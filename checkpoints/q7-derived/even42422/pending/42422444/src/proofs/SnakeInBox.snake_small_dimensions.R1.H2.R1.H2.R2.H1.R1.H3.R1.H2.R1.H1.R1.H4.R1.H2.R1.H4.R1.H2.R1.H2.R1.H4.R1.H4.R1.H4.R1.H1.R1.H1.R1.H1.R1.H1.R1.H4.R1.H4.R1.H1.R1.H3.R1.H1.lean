import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s41972 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 828753601907441700) (lf 90117)) (node (lf 10671579287) (lf 1053928081825628188) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 8486403093894271664182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 8560199052099731406856) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 85771236081692) (lf 8781695105466144456742) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 126450682724392) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432077) (lf 126457528238156) (lf 14027432077) (lf 14027432077)) (node (lf 135255098540210) (lf 118759604977676) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403094675) (lf 14227767303) (lf 1071978769453793374) (lf 10403094675)) (node (lf 11879702701) (lf 981879282806980652) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 1026937269984608340) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277077) (lf 8560181044298291658772) (lf 3277077) (lf 3277077))) (node (node (lf 101715631349909) (lf 8412417942723020161048) (lf 101715631349909) (lf 101715631349909)) (node (lf 12752216218) (lf 100063611633716) (lf 12752216218) (lf 12752216218)) (node (lf 59930430971941) (lf 8191029983444245594120) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457347) (lf 7674566195271317061658) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7674737337554715590692) (lf 1597579)) (node (lf 88521290514584) (lf 116558702215196) (lf 88521290514584) (lf 88521290514584)) (node (lf 114912455614601) (lf 112162668904506) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772434634) (lf 6493920523659648335884) (lf 15772434634) (lf 15772434634))) (node (node (lf 647215) (lf 125353654517800) (lf 1044957166320730154) (lf 647215)) (node (lf 57727649128457) (lf 1035930175722176552) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040730831) (lf 128657491050586) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 828744804740546580) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 15704580202) (lf 8191291226307494019142) (lf 46732801187861)) (node (lf 29140480991253) (lf 8633913990591875072044) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275482) (lf 126451891093590) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178785) (lf 828750302432985110) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 100065759117336) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 918844280247222324) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029808365639) (lf 8560009900915381501960) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 7674737332057157451802) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 83571943833624) (lf 7674638259462424887334) (lf 1122439)) (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 8043699252721969889338) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 7305604284502109274124) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 425995) (lf 972891880533131312) (lf 7600842271574581133446)) (node (lf 11068532857727317475340) (lf 1035937872303685672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448521) (lf 981894675970048072) (lf 14027448521) (lf 14027448521)) (node (lf 3195139) (lf 7453205263087864905748) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 1053952273028038728) (lf 8560289163674697580624) (lf 47832447000599)) (node (lf 105015777091735) (lf 8633977040986658373676) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054815) (lf 5534653800828964536328) (lf 6376054815) (lf 6376054815)) (node (lf 3162411) (lf 1044917583901704214) (lf 3162411) (lf 3162411))) (node (node (lf 8043618172539944263818) (lf 8412670144302153367576) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13758963907) (lf 1035944469373550644) (lf 13758963907) (lf 13758963907)) (node (lf 131407143526599) (lf 8781397851398063046664) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 7305658338692754096160) (lf 3440987) (lf 3440987)))) (node (node (node (lf 83572548509830) (lf 85771235426332) (lf 7674737338654227218470) (lf 83572548509830)) (node (lf 15302230181) (lf 11543085096) (lf 15302230181) (lf 15302230181)) (node (lf 8634058124478226456714) (lf 8486529196882861523002) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638077617) (lf 7674584201973245181964) (lf 15638077617) (lf 15638077617))) (node (node (lf 10805715081) (lf 9060679732) (lf 936857586492899398) (lf 10805715081)) (node (lf 4228243495) (lf 8053768232) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8634031101774372962380) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 828759098391920660) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 119855827861590) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8412697176895033917484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 6493920521460625080328) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8191246163922941165590) (lf 3391797) (lf 3391797))) (node (node (lf 87971467526284) (lf 774704901304713244) (lf 87971467526284) (lf 87971467526284)) (node (lf 47833655337027) (lf 128650914381876) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498665) (lf 936849886690279432) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359083) (lf 1044936279357980704) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 8781397866791225835556) (lf 155659)) (node (lf 14966579351) (lf 8412535038512355262492) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 8412670160794827784246) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930564976683) (lf 999917873659625480) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112710479126669) (lf 1105960) (lf 104465953177642) (lf 112710479126669)) (node (lf 1035927981061849222) (lf 12214255656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 119860995244116) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 7674737324360576057356) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 1106006) (lf 8560181067388035842110) (lf 12013723795)) (node (lf 3691421747) (lf 94566053478444) (lf 3691421747) (lf 3691421747)) (node (lf 119311307448473) (lf 8634058127770183745620) (lf 119311307448473) (lf 119311307448473)) (node (lf 3227927) (lf 8560226080294565445652) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007061) (lf 837753097467265048) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576148527) (lf 102260353220660) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604257418382426148) (lf 7674539163777948139528) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260743) (lf 7305658335394219212826) (lf 3260743) (lf 3260743)))) (node (node (node (lf 873787397950750854) (lf 3441023) (lf 972891879727824932) (lf 873787397950750854)) (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 14564335817) (lf 125356808634426) (lf 14564335817) (lf 14564335817)) (node (lf 7315742765) (lf 7453151215494289850380) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302673) (lf 9060679720) (lf 936849889374634032) (lf 1302673)) (node (lf 58827831877675) (lf 14227767336) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 15301804132) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161204) (lf 8559964871516177481748) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 117108257235091) (lf 1106040) (lf 1044953874094161990) (lf 117108257235091)) (node (lf 1387172460461588500) (lf 116559775957036) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 1035947769116541018) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 8560009908611962896406) (lf 3178789) (lf 3178789))) (node (node (lf 87421711769747) (lf 116558433779736) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 1026930672914726964) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 8191093033839028895752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 999917874867585050) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 900803497418096664) (lf 8781442903887011250214) (lf 1122313)) (node (lf 29140078370853) (lf 1026906483659030556) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 918836586618650682) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 8559982881516640485388) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 112159246352436) (lf 1071975470382039088) (lf 3288473613)) (node (lf 96768634421388) (lf 1026932871938015272) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027399313) (lf 8634058121173113978952) (lf 14027399313) (lf 14027399313)) (node (lf 3293443) (lf 8781370836397368541204) (lf 3293443) (lf 3293443))) (node (node (lf 84023517438318590189256710) (lf 1026932874555457612) (lf 1071978771601277022) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 8043699245025388494892) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967062734) (lf 6493884492663606050824) (lf 14967062734) (lf 14967062734)) (node (lf 3309867) (lf 972874286601994262) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 1026904285978066968) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609411) (lf 125351037157428) (lf 15369609411) (lf 15369609411)) (node (lf 135805726941351) (lf 1044909887320309768) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 101165807517728) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900803498022609030) (lf 837755301926486044) (lf 7674755353052736733222) (lf 900803498022609030)) (node (lf 30239724216359) (lf 94563771711528) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162635) (lf 112163608428616) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 7305658327697637818380) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 900819990092513334) (lf 1071965575314260038) (lf 14027071633)) (node (lf 12819243183) (lf 1035953265466703912) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 1053954470104973388) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260685) (lf 855785094202769428) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 9060679766) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416630936) (lf 8634103141776224976940) (lf 12416630936) (lf 12416630936)) (node (lf 7181459523) (lf 7674512142180183867400) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 972891878788300822) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 109963377180726) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1071957875511640072) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342701) (lf 7674737335355692335136) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 7674638258362913259556) (lf 548883)) (node (lf 2214846493) (lf 7527109337371195686940) (lf 2214846493) (lf 2214846493)) (node (lf 1477237857751474246) (lf 1026920777310191670) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 58830516477995) (lf 8781650052977196253192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 918820095555379338) (lf 109960491499560) (lf 122058139484202) (lf 918820095555379338)) (node (lf 22542605918217) (lf 981884780365135912) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 14228062292) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 8781541968785162420236) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 14630871130) (lf 1044953873557291070) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 819749698234925100) (lf 3959873587) (lf 3959873587)) (node (lf 119311240331416) (lf 1053958869091172436) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162395) (lf 8560289130689348747284) (lf 3162395) (lf 3162395))) (node (node (lf 119309428007049) (lf 94568200896536) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 13690830900) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 720650709988802568) (lf 15638241445) (lf 15638241445)) (node (lf 3490121) (lf 855785094605422618) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 8560289139485441769508) (lf 1409392645)) (node (lf 3422871587) (lf 8486403079600620503068) (lf 3422871587) (lf 3422871587)) (node (lf 14564270217) (lf 7527172404258653405242) (lf 14564270217) (lf 14564270217)) (node (lf 13429720636300764741676) (lf 8559955859918876213260) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1433739) (lf 918828891312324652) (lf 972881984928333872) (lf 1433739)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8412634141893413404744) (lf 1712209) (lf 1712209)) (node (lf 7986864223) (lf 7453178241490100633620) (lf 7986864223) (lf 7986864223))) (node (node (lf 954848893111279762) (lf 954873081225707592) (lf 8191291228506517274698) (lf 954848893111279762)) (node (lf 65424633159703) (lf 126455380754476) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244826) (lf 1053967665184194660) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 126454038577176) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663171) (lf 954875276826345524) (lf 1663171) (lf 1663171)) (node (lf 128108608643271) (lf 828753600028393480) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490133) (lf 738678302637850656) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 954846693215076376) (lf 936849888703545382) (lf 40134926016521)) (node (lf 55528894341157) (lf 8634103132980131954716) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 8634031091878768312378) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958121) (lf 6493974566855176880140) (lf 1958121) (lf 1958121))) (node (node (lf 5435957257) (lf 5771788295) (lf 891817192172601406) (lf 5435957257)) (node (lf 1433647) (lf 116554004594728) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1026930674257133640) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 100615582834835) (lf 116557292945492) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 954857684774584364) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966964382) (lf 7674476113383164837896) (lf 14966964382) (lf 14966964382)) (node (lf 3522861) (lf 909828289865531414) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397525) (lf 10469310492) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674953) (lf 1026940568519524404) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266394278) (lf 7453277314084833198088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 7305703374689027883040) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 954848891969896476) (lf 8191291208715307974694) (lf 352267)) (node (lf 56628540203047) (lf 94566053412904) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254455284244554) (lf 125357748158536) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 679987) (lf 118756651384844) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 918836587893719098) (lf 1044946176573243466) (lf 1543675923)) (node (lf 16040583343) (lf 126451891093544) (lf 16040583343) (lf 16040583343)) (node (lf 186924762046484) (lf 981896877006602316) (lf 186924762046484) (lf 186924762046484)) (node (lf 3211535) (lf 999900282278887444) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507029) (lf 1053962166686400523) (lf 119307280507029) (lf 119307280507029)) (node (lf 1531963) (lf 1053936878858616876) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 8781316786604770230280) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 1044953870872936470) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 8633850931400998748188) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 119858981978166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757368004680) (lf 8560145008904202862600) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309935) (lf 7674755349754201849888) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 936849888569327652) (lf 1335431)) (node (lf 88521357631641) (lf 8486340029205837201436) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638012103) (lf 8486529194683838267446) (lf 15638012103) (lf 15638012103)) (node (lf 131407411962059) (lf 5903624713299868942348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 116557561364520) (lf 936857579513495594) (lf 385041)) (node (lf 57727112241161) (lf 900822184887795752) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 15704342614) (lf 7449862223) (lf 7449862223)) (node (lf 974903) (lf 1044953870201847820) (lf 974903) (lf 974903))) (node (node (lf 29139004497941) (lf 15301959780) (lf 972888583474593862) (lf 29139004497941)) (node (lf 12282388627) (lf 7822257251347178405932) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905995) (lf 119854821228630) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 8191048005539336503318) (lf 3293467) (lf 3293467))) (node (node (lf 7969822186296669536392) (lf 900803493190074392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309471) (lf 15301640244) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273482279) (lf 7453205256490795139080) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342667) (lf 1044936278955327514) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 702645113813434392) (lf 1044926379994726438) (lf 73735)) (node (lf 15235063971) (lf 8486421093999130017820) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 8486403096093294919738) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 972859992279531532) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695879) (lf 1053936880133685292) (lf 8191246178216592326704) (lf 1695879)) (node (lf 59926403964965) (lf 954873077803057192) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416017) (lf 8043735289215570313288) (lf 5436416017) (lf 5436416017)) (node (lf 210014640521278) (lf 6051252713483388846100) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1237015) (lf 1026930675263766600) (lf 8560289160376162697290) (lf 1237015)) (node (lf 105015777091763) (lf 7822320301741961707564) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 936830094205911060) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8191102048734865047574) (lf 3309863) (lf 3309863))) (node (node (lf 120409073901723) (lf 8486403077401597247512) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 1035940071326974004) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7674593206973476683784) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424599) (lf 7674584212968361459744) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605864921497911300) (lf 1026904287253135384) (lf 1071957877524906022) (lf 79791760605864921497911300)) (node (lf 11544076450) (lf 1053928082765594652) (lf 11544076450) (lf 11544076450)) (node (lf 129207314800843) (lf 102262635151418) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958065) (lf 7674566187574735667212) (lf 1958065) (lf 1958065))) (node (node (lf 9731940489) (lf 125351036878855) (lf 999903583229689918) (lf 9731940489)) (node (lf 7449485359) (lf 116556286296104) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 954875276960628812) (lf 5839151123) (lf 5839151123)) (node (lf 3211529) (lf 8191102047635353419796) (lf 3211529) (lf 3211529))) (node (node (lf 711652314142883974) (lf 1035944471856726100) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7010591510958326464662) (lf 954857687056285740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623090208) (lf 5534689829625983565832) (lf 23623090208) (lf 23623090208)) (node (lf 3260721) (lf 1044936278686892054) (lf 3260721) (lf 3260721))) (node (node (lf 720662262378037388) (lf 85767678656540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125358554284226) (lf 1035953265466703924) (lf 125358554284226) (lf 125358554284226)) (node (lf 9076870067985174806694) (lf 8560081958509419560968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 891813892027105312) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1663115) (lf 1026906486276390940) (lf 1044953871946678310) (lf 1663115)) (node (lf 88859811120685952419553286) (lf 112155286732840) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495254455284244492) (lf 116561923440716) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 2023603) (lf 8560081960708442816524) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 122060287705182) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 900814488306352172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551708308) (lf 8634112166567665778764) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326223) (lf 7674701299961603538964) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 1035953267949748324) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414162721943142426) (lf 100061329932340) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442819) (lf 828744803935240200) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 720660605593452570) (lf 3277119) (lf 3277119))) (node (node (lf 10805829787) (lf 954848888547082268) (lf 10805829787) (lf 10805829787)) (node (lf 127007486189767) (lf 12214796342) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 8560181037701221892104) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391859) (lf 999917875270238240) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 7674593222366639472676) (lf 155653)) (node (lf 12819095707) (lf 85769960456220) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 8633977046484216512566) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030211084363) (lf 972891877848776712) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000834017446539126980612) (lf 94567328481320) (lf 891809487940616234) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 128649974415400) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 128656551526476) (lf 114362968260748) (lf 114362968260748)) (node (lf 991349) (lf 1044936278015803404) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 14228185172) (lf 1071984267011932264) (lf 12013707411)) (node (lf 11879686289) (lf 1026915279751774252) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 1035944469373567060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293461) (lf 7674755343157132083220) (lf 3293461) (lf 3293461))) (node (node (lf 119307817394325) (lf 8486204919017992585240) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550815898) (lf 12482723892) (lf 12550815898) (lf 12550815898)) (node (lf 13134604257418583777378) (lf 8559964864919107715080) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3162439) (lf 972865490777276442) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3359103) (lf 972886382169604132) (lf 1335443)) (node (lf 88521290514576) (lf 10469687324) (lf 88521290514576) (lf 88521290514576)) (node (lf 128107668906183) (lf 116560715481146) (lf 128107668906183) (lf 128107668906183)) (node (lf 130857656139978) (lf 828743704692031500) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81605370723245044590002182) (lf 126452897726504) (lf 1071978764487606314) (lf 81605370723245044590002182)) (node (lf 10920940892388331929636) (lf 102262634922024) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 14630715482) (lf 13893198023) (lf 13893198023)) (node (lf 16577773750) (lf 7305586274501646270484) (lf 16577773750) (lf 16577773750))) (node (node (lf 83418980732527781374738436) (lf 15704342539) (lf 8560226107782356140102) (lf 83418980732527781374738436)) (node (lf 1387172460461703204) (lf 837764096744439852) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224209946) (lf 128650914381910) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211553) (lf 7305631311597431685142) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 102264782405656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015575691422) (lf 954873077803057204) (lf 105015575691422) (lf 105015575691422)) (node (lf 56631493189671) (lf 8781370829800298774536) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 8191246166121964421146) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 83572212269080) (lf 972874287675736102) (lf 1237127)) (node (lf 29139809902627) (lf 8634031075386093895708) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829174300739) (lf 8412634134196832010298) (lf 58829174300739) (lf 58829174300739)) (node (lf 16040943847) (lf 7453178237092054122508) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187857) (lf 1138740) (lf 8560226095687728234544) (lf 1187857)) (node (lf 11068532859376786243596) (lf 1053952271081603112) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027432137) (lf 1053952271081717832) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 7674566191972782178324) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 109960223457352) (lf 8781650092559614853200) (lf 47830836371475)) (node (lf 135802505339063) (lf 900814491527741484) (lf 135802505339063) (lf 135802505339063)) (node (lf 778319) (lf 5682227753418909384712) (lf 778319) (lf 778319)) (node (lf 3195179) (lf 828759098526138390) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539877081226) (lf 8486457120597125791768) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14295834819) (lf 1053958868151468084) (lf 14295834819) (lf 14295834819)) (node (lf 131407143526567) (lf 101164196904968) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 7674593220167616217120) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900803498022609030) (lf 85770967089180) (lf 972886382303821862) (lf 900803498022609030)) (node (lf 1368103) (lf 900814488306286632) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 8634103149472806371386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1712305) (lf 972867688861040652) (lf 1712305) (lf 1712305))) (node (node (lf 11879456905) (lf 9329115188) (lf 118760544862278) (lf 11879456905)) (node (lf 7449468967) (lf 1035947767908483112) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 954875279242330188) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 7305703368091958116372) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 119856096297046) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 8634058105779951190060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 828743704423596040) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 8560181045397803286550) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 102266795671606) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755017) (lf 118759604944904) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 1071957877122252832) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 891802890870800420) (lf 286731)) (node (lf 14966841503) (lf 8633895967397272535068) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 8634031089679745056822) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801099) (lf 1044953869933412360) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552868493) (lf 327691) (lf 108863999754282) (lf 112711552868493)) (node (lf 1035927981531652230) (lf 900819985864507432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 125358553464916) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 972886380558991372) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 704523) (lf 972888582937722942) (lf 14161207443)) (node (lf 3959857203) (lf 100067101294636) (lf 3959857203) (lf 3959857203)) (node (lf 14564360392) (lf 981901275053113428) (lf 14564360392) (lf 14564360392)) (node (lf 3277079) (lf 8781587009179482718228) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349897) (lf 10200875032) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228341815) (lf 1026922976333217844) (lf 4228341815) (lf 4228341815)) (node (lf 13134604257418583777316) (lf 8191047997842755108872) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3293511) (lf 999883785980166170) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3506559) (lf 8560226089090658467876) (lf 872488965)) (node (lf 2617548835) (lf 128653330300956) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 126456320278586) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433745) (lf 837764098019508268) (lf 118759605272624) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 704552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 15436021862) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144808) (lf 693635709294297108) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 117108525670547) (lf 983051) (lf 8560289158177139441734) (lf 117108525670547)) (node (lf 1499191) (lf 11543429164) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1053962167626055770) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 828752501456273430) (lf 3195173) (lf 3195173))) (node (node (lf 102815008792731) (lf 10201251864) (lf 102815008792731) (lf 102815008792731)) (node (lf 6644392003) (lf 1035937872303685684) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798886) (lf 8781388844198808289288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 1044953871141371930) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541666164741) (lf 900803497686532120) (lf 855785095410728998) (lf 22541666164741)) (node (lf 55528357437477) (lf 1053928081825906716) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 954865381355978810) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 6051252709085342334988) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 112159514787892) (lf 8560289146082511536176) (lf 5435957261)) (node (lf 11812577420) (lf 1035940071326973992) (lf 11812577420) (lf 11812577420)) (node (lf 941365585509941392) (lf 981894677983346760) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 1035940073810214988) (lf 1071984269159415912) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 8412634126500250615852) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177917086) (lf 828739306377019400) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326251) (lf 8560081966206000955414) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 774704900767809564) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674947) (lf 126450683002932) (lf 15369674947) (lf 15369674947)) (node (lf 131407143297191) (lf 828759097586614280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 891800691847544864) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 10469212171) (lf 8560199068592405823526) (lf 1138699)) (node (lf 56628540153895) (lf 981879282806915112) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 116561655005256) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 7674593209172499939340) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 12483354682) (lf 936859785516154954) (lf 14027202705)) (node (lf 16040468655) (lf 1053967664244621352) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 112158239801420) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 891813891221798932) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929301) (lf 1026940570868416602) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416630936) (lf 1026915281094344748) (lf 12416630936) (lf 12416630936)) (node (lf 15504023779) (lf 972858892499451912) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 8191291199919214952470) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 774704903586414620) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 112162400469046) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 7305766411889671651336) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162479) (lf 972886381901168672) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 972874287541518372) (lf 548899)) (node (lf 2214830105) (lf 7822257242551085383708) (lf 2214830105) (lf 2214830105)) (node (lf 1477237857281687560) (lf 100063611895862) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13355938164705535475786) (lf 8781695088973470040072) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 918828891648401546) (lf 112159514787880) (lf 127555697705002) (lf 918828891648401546)) (node (lf 57727112241189) (lf 1026920777309929512) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 14630469718) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 8191291194421656813580) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 15301640199) (lf 1071975471321563198) (lf 1220629)) (node (lf 3691405347) (lf 102266124582956) (lf 3691405347) (lf 3691405347)) (node (lf 14564262040) (lf 1026940568519524438) (lf 14564262040) (lf 14564262040)) (node (lf 3195163) (lf 8781695095570539806740) (lf 3195163) (lf 3195163))) (node (node (lf 6789122479188201341064) (lf 7527046284777389129752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309023) (lf 14227767348) (lf 4228309023) (lf 4228309023)) (node (lf 127558718603428) (lf 6493974564656153624584) (lf 127558718603428) (lf 127558718603428)) (node (lf 3162443) (lf 891813891624452122) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 112159246352395) (lf 8781650068370359042084) (lf 2483134469)) (node (lf 6644097059) (lf 8633977032190565351452) (lf 6644097059) (lf 6644097059)) (node (lf 15638012041) (lf 7822320309438543102010) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 1026915282100977708) (lf 8560145030894435418160) (lf 1695883)) (node (lf 26941055131685) (lf 15704342568) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465225) (lf 8486421118188385828936) (lf 5436465225) (lf 5436465225)) (node (lf 7449862207) (lf 7674539170375017906196) (lf 7449862207) (lf 7449862207))) (node (node (lf 116558434312338) (lf 109960223178824) (lf 8560226109981379395658) (lf 116558434312338)) (node (lf 11437512784544503578662) (lf 128654404042796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 1053968764695822438) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 128653061865496) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 112155958018100) (lf 1728707) (lf 1728707)) (node (lf 128108608643239) (lf 7010510420318724866056) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539285) (lf 6493992592248802672672) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 83571944112152) (lf 118759605190694) (lf 40134926082057)) (node (lf 55528894275589) (lf 1026906485001322524) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 954865383637680186) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040927441) (lf 828750301761896460) (lf 16040927441) (lf 16040927441))) (node (node (lf 3288604689) (lf 9060401204) (lf 909831590682116158) (lf 3288604689)) (node (lf 3288719403) (lf 1026937269984591912) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 8634112164368642523208) (lf 5704933443) (lf 5704933443)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 981901276328181844) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 8412670155297269645356) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610177917086) (lf 972854494452875272) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178801) (lf 936849887629803542) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397517) (lf 900805692213231644) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369674957) (lf 1035947767908483124) (lf 15369674957) (lf 15369674957)) (node (lf 8781695141208057757862) (lf 7674638242969750470664) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 7674638256163890004000) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 954848892238331932) (lf 8560226090190170095654) (lf 614411)) (node (lf 88858040197222780681601030) (lf 100059182432296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 126457259802696) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13651122103079349665842) (lf 7305703363693911605260) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812111379) (lf 954865384912748602) (lf 118761215950928) (lf 1812111379)) (node (lf 1071961176731410598) (lf 128650914381864) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14564368595) (lf 8486529206778466173004) (lf 14564368595) (lf 14564368595)) (node (lf 3244303) (lf 1044936278552674324) (lf 3244303) (lf 3244303))) (node (node (lf 88520954929289) (lf 1053962168901124186) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 837769590141796404) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 5903633718300100444168) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 1071975468637208598) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 774704905868115996) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 125356540198966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757367775272) (lf 7674737322161552801800) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342703) (lf 8560199065293870940192) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 118759605174308) (lf 1597575)) (node (lf 88521223381137) (lf 8633913981795782049820) (lf 88521223381137) (lf 88521223381137)) (node (lf 13490512009) (lf 8634103147273783115830) (lf 13490512009) (lf 13490512009)) (node (lf 130857656139978) (lf 6051198665889813790732) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647185) (lf 9060401192) (lf 1044943972181000234) (lf 647185)) (node (lf 26940786647049) (lf 918836583665713192) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 983126) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 8560289126291302236172) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 15436144742) (lf 8560199086184591867974) (lf 46731190542357)) (node (lf 12550824099) (lf 837764094462738476) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 1035953265466703958) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 8559982887014198624278) (lf 3326235) (lf 3326235))) (node (node (lf 7969822190145161576584) (lf 1026904284635496472) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 860289795624386718) (lf 15435874356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616135) (lf 7674566185375712411656) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 972881983451938842) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 702645114081869848) (lf 828759099599880230) (lf 188423)) (node (lf 12013854883) (lf 8633995046589074866204) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906121) (lf 8633977048683239768122) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 8559964867118130970636) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433759) (lf 100064618266676) (lf 8560181059691454447664) (lf 1433759)) (node (lf 59926403964941) (lf 109956934729768) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396576851988690042896) (lf 8486457146985404858440) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 210014103650366) (lf 720657307058569236) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 30238247673875) (lf 1035937874518523976) (lf 8781695125257353756746) (lf 30238247673875)) (node (lf 101717107957927) (lf 900814489246040108) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087639) (lf 101166210785318) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 8560036930209727168534) (lf 3326247) (lf 3326247))) (node (node (lf 120409073868947) (lf 900803496411463704) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 1053954470104891444) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 972868788104249352) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490135) (lf 8560027928508030550048) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869319544422404) (lf 1035911486507892760) (lf 972881984257245222) (lf 79791760605869319544422404)) (node (lf 125355869642914) (lf 94561490010152) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 8412697184591615311930) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040730801) (lf 972865489837752332) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805715085) (lf 125353386082356) (lf 1044939579503476798) (lf 10805715085)) (node (lf 3154468903) (lf 119852807929896) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 8043735291414593568844) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 8560036929110215540756) (lf 3227913) (lf 3227913))) (node (node (lf 819738705199775878) (lf 1053958870366240852) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 1026915279752052780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520355377184) (lf 5682263782215928414216) (lf 193520355377184) (lf 193520355377184)) (node (lf 3309873) (lf 8191210135125922136086) (lf 3309873) (lf 3309873))) (node (node (lf 87971467575444) (lf 1026906483658653724) (lf 87971467575444) (lf 87971467575444)) (node (lf 125358554316994) (lf 1053967664244621364) (lf 125358554316994) (lf 125358554316994)) (node (lf 1908841) (lf 855785093397463048) (lf 1908841) (lf 1908841)) (node (lf 3178857) (lf 936849888300892192) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1155085) (lf 1035913685262712860) (lf 1071975469710950438) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 116553870114856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432139) (lf 13690912844) (lf 14027432139) (lf 14027432139)) (node (lf 1859795) (lf 855785093665898508) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 13422878792) (lf 127557845844072) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 918828887084269612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1035940072535146572) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 7674737328758622568468) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507017) (lf 1053967666459263076) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276699) (lf 981884780365135924) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442787) (lf 7305586267904576503816) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 828750302701420570) (lf 3309887) (lf 3309887))) (node (node (lf 10805829783) (lf 85767678754844) (lf 10805829783) (lf 10805829783)) (node (lf 127007486173379) (lf 7527172402059630149686) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 7674755336560062316552) (lf 15638257865) (lf 15638257865)) (node (lf 3424627) (lf 1044953871544025120) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 972868789983297572) (lf 286725)) (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 918834387595395126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030211084331) (lf 8191291192222633558024) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81000834017453136398098442) (lf 9060122664) (lf 118759067353130) (lf 81000834017453136398098442)) (node (lf 819750800901554310) (lf 8053489704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 13691191372) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 8560145011103226118156) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 14227767307) (lf 7674737351848366751806) (lf 14161191059)) (node (lf 97318457409680) (lf 1035922479140732972) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104419007622332438) (lf 1053958868151484500) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 8560199058696801173524) (lf 3162391) (lf 3162391))) (node (node (lf 101715094446217) (lf 702645112806801432) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466155454618) (lf 900822184887795764) (lf 104466155454618) (lf 104466155454618)) (node (lf 107598678076773038304280612) (lf 5903651732698609958920) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 8560009910810986151962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8191246171619522560036) (lf 1597587)) (node (lf 88521290481808) (lf 119857237147676) (lf 88521290481808) (lf 88521290481808)) (node (lf 119310502125705) (lf 12482953274) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742821) (lf 7010429357724455305228) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 126453166161960) (lf 855785096081817648) (lf 1187979)) (node (lf 10920940892388331929608) (lf 13422362664) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966972619) (lf 126459138850916) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 7674521155976508391444) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83418980840614172431630340) (lf 15704612970) (lf 8781587036667273412678) (lf 83418980840614172431630340)) (node (lf 1387172460461703188) (lf 109962706092076) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558295504352788506) (lf 8634103167064992415834) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244321) (lf 7674566193072293806102) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 8486340027006813945880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 109956934729780) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808136231) (lf 828752500516749320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 8560181047596826542106) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 837753102634795032) (lf 8191147093527231856678) (lf 1368199)) (node (lf 55528088969251) (lf 954848890963263516) (lf 55528088969251) (lf 55528088969251)) (node (lf 99739700883462732043010058) (lf 8486421110491804434490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 7674539165976971395084) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 109960223064116) (lf 999917876343980080) (lf 1140957193)) (node (lf 97318390243469) (lf 109959216431144) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 109959216545864) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 972865490374623252) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 112159246434380) (lf 8781695128555888640080) (lf 47832447049751)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 778271) (lf 5903588682303826657288) (lf 778271) (lf 778271)) (node (lf 3244331) (lf 7305703369191469744150) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 954846691940007960) (lf 1286173) (lf 1286173)) (node (lf 15369576643) (lf 116556286296116) (lf 15369576643) (lf 15369576643)) (node (lf 127008828350631) (lf 936823494652805128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960827576454) (lf 85771235524636) (lf 8191246172719034187814) (lf 109960827576454)) (node (lf 30239321546787) (lf 918828887084204072) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058124478159274122) (lf 1035930176930496570) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857454665904) (lf 6494001588452941152268) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14026940553) (lf 12214919222) (lf 999907981276201030) (lf 14026940553)) (node (lf 7449600047) (lf 1053962166686400552) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 981896874993303628) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 128649974693895) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630936) (lf 981879284820557868) (lf 12416630936) (lf 12416630936)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 7674755344256643710998) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 7379472334386467536924) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 8043618185729653817398) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500754985) (lf 999900281473581064) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441003) (lf 8191210140623480274976) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 118758261997604) (lf 548875)) (node (lf 8191210140627843104918) (lf 102265050841116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 954863184614424630) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1071975467697684488) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112711552966797) (lf 1138728) (lf 114361557975082) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 918834384642424872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 126458065109076) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 8191246158425383026700) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 1138774) (lf 8560199081786545356862) (lf 12013756563)) (node (lf 3557187619) (lf 8412535047308448284716) (lf 3557187619) (lf 3557187619)) (node (lf 119311240331416) (lf 8634103163766457532500) (lf 119311240331416) (lf 119311240331416)) (node (lf 3293463) (lf 999917874464931860) (lf 3293463) (lf 3293463))) (node (node (lf 119307817394313) (lf 900803493189976088) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341807) (lf 1035930175722176564) (lf 4228341807) (lf 4228341807)) (node (lf 15638241507) (lf 6051252706886319079432) (lf 15638241507) (lf 15638241507)) (node (lf 3342663) (lf 1044919782924959770) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 999917875538673700) (lf 1409359877)) (node (lf 2885984291) (lf 10469965852) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 128655343566906) (lf 14027399305) (lf 14027399305)) (node (lf 7315693613) (lf 972858892767887372) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 11543085067) (lf 999900284157935664) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 14630469672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 15704457322) (lf 16040845519) (lf 16040845519)) (node (lf 958573) (lf 828747003763834900) (lf 958573) (lf 958573))) (node (node (lf 117108525703317) (lf 1138808) (lf 8781650087062056714310) (lf 117108525703317)) (node (lf 30239992635415) (lf 119858310889516) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 8634112179761805312100) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 7674584207470803320854) (lf 3227941) (lf 3227941))) (node (node (lf 120407194837147) (lf 119856968712216) (lf 120407194837147) (lf 120407194837147)) (node (lf 11880144581317376917571) (lf 1053952271081603124) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 108203214755541699262988326) (lf 747672307753074696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424597) (lf 1071975468905644058) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852209157) (lf 918817896196046872) (lf 891813892429758502) (lf 40133852209157)) (node (lf 29139809902597) (lf 85769960734748) (lf 29139809902597) (lf 29139809902597)) (node (lf 113813212455107) (lf 8043735281518988918842) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994831) (lf 6125039685380314759180) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731785) (lf 116557292929076) (lf 8781650074967428808752) (lf 2214731785)) (node (lf 11611177100) (lf 1053954470104891432) (lf 11611177100) (lf 11611177100)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 7674584206371291693076) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 1053954472319729740) (lf 8781695136252470034526) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 8633995055385167888428) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967062686) (lf 7305541231908302716936) (lf 14967062686) (lf 14967062686)) (node (lf 3391789) (lf 855785094336987158) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 819740897712603164) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867593) (lf 128649974693940) (lf 14295867593) (lf 14295867593)) (node (lf 135805189808295) (lf 7010555456314998652936) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 1044923081459843104) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 900805696709787676) (lf 8781559997477323096102) (lf 106507)) (node (lf 30239724199971) (lf 1035922479140667432) (lf 30239724199971) (lf 30239724199971)) (node (lf 59928551710733) (lf 13422477384) (lf 59928551710733) (lf 59928551710733)) (node (lf 811091) (lf 8560036924712169029644) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252833928) (lf 12482723851) (lf 118760813297738) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 125352379449384) (lf 12819226791) (lf 12819226791)) (node (lf 186924762046546) (lf 8412697194487219961932) (lf 186924762046546) (lf 186924762046546)) (node (lf 3326221) (lf 936849887495585812) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 1026940571136852058) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416630936) (lf 8634112148975479734316) (lf 12416630936) (lf 12416630936)) (node (lf 15772459235) (lf 8191020976244990836744) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 8560226081394077073430) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 8412490002516081475612) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 116560447045686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 972881982243979272) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244399) (lf 8191246169420499304480) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 855785095276511268) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 837755298369716252) (lf 2214830097) (lf 2214830097)) (node (lf 14027399367) (lf 8412697182392592056374) (lf 14027399367) (lf 14027399367)) (node (lf 13355929156955920744490) (lf 5534689831825006821388) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 918828892453707914) (lf 116553870016519) (lf 1044939574134423594) (lf 918828892453707914)) (node (lf 26940786663433) (lf 1035927976698888232) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 15301640278) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 8560226075896518934540) (lf 974951) (lf 974951))) (node (node (lf 29139004465171) (lf 15301927012) (lf 8560289153779092930622) (lf 29139004465171)) (node (lf 12550856883) (lf 7379535393577343860780) (lf 12550856883) (lf 12550856883)) (node (lf 119311240331416) (lf 1035947767908483158) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244315) (lf 7010456384819777716246) (lf 3244315) (lf 3244315))) (node (node (lf 7969714099905612644488) (lf 8412490000317058220056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732412989545260630046) (lf 704564) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892455) (lf 828750301493461000) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 118759605092378) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 8781695104366632828964) (lf 2483200005)) (node (lf 11208532131) (lf 900805695434719260) (lf 11208532131) (lf 11208532131)) (node (lf 128107668971721) (lf 900822185827434554) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960551) (lf 7305586270103599759372) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302663) (lf 1026915282369413164) (lf 7674737344151785357360) (lf 1302663)) (node (lf 26941055131661) (lf 983080) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448841) (lf 8633995070778330677320) (lf 5436448841) (lf 5436448841)) (node (lf 210014640652382) (lf 972862191839690772) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 116558702747794) (lf 981894678989979720) (lf 999917878088810570) (lf 116558702747794)) (node (lf 11437512784544503578646) (lf 11543707692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 666609718516678668) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 7674593214670058078230) (lf 3227943) (lf 3227943))) (node (node (lf 102815008776339) (lf 10201530392) (lf 102815008776339) (lf 102815008776339)) (node (lf 1859779) (lf 981896874993221684) (lf 1859779) (lf 1859779)) (node (lf 135805726957799) (lf 7305658325498614562824) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359063) (lf 828752502127362080) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79790579942186610048679940) (lf 981868290710913048) (lf 999900283486847014) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 8634112140179386712092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 1026922976333447226) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040927409) (lf 7305631306099873546252) (lf 16040927409) (lf 16040927409))) (node (node (lf 5436088337) (lf 119855827861556) (lf 936853188446388286) (lf 5436088337)) (node (lf 3288719399) (lf 1035944469373550632) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1035937873511891016) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 7305658332095684329492) (lf 3383707) (lf 3383707))) (node (node (lf 100615985488019) (lf 1026937272601968724) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 8486457131592242069548) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376005665) (lf 8190984947447971807240) (lf 6376005665) (lf 6376005665)) (node (lf 3211569) (lf 118759605059606) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 918820090991149084) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924391106) (lf 1053962166686400564) (lf 116561924391106) (lf 116561924391106)) (node (lf 9076843046387410583718) (lf 972874285662470152) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 8560081971703559094304) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155211) (lf 85771235803164) (lf 8781587019075087368230) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 426024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 128656283091016) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023651) (lf 972874285930905612) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 981886982677020730) (lf 1044949475108126800) (lf 3422724115)) (node (lf 1450033) (lf 819749693805723692) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 8634103159368411021388) (lf 14295916693) (lf 14295916693)) (node (lf 3260687) (lf 1071957876316946452) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349911) (lf 119855828107354) (lf 101715631349911) (lf 101715631349911)) (node (lf 1414164371814629418) (lf 12214255668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 6124994647185017716744) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8560289131788860375062) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 10469408796) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 126456051843126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757233557544) (lf 972886380290555912) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3482023) (lf 972891879459389472) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 999900283352629284) (lf 1204363)) (node (lf 725166411895472272) (lf 109961632350236) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119311039013063) (lf 1053942376416755766) (lf 119311039013063) (lf 119311039013063)) (node (lf 15973834978) (lf 6124985642184786214924) (lf 15973834978) (lf 15973834978))) (node (node (lf 385055) (lf 119856096297000) (lf 122060286967850) (lf 385055)) (node (lf 57727649128485) (lf 954865381221548072) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448519) (lf 125358956118106) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 8781695091172493295628) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 15435874315) (lf 8781560015069509140550) (lf 46732801155093)) (node (lf 12550824083) (lf 8412553061706957799468) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 1053967664244621398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 6125039690877872898070) (lf 3375389) (lf 3375389))) (node (node (lf 7969822190145161560200) (lf 1035911484024455192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015844192430) (lf 15704342580) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029942616103) (lf 972865489569316872) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 8191210137324945391642) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 83571943735320) (lf 7010555472807673069606) (lf 319495)) (node (lf 15235080355) (lf 918820093944234012) (lf 15235080355) (lf 15235080355)) (node (lf 8560262142083443769480) (lf 7822338323837052616762) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927759) (lf 693631311247785996) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695903) (lf 102263909990452) (lf 7674755358550294872112) (lf 1695903)) (node (lf 26941055082509) (lf 981894675969933352) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 8634031099575349706824) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 828750302298767380) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 1035937874786959432) (lf 999917878491463760) (lf 30238650343447)) (node (lf 101717107957911) (lf 8043681230626878980140) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 122060287156318) (lf 778331) (lf 778331)) (node (lf 3375401) (lf 936831191234199574) (lf 3375401) (lf 3375401))) (node (node (lf 6862900449933387776138) (lf 8412634115505134338072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 112158239719476) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 8191102041038283653128) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359067) (lf 6494001599448057430048) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869320014209030) (lf 1053925885017407512) (lf 8560145025396877279270) (lf 79791760605869320014209030)) (node (lf 15302172834) (lf 819749693805658152) (lf 15302172834) (lf 15302172834)) (node (lf 8043708269824413548682) (lf 8634058113476532584506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908945) (lf 8560009903114404757516) (lf 1908945) (lf 1908945))) (node (node (lf 11879456909) (lf 125353654517812) (lf 1071961177267748926) (lf 11879456909)) (node (lf 4228243499) (lf 125351037157416) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 8412670172889455689804) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 999880487445282836) (lf 3260681) (lf 3260681))) (node (node (lf 819742003801809030) (lf 116557293224020) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651925142) (lf 1053936877918928940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 23622975520) (lf 5903624711100845686792) (lf 23622975520) (lf 23622975520)) (node (lf 3326257) (lf 7674737329858134196246) (lf 3326257) (lf 3326257))) (node (node (lf 87971467575436) (lf 1035913683047612444) (lf 87971467575436) (lf 87971467575436)) (node (lf 125358554317000) (lf 125352379449396) (lf 125358554317000) (lf 125358554317000)) (node (lf 66527500755045) (lf 891813890416492552) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 118759605141536) (lf 3228009) (lf 3228009)))) (node (node (node (lf 42334217805837) (lf 1035913685531148316) (lf 8560289140584953397286) (lf 42334217805837)) (node (lf 100617059360931) (lf 119852807651368) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 119860458373196) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 891813890684928012) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 13690830855) (lf 130856380727406) (lf 5570224147)) (node (lf 1369121227842879504) (lf 954857684640104492) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 1053954471044661324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 972886381095862292) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007063) (lf 126452897874022) (lf 119309428007063) (lf 119309428007063)) (node (lf 12752216242) (lf 1026920777309929524) (lf 12752216242) (lf 12752216242)) (node (lf 1876069) (lf 7674521149379438624776) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7305631313796454940698) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1026906483658752028) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 7822320307239519846454) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638241481) (lf 972888579313844232) (lf 15638241481) (lf 15638241481)) (node (lf 3473779) (lf 8560289137286418513952) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 8191102056431446442020) (lf 548869)) (node (lf 12819095703) (lf 819740899860201500) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 954863182332723254) (lf 1646665) (lf 1646665)) (node (lf 59930565173323) (lf 8560226073697495678984) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 95118293082253) (lf 9328558120) (lf 1044931877552914474) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 837769590141796392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 14227783764) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 7453376395475658784780) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 14228217940) (lf 972886383914434622) (lf 10403111059)) (node (lf 1466419) (lf 1053936877918650412) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 116556286312532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 972891878654083092) (lf 3211543) (lf 3211543))) (node (node (lf 119307280490633) (lf 819738698689347608) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 918836583665713204) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170596) (lf 828747002958528520) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227975) (lf 828753601236353050) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3408255) (lf 8560181053094384680996) (lf 1597603)) (node (lf 88521156264080) (lf 125354795368476) (lf 88521156264080) (lf 88521156264080)) (node (lf 128106595147913) (lf 119859250413626) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742797) (lf 7305577262904345001996) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187975) (lf 128652189450280) (lf 891813893100847152) (lf 1187975)) (node (lf 10920940892388331913224) (lf 13690830888) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714443) (lf 128658162139236) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 972859992816402452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 86321931657363) (lf 983047) (lf 999917877820375110) (lf 86321931657363)) (node (lf 11363716796102272647188) (lf 112161729380396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 1026940569861783642) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 972865490508840982) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 112160387203096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 981894675969933364) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 7674584199774221926408) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 8191264180520473935898) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 10201653272) (lf 8560081975002093977638) (lf 1630343)) (node (lf 55528894275619) (lf 981870486714236956) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 8633995063081749282874) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 972862191302819852) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731789) (lf 109960491499572) (lf 1044953872617766960) (lf 2214731789)) (node (lf 11812577444) (lf 954875276826345512) (lf 11812577444) (lf 11812577444)) (node (lf 14027432081) (lf 8412697192288196706376) (lf 14027432081) (lf 14027432081)) (node (lf 3260675) (lf 8560009907512451268628) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 981896878281670732) (lf 1044957173837004894) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 918828887755554860) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 6124949611188743929864) (lf 6376087639) (lf 6376087639)) (node (lf 3260715) (lf 7674638250666331865110) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 981868287690981400) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295867587) (lf 119852807929908) (lf 14295867587) (lf 14295867587)) (node (lf 135805726941383) (lf 999873890375516168) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 8560036935707285307424) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109961364447366) (lf 819740903148535836) (lf 8560181054193896308774) (lf 109961364447366)) (node (lf 56627600613411) (lf 954857684640038952) (lf 56627600613411) (lf 56627600613411)) (node (lf 1679437) (lf 1053944575440011322) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 12214255627) (lf 1044943977549987910) (lf 11879587985)) (node (lf 11879702695) (lf 119854821228584) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1026932871938097228) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 8560081965106489327636) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 128649974693899) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515702) (lf 8486529189186280128556) (lf 1515702) (lf 1515702)) (node (lf 6913024067) (lf 7453151213295266594824) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 8560199059796312801302) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 7527046286976412385308) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 8412553067204515938358) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273269289) (lf 1044936277747367944) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457387) (lf 8560145022098342395936) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 828759099465662500) (lf 286739)) (node (lf 1318945) (lf 7379535384781250838556) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 981884780365398070) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 8560289124092278980616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774704907479523466) (lf 109960223064104) (lf 14497021994) (lf 774704907479523466)) (node (lf 26940786663461) (lf 954863182198259752) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 128657088397396) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 8560181039900245147660) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 14630469643) (lf 8560226103384309628990) (lf 14161240211)) (node (lf 3557187603) (lf 8633895976193365557292) (lf 3557187603) (lf 3557187603)) (node (lf 14564360344) (lf 1026937271326900308) (lf 14564360344) (lf 14564360344)) (node (lf 3326231) (lf 1044953870738718740) (lf 3326231) (lf 3326231))) (node (node (lf 119309428072601) (lf 83570937102360) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341791) (lf 13422362676) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 6125039683181291503624) (lf 15369789605) (lf 15369789605)) (node (lf 3457353) (lf 7305703371390492999706) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 83571943604235) (lf 1071975469576732708) (lf 2483101701)) (node (lf 2886000675) (lf 8043681221830785957916) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 12483231802) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302667) (lf 900814492534374444) (lf 1044936280431722544) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 15301640232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 918844280918343752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25502318700) (lf 7305604288900155785236) (lf 25502318700) (lf 25502318700))) (node (node (lf 85772108734610) (lf 918844284206678088) (lf 8781695123058330501190) (lf 85772108734610)) (node (lf 34638307581975) (lf 125355869110316) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 1035953266674679908) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309861) (lf 972867689532129302) (lf 3309861) (lf 3309861))) (node (node (lf 102814874558611) (lf 125354526933016) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630403) (lf 109959216431156) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 6494001586253917896712) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473749) (lf 6125057710773940551712) (lf 3473749) (lf 3473749)))) (node (node (node (lf 22541666230281) (lf 954846692946640920) (lf 909828290939273254) (lf 22541666230281)) (node (lf 55528894308389) (lf 8634058096983858167836) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 8486457139288823463994) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 720652909012058124) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 116557561364532) (lf 8781695110963702595632) (lf 3288473609)) (node (lf 96768634421388) (lf 112158239719464) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 8634103157169387765832) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 8560027921910960783380) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301523) (lf 112159515148364) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 918828890037256236) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610177917086) (lf 7453115184498247565320) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457325) (lf 891813891356016662) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 837755296490520604) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369609417) (lf 8053768244) (lf 15369609417) (lf 15369609417)) (node (lf 9076870068535266394310) (lf 7305703361494888349704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 828759099197227040) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 918820095219302428) (lf 972891879862042662) (lf 221195)) (node (lf 56628540137507) (lf 1053936877918584872) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928820162573) (lf 119860189937736) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 891789696731267084) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 900822189384204346) (lf 999910180299456586) (lf 1204243)) (node (lf 16040452263) (lf 1053968763756265512) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685304852) (lf 8634058123372137234508) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162383) (lf 118759605043220) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 1035947770391609434) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515672) (lf 1035922480349102124) (lf 1515672) (lf 1515672)) (node (lf 15369789635) (lf 8559955857719852957704) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 999917874599149590) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 8486276978811053899804) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 12214517814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 8191210127429340741640) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 8560181050895361425440) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 891813892295540772) (lf 1204359)) (node (lf 10625473221738958618640) (lf 8043618171436002656284) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564270279) (lf 981884782378696758) (lf 14564270279) (lf 14564270279)) (node (lf 13355938164155175485482) (lf 5682263784414951669772) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 253969) (lf 116557292929064) (lf 909835981346619434) (lf 253969)) (node (lf 57727649128487) (lf 12482723880) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 15435874390) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 999917873928060940) (lf 974935) (lf 974935))) (node (node (lf 46732801122323) (lf 15301640203) (lf 8781695118660283990078) (lf 46732801122323)) (node (lf 12282388643) (lf 7527109346167288709164) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1053962166686400598) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7305604289999667413014) (lf 3277083) (lf 3277083))) (node (node (lf 7969822190145161576596) (lf 10200973336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911309487) (lf 14630469684) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273482311) (lf 7305631303900850290696) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293515) (lf 999900282681540634) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 9060679691) (lf 101166210170918) (lf 1105927)) (node (lf 12013838499) (lf 8412634117704157593628) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013001) (lf 8043681238323460374586) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076833839) (lf 7674521151578461880332) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 1035922481624170540) (lf 972886382974910512) (lf 1433735)) (node (lf 24741897609229) (lf 918844280247222312) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448785) (lf 918844283200045128) (lf 5436448785) (lf 5436448785)) (node (lf 210014640652350) (lf 8781343814799604269076) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 116558702772373) (lf 981894679258415176) (lf 1044953874362597450) (lf 116558702772373)) (node (lf 11437512780695877238806) (lf 7527172396562072010796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999919527894007962) (lf 891789699885613068) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 972868789043773462) (lf 3260711) (lf 3260711))) (node (node (lf 120407194820755) (lf 8043681219631762702360) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 1026932871938015284) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 7453232278088559411208) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408215) (lf 7305649331493499338784) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760533807327459983364) (lf 981868290979348504) (lf 1044936279760633894) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 1035913684256079900) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 1035930175722405946) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958097) (lf 7453205258689818394636) (lf 1958097) (lf 1958097))) (node (node (lf 5436219409) (lf 119856096297012) (lf 118760007991358) (lf 5436219409)) (node (lf 4228259887) (lf 1053958868151468072) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 1053952272021405768) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 7674593213570546450452) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 1035944471588290644) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 8634031084182186917932) (lf 135801968320663) (lf 135801968320663)) (node (lf 23623090256) (lf 8559919828922833928200) (lf 23623090256) (lf 23623090256)) (node (lf 3244337) (lf 999900282413105174) (lf 3244337) (lf 3244337))) (node (node (lf 88521223348365) (lf 954848888546983964) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358017413314) (lf 119854821228596) (lf 125358017413314) (lf 125358017413314)) (node (lf 9076870068535266164902) (lf 8191147077034557440008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506533) (lf 855785095008075808) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1269899) (lf 981870490002604060) (lf 999917875672891430) (lf 1269899)) (node (lf 88859811120682653817520134) (lf 109955995041832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495254455082893324) (lf 13422755912) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023635) (lf 8191147079233580695564) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 1026922976333217799) (lf 1071971072872398928) (lf 5570207763)) (node (lf 26941055115281) (lf 11543150636) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368533) (lf 1026932873280389196) (lf 14564368533) (lf 14564368533)) (node (lf 3293455) (lf 7305766418486741418004) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394327) (lf 1035953267681312868) (lf 119307817394327) (lf 119307817394327)) (node (lf 1414164371814629402) (lf 954863182198259764) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8781695096670051434518) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 918820090991247388) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 128655075131446) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257893) (lf 8191246156226359771144) (lf 15638257893) (lf 15638257893)) (node (lf 3359091) (lf 8560226086891635212320) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1044936279626416164) (lf 1335435)) (node (lf 725166411895472272) (lf 112160655638556) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128107132035271) (lf 109963645616186) (lf 128107132035271) (lf 128107132035271)) (node (lf 15973834954) (lf 666609713483513868) (lf 15973834954) (lf 15973834954))) (node (node (lf 647199) (lf 125353386082344) (lf 127557845188650) (lf 647199)) (node (lf 57727112224777) (lf 102260353220648) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 126458467762266) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 6124994653782087483412) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465157) (lf 15704342535) (lf 972891882009526342) (lf 29139004465157)) (node (lf 837769598262853778) (lf 8486340038001930223660) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1558297154224275530) (lf 125352379449430) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 720658406570197014) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 83570937200664) (lf 1269787) (lf 1269787)) (node (lf 105015844192414) (lf 983092) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273252903) (lf 8191075019440519381000) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 7453376403172240179226) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 83565568262155) (lf 7305703377987562766374) (lf 581639)) (node (lf 1017911383462019235) (lf 8412670146501176623132) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1663051) (lf 918836584336949306) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 828747003226963980) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695919) (lf 1105972) (lf 8560199074089963962416) (lf 1695919)) (node (lf 11068532859376786292772) (lf 1026930672914726952) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448525) (lf 954873080219074632) (lf 14027448525) (lf 14027448525)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 1053952271081603079) (lf 1044953874765250640) (lf 47830836387863)) (node (lf 105015777091751) (lf 8486403088396713525292) (lf 105015777091751) (lf 105015777091751)) (node (lf 778327) (lf 5460866824533992112136) (lf 778327) (lf 778327)) (node (lf 3457321) (lf 999881586956910614) (lf 3457321) (lf 3457321))) (node (node (lf 8043492070650799079562) (lf 918817894920978456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1026937269984591924) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 8560036922513145774088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 828753601639006240) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110511187435657) (lf 83571944390680) (lf 7453376409769309945894) (lf 110511187435657)) (node (lf 125355869642914) (lf 837764092583575592) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634004080183119200394) (lf 981886981401952314) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908913) (lf 6493992581253686394892) (lf 1908913) (lf 1908913))) (node (node (lf 14026940557) (lf 128651921014836) (lf 909835988728627270) (lf 14026940557)) (node (lf 7449468971) (lf 126450683002920) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 8486457149184428113996) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 1044916484390076436) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 116557561659476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 94566053756972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 6124985639985762959368) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 972886381230080022) (lf 3375413) (lf 3375413))) (node (node (lf 86321998758028) (lf 1053928081825529884) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 126451891093556) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 909828288926007304) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342697) (lf 999900283084193824) (lf 3342697) (lf 3342697)))) (node (node (node (lf 80999653353768227677749252) (lf 1053928084040663068) (lf 8781650069469870669862) (lf 80999653353768227677749252)) (node (lf 127005338427555) (lf 125351036878888) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980237) (lf 125358016593996) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 936849886958714892) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 13690830859) (lf 1044957171689521246) (lf 10134659219)) (node (lf 1369121227842846736) (lf 94563771777068) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 65426780905495) (lf 981901273039814740) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227925) (lf 8191246162823429537812) (lf 3227925) (lf 3227925))) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155454618) (lf 1035927976698888244) (lf 104466155454618) (lf 104466155454618)) (node (lf 59930162520101) (lf 972859992011096072) (lf 59930162520101) (lf 59930162520101)) (node (lf 3547567) (lf 7453205266386399789082) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 1035913683047710748) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 900819986804178998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 8191264170624869285896) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506547) (lf 8781695102167609573408) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p41972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c3c38057000e0fb2961c3510749119603c8464a583011417380c0a57f07bc03792bea4070cbc90152bf81f24af6197924aa5634ac423252bb8056020a95cc6db0e894a9e067848f254d4ad6243803907524ad295bc039256b102c1f752b3819e12542cf92a6a55f4abc05152b180360302957c6f30db6016237cc6f90145143627b850ca55b00e40b38148a557183c22552a986560a123d2c6db0f494a9e150840d0d8b00e436252a58dde028a951c37316254a868fc82748ff320643fc8672a4ef49dc39c529f80720a440178054a53b1b6c3ab529b8902132a94cc167019a0a5416a9203807248bc3e2873904e6003c0029202a45f00e436f870d245d488691082788ef31fbc3bc529785620c1294ac0f903da01c41b9832f03464a249128714a413005405192090d811d263e2874882b7010c0ad478d8efa1e32949c7c50e311cc639880a28de31bc4051529181ba0c12927d24f042d484e11a9212a51f06041b7528d8072031403f805725171b6c373528981f2051a155c37305554a1e26a853b0a411b3e02286cea50b080c941c2e907414a0603882aaa4ff49ac151873f101549ae341926a8ee320643b8527d8fde1d1a93dc7a70efa1bb21fec047093a0ebc1fe52798e9249de3e286eaa4eb03741628304811f01d406e82c5011d1b263e286c8a4e70b9c14246a78d4e49c635788051032205a39fc7f50e7d49be02180ff02b51b4636887b08d9f0b9c367526da36e1562935c68d0d4d49a641387bf90321efa403c809100d1bde37b80a28f5720643d552678d120c2c19252658d2e14fc35c526386160c8a930c5dd22d1497e188838b06ed208e412882323bd4976070817300c1496e25080c0a4b312b42a7525781b21b3292ac23504b14926344830b2491494e1568743814648243a1474190221d02928c22f0b4a09ea39ac8010e69493e39286db90021b6a921c03d052a490a926c167042d492e01d80a324460532924c323232a0dda3b7c8250edd491e0748224a48b1a2419191dd0d4d48ae3a1922b05f5490e01680548dcb204c37251f5a3ea0bea8b5c6730d5e45ac3fb52418daa1ae291fc683247b1b548ef523590261d0a910d2210e69486e01e92348e631bbc40886e28d9b01d404746cb8f1a028c36686f88d7f1cc439c86bf0d961b5c3c5921aa4771bcc05146c581461bbc37986bf0d8a1b5c3c3921ba436016291cc8010f0d48de39c87c50f1548d61178274a4670ea427e83f4a46303e490f522f80aa000c0a3522d85f21b94915c8130ea948a603c849b0181489e91180a2a43f487c051522590021c22911c70924432004379521f8dea467c0a3521d81461bdc17e875b8d961d6a90dc00707dd1c164088704a43305840305217807600bc0668167242b01548f9c0a323e61b5a909c2ed008a0cfc14252118fde1c5a8ffd1ff0e61483e0f68146a41b2044398520b80820182389c8130e251e0e4088782a413204c3785207842e028c8f98720838301dc0e0520581520c12385c70b0fde1cda901c14700aa480638291ff90221b5a37ec8130df9463e03c918ea3fb1b2c39c51fb904e1f8e40c87e2a3f31ce405186cb0ded47de1178272a3eb028c3a991f390221bba8f8c04505da1b3e11a828480cf010403346ab8d9e201c35551ef8d1a1adc8f6d1610d4947ae02383af080147a60138258902b1adc36ac8230daa0e7e40a86ae838701dc0e1439d873e02ec1ce476d817a0e82369c6d30ed946568ca876ea3cf08ec11e86808da31b4440651e5842615628f1c68f0bc61a928f0c1130329477e34686b8a3bb20143b0c8190ec1476e35f87a1097547660748222a3af1a6c1f48500a3ab082c1d080bf0aa1474e8c98028a3a31a6435c4769904a1da28e7c5570f5620643e451cd843604b40ed51cb90464656412875e8ff70c943b1c6af232a1d8a354c6830d511ef63fd86728f5b20243d6471d8f7a209438e51c98f52471e41287bca38b1ef44128802a387039c18251c18d9e1dac19a47b5904a1ed28dfc8090ec546f634f81410a0546ee35291b98aae46de40388090f9546d634384cf09d946ce01283d4a36308dc1c151af8082038c03051ad808210ec0335179876e45e28d5c07909460edc23251a99c0610246fa51a785f61cc44088752a34b02a4056854aa347011c1fe4063808203840bf8062a3431e248cfc7ef0e1546762d885bb0d01466e05980b900514666342858b232f1abc3e991959012206a8c9c23704721a028c8c04709460ff28c7c4a508c9463625680c0a3170414274518983fe152a8c3c0250269062e0708041031601828c2c0e1008206342188062a307060c28a4227814e02d41114221844e02a41105181808210e4032517f8176088a8bec04101c601928bdc041086601928bcc0790946117210ec1ff043945ce03c83b122e5153624e8047082a0ebc1ff45498a9a02f42a45177808203942168064a2eb0104072842d00c545ce23d849b08b945c6220862722df147c8b6c6af0f7a45ae4128814a2d31a0c353858522cf20143e8c8190fa10afe15f86af0e9e1fd440e5165888214928b1c6b722c3200c8afc8251045457634186910d51456e08781bea2b319ec33b85d50b9e0bbc14246ab8d0617bc35551578d061a4c354515589c2138c01451538a76454626a851ea29f12d48a746a58d061a928a7c3e90821) (q (ReplayFast.packedGroup 6 0x1bd29b5d235055d4da6206859f00b647fe8ff8274a6cf0cbc944870b04e53d467a890d2a6cb4ab41ea5363893a0ffa9b0c7bd0f82147a9afd1b104b94d76115929f26b747fc139535988320ffa9abc043040e03029aad28b01014d4e9a183a0a6a305e48d7534f85d60c129a6c48d0ddd4d2e2338080a6930b7c91d534786e60b743888741268a003c157534586e607bc0d1534387464d0618a8382a67f0ba410592a8a31b082c8c6472d845a0ab43968254a67b191406047238dca1c8a99dd2ad07b14ce61aa834d0d014cde2548404a66b0b542ce86408f030eb43c0518d85e24632999c56d0c414cc637f86e6a65f1bf4091532d875e12a48d152b380560314959532b8862019a994c49d23454c9e3908216a64b10648d153238e1609ea00ad19f00294c8624e84caa63f0ebc8d1531d86560d9a98dc3af07a94c6601383d6a62f1f3c37c86d70f1a016498ac00707d9469e8d38274a62713f40a6522b81ae48aa988d1b104b14c3e0c2920aa61b0ebc202530ba4f201fa984c01904b14c1e1588092a60b1d6c17f53038956100a95bc0cf05a60acc95b530185e24bfe25580c0a5fb096411c8620a5f70bc41d052f9875e10641ec52e1a32e1622915c2d324554b662c883d8a5af1eec33952cd81f2079437386e3244a1c440a381a306564afe1b8839aa577037c2408092a56f08b401782ad25720152959c07f24f20ab2956c3b507661a02955c0552402483a953c2f107454a9616982b3045a48ae91582ac8e5b1cb43a2417f81c205fc90552a18ffe1f342ab529981d2132a946c0ff02b149460b3920e86c3101c289435986b219e41b05237a46e0fba379c0450de51c260368708a46700f49505221807a488290bc073254d209616a92b28d97123c36546bf807e1afa410c1e7242d0aae03882aa903f0b5c17f481d80e64aaa40dc0732599206617092be902f00fc9284813892248ca408c06d251920260f392e09003011c96c47fd808e4b5a3fac1e725591fce0f392988fe3122495b47eb80da4aea02cc03900b1015601c805480b700e402d40578072015a02ec03900b9161e34285868b131a142c441a380de068a139c03d04e5020e0368082855b01c415641a580de06920d3c06f034d0fc601f83f087df00fc1f7407f80da01fa223c073088d0fb601f83ec87eb00fc1fa43f3807e0fca13bc03d04ed09ee01e827a84eb00f413a4279807a09e20a6c03b0299052601d8148829700ec0a541478076051a222c073088911260398448810301b4040408580da0212193c689064d0c96344832486531a2419444f18d0e13c2277c68709dd0c8e3448322855f01c4157444b80e6112a276c68709d9162e342858a8b071a142c145858d0a1612030c04300c11ef640487bc8f7320243dc476b90121daa3e9c8090fa51f9e40c87fc8f3720643cd474d90321d32361c8010d851f7640087dc8e5b200439646ff90021bfa3e7c81125491af640886bc8f2720443f5477f90221e4a3bac77f0ee91d9e3bf87668ea31dfc3a8471f8efe1c7a3e6c7cf0f991f0e3e787c28f771f3c3dd47b18f9e1ec23cfc7cf0f3d1e463e78790875b1fd41d647e18fea1f9a3ecc7f50fb11e763fa879c8f1f1fd43c747d58fea1f52363c8250d8d1df641287e08c631df431847ef8efa1fca3efc77d0fbd1e9e3be87a68f8b1f143f8472f8f8a1cba393c7ef0e4d1b0640986c08e57204c39546af90421aba3ffc81f0d5d1ff640b86ae8fef207435747e990361aba339c7ff0ce51e063fe86728d8f1fdc33946318fd218c21d6c7810759005636380148d871b0c00a46c18d82005235ec6bd00294bce066803925e54bde1b981ef05ba0e528fbc03d23ed483e07c803b241d4bbe0f292eea5eb03649055273808a49ca931c68924c54976020925c88bb01e422e409580ea0252049c07501250a16022828488bf01e422f446380f2118a146c04505190a260228288850f0114143428b808a0a2a1ffc04707fd055e021815682bf010c0af4069808201a2048c075012105660218158a2b701dc8ad41bf80ee06fa0dec0770379100602384008807011c2015191876e46428c0c0e523014bce9278054a5e30ac412c52ef80de03cc0e381a2a5db15e4014474f8fea1d3a975c29505fd490e0679242a5d307ec0aec04302b905ce02181fb02e6055a760cec10392071c7144ec19cae072c76052e785ae034c17c52e5851e0bea971c0d92433010490c528983de00f41979288a52716441eb4405808e10123bbd2250eed49f60ff85508e2f49f438b477b8f8a1dea39cd2930e713d46827832f1ea11e663be87988e232044388403380da032415e803300fd1b2600a86c90e714b860788163028d4b7e03b820525514b761279168a5b708d412e474382a2044237ac743055d019602080648a3b14748b540a38dea028a94ac03d25294b662138064a5af03ac24e80c0a55303ac398c49f01811c26398808280c305b403047018fde1c02379c039014600e437988010e124aa40a352d585620bea969c0712495476e3c186d68ddf028c8ed86ee8d9700e403986cb25694b463898784a59f46ac2ec52cd87524aaa965c53f1a2d488691080a2a3ef0b6c8fb52c98f0a1e56409879488c301e423052c78072028c37788110dae016400292a0a58b0c0c06052238146488c0a4478781461bbc37988111002) (ReplayFast.packedGroup 6 0x534e0738222a9a30b64064923a8a5314a40e154cfa3ce0a123cbc4470c821f143cb54cd8a36069aa65c1ed01f20532a64c03b03ea1bdaa63c3bf0d0105ae0b58158a98b0b6c13d54c387ae0f6c27b843ca983042c0af54bf83aa4fcaa5ec1f302992efe06c8064938300fc2d282f780e6183c11782f704ea25e439d42f785ee1d2e156874b12f31fbc32042f785ee25e43204619894e18641df845e93371fdc3f086129303266c4e08981023a28fa4e0c119024227024cdc99b13fa046c5df48719072213c090884090c752f4431811d10e152f608d811911992216442889f0492236a442c25104962212a5dc045050e007c06054b9900a1f442c154b78d1e1a92a5ac62f08e152c631594b0a967158c2c1547b8cd219aca3d54b18bd2160aa57c61323f61ad2a56c56d0c3952ae317807d08f31fdc3ce8478a953114424154a78a7a147aa52c08d0595528e1e28028a9431a24a3e549fa06e413c3079058a3ff47fc02c4f439e8640ec19790a4a93b1a0c9d2549ba1263a0c15a90aea9331ed4281545d8d0e0c441c5945ca92f01e403b85328ce719cc3d884eca92b11048a949498c5e2522a49c6330d6d3ab675e8ead0392388aa48c8050ec2499aa45c0792915523e192948d8ece203c354548b8c56189c45a93331171522603a801f04ba0b32a43c5eb22d1521603a82ca8ecb1f543b2548386120464192548186120c92a3fc11303bd25e63e286f6914b25e445085dd114925e62f285eb12f14fbe9f786aea8fb1d8c9314ebb900a1d849314e4f8ac6161271ece3d1c9e07240e58eba9c9f38f403a8e1f038e393a4a4c0790c5218b44a448658882147a428c4d109dd210e03c807728e520ee41d886510860484428486582360464467483b9076219408e8872a8f713bca3cc32528ef1d9c3d9547580ea01dc0ee547389be14d27bcc01f04b116be2d786809d571fdc3ea85829c7b01d403b8e3d1ef207347555391891e4e424a6c01f04b925264a69333129151c6268853d22e151be349946ea3834704414546f866a51b635486d38da6203aa35c7b1101a455aa34c30b0ff5519e29e8520a8cb00ac02b928b0fd522f609088bc9c8b07340e38e44a8c71ef441453e7a7ce13b272dc1cb1cb551869008146a8bf0b9ca2c466d8cce19b4280545d8c520aa41cf876f06e9516e03882d30ded516611a8286a593123c1d483f52592112aa2bc03d04561af29acc3af26b1515624983a90b4a0fd2a29c5a507e5514607c9222a89f01cc24887cea89b0a8482b544b85c207dc91d54498192034c6a254478d2a1adaa22c0e7288707f4060544181ce07fc060543f9d0600c477951998bbe4662411c823100550f68b386a4a877158c2c45439818250de03b8382a86b49c48ab537fa6fe0fb2a19d2690a4150c607480db1c554e36244840b271a0fcaa17c60f254950b6015846b010149e6117807f24f24a02a15c1ed01f2068a3d2c7a5097550a6945807ea697031401591d9099607149a55427a2e638a2a12c2ed0509508e07880f91c2d508608681c2a83f1b0436c52238076488a95cd2b92501507615a941b845e4a02a0cc59104b9505e11682b7250150562ba94138d421a02a08c08b0595503e169822d05660ab2a06c4970b360fba916c46b057a48b4041540b8402041c0af53f189464fc2913c1e7244e052aa04c38706f9501e1d0837b26a5501606e8092a8070e2c8ab91610d71500604681e0a7ff457c35a53fd8ac216129fdc4cf09dd4fde26793f6a7f31f3441553f7a4ca13bc3d68828a7eb17ac35253f3820206f29f8c3b707fd4fbe38f81ce8fcb1f4c3f253ed88fe4fae1d883d4a7d30c243b38322a7cf1ec43ff53e58a7a15629f1c4df09f14e76312939ca7c31a0c3f353df8f561f442c193dd8cda13b29edc08d0366077a239c4b508e54f6629f85588c2b1fdc3f08614a7af0ecc1ea53d583664f4e22b8534a7a314e48ef53cfa77e13ba9e6c56d0c354f2e1c3837ea793115c29753c78f92155a9e2c1b30a614f0e2b88028a78314f429153bf8f624ef640686a8a7771a3435453b9900a1aa29dbc5710ade00a29dac4b10aad4ece10784b10ab94ec626f852ea58b0c0496253af825a13e29d6c121039d4eae0c481daa7530c2c1bc539d80e601c49ce53a7900e1f929d2d2710d514e8e94393a18f824e7e40386a8a73b158c30a452589a214929cdc03d0f1648e48fe9399a476002c13a539780e6124c3e7539580ea036c0604f9d875e105c8d14723842e1c8c03f4f159e2a07b49ca4f15a72e3c540fa8f9ca72f07cc0f781f71e314e560f881ef1eb54e4e1509391875210349c7c3ef271b476c02c538b83fe03a43985389807613f440991a102994e1e018803b018e4e1440487050dc54e160e6807ea70715cc30d538185ae1bdc3bd8394a6ff476c02b4173820e05ca9bec201020e06f29bdc52922b54de62cd8640a6ef0ba418252f381c645ea95bc681232600a42b7825e8ee707a497944d383e60cbc0a34125852a4adc16d822f007201c4016924301e21b5c36c86bd241a1d0437e91f724360abc34e832d065e159c9248377024a1dcc26987bca6eb16441eb83db085e13e29b9c1bd0382043c29746c98d9209d29b8c1d704414dbe21b8068a5db15ec976536d8a2e152a2e0c49f0aa10eee2e085c70d010ee61dd83b90d011bd603882dd06e6))) (q (ReplayFast.packedGroup 6 0x44a22ebc4070a1a156caa6840d017254ac8a3455b8ab6175c206952d1e213a7e01b8e9f03ce4852746c7610651175e05c80b5008e3a322e9c5d70cea174a2adc7010ab6176c0238efb0cc23b8c0228ed5052a4cc22adc50d0e021974a81855b29ea3b322adc0451dae010c75285db05223be47728831115249ac32a880d1e161f3424b82e31042156a77ccf07008a3b5c16a80cf04560a440218ea5016a546c761951503ce1fcc94f920306561b5c77c920d254e09d42d28f0aaa3702d4053954eaa07011476b85db0b223b3414893319152437e8dc926a8a1b1c04023850d1dda3bac206865d1de5143628690df25b3060ca8e50df8e02011c86f865d21e5437e871840d21f51436203804321be05842868f5502ce3f7286fc701080e02e40538047008a010c02090df0336217c8718f5520a643cc7ee840d03ce132c066926b21f6194c330847b100643f485590ed22be125c17185a5052a0ea490194f124ca0fd286fc4071f45422e00d92d8a04b5404a814f93808e0114826829929ee19848734701880e011c17b870121c63e4c7758fa389ee142a7c9c701008e0bdc0208ddd21c6103c0218f4f096612d425c8407016a044c0b2802d01e23e8c36b86d90dbe1b9437e875b204a39f47c9908b0326534c0e290b9824613ac285508b85ee011c380836121c53e4e02180471e9e03c40208ddd005a05940898045209a029c01b90a729ee0b5417d82b101261b3423f81c521be048c03984eb0f9e14540f6819303a63e4a812c041008e377401680b501021fac0e281cd1fb2534c80bd08b056a429a7d1c041008e37740218f4f02ca439c022904d253e405c420c59129e91c0617b804700861c04a968f608e030bdc42080b9016a011c3808e8d8aa23bfa427c591058a096a380c407097212d417b951b109e54c428584eb031e058405a80a7008e005c01680f12a5a3fb42798f7d1d1a1c040e281c701223e8c23f852f037d1c06022804720ca00b405b81230e021b7494f9243204a49d485c4f7d839a4cc2720ce411efa072c72a4e41839a071c7205531817202d4a98484f9082546c20782f7080e02e405a80470086144ca998f5f1dfa152c0b293e310be214c427926b2ab31b448da4841816a029c420955783020892420c0b9016a21040c495318aa254ca420c1132a36103c17b84070a2654c442f88530d2249ac40288030ec21ed442083250ce21402aaac04700863c8c0b28ebea97352e4935555390621f3aaa8c68d0d6954de22b861aaa370bdc6ffc041008e54b46fb4daf8a56153a419c4070a150bde17b952d2a6d0bde20584b3096a12e420380b9016a010c02080370ca2197c17b8dff1b5e15447048de51b02375c289850b09e605840c4818f0a5e35b46cf80f103ce20cca8d8e1105b2487aa8dc0b7016a0cac1d1951a90670104036883308fe35526d7c517016a029c0228043008200dc6dd8db11b7a35d46e08daf0a560b646db8073075211143cc86f903ce363caa7c18f044937fe20384b90966102c328865f05ee02e405a80410aa238242988d8b89e6142a17bc0b9016a01140218041006e006c2a78e091bca36f46c08e111bae0b8c2d28dff1b1601bc0f686f90fde1904300846505ed37fe0208045017202d42a78dbd1c22169417180431b0200dc00b81bf0a2606240c781e11b3e535c0f382f79bfe0bdc6e3554d8312144aaa5c3a9088951460f694508f53134427687a9238e14840e38216aa932014aa3c76106455246a48926a9a87350c6ae8d3f0392356a6a1cd431a8a072c6c24d43839a071c6a15525816a029c0b082252a494cc6040933102455516020806d00e620cc6a5847f1bbd550e41a9222aa830b8c16a8de90caa372aa9fc047008237742048de6aa7b011c0208d6f081235929c7c013000a4e3aa9dc047008236842048d96aa73011c02085e707d237e2a92c0430082549209dc13d02764822a9bc047008254d4895840f1bed54d620584091c1d54ce02380411c12102c8935531808e010c2058f5f02ce3faa138d29f0dae09c43e75003808a01046dc900305364102a97c76506454a7694e82faaa5b02e4a95c0b50aa154a60208e08aa4b3c84a928d6300860104a93c1631af154960218f2100823652790cf2102ce05a47504f219d7a0594790552384f61c2c0a65521802e04caa8fc1671fbd547605a80a70449546e02180411b020cbc6f75519a25a41f4832859b20fd44b6a8b912b0b3a44b2a8bc59f0b4a4532751c76106493a7e02380450086059c0b48e9f1d46167c754551582ce05a47525513a37e1f2aa88c047008a103414c9060aa1f363c14b8d9290e30a641508fbc90c7218c438550d9dce358414c8ed0aa1351dc9335507808a0104a8395092a17400c14c8da6aa1301140208293053e36e2a83c0450082381c8398291205554160298d94aa0701140208db120760a6c8005501852a0a4480754ff808601047a98de102ce3f6aa7ec2911c0d53ee023804529f315ac2ea54f7808e01046ee8295214d53d600c825ca9e71b743c4840b07da001c02b54f185aa4e6aa77c2d524651afe35f8274a9db19ec33f823ea9d7043408181daa9d30c541bf54e7845653961718274a9c7036403454e189560ffaa6fc5bf28b153767ea82951f8d536e32685730b9d4b0e17692c2a9b302b4055864ea9af11fca6ac3b108b9) (q (ReplayFast.packedGroup 6 0x196c2e9426f8082011c6f98ddd04de37d40c78d970aaa37fa137c041008e101c2898df484bf0cbc3f9413b857a020a07dc885080e02e4053801b04e203ec1ea84f70276097c205840d09963c2212fc041080e006c1ea84f70172029ca9e84cb1ad104ee4428407003603ec1ea84f707ae09c409d825f0172029c020859104de063c26588971aba15546b44897808a010c2058ea51dae3b3427e889a84df0d8444240fb8276221400b9331112e0104138825f008603ec27e8d591d4a103432e8ea881f7225c12f8271092a04ec44280450086356c2068d670cba3a9476b8d3903ea35c4715847f1e060ea432f8ee500e60b5414a80cf081a00dc6ea923b02c2013491c80fb07ea003c137924a9ae31974233802b018a35c477280451dae02dc0538037060a19541588f0b05c61c226b8c0c50056011476b803700320a5416a952b0e123b34158859104b5359e6ad8495008a010c7848edb1d5211ec24081f51e0a38c403983a9005603146b383f528aa3c4c32d8ee7052a0b5474f951b1d8d359e0628073008a3b6c01b923924760b6c76f4d5b8082119c24a80b5008a010c01b80171ad235646af8d8708f612040fa8d671a7e0ea46b88d6f0b3e204c3c28795088a145c28d8d5b037e546c0f04d71808201146af80370ca619846b88d6128aa48e4a684d8780da01cc69f847f1acd225e442813b04e20104205825f016a029c2aa954f1ab909c609d888504be02d4053804704e2225c77d85552a9e3afa6a9c27312d705841958368912f04ec90188848da31b449354271910a101c12f85390172029c265847b0a1613cc29783d3096214f44b589750bd203f693580fd082104ee0238045008209c409d8ddd1f26197432b90e71152174ca9948358ece0ca209dc271080e20d4020888504be225c6b1804100360f5423d8ddf0902119c6a98de721164b6432986611b4a04ec6ca4d53875201040218d7903ea01146d88495016a00dc00b859f10261e143ca84450a2e146c6c381bf0cc607446e59449052e53c244bc25f092a09c4203801b106a0f54240847b110a01140218037081a354c44b90f11eb2415c741807303ea13f40628dbb215e37540b094f49b77011482b80431eb2006c1ea847b21e200dc32d91032a420b8ca2a81610f21225e2068271080e20d48458661204a225c45485a724d5354e2068271080e006c41a83d50902119c12f8045008600dc7508ed31c463bcc0fa802b018a422c76582912a561984770483584e20104442825f008e011402184f71ac63bac7508ed3081a13f47798d531d7a54743308161106a3b826a9c0431d4201046b1820f02ce064c4294271910a011c020827109ee358c775840b1dd909c6020888504be101c0228043006e354c24a8dbb1dda37847a99051081a07d427e90f521164b6480c94ff1fb600bc14880cd00aa1b5c3c1870502961fd4004801104e20fd26ddc25f1aa60104442840b1ac64b642aa8d949aa7221412f80471dd6438496c85551fb1226e148889a910b097cab38d532a9a55ac44280b5014e555c7014885aa9a2214023911f205215547f54885808a010c205906f1ed2430444288349aa7559c12f8dbb1aa53bf63528dfda3ba0c926ddc65d1b7520d624a803703ea13f441a8dd5819e0a5416a87cf24461b5c00180549b7701140218dd5081a431c83c8dbb1ee1375620380b9014e132c2338047008a010c01b80171dfa42dc7af9063019e07d414a82d508f6120488c8e8b289e00ac37186d7010201540e28161025d36ee27e82951135354eab3825f080e02e405384cb008e01140218041006e37546fa8d7f1b7612540fa865d1c16167c14b847b090237f46a98813019253c2ab5c0472ad63bf42058f06aad701046b5554d808e55348719569881643caab3c0470082198c32f9567106246a46fc5567aaca559a701c0411b3a15547015567808e01048d48e0aaacb102c206913eaac708bc919521b85b6486aab0c29126b9557e15e87eb25160152aaec32b0745556e411926aaa9b01046f155338bc6228aa98c6a106cd54ae16a822b057a1c2404183e70dce1cd413a5515836653a2422c845291b523493355039fb6102c7ec54f589ee5482901c4f724054cc627b81890265480e0c49520a08715447045029816a029caab5005900a1d84a404977808e01148314831a23e103c89445a7900a1eac2784233846608c4363425f8082097c2d3952d1ad91e463c49239233e48ec00481488a1b167c286897c8b4f169c1b785a704be01040c4952d1c11175e2b186250b09169e203804104be3e8c6f1455b8ad6164a286c5e30bd225da09dc045008601046d88d791bd2372c11581e7092e169414780d3106253ba07ec791101903ee16a80370de21bdca7786c123fa169c2d180fb01fa09cc363813b10061a9442f425f8ab6097c203954d0a19097e12f85db0e02437c2eb4ff58f2a1cca77cc5610b053b8e1709202910b010c7b480b5014e05840b382251fe9175e12f8701008a0064a0c88a90bae0a4414d906f0cc2410a2ebd00520520a54330901284bf156c2868701080e02d405380470bae3b8c12f954d2aae3faa12fc4072a9a033420380b9014e011c02280431ebe418c88f81670532132c23384811d1600ac02a86d90dca02043f581c5002e04d4158804700320f4c12f888520453b8e20380472a9a) (ReplayFast.packedGroup 6 0x20bc36b87050db20494205802d008a00dc7ed8f5320a220240f380f102920f841f2826f84de1b021b0c04101f6044c021819306c120e60fa86eb89fa0522137c26d0f9d049613780fb0086011c3758f4f02ca01148268125005a101c05c80a71072439c207829921c2132c23384811cfa031402a86d90dca37d60408977838a089a41cc26f0dd6011c07d80431e9e059432e90e101a201148268037107243940fa848b0cbe429c6fa82d52486554c36b48398dd6011c32e90e10a721c02375c12504de011c41c8e03216e380c09280fb04de011c0678e6902ca39cc3758977052a0b544209023263a4d7269cc0a7003602441ea81c51bfd1bae02384070172029c3758d389ce739a420380471ce620c47458165017202d40538047008a418c92186d90dca4d2a743c01b08f645cc9f183d49ce739a40b280cf005a101c0238977052a490c36c86e50e5621048118e8b0456006c73982bd08ce09542be83d69ce7011c041813b056a402a734c04700863d7a72ac2bd00fd38d60fa81469c07546c0924d39899620c241cc65f008e546c33188308f0307cc77146eb890220c2092c26f01f6011c09287811fa21bac69c8839008e101c05c80a7081e132c7f44d39808e34e441cc65f1fdd1bae02380431e4603c40228fc10226555401684070036395406286eb1c061b9c03f80810562119c9848fb710724a7a701c6eb008e395406280431e4603c40228fc10226555401684070db61bfc02a929f02460a647db84eb21163fba375c0471caa044caaa802d016e02d40538017038a39040de83711f964a5c02280471f8208bc16d80c5080e006c94087450e921b6c3758055253e1fac14c8fb708ce4a4c7f7478181f6011c09280451f82044c1379555016a005c92182d50dae1d043c081c51c06395472081bd1f960dc4a0e4e0381f609bc09280470f0207140899555008a3f0492186df0eb60b5414a80cf014e4b543664d39881e12047f44781808e010c79180f1022655540228fc124861b6439586fd0dca033c0168407024613ac3c08fe9008e006c1ea84670902020472a4781808a011c7e08295080e006c2078fef21160f647db857d045609541598fca824b34e4092878104de03ec0b48407008e01140218d4d20c23d7485a92430886447a6ffc4eb024537d6023804529ee41323c0cd4d0f02049469c826f01f6044c02180471eba03c40b480cd005a101c05b80a700360c14a00865f2246544402a883987aa1b64275932e8f03049469c826f01f605a40898407008e010c0208839032a1e046a68fa10086011c7ae8169005a110c02180471eba011483080cd016e02d4053929f20420c1416282b11d12426403f9295259a441269bc711264d1e0613780fb080e353400b80b5037a0dc4023804520c21e0416d90988f03010c0238f5d008a41840b480cd005a0064221929f2042096415882c51d1249e484c444381e205a401683318db21bf485c41259a7209bc07d8169019a02d40538047008a005c0e281cd038e04948308e891f421b340de82b106e20cc4047902121324a7c11582db25710cc600b80b5037a0dc4023804520c242d474392430dae1d04a0d9098824b03ec0e681c504de05a40668047014e0114021840f024a3ccc71a8f630d9a0ac432f8f451d0e490c14a929c824b005c0e280b501f609bc2078dff037e07340238407014e011409289771cd2419c04886cd08fe197c05c80b5058e422c27985510a5d04960f380fb01e20714137840f1bfe071c0e68169019a00b402380371bea34dc747865f1ce63a1c92187f30dae1b64198832d0e0a1fd47378071024a25f43e784d7088615a43c04df584de03ec05380911c06023c20780471d3e11fc32f8e91204e426c03982911be93a7e243847f1d23011c32f911a9c07005c05a81bd06e2103c0238e871d423a4474f8e03090e446a750c0a708fe024274fce87016a005c0de8371008e3a44701848d090e194488e4e9180e201cc84b4e87808e0b5416d90829c07029c36682b103ce03c40b480cd005a011c01b87cf0de2487c36b923500aa490c1329281210537fe0e381c502d2033402380a7008a010c01b8e411f123c5c7d2809103ce11fc7cf865f00e6121c7c7924305aa47ca6fac2db104136ee3488d878a021eec9de4d718dca01fa69ccd3903ce09bc07d8043008e01147998169019a00b420380b9014e132c233865d1ec60a6402a84810db238d4372889e9a7309bc07d84070172029c2658d391ab6119c0b480cd005a011c01b865d0cc6195c6b8829900aa1b5c36c86e5113e39cc74882d508f64e5c7434d7182d200b474790bb113e359e94592429ab702e40538407253534e605c80a7080e132c137804701f6011469c84811cd134e60218047008a3ccc07880b9014e132c2338169019a00b47be84eb0a16418a44bc0b7014e0c12137c041008e010c6bd80fb1bba09bc44b8d9703ce03c40b181490e0e101c69c8df31a9b15543804d398082011c6cb80b9014e132c6a680311a71353623386e50082011c69c889f839a227a69cc4811a9925f6038822f0d8122a6018889f818e020244bc0470082546c6fa4885818e3df2137c26f0cba101c13780b9014e132c02080471bea37e42858885112d226e31493a4912f22a42f483d3113d221602380411bf201146da85ef2a720a5c4be8dcf04e3)))) (q (q (ReplayFast.packedGroup 6 0x2841f08e689a730994427826f031e197c6a6953a8f530994427826f031e01043d44897808201b46a884090cbe355a384c47f080e213c393826504de063c020870900da1ea66a88d4d1a891c2623f8467080e213c393826504de063c09280fb022602d402080170f52366c6c98d45091254ec06b870903ea07b46cf8d850a5607840df4709806201040228d8f05aa00dc38482bd108236323d4c47f08ce101c393826500821ea46a68d508f53079c132816101f603c40928045008200dc0e680c711521b946a683e31b720b546e9472788f637d2391c1e701a6488a1f1c70707c61bc2381d2810e92516a221c0f10f9e1bec85c43e387ca0522198c1cd018e1c8a132c40704ca20bc1988265024a103407d802d109e09bc0c78161080e01141f18fc71c9a21046fa80c51f5e119c3308fbd0536557a1f1c2650cc60cc4132884f04de063c09280fb07c603140678e5087c7101c6fa847b031e0584221840d005a03c401b8e511faa0f8c4208fb28887103401680f124860a5416a86d70dbe1d6c17d84431cba395c42080730752515c725444381e21034016803707c60ad47d888411f990cc6132812501f605842218d5b080e02e405384cb08ce00dc19880cd081a00b43818707233e1b9436e889f253e198c73c88411cbd1c0e20380b9014e132c23380370662103407880b510721fd41f083e51cd2154474d86611ced110e1328125081a03ec0b0840703ce033401680f10172029c02284cb08ce20bc23d865d1cda41ac44f8f7d091e0ea437386e30dd248943bf872710721ea42224265824a103420580fb005a213c137818f02c201146bc80cd04ca110c839870300aa197c42090028e07102c022802d01e2101c05c80b50dae1b64382877f0dfa20e43fa8d3920e20f841f2846708fe152c83485170889110e066840b006e0cc42218703112e4a7c6e148978e0600dc1988407081600b407886d70db21c1437e87f51a720f8423f865f217a404403994568e070334206840b005a03c420380372a0e40ac02a822b0dae1b64381870508fe1fd489983e100e61b02221c0370662102c206884121860b1444b433183ce03340789243052a0b5436b86db0e0a48343fa83e907ca4e62132c40b081a0cc413288411d290996206840b008a0994420907284cb073403680cd005a101c01b80190886015413287070dca4bc403f426583ce033401680f110121fd4134826507c20f949044331819a1034205802d01e2011401b8ddf066241cc1f1902a9bbf033420580b9016a01147358e61253e1b5c38288390aa23a4a198c0cd080e102c01680f1039a377c6ff833100a937fe32f90029bbf0334203840b005a03c401b83e30886490c6e1c65f2021110e0e6844287c701b41f14d79880e102c206802d01e2011401b8fc31fee35e472c806d018a21047dc83e384560f8c94f83e1283d35e66bc88411f7135e60228fc3005a00dc148822b0e0611fc32f8ff11fa601cc1d4941f24850f8e115829100da031494f86d70e0a4834a2b814907c6027413a4d4b8f5613b24bbc4e90d01214e0e681c71c8d213e42789288abb083c2ae484f824a213c205840d10a613f427f91ba90a703ec4278165024a1034205811300860104429926b032a203410787cd0ab9213e02080b50172410c09284fd12110bde33b867f06c509be13780fb02265492137c12501f6010c020801904de35e40788dc31bc21224a9f82f703ea13f473f8dcb12ee00c401a8d4b109e36924bbc9771d0e0104137840701f6010c6bc80f11b863784092848905ee07d427e8e730e0e1bf4701953f008a36c401b8dff2116369411586c10752377c23f8d4b019655049114dff8082010c6bc80f11bfd25de020826f080e03ec0218d7901e2370c6f08e730e0e1bf4701953f00360f541eb84eb0b22369401a89769d0f39cc38386fd04de010407d80431af203c4203806d000255146a584671a7139fe02080431af201146d882d501ae550a17bc26f008204946e182f71bc139ce1378041024a370c6f080fb008635e4078883905ed380e13780411b8637846a68d949b8703ec020804304de35e40788125080e20bc6a580311c0611ec6ef83a91b861c1c73981f52a5a37926e1c045008236c401b897d1b8539ce137804101f6010c6bc812501e202e405a814909fa15446f24e69806201b407881e7113e031c37386e3244a1b0c3e7826d028d380e2038df58172029c265482f8172029c94d426f824a101c05c80a70816103413780c5105e43d494d8e82905f09bc06781250816197c32e90a88e07029c00d83d7012634e42be82b10e061cbc12a426f824a1034205804504de20bc82890f5253e210480c482f81f600b41378055105e19844209024905f0494206826f01f6011482b92430cc642ba137c125081a102c07d802d080e02e40538045008600dc36c826f20ae3d6487a80f1099611ec87883a912fa424a137c6d904de197441780fb024a102c0218f5301e2101c37e86e5005a006c6fa83d51bff13ac4bbc977024537d6233847f1bea39fa417c0fb024a102c0218f5301e2011482886d9005a00dc87583a912fa42321b0d10121de183c848426f8dae1c1436c80fb005a04940898407008a010c0208037032620bc6ff83611fba3d548298e871012079c07890ed091e0ea41374dff808203ec08980430326) (q (ReplayFast.packedGroup 6 0x49aa78bcbdd0c4a2f82789cb9d0c4a2e62785c80724d53c0e29f8f029e0b07e411148db91b6189446f479789261e5a4e0c2d313813c0e34c94029dd7123c9c94ee785324da237ac1ef0de91bee06986fa9dcb0344a79487190e25372770c06d29a13b7e06b82fe9daf00f4a254ecd81a24e32752c1f527113a8624b93789d3f0b849b346cb81a21b2a282c6910a093a4e0f894cc9d231894a594e8b892e514a744c2e928893a1e018938485570b74155481f81a6207a40ec4931039206e247881a902f0b7c40b4813807e204a408c02b1021370e11d8dc29cff0814419489f8062227a0b5c1fb02d539de312943a9ce7081c9614e6b84164a9a734c1ff23b1202601d88088fd703143f54529840a14a2384c5b30e113986317948a9cbf08149bd4e5b8762117a72bc5a50d7d39560d985329ca306cc726c5311c9719fc1c14e4780de01c49d44e3989523e724b8c07312ce454c4b84e37836622a2701c235050937fe08e93fa9bf71f4c2c24df5a742454a6efc5e1049618b49fe4dd385ce0a2a6e2c02304b91e1e3c38001001a4dfa6e1c33b0511369e11a828884ef4e3c13b4da38cfa17526cfc56d0b253666191867109d9364e0b38ee29b23033c35f4d898cfe0d7a6c2d20100ad35e60b4802d0ee5359e15992e68d7f4e3c35f4d5b895a3556105854e9aa308bca624505899e1412429c8531cb63e0a6a7cf211bc5353635084009a8b1a842b585ce906320c48d44d419c1620c6ab288309a7304849fb484180562102294c10f0a5125f611582e104e5251606c80909153137c2984897840a4fca442c681255a21ee2bb8028909f1a348f686b48b6f16dca704841818a50a402a4833894a36ba3d4c57908aa186a395c0e704491c9e10383a28e1319d433d91e70e030b9c14345838c56160a137c30922d509962b085dd02771a943fc8804824b1694a7240fb8172029c0228043080e03ec092826504de1c04016840b081a3cdc7b48f71105e198471c8f49018a0a54265865308ce3dcc2d288411e5e04ec93b94e68e03010c0208d7e84df010c020826504de049438087092a3635ca384c40d00861c24a8d865d1e511c2620580432a363c92380c04304ca049407d8113008a083c380802d081610340b4870908ce1c9c0f0872b1e6a3db471b865f113e359c7a3472b8086011c022865d0cae38ec79d8f770ba607342d2887a8e4f1c24203882f08ce05a4066840d0816010c05c80b5008a00dc79a8f6d08fe197c7b28f4700e6123c1d482d524861b5c3bf87cf088a07ac28b854f1ed51c262038169019a1034205802d008602e405380450036132c79a8f6d07ae15f42c8865f1e5a3d1c148822b253e1b64372872b0df609549838e368e0303ec132804300821c046a081cd041e049408981e11a9a35f40208043008a35d4023865d0cae360c2e9859f10f51c0602082650086356c6a68d7c8df7073472a46c983a60242286c4cd09d9110e26884ec87c713446a5426d8d6a4584354426584de0dbc09280fb04de213c132870904da063c022804107c635346c743e3824a03ec137884f04ca1c241368489031e0584078804107c63664a9d80730e0212e40fa84fd24460b5432f8d9287c703ec092826f109e09943848d4d04db101c0c7816101e202dc0208037003609b41eb84670886143437d8dfb1b36354403983a907c602640698dd30cbe49d47038da72a0e167c01a822b0d910f8e0f3848f00e603c405b804107c6374c32f92751c0e369ca83859f045648cc16d8dc487c7079c1d4848f00e602e405a8041006e0b5439183e309fa1e543d48e048df7101c0b0818f04da006c221850d07ae119c07880b9016a010401b882f1a9e225c6a2450d808a01046dc882f1a8d110e203801b07ae119c1ec84eb01e201140208031088622146c7444380f6101c00d83d708ce02e405a8041006e22a46cd8d990752110c2868d93289225140fa85511b3d143602380450082198432d8da10ba61432221c2d505c6364c32d8da284db063c0b080f1080e0114020803700361c9c0368031106637ec6dc8d9b091e0ea40f381cd018e22a423383d509d6048c22186fb0e0a1af413688089067101c6fa83d31065251601b88a9006201b4078804107c625f46c848a9806201b407881e7018e35e444f4727831e05840788407017202d40228041006e1c9c4178df51a9e35146a38467112f01cc24783a903ce198c6a480d305aa1c8c1f184fd0f2a35543d4d36d08891c9e0c7816101e201140208dfb1b72366c24783a903ce1ea46e9872702921c3c3c683f50b3e197c703472780821c9a3d4c0411bf6123c03980451b72058407882d50e461c9e27e952d1c091c26132884f04de063c0b080fb01e2049408984070172029c022804100361c9c38483d508ba13ac4548db91b36079c44b8dd30f520b540698d510122076c2958e05092a13f4aa148978e12101c00d83d70172117c454856d0e4e099405b8041112e354432f92750b2522a609284b5128a13f43804897880e006c38480b9109e0f54275845d0e4e0994137818f02c2049407d80411a721ea6018851701e2366c0f381cd02461bec382871110720694702852b1b111c26203884f0e4e0994137818f02c203ec0788125008a010401b846708fe1c2444b87a91a7236e46cd81e7039a031c4548d798dce1b9491283e30292) (ReplayFast.packedGroup 6 0x90498e53f5a7d218342d38b35279e39340cf8f2f00fa32129e7c625279d4fa630693ef0d0e2bdc3ff879f087e4fa45c853f38aca18d430953ef8c52189c57d53e980fa11da978d2f11a0933d634892e696d34fa43574b4d96d218b43158b4c96d32da43178cf4a79f18a43138b4aa78f1a1c5838bbb277b18bc9d6c07d274f1ffc3cf8476a743164c2fe83d4a73f17ac4eb471da71a0e8a306c60d0e3a323a9ccc62726f51c7638e860d172632443448c790c4e3cb29c9c24f15694e16313932f8c4a31fa306ce510c1a28ac5ce85a719591836728932f145a27d434686a91006457c9c28a0506ce0c243068a22a71b02ac180938981220b2a306d15f0d1a1a1c267853f0d8e55443069090a70b0c541be838724ca288a9bdc68d25cd4cbe343871d265e32145cf862702421ffc3d893fb19354cbe2d3932f17214de631a8b9aa6d3189c3128cf6a6974d2c99353678b064d768b3926aa697189c3128a36a68717ec2e953318a16414a764c12128f649da2d3c1210d1a169c3544eb79d6e3b240e48e32a65f189c993c6871e593d161d88f44a63b15ac2fb8592a613139c0dd8530a60f126c22f52f18d2e3444973c6892749418ea3d9062a5bb133c6a552978d1a18ac9d251dd862a5052541cbdb0bd62a0a8ddc3b70946117a8adc67f06fd3d168cd845e8e3b394423ec47d252e4b748ee871d08fa4ae48ad8315063a4a9c1d1815f026a02ac1808223059619942fe8367177e3d128add2b90706456c0df91bb1e7600940838465017e0e8c23f82cb059a0f3c2c7917d0d020d0c7a252dd9726477495c847d087e4b741c18315254e0e8c18086650bb6400a96ec71d257211f48d5843f033e11fc165865f079e142c8be8831200a2e9a8eec47d003601e41be831b063a477296cc1bf26854b0e31287e68e3b11f438e9297817a3faa91ec30909aa45aa8f9c31507320df238ec71d07020e0c18d831507460c047d9c25d058d1c7623e819f037e0c741be83870e3a2e4c64786891912322c648853d0c4a48f238ec43f23e6008c7d9868704ba0b3403d871d0c4a1ffc79787c30a4a28928f9c687172a3c4c8f949df8d2e490246dc38310c70df410181be88fb11f495c807908a6113c72681bb0372236c1e78f3b044e142c43148dba58a00a412b82c688fb39340dc81bb089e114c46d89df191e240c3448079258a4a5c01482c7059608dc120847d06fa0bc433285db1fb6322a4efc9df0032097423f82cca57311f433182ca94170d9c0c949df80f2113c72681b911b606ec296819f08a64b1494b8029058e0b2c0558237048204d403d847d1e0a0df41cb82f106ce19948c985db0d16277c50586891fb6294c504929f91c249aa7edc5630c4a3bb68cb858494173cbc3128fda93bf0d9c776812114a2277c5058a5927ea2386184954891b73e8494f88db1e5a238294fc07908a6113c72681bb03724a7c1be8fa1258a4a5c16582f108fa19942ed8f131e4a2e7a94fc31b117e00a24cdc5630c4a266a94bd2c528220302949c8050f7e454a574c5ef0bc62ba293cd0d721f21acc87e5271811a490e9219270a4ef3a34354527180f2455427c83b1025600a2921c079076213dc01481af03bd480e9fc8556a3e71f9c4139264a3db01e48eec3b100513d7e7af8a26a3b302f41d151c58ab246dc35251bb83f2088c0df80ad004a11928d4c53f1a254656346939ea2c31a0c3428bdca23f03ec4a1510581f62502880c6830d122382877c691274943ae10183a0a1831efc9e350bd804a04ca84bd09724d5131626280c0a14f0474192401b8036429a85bc4d1216d42e6268843f216f14f4a5387c10f7e1eb43e4855909de083c0899400a16b1aa440290970ec219c419150a98432030284cc08d07924264853c0b908c940468088bc2a13301e41e48465005202b405e81af03be07740938224a12f352c402508d8f8620ac35a413b8aca1a3c09d508b8d1251a2841d1dd24d541c6346906fa7424062834c201020e06fa831c6a9208720143b087ab1e6d40a633884eea04b454c8e493faa04745b480c5021a1523f3c2aa90ac99ff14f429f8cfe9d1b3a34402501989a2529a801cb9717262e7c7e6c4d1294e1a347e64d4197a22f748018bc8906320c46a0500589a24014292501197aa402e26894a7200b47242764f659eca142c4184fc3945a3f0c51450038a8e556a4bfc121023a25fa7f8c53d2ab53fae1d884649fb7289c0908eec9fa717ac96e4fb7899e3eda7a2c1930a26353c4d48f4512fd3f468e387c68e3b289c645871d19393f368e286a48e3b4f0438e93ac9177238446988bb28d64fea7e5d3a9232a498a411c8230d513f0e31a91ee9f830fa42d446178aca18d430b4fb98f7214027dbc1210d224f3a7d9ca2b1a72326277ad00522ad37f618481211bfa455a778cee91dea1acc7784fb1a37e0c927d0c6830d0e2f127cfc1f901813e4e01d92269f1f167c4274f89900a49aa7c1c0fb11893df69d394b69ed71a348b44f698cbe164a7b2c50b1a813d7e10989ae9ddb3bb475e85551de13d4e0cb843103253d3e0908f469e9300a447dc0fb11f53d1e2789477065124c607d893090c7010c020819510c63c1a7a2c1211e0d3cee08081348c2b189430a4f079d8a3c1c2aa8f0c9e6f13bc799c671064918562b186149e5f1a1c09093ee9e5b1a349d24f25a4e2))) (q (ReplayFast.packedGroup 6 0x32443468df5190d41be26a8d069efb18949f985dd1ef940969f991fb2045404669191531a5534a62678d1894c309441278a6097a74a4c3524ae5a32e52ca527c2850bb11856316916c88fb11f423a8615087e402c5b18bd515ca09245274a598ece41ba30ac475278e11d421f847d204a1854808808d059a090485c8a4f9a561a3485a4615949e41c452c447d88ea185423e91ab076211942538463097e4ff421f868717a634a280cc6290ffd2f4e21f8bd320e2506c5964bd38d0e2f4c80c853d20e21f0c5ef882b20452f4e580941517a5408e31a86950d6911f630a847508fa4f1a7e0c4d113d111f623e847521320234678c25705991ac618487f92771185630a8475087e33c47e084d10d0e41c4a2286250ac6266c1cf91c70a3e1494358819f20453f0665189e128362d82678d3671f8233c29b3cfc10d0e42de7968bd6a0df19ac1915023a7ba45aa678c687204518568128475216e1854678868708ea10fc65486252046328a678c68d08fa02341668241216918561b8843f20de4da4158868727ce408c30a8cf0a0df1a3483789e1273233b285bc475087e4d9c23e93c3216e2f5a9e1c68d08ea10fc23e808d059a09048058a7d97a229f43128563290d4d9e21f936717ba2ef45eb84d127854d9e346943b0ac641bc5da93670bd629f2a1dc68d20de2f429e1c62509da1ebc3ea879d1cee11dc120807b0599409623a93c3087e2e7409085a71a5640946915417833e0e029e1c1c5282e11f43438475235610fca1d93c30762119425f84a727fa34a659a8629073e471c3be93f3203234a29e1d43b038a505c23e93c308ea10fc0908687288a18943f4839f237e471ca248251064e0c1c1c1819f0a4a328aa24d01916c951163438b6b1a4e18a4811543b8b4e4f0aa14c315070647cc0df541d8c522cbaa0bc47508c6009423080bd017e071496c53e78d0e33dca388d26a7bb0c1c1c153c38d0e11d421f93c30c4a0e7c8e39019172d4b660df92d8a78707143438475235610fc9e3847d27ba0e7c8e3877d27860ec423284bf094e4ff49f9901917a54f0e5e884d12786147a9eec62915ed4f1e1d88462a787151c5e452d9a5b20e029d6c6330cc94e7e27e8e2ea61751e427846158d0e266c3fb86150c761f543ce8e7708ee11c4129941701964c2a9a5c53f0d694bc61248ad68b530fa42f186a910161f642d452618ac21a3c930469d86121a743634fc18c4a18a4581460d8aca18d47e0447588ea1834526cc91191e28045944a4ba786164a500c62913d71a34a4e49e18c4a4dea44dc7e327e51f863d891b488eb1f843068e5108ea226c3438a5913e618a43ff87b1236a293244dc68d0d5220143d592e7113618a48da8a4a91371a3435488050f5646d44f547e188ea18347288a030d0e1a344f0889b14011e7e350835e88eb1e7c23a92f1024210fc9a58687195a18a435787ff0fee1d9c3d887e109de4fcc3388cab27f20c9a9a5c60d16694bc65cf84758b4e183423a879f0d0e2bdc5ce86291e4a0f3c789cb8f0bde29d2528c52d0d0127a634393e68f3f1e7c4f486870c1a3c4c6988a59036614c46918b710cfe1a5c29f862d14a13c4e3cf89e90c1a3c4c7288a0313e609443128f2f8d0e290a789c68714a606cc2988d1f16d619fc34b853f0c5229461bf838724811e7e4f4860d0f3e29447288f1291c323848ab4f1393e218b49934a5194a21a340d986a90a623474401867f0a7e457c1bf838723bd27b6aa486a88f3f27a4306879f0c4a4c9a3cfce510d0e1e7c4f64a438fee1f5473b4a3f81ba19924f4c60d13d228fc2d381210d0e34c45b882510c5a20d251fc60d13d228fc5218687178718945aac7e90fa62cd452ac2511ced290e090868716d618a43f487ad27f6347a51fc5a713d127e62f48f2493ef17a474849e98d0e3c4c7968b9e8f3f1a3444d44759ca218344fb847513f21a2452189e90c5246ec21f87f70fc24fcc520879f147e0ec422f849b094e4ff23cfca430c521a243f487d30ac609442c2939f14891d4634792e688eb18344fb847516ae33845e1862f25e111d64fb91bb0c1a10fc23a83b108be126c25393fd0ea21a243cf86290fee1f849f98c8c8f3f2d14a0e8b548ea34fbc5e08fa1280511d64fb860d087e29545e28689087e4f3c5ac87ff0f3e1abc3a88d0f04a2266c7ed86330bb6338c03e8475058612c452b4a55a79e4dec52a4afd8c66176c52bc2f50cc9295634193cf15fa4eb45d849f79ca246ec3068f2f13ee295c51d89f10c5e4d2c52883b108be126c25393fd14aa296434792e714b14d2e31782510d0e1ffc3f487b10fa64f742c44a578c1a394479789f70d0e46ec21f934b0762117c24d84a727fa4f1c51e8a57283b189ca0153c7a78e506e314937aa78f4e644f3534b8c1a3944797934b13e610fc51e93c714a54d2e728934aa7d309444fec309064527de34391bb087e27dc4f08a010c4e27f41d8845f0936129c9fe940313fd27f6500843f13ee27f49e3c6270d0e1ffc3f486150f3e1f4c23b82b71ced3cbe30693e9278e169c67e8b710c5e3cba9fac3bd298d20d641a86aea78f10fc9e353e9a37618349f493f50762117c24d84a727fa1a1c21f85a719f6189c3fb87e11e5e4fcc5b74cfb969e33eca0ac62928071fdc3f093f29e5f01f4797819f1c994ff62fb931d0ba619946a286cea7f3) (q (ReplayFast.packedGroup 6 0x1f2aa62c53f0a7a2f1a8f1d3ef23c552de1b783590d4545965dd9165176952d6a23837f03fa076a8b2d28722ca2ecaa59c6831e4952ae03b8380a9170294057822528e9521ea38802928ff06bc1c1547186360c74014546b80ee01d40ef54698436078406c8194a8a71aa4a25c6930d222fba3fdc6890ff5511e0ed81df01b608928e6c12d03be47340495269a4d250ee26f8e37036650a629a84a5204a1542a0ec3d31cb5506e2208df4a5b30c6c2b88680a52f12d4a5a526987a649a4938d1e30c4e18a45935231807648c2934c3d326f649a43448ca31bea11046425269a6f632b2921d2430c4e18a45a7524396e218bc67e51fb8a7e480caa851e5896a44c2677cb630c5e33ba8f1cb330c5e320a8dbc53f192546a61248322a2d317542e8914d8956468a812c20b070137d61cf91c70a7a4f04a53819f0cd237d492050118226523a78bc53f109d3a368c982589cef093c537474f8d121fa43fb91bf0e9e0c9c160807b28fd350612489fc99e31a4c9734bdf8a7e47925edc50117ab1ee43e04a83a4d645a4402866f2a8d27e6335952e8c2b3a34935401b803627e49e3401b93f21aac23a843f23c618545ea8bdb22c22f7c583853d283611d43558b0713f22f8400d81c5011a529416686590606197c1e692431506019411482351d3641f48508e0f229a0b8c9594bdf8c5a0e7c8e391531799185623a89f90c2a506c30a808d08ea27e48f186ab003646ac5ef8d2b1a6214f416682cb0cb2197c1e6924315e6335c11a85ed0ba641f489595171a652f7e30a808d08ea27e4355801b087e1a34921831b07060df40cf8387194214f46a04615a3c61aac4fc8689087e18549bd8ca7178718b4599461596e2404430a8d3093f327e43558b9c93f31aac23a8e3713f24c245e18cad0d12329c94b8c82978701e41d883d108be441401480ad012233c41e886891456320c5998c75175312d4a5549f98d5611d426f8531079a44142278453261201e41e9847f00520c6c5ef8ba9160e2f6c5f0916113f22eb25d4c4df1cee2d545e18d3116e230743168ba89cef2f0c6988b7119ae34cc316825123312f0e3448bc297bf06e496282ca9787329c5998c7513f318b44fc4a7d84fa0e5c1ac4a438a7a46a238ecb6527d2305a355c71d278e1aac38e8a4317ae11d400d91ab087e14f453e941b011a0f4ca5282cd1e2e196432f9243046a40942e98bde94fb1aac521871d161218a423a8bd7087e0f4c8b0839f238e454c5e74a4388ea1aac38e801b235601e421f8a7d17860f4c521867f09c2455423280bf015a02f425f84a7294a0df41d1941d0cbe0e1c1e684f300ca20c46688cd50c4a47ea521ca7d1786023438e86890d5639dc31282cd0482290a73bc47507a6023400d843f1a4e14f416692430636464c8d8837d0d16067c1c38d418d7249a49e04bc388ea1aac34483d3178632a25d4c25116d12d5635085770d0129f623a86ab0e3a29f4a0d8b5494fb1c7423a941b08ea1a24355871d087e0f4c6938b6b0c520e7c8e391531a3d1aae38e86ab278d266e2ac91b727751aae23a86ab0e3a10fc9388023004e0c6c23280bf017a266c1be92d9070e02341e982cd079a09043468a7d175239dc3e993dc97532ea453f85ef1a81507633d8677288d49c623a871d0036266c93884750e3a507291fc315285204041c151d9817e47627d8c6831f611aae38e86ab278d278625a85568d57278435550b98bd22a92785c62529391aae23a943b0e3a10fc78590b9011a0f4c1668c9d04ba2abc1e6831b18e21aac9ee50b98d0610fc1e98c9d122a14f41cf923f238e0e1ca0b93c09e172894513853d22e642e4514902313a220a42f28f0aa89315dc350944785021762442c023063622141be86a107451a9e34186a6a88b18944f5543b8e3a4f1c0e28475283b266ca0dc3d3076211fc23282cd017e02f4a0acdc525b13d1633e837c933711d41e9899a99f749b4354471da6121c74a0a941b173e33ec7a28689087e50746424cfb8d1246ec21f83b108be126c25393fd19f6507631394031955506e38e91e387a611d244dd1e3113620127d8d2e70fd219ac7d854158e3a11d41e9871d13d64c243138629164e3d1434686a91902200c8af90230a7e31ea7a2d31d04ae3d129c2c62717214ae68c885d28e3b1c7495c8b9f270a2d56312868916a94e4e29f8c9aa70b32a495cc71d133727ac48ac62528391c7648a871d089e11d426f8531037201e421f92b9173e1a2465489292725245638e844f08ea137c29881b9257224543418079087e266c3198635270a0c0c32f92c52582011c2e9891aa70b4e1416353f3862a0e5c1be491580f22454962847f05954f9e40793baa7274b144cd82c70c664e1612086650bb63f6a38ec71d0d124e149b48ca90fd21f4c9c98e76a70b1c749c2937aa71b142427c4f7d8936129c3324a4f8d42221238ecb9f08ea38dc8b084df0a6206e47be8b99237610fc4cd863326f24e3438e837d0cf219f418d8a4e9efb0c5423a930909be01e421f88bf17323df45cd86a123ba21ec34053dd8a7a1f0441493c12797477c0cf93ca96d31a245b451fb8c6a4fcc8fd9446a787189c3128cdca77319e42ea53678d121f9a949c629204942e68d593fd094e0f2423250b58c4e409284cd1531a0d37d61c3838088fb1894a1e94b288eb11d423e843f1912) (ReplayFast.packedGroup 6 0x34ac9f4853d177630740cf8bcc94ab2da460695250d0a0e7c3fb87d5238e0e0c0cf8bbb14aa2f5aa92cd07286b19fca144d0783660e0a606c62d0c4a2dc25b4cd110ac6541c3428b691a1637d428e8d0696d32f140d98b5904a2541c5b49341181933d63418629286a2df467a8c10aa43035c25d551d84a233baa8dc9fd17f1545e5f093e918391c76316868517ae1d8c38e470385a61c0aa88c0d705b247d2358c6930d61541e316862516ad393e35291671c9d4e9634293a4a9ff1ed440154f7a8ee13baa7ac69709aa151ca1986b8a56301e495850a78612429aa79c19f03b553c618e83828a3b0e7c8e387e7104e1a5c93292870a3a0e1c0cf830706fd539629e837d07060e1c0cf92410cd319a429054178d0e505a814c7e90ff61eb481454178a7a1f9c1cf8827238e1aec5dd8387282d1d3e128874e938f14f429f89c6a36f14f48db54dd8c6a2cc23b2c24f0ec911d623a8532a85306cca1493c48ecb27f43b28e4ea7eb54bc727416f82de05d40ed44c5894e4fd423244bd897a131297fc04725fd51ce0d99472969b4f3c5a654d1877210127edc6851fb551e608e9478a99b0bbca67546789fa3b329d1c6912745506e05e84ca88c312942305413a38e14829f7c4b5239f473c22151bd89aa14ec8de53e1823a51e442853aba3d20f52978c33f06f942dea63853499bf063c9d54849815a15423d7c84919be1eba84cc7e7104e1ad266fc1b31ca20e0c33f853513730ec4464c4a508bd1ebe42488c90f5e3e848f190b711921ebc4dc8bc510922ef47d084d117c253348b849b990921ebc4648fa123c63cb23d7c8490f5e490c4dc88c91a1634a44f44c0b85de0a125e6cb71062a0dfc1c386b90cd60c8c1248af2937326e49218fc09373232434492430ffe1f0c6888ce3088242623d7c8490f5e2f349bd47af909249a43d7433586120cd23d7c7af119247ec4dc8cdf0d122d5c60583090fd246fc978832293731ebc46491fb1372337e22086891be926e618a86890d1a14f43ff92410f860e1c1bf819f250e34123d7c8c90d1247ec1cf915f19c21a3429e924120460e1c66f89b926391e762688441096a13b4238879d0f5d49a634693bf088546e68dc86a8a3f747ec317862716ad47ee6708629168945b60ed81df01b6024a8b2c02707a9458e1f18bcca18315aca094d4f888241c2677c6af0ece0c8c33593a4979b33bc313862916912eee2689466937726ec2f185e515712eb629e8b2c94fb43b487e8493175926ee65d85ef15a926e612c899986360df24c6c3090d260cca466cc8f0c6a323245dc68d22c61aa2424c8491ca206cc8128551089e221672585349093152446483cf0a160f24424888511760c544c694371f060df44cc9486917722140898549119211d442483cf0a1622ec53e89ba917722ec466498d88ea0c541c181af03a204cc5e680410086066a442c849079e0f24464946b110a3e0ca389487131a0df44ccc3431775221642483cf110a3e0c4c6c8c9079e142c1e4898d137522168b28549119211d442483cf0a160c548f98383110a26e48608bcc910b23241e4946b062a0e0c0d784e906fa0e5c8f9854908ea0f3c7c181e1179a521c442848129c6056420088311a9e26628b2c8c9079e142c1e485911092152423a85f70cba197c2008483177e53148628e09224e44f4816840b053629da5ddc02309d24b62498d47106f9212646483cf0a1624c45dd83691376005c0208043014e02d407d8133044a353c42449bba91615244648475079e0f24a389487004615c427481330d0226eca5a86a3149606ac11a837d110a4a9c05f9011a346174a5ddc9310a92232423a83cf0a1629f405a80b70746447c1c0837d21820c1c346901094fb0f3c1e4898d1776521c1b38a7c977701dc05780b107460e0253ec31b22ca0e0c8b6940b033526ee1e485f70cba1a8c24192d900ea521a4c6d46b28e20e0ca058367177524c62a488c9079e142c8fd898d002e029c05a8133044a07842408f07126203ec08e8848931b47ec18a94370a92232423a83c9290e008c099836f079e0c54a5a81ab13720784a71802302b20f242748a4f0802152453e926914960df41c3898c9373074c11284c70905263628581e1090249d433288310c66353c4c689b9137617948f752698cba19442578483011203028fdc3150a92232423a83cf0a162f340239105070643040ea84830962197432b8d4501f624ec49989430c6a47ea860c19f008601040ca81d301f6120c4998935096243025e6c315286e0f245e6948723164b647e88315286e0f24a4392d922ca45b41be8355033545b61c181d522ee120a8b2c1d107052f3618a83cf079251aca4380230ae213a43408bcd1fa30d0c1be4bcd862a0df41aa8bbb833251a40324baf9eaa414c6f190ab1fba097c86b4bada1f243f47aa90e320a642ac84790ed03ea270246fc15906b1232646484df1c6e06cc29a88d5894a5072464c3cb07a6118c93483d10a922ebca628bad033e4734a45851328e244d446a88df088223225d7d26907a20f4c5d6819f07052eb6a628bbb175a12d48b28bc7179a11047e84bad975e2be45d68ba70d0618bca0d51658aae43043e48b0117ae18bc9f04bbb976a2ecc26a8bbb177a45949f7868322d94306943853b21813f462ab8fd10a45533629d8bcea98f12942a84fb99f72))))) (q (q (q (ReplayFast.packedGroup 6 0x56962a48535035a1544256849f0cc9568e03981f1104956767ca908f21da42ac871905321f243f40f889c0ab2312b42a880bb0c9d559e13695672b1f1ad4ac0c6951955559e413882b0ec21e6c3e695671ed2155c23b84b50c4e335a136c68d04d9375601e8dd4aacf31249318bbc9ed320ac3e6915f0aae12d42348cbf0d0e0e7a61ac08d00ea56047b493ed0762507423180b9094a137c29881b1005215c4ace44738a7e30d42398c3e9ed30b1c33182c70602563c1e595672aea2efc03a84010a263da40ea836f0cbe164c2b89565050e02d41d095909ed313e433d8f68ab43137c29a81d527c5567e617838b17f156762c9959b8cbe0b1aaccc5390a5d564687990ed20a6435c8718de321fa3e5417185a503de1b2aab3d575010e01d416383012b1e0f2c09686630cbe164c33d857109f21004ac8959301f6559aacbc5e51275564e01495952b2612baac8c4012b2214e4257852f2b2a03ec29e8934ab2b00a406082190352076aac8c40111f600a4ac895938a9206c429a5591895e43fc06081a919bd563e163808d2b1b0f542b78f68ab0b5614ac5884f173e0c2c617558ba6f20c2cac155898ce249ac427880526f21efc1858521184d55de2a495770aa1561e427955b2b0e0e2cac1558797ee18d45fa558586f232b45cf8cab190a1a2481186270da90de6935884f100a1dc41bc9583985a18d46155379a6f22e72632cc670c6a319287bd0f70d664352606d149205a431489a912720ee382489e84930b4a0a3c6064479896a11e2606c0cf18191e76313879cab0355d4a56557f9eae41548568de521b2097c7ef557d83a6041c0c9557b819e3b8aabcc29b051e36c2abbc1ad0432076aabac659058d3bae74090ab21da414c8718de30192167c0158eeaaae70a548fa55719bce42bc14a9056aadf06a4093821903b155b626a854723ad55ae29e8a90aacf223c49d85e5128555968aa8029025613e2aafcab10bc62a92aabc5e314ed555629c884eaaa70864106554f811a120aaa6cde310823a02aa2c67f06b52c0e58184ee986f30dc2a38c34a7df54fc9f74dcba07654046e55543807e1e1aaa0cc2307162fb2a9fc53d194554f66258547189954ee08181050d0122ce34688b2aa7302b405e8224aa6713e40c781e0aa5f0c641ad552d80ca086c03350a9843642a2a75c1fd074150a6a14903b0532372aa5bc50b10624f3e70588111d3123ae8738de721ea3a0c20588109113504c2b6862100f2129c32885930762090412b86430c8e0a1c9e7845d0cb20b2c4448087005203040d884e70a62463410481ff29d6076c3408127296d222645f88eb125222242f2891a91d724a484188eaaa57010c86d90571eb20cbc47255258bca49aaa8ec2a11b654fbe6428ca319224fbc63b55178d461a02a4cc5510a611bd611786f4a88b2e3c5cb8b91172614f49f7543ba876420e8419262a877309c7e68c22a86b010c05a83a106b150ce273853091bf0dbc46f5429852e0a846d84b7384d62dcaa09c56d0c3a504c0d98e4d07020bc41059352a827504c91e541782260762a09c56d0c3a4f3e32c94a4a7970e0c1be81ab254d48f62b686210c3a129ca6a506f89a222d2230c4610d553ed62b194b09e57094454148af81f622ba67ac1b30a69303620586be979b02ac05483a2970336947959001201e405412f8fb496cb11046754b6182823d525adc2e907452c3e35085d0960713442678c92916b504c1cf48b38d2e1a6460947af8dca0212303c6970a8e1354a1986b48a3b134483744758f5e11d4653851d08ea1ebc5b29435062a181c5878629279e22cc45a83c728e1181e34189eb160618a45a98b0d16b62d8426790710c0e1ac25b2c51d08ea1ebc5b2943b170218a45ad8b61175a1a34a0b4b8193d614725b2c51d08ea1ebc68389eb0c522d4c5ad8b61099e1a345d693ca96232c1c64a4b0f862a2c0c5838cf118212c0e67a8b02960f1a0c877451d88ea1ebc654447588ea14745838b11062a0c1c5e186850d5e1d9c1918251161d2c46583851d181a2e045b84b078a3a1a145f08bcd160d1476a22851d0ac6189423a83150d0a50a45888b5f0d3e50d491e8b64a85314742b186250d0a0944970451d88ea19fc28e942917ad27e64fc858490f715d443d501983660dfa6fac54720311c76338852088eb11d438e8df50a7a1a34a4c94e58d0a2f32a4ccb5d282f13549e54b0f99e22c3a9f4c62d17014f2e80c86a8a74b1a14a8e519589a2406640288030f7e457c9e585209c9f035437748238d1a208a6fac6250e3a2d8e3428f2c960349948ca882888eb1c74580868d08ea50ec5b18b010c5a4dec38e44758e3a1a3458084751bea2d8e5b1862525cd37d631693a488eb1c740d9837f070e11d49bd8625166511d631681b30d1a1a14920853908e93076a4c880296031c743428d0716022f363168f2c97031a141288b698fd216263e991bf064619bc2c4471d8e3a3034342839f238e539228ecc0d0d0a2f845848bcf0ac6406429d84d50f86147428f471d8e3a50ec6514a558c4a393a3a7c5fb0a251c763d78ca9181a1a14a92871d16e22d942b18df50a3a2d7a38ed52516d2303434286af0ece295418383152a2e1c74342839f238e2eec0cf84d10ac645ac6fa94170d32183c3a78b8094ab30343428b69073e471c35787670fce209ca928a5517c2) (q (ReplayFast.packedGroup 6 0x15442c89333047e4554ab280290a5e13dc28981510222067c8db958905710ce627182b106722d0c03a8045115e4ccc2c8858d0a1627041a38681099a319c3d98c9098cf176c93588050ec21eac2768be19726308c7928aa88f6727a427686290f662f845798c670ece3c9612492629bdb49ac606c8050f5609b429e84ed19112d0e01383c9050e02ac0494b1586be0de6085868086730de403a84e30b1a1644158852901260f2495d850b23aa10042ed8bbf138223ec1b78339068608fc3408029099a139c8c58dcb04320e8432882d1181a33fc84b953e8a5302ac05483a086f3138c2858379079216442c68bbf00ea27041b788fb115e08fc014812702a2372c1b181d30cee04421bcc4e30bb6142c2c893330562024c1ea83b3015a02a41bc85510a5e4fba1bcc2b1012653641ea83b3075e02b405491b3257614a4956868b0d4a154446f8805138214bc3d58349038651a478a811306f114a6158809329b20f541d983af257614a44e0d0ab20360acc8474529815a02a41b7833d28d21544935811303aa14bc4028f150f560de64e084f119fd0ae6341926b109e20149bc83790ec20c8c15c8f2489c7138c95d852901ba024c18283d3079202fc58a8dec94db2d0c2f78a6c9c1b44aca9a91409bdb0ffc5df8f6516493776204840f1bb905bea97836306de041c0b74b158cbe14a627192bb0a5219943198b15087e4fb423f84a70c32535c2c984df048209648c9868b1bd929b62f18a6c9bdb2cd403d86a9100a1d843cd826d08e635d69318af696872dbc2f38a70962b138c29492bb0cca4ccca6c809307a62c5259dc3671aea50a452d8a5d11c229c258ac63325762efc58a859304b2009ca70850b10622cec5a18b3d8a7e09b258ad2bb177e19ec2af856f0ada5384ac8852f0a1620c459d8af916722cf458a869709aa37b2294c4e30b1a14a4703d3ed08fe024c056941d1b6f194430e4a6b9c0e09b24e0d149227a123484e48af862e2702396c045016e50d2294c65109c622bc6db85910b1a2efc03a857d14d60f4c1e4850b0e5a14a470681d303aa06540ce810728160d2419e8345005253b43404e0d8a6638345d690f88a532efc7a181d303aa14a40ca819d28160d2419e86808e5b0dbc8478de32156406c87690fd05be00bc14d860f0e593d0e5df8f4306de38361b3816f02c20cac7064f439c0e43f2706ce07205e43247068fad1ee600bc067829b255529ae32884e3115e36dc2c885db00ea024c05580a907423d0c1e58a6b2b4255940118b81838647341b78f95211e4a8c86b4a6b9e86024c05580a90742036c06180ad177e13dc279916d033e154429781c30046041c1438a6b06de0d9c0b0832b175a561470390cd1c2240cc83f82d32ac129aeabf8b81186a14f45354f43812602a405683d50766154429791b71c033804703d4dd166538064278b71169e2dbcac792430aca1a547b494ae9bdb0c2c34486729baf0d9c6e5c151032904ee341813a9b6f19449e64c35aaf2372a271cc350b220b142c784e327da22247be941c9113222430e4dad8a92137cad24d77a296444435991469ac3189c7e049c1863200a2303c49f0995138e61a9333058a164412b8087011a01d46f683cb0c0e138c8aa919b016e20bc3c3c64f0cc9181e03a84012b4a181c1b785132aca010c02280b70172193c53e4607ab4a10045df8075038a058409684f90f0e20bc26584a1005202fc05e8485050e0e84303957d03b605dc6d6905b285235da303c52f06ce05f466f818f0656067c30389c11aee35846db86b32a3a40f26bbc53f1aed36de6b08dc1054241226b0c2971ac127066db86b32166443482e9109212a3f9c0f589c09ba342cc6f8829520b936de88b9081219e384c7ff825f1eed181e86586071bae35dc6db859b225a41926dbcaf127462b8a3c3c1612b4a14bc2008bbf00ea0714332863320f61e1c6ba9429216200a4abe81db043205dc97d8f1506b236b4ab591071e863d448258ddb21a201cc4124dada12241547ab8f97252a43626bacde721ce42bc87f90f520ae416c2058295070e47bc5624787a0f618cc0b0852f08022efc1b3817d19be063c195819f0c0e1e1c29f8d751aef2b8455d85e315bd35d66bb82a1052e36e46db8d751b5a357c24580d700e607d407882d3249535de6b090410aaa3ef26b0c2991ba2373c6bb8d610b3e03c47524787865641ec2008bbf0f0e14fc55547878a7e380483990671f8e411c6df903909160344205803f03d60b4c3c34e01807a411416a82951b9238046c18e071b4201c424880d7244d411601e90bf1e963f546ec90bb2186421c24881f501aa102c16d87868c0f432c6eb826d15ce181c5704dd79bae41141508dbc9baf0a5c14c8dd6a197383c7ba8ffd21961fcc83e510787162a5a858c0fb111d41ee1778286a0b7379c8789093215e436c82b8039019e01cc24882d303ee55ca6f6cc350b220b149998257010e02349eb91b31bda04cc1b785152b4a3bbc87c852f1f3733fca62811d138d37b61ea83af236609045df807b02c2142cad2852f1f36132c25080bf017a121414383a1038656740b78f1520b641ec84e86b31bd94276862909d226a449c4e09076a0f74324706911320f63dcc150957aa0b7431c8a5909f226e44a44e090789f37199431991b72acd37b68858ded2162416c7cd95a3220d) (ReplayFast.packedGroup 6 0x400a6d6c4fd28a10b0e9f7944505861a3419c8e0104921a9c3178aa686730ce41248bac9af3375c1b74d6196523f345964d29a396498a44dc6291135342e59a953f195a4a4c6554cdf8a7a2fc265fd5031b2924be8828f8301f6447c9cc892e8f0f466c01484cb016e1e1a65bc4e7036230dc61cc8c90a6930de297853108be06c48cd4baf8a3a34a46854a3f835a14c2499c53f187d2356935826d0f3b20149bc87610adf498cac142c3a88a4fbc93588050ec2498c6118c1f184e30b43ce8c2082df01d40b7856f07a60f2c16185f7105e235423a92bb0126190c51f48d58bee4c740438257058a11cc325864907064f2c0d594390d4253ea417c67929f651c2161c56f07960f4c0b782c308ea024c05480ad105e1174999482f8366137ca4c42c38ade05bca0982c311aa006a161c16f2826021c2b783cb07a601d44e0893304ae0b141618665105e132ca38915512850b0e161838306fa4f2c0d783972336193a161c31d058651c2499c9c102de504c043856f07960f4c03a85930cf619f433a85711286132c163838306fa0c0432c81ab26ae0e8c143893306bd250e05c919b126b559409581af0222076c0bb94b4926701d41b7812d0802250c27c95652b421334880910501f624cc49789350a7e45c24a1c12d19be13cc0cf81b32b2603ec4a18933274624d22b7c16f0ade15ac2fb931d27da4ccc23a808d010e095c16283d527ae11cc1d791dd0c964f2c14293b897033d546f190ab20a61fcc7ee4a7d94da298a462c5e5167d15be0b7856f08ea4fb4999456f82de02341ea93ed010e27042b78593058a2d0c1d7802723660ac45c084cb0cae181c05f80bd090a0a1c46292ad06fa0e8c1aa850b14f923165df81c5062a501c1c081d303aa2ebc462815f14f92316a14851502c23bc44628c370d6642248528ddb21a2412c16f80cf005a10342d2938f1dcd30de86c8de51af23f7a5d7d05b21fd2e060b7808d07aa27042b78593058a2d0c01394130cca41ec1ea83b327da33d41d78bbf0a1620c45c0942915722af45628ac31a9e2ada5c0cde721ea415c87390af052a102c5524b4386ce0c547e892ac93831644acd48c5a1ba37a46bc8fe2843306ac1cc821902a6083219cc53d155905be0b785f7263a2efc03a88c505624aec19c89c107a60f2c04980a7015202b406d80dd0a5255943328023046e08d4321941d2b42070c8b691cd09ea0dbc5aa815f175d27064e083d501124fb419c88c505624aec0b7931d0ad617dc2ca8bbf00ea096400c823516860c1433286490182078c8d191690d420d9c85590ed21f6378c871905305aa485a4e0c8c5056205bc8f4931c918b05bc2fb80750672231495d89c107a60f2c04980a7015202b406e85292aca19940118643283a56845c049c18672231495d816f0ad617dc98e8259004e0f540448b43060a27025a1c027017e192c8d193fc93830964013823513822cee33b916893834aec332863304b208d411b802300324fb41208bbf00ea4adc5aa85c72b4a2cea462c16f0ad617dc98e8bbf00ea02340438257058a22242398649099627041e59565008e53ec88288310d4224bc462894311d2189c67849c182de17dc98e82c5010e023412b84730c92132c319856b111209045df93ed07aa4f5c1d788312b4a14bc4e08cbf19ae32dc6b08cca938309b49dd94c51d7630da19cc16f0bee4c7428583d309ee0ce495d8093015202b406e86650c8650748b682590046070c6d693b08673142c27b83cb07a605bc98e808704ae0b1419c847289c71a8423cc8af0d0111ce2fb8665099602fc24e85d31a8a0a1219cd31d010e1924325825700ea144c47d95948587466c05b864e82df0ce427182b1257605bc1e98093015a0374332863329b215b4999859329ae090412c84df232610fc03d82c308f22e7a161c68b00f61aa413688050ec21e6c161847308ef498c789447388ee17bc2f28c388587202c3c788050f361d8403d8b4324c611ca0b7c33909c60ac49f6933313820bd406e8093060a0f2405b80bb017e0b4417582e705d20ffc0b782410a160ac495d83ff177e20c403d85511aee31dc34689bb0d5220143a687ab058618a427684cf198505be23380750b26292c33e867502de0d9c2858c67a1fa43ec84790e321da0ea42cd860f0f2d270619c84e305624aec33293ed2666536404983c911f627041588259046a536404983c929c2119c31993ed25762efc285883118ee2efc341868d04da1aa429c880510061eac8af86b703ee319c4dd84430fce13b431484cd0a5e3322633d1371c1644fc83c90c700e6121c01c80cf05c21bba4e0cbbf00ea164c525867b0cfa142c4e0836f06ce049c0a88dcb03a6044219cc65f0b1a138c1588e07067111e663b8c850d1211e25a1cb8f172a2e448a78b9a88ef2a6c31784768673164427182b1177e0ce41ce836718ce0f4c04980ab05161ecc61a8b4288f318bc23c4c6786720d9c1ce8591177e142c855901b1bc6435c14d8c35a20e2a225a1d089202a0acc85247b3986a3694a80900086730ce427182b107a6024c05480ad0aa24ec42c885db0f664ccc5a1819f2a7e30bc65682a92b091ece19c84e305620f4c04980a9015a15449d880ab0b221ecc143802303862d0e158916d239a13dc1b789c08f6701d41e584e305620f4c04980a7115e16342ed80a9015a))) (q (ReplayFast.packedGroup 6 0x1636317862919050ade15b858c8673018c1e98339223e018c3ce82f3973e30bc59a8c8505e61a24931862f0ec50ce603183d300c6171c9dd88050ec2201c34188fb0f3a1f8c21f93cd0c6609b429c93b10fd218bc5c88c210672498a3f1c79b0fc61e6c3b0889b24c6092455392971549226e5c89297171d1f8e6109297183d1e761e5933300f251c4683923c8c2f20343e688050ec22c9c5928b03096a155c29c853d1c6e2cb22e3c2b72776202c3c7858d964e2c94598914f16550b0e0fe85290449018e03182c308ea3d0c2c6931d0482171c59a458d80c60b0c23a858d05e63d0c2e3ccad173e30bc314947c8b1b3d0c5918b5916122dbc5b8830b0d2a159433984cf16bd0bce5cf824915690b0e031856d1b6e4ccc2c9843f27d6115c1208f7d0c3a190c31982c3173e54fc6178d292b1d0b0e1c1819f1922401465142a9a9b2199213ec20b06fd018e03182c302de09f498e856b1fbe0f247538f7d04b2006400f82350552120c25f917705e6142c8b491a32a623baa179cb3b1af10aa698e8fdf04b208d400f801908ce3df475383c90ad611ec95c8b3b0c6635e4860868104da22ec1b385c70a1607dc847905321c642ac74090f300e20b7401e848908120324377427da776200c8af868d00c637a4161816f11f6163430b82b7055214e413686b90c660e1c332849f0f3a1f8c263827d04b2007c11a82f301824e2c0d681dc84fb142c13e47e3a7ae3f3494c8be08f3b0ec423d88c88553185c4dd858d277620143d582a90a1a14ba154cde90c2e11d49dd88050fc61d8421f82a88c2f4eec4068063058605bc28586171eed1636161816f0b1a4eec40287ab1376110c15b87610a1609f412084ed0ce2133c1918bc68b1b0b0c6f4806302de16342858617a18e3a6415a909e8b1b2eb453542b794da231453e427d84fa421473a82b7202515be627863518a109f613e82b3057a39c213ece63056a4032031c0630bb649ac40687cd0bee37a423a816f1a16185c24183c90b1a164425884bf0ca6131c13e85390aad09f62ed926b100a1dc423a88fb292e32fc29785330ade00a433f819f035a3584060827d047d185e0b78de908ea018c68585db24d620142fb88fb087e01e41d8844f113614e465f879d0c9e0bbc2c685910052185c11f819f062e35d244dc8d504da29ac9bc82491bd91e762c88de908ea17dc21f85db24d62034285879d11363dde59487e116551e7646a879d0d6640ba6bac7711ac235d244dcded04922e745c7889b173537b65598ab111362a926b0cd611bda09245ce8b93170651745ba4ded95662aa454b945d15113586589925f161515be3b0850b205e15bc9bc4d0b8bb649ac40287ab0ec217dc685843f090612c46b08f7711aa1e7419186b30ce237b27bbd26b101a1f3419c85569ac32e4c2218b969a17342c8018d6104922aa48388aac8573170429940638bee4fac3288de908ea3f4432e85db058605bc031819f07aa0ae4272959880c707740ef85332306018c947853923aa43f46f18e8121e642ac87690d711aa0b9401780cf053648b2789c1dd251e077a6f4c2c31b6e4ccc9f5847b08ae199431991b704d936de2b68db69baf06141b74d758ee21d846ba925f24c62dd26bacb8311c22f8a581cd7516250b0e1618f9502de2c0c98e85f70792096411a90110cb6120c98e8259046a17dc32c92b89af3293c1b38c678a1643ea581d0451f2e0b0c7ca84751f423eb40b793bb100a1d8458184830cc2319c6f48dd71e26498c124955e98cf15446334b03a77620143f18761208a3e5c23a8f951f423eb421f8b0301ce0894154865f1af1185e65f853129da00a2154cde91bae3c4c931824915662ac415486169af315446bbcd77031e43fc88186b321b52c0e8228f97058611d47d08b031af111de23b8de89af34eec40287ab02de07840ee81131cfe319c27889ba98cf142c6bb499b8cc6120a161d0451fbe3e5472d84751f5a05bc9dd880d0f9a4f5c5f0820f058614bc29c855885874eec4028761058651146f492630672266a5f0c475277620143b081dd03c2067c0808113038614bc29c826d05724de49338de896072c0c822816f0bb617dc32a866109060ec42c6859125e649ac40287ab0ec24fc403c88fb08ea3e547d08fad18ce22bc2858551197e00a411f927906de0d1c1a28681032a133408984ef17c22ca265fc1b12865319eac383671ba643dc2aa8cbf1fb23f8c7df85a518e52c0e2338f95208a11d47d08fad02de153c7f58483079203ac330865b060a0b44173901122ee15349dd88050f56142c6bb8c6713760dbc6bc8f7702262c0a7cac0bf1f2941162b686590c394106175861ca06715b47f3c6430c393f7e9d5931c9fa3176c2fb82c29f9b02a4a0d4fbd840205627d6c0bb24093e8629493769f2f53649a74f95815a0c127bec23704b13dde0ec81950402070a793c201020e055a753c02304b12d9668c8b651a4535fe01393a098bf317c1c58c169ad735fc7628d6b02ce3a9a6cec0f1029135fe6ce8d7f02d23c9a6cec16302ca36727b9c60f05593da61de845c911315b44444f518a7a0d846564d7986de049c6bc4f438d123e8275dc35b02fa0d8a703c2ed050d3806178864e85733804ac282b9195a0aa461742b984da562c15c4de99856178c60f4dd794da2c923ced26b0f3a47ba685cd0b2876) (q (ReplayFast.packedGroup 6 0x10c7b78047224e13ec73a88bf022602d400b8503025e06fc0b08fa903da03e490787070e2652340d145038d2e011483b80431ede011c89384fb1cea54a4096877702ce03340f388550d2e208c17085028eef02d405382251ff1134e05c80b50aa2240c48488bf044e24a4a94869709be14c408980b5008e01140218017224e41dc7b784fb1cea21140e2812f037a05841b8948f10460c3c17081f309a61ddc1ca4845808a137c29880b50086005c42293af037a219c18a8f5106c521160218f6f0226005c09793c503a23fe40b388449243133c28092dd0f6d089e1138928923743ec871859f20a5089e11389038a7e2422113c68b0cea1aa4401915f044e1a8448d902304da248447dc6330c39211e93381c72751140e354880d0f9a200c3da88050f7e13549d191530aae140c037848724610da607884d90a05089e48483690d1619dc0218041117e239447d8309108e240c28493af044e4784a4748478d5220143d5804300824fec67d8113041e282a1b4c847014e02d411280b9008601042a88f9706d23d5ca8f8de49f2f02d4022801710460e1c46f4f8f892e08ac5f04f83887e186a7bbc045008641dc1978f6e9ea30e1c4114f4983424a1a796c047008237dc2d28e109e430484a404f13825a4e32775c30b06ed3b963158b069dbf0c441994e878c6609b2740c5a51f1d39d6411832f183a4572738c043065e3d5a4b0c53f0a7a2582731d1970b0538de8268dff89fa41520b1c16502c636826f6d41f00b137a627e87f49aff0c541be4d79808e01140218d778d42070c33e83629aeb3d1430e4d638cb20b3a6b0c5cb20f51bee01886fa9a530b6476f4b7182c62dc2685c0c71d0d341e344916082d703fc0b5426f8d1209ba132c68504c9317e01d921e988f07a49c0479180761e425f0c5a5246e04925b8c1e71b391fd60b38ee50816467c3fa801100064dfa5b7c6850fcd2c0e6ff830b28f129b6090926694d70baca2049359dde378c0b28f54925f14f48e848eb80ee01e429a48e9a28e449c2068e0891370d0c340479d8cee19e4088472d98e618d463a45c78e261b6223cc68d2b0111ce2e48680856f20148b191fa8437082c1d041c38d4217520b7d4711269018e15b83d311d6018c0e1931d04ae090415b83cb0bee05bc4a185c7043611cc27b95651f06447c07d88e10e5a23a2239c1df03c207e411283030595086e0b78063056e070c2fb931d04ae250c2e388eb079615ac10d872d0d42455423c421b83864c74120821b1f06447c07d88e111d1086e15b806302de04b40f081df1286070c98e8257079600a40d8821b0c92192c854421b856e15240e1806302de04b40f0952d0bee4c7412b89430b8e23ac1ce821b02c20ac40e2847320661b3c44d879d1aee30d449785ef236e0d8463a492f9ea2317a2e3c36f06ce04b435085c714d923ae03181c3263a095c15b83cb0bee504c4a1882f125e24d23c3c627160d070e3c382b702de23ac5358017016a1cb41b78f13025a070c26f8a6c94d7018c15b894302de0f2c5358a7d0f0e4554014812b03be041c5368b0316870c041654b03a1d60a1c1ac4a6daa660dba475c063056e250c0b78a6b14fa1e1c1b3839d051223ac88f80fb2162565ca954943a8d604b4a4548eb80c605bc1658063079605bc5358a7d005204ac0ef810d036207840fc915506060c0433186590e561a8c20095930d0215b4231478780c629b453e88eb062a50dca0982b70796250c49a8017014e1e1a49ad155126a00a24a1c2b70796018c5368a7d11d60c0c18088fb128529f62b882570b25250e18a94370fc645541cc8943287123ae03188fb06ce29b415b816f079623aca4582cd04ae521a475c3cb00c6504c158816f038a0584096946b03be07843518401035e502ca96821b033213cc96c87870052198c88f80fb2162565c475489ba322226a15bc06302de0b2c0318a7d056e198c44d91912a9d29f615b806307aa0ebc0b782cb1137198c32c93fc856f018c0b782b711360b3453e95390596095c3958663111202d40ff954f23da0f2465f846491370adc1b7806302de0b34165806300ce0ac40b781c5113529f60f088d583ba0404099489ba8be19649f58515211e43b48298e811bc643f416d822f0c1e4aca23bc59f15810ade031816f0596226c0b780630cbe45f423b8161056207141e482b69137018c0b7889b05950ade3318401056d226e23b816100c60ac40b781c5113645f42c883d5075e198c15bc2b7296d226e031816f113511de031847702de0b2a23bc06302de11dc166825702c216441e4840122fa0ac40e2850b0cc62354aa794b710623c4c21f80791376067c8028c6f03623d22462c4bf295111de0b08063056205bc46282cd14da0b2c8be8663048207141ea83af296e4eec402876108ed29b60b7806314d7164416648c582c2018c158816f038a142c44d88c50596235632f917d28be43ec6f1954d0532414a462cb4307a9226eac682ce8f3b1e7486d48418ae235fa3f1c029035e0e023cece7b2096376c14c88408e87049c3a146178a7e4a822e3d4fb22a90ce62f28c7285e73c846ca95271ac50ade63b8cab0bce2ad2031c063056e4c742b583d304823f9c23a833905e516363178629188d0ce69dd88050d06185c2c687e6856f018c1e9833908ea0bcc19c93bb10161e3c34182b71e5a) (ReplayFast.packedGroup 6 0x189c3418cef0ea2090498e887ca463489c00e9475025d21e69139475125a21ce43c85eb10c120ee913892d00ea007403b813303b220ec918906310e5216e42c8f7b0bba216a918c077244e01d400e813303b220ec2878eb49d6f3ac471e9149016602c403a80770c1e182475b87e9237e0ca4120931d0c9d48b67588e3d0c123ec2758c07900ea01dc7608eb091eb23d4478844111f12296452892ca44f02bc0528224a43f01e403a8482a40b008400e84e8a3c301d4166501785ba317a768c29905423b42757c6790cfa173a73ed0171cf939067208eae9b4719e46d151dd80ee4d028edc38b2481473603c8620a39701e403b91970a65470627b83d8a32f02cc0578550a313204c9688e92a307189c3f347658c4a1d928b8c02509ca3ef629a8fbd0a5d27de2f489f6a2cf0ba41c182030181458e01481bb070145862b68025063a18749998383094e06ec22e514980f24cca8a0c2c7059a0c9606e8090861f0c3c08a83248e131c2430e513b85e21872896d1670b0d447e29c93c8a23b1f4488bd5470cde161a889c52b231125d63158974846308ac1188322a21b161c885c66f0645441e8ed8844a20b1b5c02a510181160b3a864c43d219243de2408090a19f07cc6ce50cd803614ba572c62515c92916522811d1405432e0ab80230519432606f80d9087943163508362a187093c84143bd877a149c23250b186b60d7c1038b1502b1225e29a88970a5d29ae2568a6a9dbf115c72a46d387161a4c2f28edf0da649aa84ec4ad094a4e0a13ec20504f93b7e1358edea12b07b40f88f749af700e401d803f1af5424600c8930a0f33fb414d929c9e571a343168f2a9fcf14f4aa849f7a87a27da1bac38b06220dd2432c4d510c9294652883829ef715cc7f34e3fa0f23dec71f508582020414298507f8c864e0a83cc1cd1c7d41de868859f209541c61708278a0db19dcaa24f8d80e201bc7c6506b98560e2c5fa505f846a0d44a124e57892e395a807c0c500b11ad60f480d50df10a3e35a901f215e0a3c82b46b58d6a0a74149903a8d6b403c14b90008cd314f48af91c70cd21ad2762c6870fcd3afe75f906b2236169489d4ebf9d7e417c2cd906c9d7f167c2ce911c9d5f3abc71348bd917a23ca75ace2d1d6a07247624eaf9d7e07247574e3f9ca6071c71f4be1845e125c5f04f7b83963dea7c2c1cd03963e1257acaf516fa09245864af5849e092c57a5065852a39b27f6c02f1fd94176150805ca0b700bc02b50499bc6059c7aa504785160a1c1a391e6a05f00ac03f502d81f20522811c0f90349404e784840b1e01403625294d4a00b145c0df50038b661a027f6c29b00a93f8e14c859f0d7d3f7e20a83fc9fa70ea424783ee9fa300ac02b4fcd8936396a7e2c31106ed3ef610281bc9f2f08240ae4f77804a0f5a7b0c48d057a54427abc2d305fd3d46072936e9e7307ec1124f2d811e08fa73ace030156482a738d44703f6076a6e1c1071f79364607082249b0b057469ec0a900d133ee25183b708092d2e9cd83ef15070034009923294cb14fc4d58213144526e629a89b90a61282e24c848d0aad27e601d803d066d25f6177828a92eb2a0c33389f892d314ec2ac496190064572358c6890d6125765a38b4f14ca17ac2f78b4b166e0f444948b448da30a0412c44ef899e1b4427749578d1e18d435a4951a8c61ae24a0c63323dd24ee22d852e927304b4abb4929aab24eea484c5a50b3a439a481c2d51b21239669888d38c5633f245fc1f90379223e01c92ae90cf479c144485f8b7e4d622e3c02d01e6071c06681a50b8e015a42acdc3080a5344013834705111cc6072804104161cc2422c48f07520fb241bc4152659176607981e50349140e0fa9312844f10dc072860681f7414c19790d68173499ca3b93fa806f033c02c4015917e089c00a8929121202e401b915d01f614fc13686330bb100de113892912120dbc01b40b98a06089c00a8929121200dc1b78037017202d42a881610312063c29f8e8701f6011402180410a7e09b441b8f391f8a36f44088ed8906f011c02185a51e5a3fb47b08eff10230334404802d1b0917663488047008a5564408888f127617642b9856b0abe250449c86251fa5204602380450a124d0c4ab45038656089c494890906ce00de05c80b50aa200dc472915d1006457c022853f0a06499201bc0b7008a010c01b94348f8f18aca4e44d38d2e47049324037862a0d7a00ac4d3017202d42a88047008a010c00a86830d1a4eec401915f121214fc9329529224e41dc7b78f0d1eee0b8427d8e8101e207cc0b2814704664c8a00ac4d3017202d42a88969008e01140218041006e14fc34b9529224e41dc7b78f0d1a7a20dc01684fb02ca03c442f8195041e20444ae93e312ea15643e487c70f7e457c1199153250e49941d480152511204629f855925ba1f223bbc1b322b5134e08980b9016a15440228043002e00642698135026607140b087770a7e54a483b8f6f21f2060407d8ff9019a21147bb82e104be5584862902d04b20ac416288111d2d211629f882327ee25723bbc4d30226234c4a8906312d1134e26989088a0739c482a44d389a6258405c80b50aa224a445f95290d2e044c05a8047008a010c00b912720ee3dbc27d8e750a06071409781bf02c23ea4907870d23fa208c93b829112f9140e34b804520ee)))) (q (q (ReplayFast.packedGroup 6 0x3f06710829b01ae0b6417d8fb18566387a7d7d2b51c52129c1d38e329eff0384a188d3f1d620a6c0178eb49da3057c70a4ec1a34602b40324eb9a31a4e7a398c4950e6238ba75bc1fd0e553ad606880589d63102c3f6cda51a7d1d5615992e48e4f16d470e823501ae1fb491c87c5092e00fc1d3859528b2387c176945b1c4a07cc70a82890a830d1471143a78816125c3f892b507e60e9c71485410e4e38ba17ec60f05a6503c15992350eaa0bf2756c17b22e939e620384091cf11d2e16f874a9d430cfc7114e79a322389a732c0712ac5395e0f181eb1c8717047174e3f84f24884906800122090bfe07282ff080e019217fc2ff01a638646d2c18b1c450bfe1718dab1b4a1d5c17f4e3d9a9238a26d5c297052a38c469f85b5230238aa2dac75d1c62357469f8e230b6a38b26d2c5a5092e48e439a83ef002604926c6c1911c45357606b82e3052a102c72b4d4988f63f3257ec1ff1c5d29063298e308e63123c2448e291c5601e439845f38b3a0a5c90d873b0fde17cc3078afd1c5117ce1c39335093229042ce829705aa09d439d87df104617ca6a3c2d5246629061178e1e91271674520889295fb027c57e8d298b3a0a5c16a8e1f24361cec3f786410c0211ec8dd4a418002002c8ff49bd80e6121c96349958216138a4c9c1ff095215424c1c467130638940f78e7f1c2d260e2528097013a078c70083a10c020dc425d8e1f26d61e8a393ce7f1c2e07bc0f68e251c2a0bb41a88726874f0ea47148007001a0e9c3ae8e3105b2035c244803f0df21bdc37787ef0e92119c4c186410b2a169470e89931c5e403429393751c36503c70f499381ae0b642aa86b31c5a3864712918505da34fca2c888f0536386a4c1c3a91a6a189c9d3475d85b2035c244803f08121d7469482a1052e0a7469f8e231c3a386c0c592131c3238940f48983281a0e9c00683a90df21bbc71487ef0aaa119c7508e2f0c0223224c1c75d1a520a7470d82a11a7e388c0c58e19052e38749098e2503d2035c16c8489007e48e491d897b80e2387a3aec59b08120b6424487570ea61d7491c87930f4e50341f98ea12a420e9c1d4853f0c02119c71488c91c5d25ce0ae896f9c4625b60be8e2c92c7502c70b495ba6a2388a4acd20b12ab05e471145b5832246b22d7c5b50b5d16de20c85b692a726544a5c62f1379251e3158992927b38fc756493797e60e2c614492596160e2c58948f3819a4932477cc91145a04845cf48d786e60aba467c2d7111d232e0b3814a918f032c2358487110601fa45cc4ab1ac2172c0138404916f03c462f48a580e2405a450c4990f9d22760629464913305841b7489385c60a64963489189561012446cd210bd62b7a443c14f0221220e93d84ba90ff1264410487da4461e4443cc01107d921de43b901f20ae0a446f3487790ee0a641498da490ef400414f8db090eb3dec6e948738706080c1be48719306290408e89fe90df21bc4388d49052e351a438c29905423992437ce7920ca355a436d4292ae12186438950f1b41217614982991b55215e42b898a90b73ebc14c8d8c90b30a7c1498d8e90af084c4e8484b83223d4241ad50d106a35bc14a8eda906b3b4414b8d5e8efb29d45308aae858318bc160446d832201a215dce05081a44820ecc88d125a20d48a481d90bde11b415d861311f10aee30988ef057623c41e886271095184e05880af23ba0e8ca55446d925a17bc23688350c261df4313885910ae232c1e788c690b324f41e7894a90af4c74429c241109b498c3b393e68efb4524492461393d624b2236c92d0bca20d42be846d03b2178c44883cf112611043138565003e02c42ca82870d0602cc03c80210bb60e7c3be86130c66101475f484b9f824dec4674835925a24642f58887125a24642f59489110617749d286098c4a18b445c8f7b116d0aee1e788ee83b3076415d860900ee007409a807503b9182649688430c12210c0ec811311ae21344a3892d0d0645244b986271096090441a484b908624b498e896f07a2212a15dc1d90576044c496883b025a472c46b906312a507660ec80af014a51ac111484d925a0f4c1e6896d0bd224da41dc0af014a088a0ecc83b125a0764304c96d0bd622720ecc83b229225cc496807500ee076443b88791c7a182458389629097178c49b483b9076230c425892d00ea01dc0ec8843109a169c49688990bca2562426c92d10c2179443e484b925a452403a807703b2210c341931d0482213442988610bde21b41e7886f0c4e212a429c07500ee38f443c8eb70c12048471f947d06ce4774479484d925a210c43f85a712b5212e8778874907701d403b81d9125a21cc421892d109620ec0908852907720ec496484b925a212c41dc83b11b9212e42588791c7a210c4968609109a214e4aa85eb113121363419028909724b44528f7b12f617ac45342bb8576230a41dc5eb110d1d464298eb48577489c496801d1076210c3a881c5025e21e415d884d07a60f3442c85e9109511b6453914911410aee3a88119125a00740e2812f244e21e471e80a500ea215c1098fb11c320aec236885b0c621bb43f5920b1ab9216e00f857d0b02097475c4857823248b4496484d925a215c426844110ba452442d487980f201d403b8ec11d623dfc0e68e428ea320ec913892d00ea01dc43c914907a648c40ec887f10de) (q (ReplayFast.packedGroup 6 0x493436d905b081617363308e2a877b08347188d3f019a389405e83bd1c360a6c7108e230caa38cc2e68e270b7e21522e6c1e305ca125c2e684fd1c5e081470b942300de317a2e6c97b1f250ef61068e31076f08d4a0c420d9a7e033471280bb016a02bc1068e3320f20ef414f8e1b1c4608d4701945f0b9a0d1c19d832b0b2a170c7138681081a0edc71782051c2e4944387919f0f1a1b748ff805709ce001c3f883ef1c56123ca1343bda0f208347198d3f019a38940f180bd017600e4465832b0d9e386c017897d050a01542ca85c90b9608a470f86d70db6479c71382dd249a1d049c884951c5238bc1de82050c02235c70b48cb9a7e03340f180bd245e386c01792ab00aa385c36b82050e0a38bc46584fd260b4b64713522f841a38cc69f80cd1c4a1734713840d076e017471786d7040a1c149288e16a0f334fc0668e2503c602ec71082d705423ec41959305245d3ec669f8e2505ae03347018e1b1f6241e2106cd3f019a38941068e17040a4e9e3598e2ea66b25ec41045cd8176172ca2c43b7819a078c20684fd092a550c3fa82e505ae38ac719865b1c41083698081e31a7e01bc1068e270b36125c20686c5266a0a7c11a8e1a841b083c09c819f041a01bc98080bd0c6634fc1db8027047a08d470d8405053e173441091e709264e9c71443b7a60234fc99a848d092638ac71483b7017a10548d1533581f201bc0f180bb0de54c0616f8e1e9a530cac14245f3808e076406082d105da0ba470f8e1d1c4201c4117930104ea033ca77873b0be61fbc20793351c56183c6948e28a7730b8c14c84a9093a128c7178e2b1c52103c068854513794ebe0118351273d21fe0fe820b1c3221fc717414380ca050c20d8e2682870194203920b1c3e38cc16f8071050208d41768023003e165424b814307e64ebc9cf8e14a75f1e248cf81611b4a38640f387910292034c06a94231c4238ac10184c12581050e011939f1c2a050c27e820b1c5d4ea670a84fd1c5e0a04176820b07454e9e30e83bc8287386c70a8e2d09fa38bc114801f0032030424f84a51c5638a40a18d3f1b1a482a0a1c3a9007e00bc95a86cb0f0a050c3604eb99c3e08d470d801f00324e9c2e5809d1d72389a9d3ce1f046a386c013801f0032224471384fd1c5e12b48c6820b257249f491680eca74b172c44853a185be38cc1698e21013a4ae29cfc20702bd4e3e0ec938f1c3d4e3616b82e527194e3e16982df271b388471980eb09424b0223bc32b007e1224068938f0dae1b6c90684771c2a09dc70e833f1c4a4e3470f4277881a0a642cf827688ef01249c786d70f064e7c258840d0bb60f7c1a2817d1c3a10f414c8476a71f102c068816120ba017482d8e210532386c70e82350d9e0d149c78e14a73f05842448d3f01a21654205803f0fe24ad41f9800d000e004471480570dae1b8438287110f4e25b470a84fd273238bc0a284a50f9e12ec233900d0a2e14ac2a88e170416069c1c48e24a73305840a38e2d03ce063c70c538f81a20764022816109120cac19f8347067638940f991ff01de229470f538d83e649329c0cda501c6482c0328f5301c64dfe90581911c59212e4258e2c82b70a14011815aa6df3ad414f8e1b1c460d14367536b808a0d3c34092ad021645542744427884e38c29a8c3a907dd4a3e9478e20a60307642cf859d1c4e4c0471952e585de38cc05f80bb0d664b929a7c373034d4d0e0f9803b065e4d0491d924b0e6a003c13d53418012002ca91531385da16d470e52f384f61c2ca6549559c2a0d44712409d80e2172c713803f0b7238c406180ad015202ac052809d1a7e039407092891c563864710848905a60acc14e895523e902762e58e270b7238c4061802f081a0a7c02c86d70dbe02743ad8e211d9b0b4c15982fa813b03ac715809d0912123471385cb1c6502760738e1901d638ac06180a90e0a1e0c017859500e24bcc7138ecd0fe20044989809d05ba0b7c7128e330b8617249918e1502ce13f40a38e2f065639aa991c35102be0de60848378a62700e441087cf1c2a07940f48e171c4a0d44a0552f3815a4b667ce8e2ca57303ac71592d10186038c69f80eb1c56039c70c92b91c3a02ac9798e2725b20a1a979c0e71c32038c69f80eb1c56030c05680a90fea13f4972c5511c5d4b6601380ad08094b462438489257738a467d8e26a57301c40b381e705b60a44ab088211dc60cac245848d1c4a38bc7358e32a56f05840b392b382ae3852940c2d305664afc94048cf89fa3b420b9c1f503e207ac70a8e171c3205cc4678d3ea55f38ac951c41d1c594a761058550a52f388c9098e1aa52b109471652938b3e4a3e32a8e30a513010407180c0a4f70dc40e281bca49b01c416e923aa46f05d4711523185b6387a916c4a10aa1264ea1884890916389c4c98e2ea44f0a4471183451c3947fe9568028a243388c877c3451c29432e0838158a0cb195471950178aaa38ba4aac1e703ca385470b89551b853f367168d8d26553ebe71684071b1a019a4b1c5551c31233e758803f1c42035c14d802f00b21b5c90688cf1c3a0b541158d5d04e638cc19584ad094e38bc714944f03ea07c44b18e14919f3ac471080d7053600bc02c86df0eb61b5c3c184851f5e16547e08e33095a129c7178e2900e6211427e8e151c5a05dc8658dc306a2385c71281ef119d) (ReplayFast.packedGroup 6 0x2d2e04d92ad00ae101c205840f1c4e38c42df840095fb07cc01d809b0002001c001802f028e386c387922528be1e342ca87f11c4e172c7198893891a0b9491d4037852a00da42ac1610449212e178881980220e8a3c8c2eb24b51b761ef86330cc2174a236c177248d0ef61438e1f04520b7c7b942b380e20acc8fa42c98f220fb20add1fd1aa1004600888931c4d050e1d79324816b38848328e308137034406a82c88023026c71580111c2a07ec70c8209202d004604d8e2b0912004470e81e31c5a02d470c80d5028613f4717820b040a389470b942305c20cbc0378c5f02c2059c69f84311a79050e04d8e2b016a38640a18e250416405a0a1c09b1c5602d470c848901aa1fd469f8e2d0022387405482e12686167c718843b08da388a05ac09b1c5612240088e1d1b4a07e40ff81fd1a7e385c7178e2501a213f440c409b813634fc4258e228137026c718842b016a0ff471340b5816a38941018e1700de082c71782071c2a2bf404d8e31002238740f1849509fa37541de40b5813638c41de80b51c2a07ec70c80cd0402385c03782091c5e026c71880111c3a0a540088e1d05c200f40f18653103e38cc4508752816b026c71880b510aa194c71940b58022387404d8e31016a0a541de40b58022387404d8e3103c63b8c06783bc8137004470e82990136033470c81fb03f207f470a8e171c4a0cbc0ad80b51d3e1c348cf800523fa1b740a1859520e1056e04d80cf1c42215432d8e328137026c0088e1d0532078c4498e270b3e10345a582e11c4a2bf40ad920100b92bf60fe82071c32059c70a4893817a4b6243fc29905c6224a04dc0111c3a0a6404d887f119738bc24a88cb1c4d21fe0088e1d03c6082410581ff1c2a21fc71248cb892238a4951919090ff364c70c47ed881e3632375c0d3019e0b263f68e1882b7078c103820304163854a1186eb1c5d050e02a805b01a21034715854d1c4d02d60fd81f91c2a483c70b4011802221fc69f4011828602ec008816102b6388a008c0b5028607ec70c80cd0072082471782071c4a00440f180bb00aa1b7c36d875b05920a1411a8e1f1c36359c9268e210932122c71983f18cb638aa164c541028502d60a180bb016a02bc0178e1b046a0a1c14286a1069e05548ff414390fe050a106cea11c49052e2df82868287052c7198e151a7e21540a1820c8297385400880a90176052c14283f11ac20cac71392191a7e059c70c81f903fe07f470b94231c5e38944658502829702a40a58d3f1d7238641648afc9d7338540a1c1431c590b2611a8e1b005e387c038823b0022078c70c81f903fa385c1c28e2506e60b7416486550cb638c4715840f01a23636245888e8593387c70d8e2105920acc52f48cb8e0e1c3c91a878d119608a411a8e1b1c3e0aac15882b323863882465c2871ac216542dc8e271c6212542068820841b38640fe8e2503fe38bc008820d07e21acc719420d9c3207f471281f91c2e004411d8e1f070a0dcc54b41439a7e00440668167028638cc1f882351c36387c01780550dae1b7c382875b119638941068d67251d232e0f182031d72508c0a441439a7e059c066801103c6235c0a188cb0002000c83c48cb82ce00440a180cd03c6232c02a800928c1232e42a80390022078c06681432556485470b82e504063892008c0a91b1a385446589590021232e054816111964b469058d3e9197363470a80bb10aa38cc71188cb068a380a6c6c0bb1b1a0cac43f8d3f002221540b380531c66386446581f903fe08d4a2c94231c5e35842ca8e270a0613f424a92278e1e1e341f94d8d815202ec14282351b1a05849058d3f10aa232c7194d8d8152052c008487f8152052a1dec6611c41052e9bf8e228023078c05d8d3f1b1a38c400894590516386c4658e1f06560a6c9138e3300e20b7c7108e151c460cfc33083bd1c56386496880d103f2508c62f40119b1a38c42dc8e3300223854103820910fd00466c68e310b7238cc2df8e27092e34fc91780111c5e082c0ff814aa45f0d9c711414b877a3862008ce2709fa38cc2ca81e30656052c387878d10420fd4028800d002241e69808c5e9b1b34fc0f180bb1b1a0a7c7178e1b1c46380ca2c8345067e0cec19583471c2a38941068e1903f2385ca11920f1ef6387c38383730e263a4c0d386b31c52145c2628e3287e302ec14385b91c6235847138285065616540f18e2d07e24cac69f840d1b1a38bc24a85411c2a13f44108f93a342052a6c6c209041607fc70a820d1c310fc671880bb050a054c70a83f109fa38bc10581ff1c32363410643f181760a140a98e151c620cac143859503c6052c387919f0f1a1b746c68d3f081a016c00383f09197386c14f829b251d2156716816110aa38c421785128b9b173471048559c4638b446b81610176232c70e88551c2a056e1a2815a91af125c24684931c4e38ac714841d2321232e14c82e303c6215470a81fb1c3203344498407081a103c71383fd1c5521fe71786b31c4921560b38e1903fa38940ff93a6904313f41f941438c660cac05480bb050a0a2c11a8e1f1c3601c416f882110fe050c69f48218656387c16f807101760a1411a8e1b051602a4711937f1a7e08344108e31092e16fc71343bd841a38c469f80cd1c4a078c05d8039077a0cac701828b1c36387c2df85b90536389c7198e21092e))) (q (ReplayFast.packedGroup 6 0x388c4b682ab009e38cc1778e1d007a387c05582eb1c420e148fb832b002205721c2c29512b234fa01ec2ab009e38cc1778e1d007a041c70b82f11c4a387c1b9822f05d638843758541017e01bc04e80ef004a1ccc39a92350e2648ec15781a7091e180424c41258556013c71982ef1c3a387c11782eb1c421bac1788e25017e041c70b810b021202742ca83bb0b5e389c718829720e21ce413a404f8a820aac0838e1700de042c084809d084e38841738e1f1c3a12f4399804f0b2a486c4ad8d3f053238c4092919d1c4d049670e803d092e1bc404d86dd1c55013e25e87330556109c71082e71c3a00f40838e1705d2389470f8373045e04241c2854100de02743a386f10b6a389c2d2812512b6388c69f80cd009e38640ba89a48b6b0aac05f8025080912f60838e170556109c71082e91c4a387c1b982e71c3a08bc2a080bf013a03bc01292350e260abc0d386010c1e126628b84651c51109e2138e1d093234fc0118109021612f471181071c2e0aac1768e251c3e0dcc0848385068a41944b68988897b0a847188e23068a0a242de900289330aac0558958884f0aac0558427052a36ac14b8d3f1c4e200471844278dd6150415580bf013a009425e8e2f093217cc69f82ff1c4e16d42ca859d084e0ffa2dac6eb1cca387a17fc5b505fe38aa3acc05d080e468a25ec4bd091a125c71588371c4d12f601e86eb0a820aac0838e1700de042c084809d004a1bdc3ad91fd097a38942f98d3f1b4a207c70c45f38a82041c70b806f013a0aac05f8025002217cc71385a524420cac4b945f3880a468c2ca8407258d12f605f80ab1c3e08bc4ac81251a7e12f47134541855602fc05581071c2e042c0848025002e0074008809f03e207940f78e2f1c3238948c68da51d120bb47198d3f1c42387414a84bd1c4e3574715846d1c5912f600885f31c62467420242ab8556389400883a30682388a155c1071c2e03bc1558759242212f425684a720f238ba25ec75924220aac6c981071c2e150470e810b0212007425e8595077616bc7138e310dea387c838c1ef013a03bc012822f06e6399490d81a7091e1ccc28b8e29246a119430082ae8deb004414b82991c424a2469f44bd8eb248441558d93020e385c0f785411c3a03bc01284bd20e2427471486f5231e387c28b934ea13b009415590711122389c6c981071c2e01bc04e81ef0a82387401e84bd0df21e641d4864f002218049b6844aa0e30aac6c981071c2e150470e8025021612f43ac921101de38bc83890799c523a4c1b98e1ea0e3385c37a853108c91bd601e86010dea387a25ec4bd1c5e12547cbc8911c4d1d661558d93020e385c0f785411c3a00f4037810b0212027405187590912121c7138e29077633ea3acc0250212042c15581071c2e07bc037809d0a82387401e8d930146007400b8011090a03047cb8e2f0eb238ac95480e51c424bac69f4f978916125471383bb255e53826c9c017003a0044061809b0182128471542ab802e00740088e330556030c04d80c11c56127c9d342ab9c660aac9d38747004a4cdc7138e231b2625b47cb4d938a8238742d2803d020e385c037809d03de1bdc8fe832b1aa2387a3a3c49709264aea155ce33002216546c986a102ba0aac71986b31c5e427425ec0110aa10aae0838e1703de150470e803d013a387c11783730e8e0aac1578e230562183c0bc8e291a7e12f473282911d4e386a6c9ce33020e385c0f785411c3a00f4037810b0212027407780250d0215cc70f822f06e61d1c157860f1c5212f40519211034e145c8c793a6897b009400b801d00221214246849708be38ac71384bd26511d1e037809d01de1d1c91a92110de2069c24b84930a2e389c8d58e288a8315046c95065802205840ae50179c5650c407580e51c32388469f8167081a41727d7c023050d39ce01293a49b27008c142409d9b260b4401182851b26027471982e50419359e7d7814c813b364c16880ef0046027425084ab095a129c7158e271c5e38a4739828d06563dcc6b38e1509fa140c7d7d1a11089359e0118d9305a239cc14683511ace38927b9c40b1f5e34fa739c09d0956389c2538e29075212b471784a11c56364c05080ef004a005c00e85950b7238c420483ef0f0a1c4c739837128e23a4c239810f1c2d39ce04e8595094e38a42568e2f0956389c6c982d101de004470f82dd1c4a0e94739832b1da33a9470a409d9b260b4400b801d004600440608e1f05ba3894143809d252d3ae614384738b8611ca74fc5531c5d364e9188e1c92c707d40f881eb1c2a385c70c8107002248dc0ac47ed804e101467d8891080212a47148e3300e63a7c70e8d931c3e0b7c11a8e1b1c5e026c71889631a7e0a7c01787ed03ea07dc70a93af1c49258e4b18e2e9d3f12a47178d931c6239e469f89639b4a258a73cc59d2771364e2118e2c8f43183c70f401980460044768848d01361654013803b0032364c70e85bf1c3e38c403882df0dee1f3c3e287a10c8218043078e290946117c2338e790975364e00c897b05c600ec246809b0452004491d873504f60cbc5ad8e248033007c00c81f503ce07cc7178e191c4a12a47444d8d85c613f42d292f29acf0b7470f4d6183e61b6c01d809b1a7900260f9803b0136059c57e8b4b0dae1b6c38281470012224c71988b91c4e122469ed24d1c3d) (q (ReplayFast.packedGroup 6 0x8c142828709c616cc71893810eba3882213c03d1c2a08cc71782ab013a03bc01184270de607cc71280230709154e256927c8a2312948894427846638bc0278e17002201cc4198e28877708cc71782ab009e385c01e8e15013a03bc00b801d00460044715938b093e386406081e701ca34fc0b3854b0a5638a403986f28557005c00e80110186026c060849f1c5508ce01182331c3a0eec1768d29046638741dd82ed007a38540fa84231c4e13f404e80ef055625ec92542ab80460aaa1ddc2331c3a008c71283bb084e1bac71082e705570aac281c595050d109e71284231c4e03bc01e8e150776140c91281f5007634f21ddc2331c3a0cac01192e5050908ce01e8e1504660cbc2888e24846708cc71084231c4e109c71985a5077600f470a81f509fa027407782ab2682492a288c2331c42108c71384271c6616941dd80112ab90eee2118e27007a385407782e91c3e389419783bb0a0511960b0872a884f25ec1198e2105d6364c01e8e1503ea108c71384fd013a03bc925832b065e212c71242ff82c24cac716425f8b4a36ac09242338dd625ec01e8e15013a07d471184231c4e13f4077922312d6492a092d39b15060fd2027c04f046638cc0928e1d007a38540f6806f0846389c04e80ef002e007400882eb1b26097c060928901ce03ac69f8e191c56059c2448dad18be38bc195873884bf08cc719803d1c2a07b403784231c4e00ec04e8485094e12b425086f91c5238bc715878d075213f47b983ec809f00f470a81251c3a097c1978e2506563884027881884bf388402781251c3a108c713803d1c2a005c00e801104be389417f848509121cc406094311a7e1fcc70c42ff9c421bac1198e33007a38540f6806f0846389c04e80ef0022492c27e8e2f054f12b42a8425f809e1bac0928e1d08ca108c713803d1c2a005c00e8011090a12240608e2b01ca50c469f825f1c31013e37582331c66049470e803d1c2a07b42118e2701de004405f82f11c4a387c1978373009e109c0d384950a2e3a7a119c1251c3a00f470a81ed0846389c04e85a5092e08cc2888e210dd60bfc1538d3f065e1dec7124511846602fc2118e27024a387401e8e1503da03bc00882e91c3e38941178373065e363440b8e2f0e661c4c9b681a68467108c71381251c3a169401e8e1501de005c00e801104661444061809b05560304715832f093e126c7128e2f1c524afc8c44511807a38540928e1d054e0cbc712823310310a9e2118e27092e00f470a81ed013a01bc01d86f90f1a1bdc8fe81251c3a16940778c5f244209ec6d580131c420fbc203805322fa34fa119c4231c4e125c0928e1d0b4a00f40cf8e1503da01bc01d809d01de005c00e80111a6a0cac18c8111099a0aac37b86f918be492c91091fd0f1a13f427f8dab04f638bc7108013045608cc95483ef0e7a38ac0298409054d0aae2118e27007a38540778017003a0044061809b018238ac24f849b1c5e3a94714412580460aac09286eb0e023882092c19f05561444011855305da0b9c70f8e251c420494213455385563eba288c4231c4e00f400b801d004600442428497092a38cc71782ef051a030418c811109ce4692155c02305560bb41c2cea105090aae1558e31070a026c37585cc870b38941558e310b6616e41c284231c4e38cc24b803d1c2a07b4037809d01de009400b801d0046317c0b08e2d0aa6388493984e322aa10bc28845539c4a0aac71885b91c6616cc1c284231c4e125c232ce1f084f00f470a806f03da03bc04e8c5f02c200ec3788713268a0dcc0e28c47044238621c2c4231c4e38cc24b803d1c2a07b4037803b013a03bc012802300220cac1c28e210dd60a1437880bf1c3e1c4c1b981a70a2e18742328e291d263a7a155c19f0846389c01e8e15002e007400885db084e0bbc6c982ab090a12240608e2b2862405c07580e51c321b5c7108d3f0e0a49440b3832b1f610aae01e8423033e176c21382ef1b26170c70a81ed00de389c01d809d01de009400b801d00460044051919f0556140c71784ad0aa6139c2718284884f1e7475785cf0cf60442211c5af1a7e108c2ca85f3007a385404e8025002e00743a38e1d065e3894213809703ea079c09e8e2f1c3212a47448e1f1c4208bc14a8275241a1b5c3ac4427807a38542f987471c3a0cbc71285af1a7e109c21185950656027400883a30ef70ba47108e1f0dd60a5473247478b5e34fc21384230be60cac01e8e150076008c2df9273050a38c47108e1f05da1bac1508e2503e6516c3ad8f568b5f4a540128ec0884f17cc195803d1c2a109c715848d091638cc71785af1c3a1ce61978e6b1c49109e0128485084d1c6601e8e15002e007400887188847009421184048e334cfc0758e2525820cbc70e44238be60cac01e8e15004a008c05f848509521274255828d1c5e38ac7198e1d03ea026c21184008e17059c70c4423880e4a5469f8e2d10fe108c71845f3804a38b42f986dd882e10022f9c5f3095238bc01e8e15090a07d424e8e2b013603bc04e84a31c5201cc7168c5f02c20fe428945f3804a468c2e5c4171c5916d642f8e308b5f12347398e32897b12f402c4541852a00dc25ec00504e512662e58664884f4a8c8d143bb8e1635421c2c2e70557008c694412586560a22027c7190ef60cbc97b403d804a013c71981251f2e) (ReplayFast.packedGroup 6 0x5574712449385b248ea159c4a705d64a220b9c2f51c6612b4717803f0136121411a8e1b1c3e0b4c15980bf0022108c0b944279c421bac25584a31c6638a414382351c36387c14e942e884707d40fb8954877b0ebc36e8e2c82971fb40a543bb9c7238b21c2c01105564b0217fc16722410aae6e980e71c3203ac71580099c460cac1a2833f068e0cec70a80091c49099e0ac8e1482fb05f40ac4233875e16da106c0cd1c320834716818f1c45083600880cd1c32030c112414d9a7e1bac710809b1c56030c05f82eb05ce38cc70e8e1f0b3a0a6490d873b0f1a0534713809d075238a423d8e2d02b710a4265414d9a7e033470c814d246e005c0088158829b033470c809b1c56004470a814d02c2491a0a6c6eb1c420b9c70e82e91c4a0cbc14c82eb1c66167470f921b241a1b5c39b919f013638ac04b81470006016c20383fc828b0b9c1c241258e8200441768e1f0c1e049471385bf29be386ca078e21050e007c3f687fd1c5504961768387075200fc3bf87830e82124c039881b0c1e0494375940f0f9e386ca2c91f10b2a0d441fa8e1503da53d2092c4930c1e1e4c71081250b2a1902092c2ed0e8251646e983bd1c360d441588e1525720c1204ec40d2819014e0f5944e809f00f4465404b81d61e4201ec011090a154200bc4231c4e013c70b8017092a123c7178e7f1c51005e0278e17007a385404e80ef002e007400882331c5e012c02981251c6625ec25680c1028a38aca1892df01ca38647108d3f02ce1c8a0a2c14d028a38620a6c14d00a60494719897b046638bc155804b041a38742118e27007a385401d809d002e00746d28a6b1d6234fc710931702b61e2c3c691fd0dc2150409e805c82b7108c713820d1c3a3ac400e8017024a38cc1198e2f14d638840a68da51a7e240c2ca803d1c2a027401d804b00a60aac4bd9317095a013c70b8025108a0fb471480130a56260c22e414d824a38cc1068e1d046638bc00b801d028a38646d28a6b1a7e0a54710414580a625ec1198e2f0556012c2118e27007a385404e80ef03ce1fd491182ff1a7d04961198e2f00a60aac025804f1c2e108c713803d1c2a02740778017003a00440928e2125be38ac0a28e1903ce1fd469f928901c612949058e2902c201cc911414580a608cc7178017009e385c0928e2125be38ac025820d1c3a02742118e270b4a0074a208eb1094a3a2c714878b0f8a1e8432041258846389c1068e1d0b4a08cc71780530556012c01e8e15013a005c00e8dab024a079c70c8da5271634fc6ae8e2a80a7012c1068e1d0846389c01e8e15013a014c0a681451c6616949a18e2505d2388470f8dab2626486c715873b0f1a5154a13414d817e012c1068e1d046638bc2118e27007a3854077809701361bac7158e210e320bac0a68e331c3e1c342d2815a828b012c1068e1d007a385404e80ef05e2389470f81f3065e4b4a029c04b041a38741198e2f009e385c01e8e15013a03bc2958e2900e6014c0a28e3305e238940f992bc828b013c70b82331c5e14ac71485170096083470e84231c4e16943d092c880a702fc02582331c5e00f470a80ef012e026c3758e2b1c421c64175814d1c66387c38387950775012e1068e1d046638bc2118e270022012c04d86eb055638ac71080bf0e320bac2a58e331c3e16946a88ff50775012e2118e27007a38541068e1d046638bc0278e1701de005c00e804b03ce051470c8da50aa634fc2888e331c5216941d48053271638ac6ae87f11c421e24a20919f2a724e647114053817e49f2025c20d1c3a108c713804b1c4a014c17482f11c42387c7198071045e16946d594ee80a7014c195804b10323892029c04b1c4a108c7138e2d041a38741198e2f002e007400884270a0638cc4bd84ad245a154c8c6805325263f34076404b8846389c01e8e151c5a083470e82331c5e00ec04e80ef065e109c2818e3312f612b491d86f118be1b6c39a816100a6167c1f483eb1c62012c25e85ae809705841068e1d007a385401d80ef04ce1b04025932b1a7d014e01e8e15013a03bc62f8161007648ec39a9239041a38742118e27003a488413d86f5002638c41f780530b5f46b469f4503884e083470e82331c5e013c70b84231c4e00f470a803b013a03bc00b85a50a0648ec62f922124721cd40b08dab04f6388400992df07de38ac20591af1a7d140e1198e2f009e385c00b801d002201cc71484a50a5646940604427846638bc0278e17002202fc21380731b5e38a2213c4271c4202ac1068e1d007a385401d809d01de48ec62f873502c2387c8fb829525a1109e1068e1d0846389c01e8e15007602741758e331c3e169403891f91aa108361198e2f041a387c1778e3300e202741738e210dd600f470a803b05da38940f986f90f320eec05f80110a950eee0278e170846389c28b852b103638a2106c2331c5e004410682a71c65083621383bb0846389c01e8e1501de008c2d78d3f08163ebc2ca83f30f12467c142832b297a0832213c3bb046638bc0278e170846389c01e8e15013a008c213813f0b9a38cc2d78d3f02ce38642888e290a061b2a2e6c04f1c2e043c08680231d71109e1dd82331c5e0aac0278e17021e043401e8e15013a03bc01184271a7e369470c81e70b5e38cc239897b051a0cac62f45af809e385c08784231c4e00f40128017003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c0ac832b02c238fa12fc5a50b3e2904719420d824a38ac00c804b1c3a0b547e68d3f052a1bac106859504be38cc52084ab02af12540ab425f8032012c70e8e15024a38ac16a86eb0022125c12f84fd1c85083670a80190096387416a8fcd1a7e0a543758039041a38cc2d2849704be247491992210f9e00140a09104841b04947158019009638747e68d3f052a29042cf840d123a240c4128157807a38ba0a5c0390f9e48ec44793170dae1cd4002805d028209ca092c04b1c3a3f3469f8019052a0b5424486eb08161afc2cf8e311aba1944719404b80321bac7e68d3f024a0bbc7198e1f009638ac1068e2708161d740ab814b1c61083609280bf10be049417780190096295a0b9c3bb1c5d053601483c504b9012e09280191f9a34fc0a6804b054238c421a8e2c80970b441778e331c3e0bb47128173080e02fc3758fcd1a7e004410682770dae1d4c02e881f02c2012a13bc0710dd63f3469f803900221d043bf87cf03ee07bc1c78e2f1c2e153c1578e7f0a2e004c40e8e28841b0bbc7198497082a389a0abc02f0536016436f875b1d9905360928e1f05de38cc00c86eb1f9a34fc0a68e310542055c70d92a502e718043078e3c82af05347188045002e08d48f6823500323f3469f82a1024a387c1778e330162011400b8e290c1e00a41d783b51c4e188c2068ac2829b0494177814d1c5235241d8847b295a0f5a0a6c1251c3e0bbc71980190dd60edc17e8e1a82970edc70d4125808a00643758fcd1a7e00e4008814b1c5648a47148073029a389c092848f07520a8414d8e311482386c7118e3328b2484c701834506760d1c16c85950b66389470a868103e648ec91c83ef080e362c716414d829638ac0228011093a030401081d91c6216fc20f9362824b052c7158045002210fc0928e2f093e030470f81d9148238cc30781d91482187c4534125829638ac00c8fcd1a7e005c0088125081a29047168e33029a108c0f581f51c3238540bb8156829b0b641d4848f00e61bac7e68d3f0072005c008923b2472053440985b707e9053616c86eb1f9a34fc01c93970dae005c008859528b2386c7f68161248e386417f92b6824b123c039814b1c56011400c86eb1f9a34fc0a68e31148238cc16c81250d8a223c2ca802f28b2386a092cfcd1a7e005c008842303ee07d47128e15024a055c36b816100b9053600c8fcd1a7e00440ec80c1094238cc2cd82d912c6485a0a5c04500320bd47e68d3f0022052c71881d90542103c060814d084e389c3ae8e3302e612b4253828d1c5e38a41958423224213f46b3884500061e34370805a829b38c400c84b105ea053424c8e26829b16547e68d3f081e006437580110eba38cc25684a71c5e38a495a878d0dc2155482e88551c31052e00c8fcd1a7e00440a58e27091205342ca85b90b7a16cc71982d9041a09dc14d8e1b1c461c9c9098e03068a1904712833b1c2a1804359868103e638bc3658e29094a149c95842778dd63f3469f805b000e00bc3f88e1b0f16164411a875b25aa096a106cfcd1a7e1b5c3c183a6829b052c713801905ea3f3469f801128b2386c017829b00b61b7c3ad8fc1050e05cca5d414b8b7e052a05bc60f0e95006600c8e20813b1b3c166409b8012386202dc40b1d69006600c865f1c61010e148822b005e3ad412a872f0dbd00667e68d3f002e00440ec80190b2a16bc0218e1d070a517c13b8e1b005e0ef4713859b081a38cc02c84a7095a1b5c7148e2f0f06211471184fd21de233a021c01903b200442ce859f1c66389c17592fe80333f3469f8019008a387414c88a31f9a34fc00c80451c3a0a6402d809b008638547e68d3f0022140c41e409b8d42011c02285db1b46010c1af85d31c4e3f3469f847707e1016e00c805b016e206202dcfcd1a7e011470e8299008e389c021820d1c2a176c00b80111c4a35e417081f309563b8c2448161256e38ac025d2471c3100660ec8fcd1a7e005c00c8299053e387470d8e230d9e08d41a3833b23fd00660258e3303b2176c7e6801107fe006470e85d30aa6030470f814d05d201c490d8e250e6a38b471c88d71dae38ba00cc3ff009638cc0ec85db1f9a34fc00892c1090a00647138eaf013638ac24d849f271e38a4717805b0d9e386c10683f280b73f3469f83a9013a1e343708073081a076400886a1084612f4362805b019a05843958e188137076400b809b07e6386c36782350d4247fa00cc2e703b2005c00887fd07f638ac8cd828100310ffe0ec8fcd1a7e0ffc70e838528be386c13b83f3077a389a2e6d1e7050d0fce7e68d3f081a00bc242801700224e4402c8e290dae12943c18e2f07e620842dbd121119d0ffe0258e3303b23f3469f801105c6154c060814d07fe389c24b84aa87ff38b41d7841707fd154e1718fcd1a7e121413b84ab1cf2389a255c40d0d7d09de7e6820d1a7d012e0ec8fcd1a7e004402582eb1c56030404d84850956129c2568e271c5238bc95a80730f1648e48fe85530b5e4e440178e1b28be09dc70e45af9f9a34fc14c829f1c3a517c70d4553802207640258e2b1f9a34fc2538e290956389c95a878d0dc21e2c8fe923900e612b47178485081e026c17582771c3a172425e936f00ae38540b085038e561c2a25ecfcd1a7e005c001802f1c361b3c11a91ff06560d3c76842779f9a34fc0088ed704ee) (q (ReplayFast.packedGroup 6 0x41f2133cda10aaa383a12fd4fd20e508b6323933c841b436c84983731f3105ce29f8d1482af41ec30e414b808a00da0a2d0491fb9050e090813faa1213c209ec4d51be904966cf89b8816b1d8c6a040a786ea497c15687170349027e1e7806281374f1467a827d298d016e1a183a280b300a4027c57b009b115c310404b8d0e41ba01ec67d0cea0d6a00cc2f12885005e0b0813705e500460698492801f26841c589a28017122c065846b0a36069438d92110f321ba42228007010100260668de8800b11449c1400388fe024a000c001065648ba000c0010006002c70e8001024a385400c80051c4a387c9d08e1b046a0512002c01901d638ac0058e1d0012049470a8fcd1a7e001470c8167000202840618afd1ac20152005d231000100260008019015a02ac05280091c3a0b5417186f5016900260028e190002028400c80a51f9a34fc008800b1c4a0b5c9c68e211c56002401e400b8002028400540058002006407380039c420b4c70f4001803200044c980011f9a000c00c804f01d9000e000801901d638ac0ab8e27091605ca000c001000a3874001800b9d42049470a8019018602ac7e68d3f050a0a2c8f88e1b05360a7c7108e3101d6039c2df8e2b1c32389c9d487f48007001470e800100060584711833f06c9000e001809b0dbe1d6c00080051c3a25ec0058e21001e0d2c1a980171c36387c00c80c31d99005e00c80a7014a005c01b400f8032000c04d86d70e8200040028e1d12f6002c71080ab0022387c94b822d2501000e0028e1d12f6049470a801901863f3469f8039242a000c0178c5f1c360cac02c4005801e012c02686d7000a1cec39a91fd0f1a25ec7e68d3f0032049470a81671c3250c471680c3007248eca64813f1c5e38e4713840b262a016a002c00f0032049470a8fcd1a7e012c0b38e192862013436b80051aa6388a002cfcd1a7e006405380a5002e08a4002802900b60ebc713404d9f9a34fc025800f0032030c01c920d12f61f3c09e81428097012c710800f0002049470a80191f9a34fc4bd804d03ea079c7178e192862026c36b920d013e389c6ae8e331cd60cac0a1d1f71c3d027e00c800f015a029c0528017075e00a4114825f04e9026e00c81251c2a079c70c943103ea38bc0618fcd1a7e017475883bb1c4d01360258e21001e049470a8019018602b47e68d3f00721f3c91d92151baa1b5c39a800500ba09d420383e90b2a100c713404b801e25ec005c1251c2a00640738e1903ce03ac71580c3015a3f3469f80390f9e1b5c005805c801f049470a8019018602b405580a51f9a34fc01c82950dea388471880eb01ce38ac70c816703ce25ec3e7923b0dae48e400780070006317c13587f10286389a007c019018602b47e68d3f00ae002e20593048003049470a8019018602b47e68d3f007238940f9800f1c4203ac0738e2b1c32059c0008e1d065e3b8c14c800b1c6100060928e151f9a34fc00c800f1c42039c70c80011c4a1b3c70d9335007b3f3469f86cf1c3600bc00c82ab024a38540738e1902ce03ac71581f3018600e414f92731c6208ec70f85bd249a1b6c5a5400f80023f3469f803d05360a540078e1b046a387201ec01901863f3469f8039024a385471281f312f648ec39a92250f9e1c8436b80ad007a38741978ee3244215040258595009a016c9868e26807b00047e68d3f007a00bc70d8059846a00640558284807b00040928e151c4a07cc7e68d3f00720064061897b0f9e1b5c05580170022485495b8e192862380c01e8e1a801f00640558fcd1a7e0a541428e1c800338940008e1d12f6003a01ecfcd1a7e0a6c00c80c3015a01647bf803c801f0cac0928e1503e600640618fcd1a7e00e43e7923b0e424894007804b824a38540f9801901863f3469f8039002e0044715943101d638647109251188e385c93d88f2801f049470a81f31f9a34fc01c801901861f3c36b80ad014e029400b84b1001e38840768e2306760d1c01b8e1b005e0a6c7bf888f007b389c20785b4806f08d48ff400f80323f3469f80e70135000619581251c2a38940f98019018602b47e68d3f007200047718299052a38c471080eb1c56002e4bd87cf2476317c36b87350006003c02b827b081616549ac8e2680030cac0928e151c4a07cc00c80c3015a3f3469f8e2d02ce3864a1880e71c420a547ce8e270816052c000800b26b600da00cc09f1c4e00f400c84a912c638ba00cc03d0022099c70a81e71c32215404f8e271f9a34fc00c804b1c3a0a5470f82d50dd6083436b86df241a1d6c90d82fb0eaa16541588e1b23d21012133c09f1c4e00640258e1d05aa3f3469f8295002e00440af81590656058410686d7241a09e412fc5952619083604f8e271f9a34fc00c804b1c3a0a54375805d080e4c7a01ec09f1c4e0ebc04f8e27041a468c106803d013e389c7e68d3f0032012c70e82950dd6128c7148073080216546a3420d813e172c713403d9c5a027c71380470022235c719803d1c5e122c2488e2b1c521074914864b27e1049600b801104bd027e00b8011024a027c106825f92de056209ec32b002e00440b0813d256504fe0b08017002204fc1334125824a38ac12f8e2d002e004472b8e1904e638540fa8e2f04ef127c93e427382ee056212fc04b1c3a0494715825f00320b547e68d3f052a1bac00b8011041a) (ReplayFast.packedGroup 6 0xe2c502411b9002291408d8119178920064e289850242267a3fecb8324be2dd23f7cec702c63ca23acc30b049e1d623e5c31929451eee63c8b910b4e287a3b2c5a717d91be65ce8a1b02423142362c2e105ba40da320c36f0a81188e0a18a2c8c1751dc193437394a6048468741a782124e7a07ed135227a3a5c704846b1139011e33e85092322453407e823704760c5c18d8623008e19f433c840122d24c742ed9191234612a49d883df06e61a440d386a51006182c60a8be516f61f54548460b984e457c1d5c38b24c90e961c591d086e746448d184a9276222cc1d2837307550e96689847d1a2d0dce23e8c94834f1a4426a853b0d4a53fc28040478a1246448a68401234612a407e83170cfa19e411d9169046e188c98e81a71a0e32b433e914d2322188c8d184a926520c1c1ef8047074a02cc1b941a78bb619f431193b1182e34ac6938bd70eca2b9a07ec5092322100483f80fd0a12069a1d5c4010b2a468c05680b3229a4ca402383ab198625944b3853d10021b121d5d191234612a49d884010b2a121418383df09aa1a44341853b0a021edc3dd87b90f7e1fe441587cb22a64a1c4b883ab12d2155c0f280d523be1fcc17287970c8212d43f7893f0df10dce9d883732a7e0f4c68f9471115e1a143128c59182622cc8ed41a7a34612a4059914d060e0f7c02381a707a622bc683860b195a326c1d2c8b30749182e305868d0d52200c3da8c990c23135429d85008c17182c64a88b30c4a11f42f488168c17341c34883a589aa14ec28087b70f7e1fe48a9860b0c22428a0d3d191234612a49d880ad016610048a6932907be011c0d388130ffa206465783a519ce17a440dc6252965206629e8627088244c425a8817a6f62e92409c401234602b4059914d26520f7c02387fd198633a429e84b521be20062f483a51a391ff634884d50a76361a0d3c37309aa14ec0d38cfd19ae278434b8fb886e72d946628ceb2a7e47920d3c53b0d2e321426a8bdb10c903f607e80470a12468c059919109524ec40568401229a4ca40d38cc119961a4483f8cc9074a331c1b985db14aa2af41278ba686e741fc6648ccb157a17ac1b943a58cfa19e41e9931d00c617dc04885d10cca22bc04e925486e7213c89c860f2141069e2849191265245348d184a901fa02b43fe81a72286213c20780651c21069e2849191234612a49d88047016604a407e840102c241fc3fe868d090a02f41ef880107a651c44578029074a508407781091e2a204caad86a505ca202c3c78411082612e40d38f8b1f4e3c64038860f18be0e2c62e41a7807201bc3788713034e205c1b98edc902f17648e248138bd2316c6898f03182920069d893bb101a1f344f08c7c8ffb4ec465140fd808e14248d180b3232212a49d88401229a0f7c3fe87332a7e03f42f7853f15b503f6a9f873301fa1ccc29f84b519c90e9605e80bf016651c445783a4825304a401447fda76214241e99383115e1ccc965853f181e3464689869913ed1fde31593de8b8f03a42e345b58d2a16d21fdc1e507f51fd624a88208fe71a5c9a547ed88a645c23eac5eb21851f160ff82248f43008c65b473b8cf61cea3c9c29528991e46247954a8e6b107439a471b881e1c6a159c079056511b60fd846c84e707ec139478b818a3f423bdc02b201d0ba617494ea8bb3071c2ec477381be43da3aec04123a519ce34386728eb70c6458a47598c4a4fd23aac68919dd1d1e3158f2e8b531a442d442658d1e099239ec0d3188d1cee2728b3a8e730c5c5aa46ab8c021aaa39bc5e915d11cd624e92988e6714fc66043fda3220ff4241473181b60242397c41526411b2606d86c88e4f07b4816472385120a1c19582d118bd1c8615a902e8e3b0ec423f83d68e3700bc14f8eb48e3314ac8c747178cee3622386c4c10c920fe49fe42ab8cea19f4155412b825621ea145c2ed05151c2e34187e90d4e1f4c33394b08def2b5c2f58d0c8deb108c16746f387a2018a375c53f23b51ba6936915c8dbf017c04380ec8dbb4c3421e44d387160c4426946cb89be3c4a362d26b101a1f34aad884f05ca437c1df855912f21ad235fc281047d19b660e86a48be7068445a45cb89a22144290811329e5171e25080188b7f15843158e628b7b1f14320428d851a0df22dcc12109e116de3128bc28b6b159431a85aa8b6707ac0f4955a863f042418f45af8c5e1f9a2c2c07124a5154e75381348a830d741af82ed0b99140e1ce90d6897b3efc79881671b610a36176828c89571354234851f239246d224cc24f08ed124e18887f888ef1a243fb86af0faa1d9c21ad10b0b09109e2af86672926187201ec03d0ba1108e1658260883f4bb431043ff89121fd21fdc1690b8d0fce18c831729450fc608c811d14410efe259854321bd0ef62dc897c87771a6c33685ac86ef209c3b887bf0e3a0dda1dcd0bd07b10ede1dc91a2876b008c0138a4b07b10e9e43883a7023604844ce43a7938604645e043858bfa367a1bac5fd0b250d9614d877285ff4584a0988da85fb38041be42f5820206fa155c3b9080109ee31082cd094e535a13cc3bf08c509d6185924484cf099c84090350522384a133c85d1b820a7c804425f84be099c42d82750aaa542a13ad007053236a2133c859053e0a4c6de85551b71097e12f8fbb20621554815425f84be099c1488fc70aaa))) (q (ReplayFast.packedGroup 6 0x3ee07d8f54930b13dc09949838c4e52ca4bed5370cf64f224b3c383070219f418a820b254e1872463c8c712ce34bc2f68cd492cf179c2f08cd0918f2b1457685df15e1175633e86790cfe1754a668eae914b15c411a859290fb0c2c3b092630ff209042af8592903311ac3f54009a1fe439c24a90e71fc243d47ac80091bcd1fd62d38c8a8f971f2c0e581c91d851f2e00081c71cb11ebe03b8f9e8e473fdc74a93871e11182e74181cd1fc1156e7ba8ffd1d364e1c78843478ab60f6212cc5b90242182a001c235000645f412c8bbf05950bbe1a7804526d50b260fa84fd1f261fd2006c87d001a0b220c5c527094a3da20a4d227029105fe68f93f71a1d053606a8892814303c4050409989fa359a030c6850d0e343a022c6810083139c2728028806f1ebc3d14003800646bc97a82cb24a9000e2199177046a000c380907b0cc9000e02284330006076421882350082018496d83c5079e528c4578099128a049c0a686c9006d053609382830d4205341ae818b03b50536909819703fa4d4a04cc2350866018420d809904b219641654099846a351412e4061846a0a1417786cf08661c8a022c433000607648bb82350082261412e8151294500de11a825d032e163c3e594a3068e043c3404003a2ee000c01b8f6d22ee25f487a4037846a09741e883c5046a206483d8595013205fc203841b006e000c0a68489008a01dc03a80611d523d9c7a58f411e3638ec9a880d700620ad40e58d710f09018600e82ef1c0608d483d859524ba417c4be834f08e613a428b9093114a3f5485f90b301aa0b7403048a581ae0b4c878806180ea01ac03b8489007e4d443c292390f2a48ec3c8846b1d0a07bc7244045878a20641778e03046a41ec2e1809902fe106c001814d00821f2ca518995078a41ec2e1859505de122401f84071ece3d2c7a0804500c201cc9a880d705a63c6c91c923b03c6496484a481981321c8e8bb866482ff08d40bf8723050a02fc12e870f87621c3a391c3b1046a260c14380bf04ba1c3e1e78357a95a117a0bfc3b1008208d48f6807905de380c4578967079e4b6a04cc2350082517c36782e704ba260c1e283cf0132000c0bf86cf006e08d412e92550562517c4c185c3058a101c020835724ba3aa471d8f6700c200c478d81cb118d0d5e2038ec71cba3fcc03080311f0a231a0bfc6cf235e517c4c18431000619242aa8f71228e054c2a8414d9ec625f487340038862000c7fd818b21f502860f988a4813301e4253845d0f960112030c3c500ee528c08784e28007101c20d84310132000c195820f027200dc11a80a128b216544c18061235e058412e8197078a0f3c90986492066117c78780d503ce03c40a6406180c249520a6c809234205fa030c407083610c404c8003014251642ca832b01aa079c1078139006e01040a6920b02c2065c9098f0f01e22024387878d00c205fe0bf909b2212446c24388a482ff12244cf414d81b20b2a050c407083610c404c8003065603540f3820f027200dc02080ab05da482c787816100c203c489b9129213e444424788a4800703540f3803b046a1b3c14291f11b4e02ac16882ef0b2a431c894909f2222452c24480711126487491c82b1056a267c0018e98813310c48bb913e80c308d48f6831904ba065c2c783cf068e259c34094ad09ce4f1a01bc43122ee262404c801d004a0414050803700c2061487a4061820a0c6411a920b01560184a2c40a1846a01040b0920b21f602ac12e9459068e206201bc09902fe00dc4c48431083644a407781e701aa040418c823509120d5c7c687228133010411a91ed006e26241958431083645dc2038993241605840a68077016251642ca8099224644cc24789a281330264035807724160584987803713120cac0bf8431083603544ce90e6813302c4a2c8595015e01d403b920b02c200dc4c4832b02fe10c420d9177080e02844d1912301320ac492a49a3933e1e248cf920f1f55267e9a891368133026484d8e8f22363e9416e846b039244249668084933b079c2448c5f01f23eaa4c9c235008202940a64357820a0186860825c806f2624020899300c203fc1a78357014a00da4c9c989086208d40208f59132609749879459068e0cec2b580a52a7600da4c9c0ab00c23dc24c4d177046a2616367828505de19920bfc17f08623fea4c1d2db083635124bec179068a39d240cc55b0ad620624bdcfff1fde16947e34973820a04d227ac4f5231525c631084a70c3925be05680a90aa125b620b93f092d715ec30e4045808a00a4143828509ce43024b3c4a720f65354273847292cb06ec4b1c4e70221256e205890292b30a6420789bc92ab006c9d8491d83d607d479448f3a206242482b48db873a51c41c1489b915e226a02ac02d019a05a402a48d780e20b4c91d48cf80e201b473748cb8bfa205a453c6790cfa1742451c6cd0905223e4478cf70c5e2daa447c62d0c562d3a438c24124c5160e2ef85610b05217e34a853d0d712176a3b885090b72e5c4fa81a1170521663428ae490ab1a4c77e484b8cd63a8a41ec0e100c920964128bab0bde2a02385c5e90c561c2a41bc5f90ab520ce51885e513a520962f295569043461c0ca44998c56126240fc81f0bd617bc638481fa1722aba40eca1d0bde274240cd53b23a5205e53e94a29027164497c4801941a) (q (ReplayFast.packedGroup 6 0x1eac258847b0a6a13c467f91b88a83076401e83c9115e00548f583d30a16018c2ed85410b1e154c0a88153005204d412b88a513a645dc032883d24ae45f433294d9009a41a43a8881c93a7142c0ec85db033a2e0c8e1813110da20c455d8ab913a63edc53b455383b222bc2a0835f07a6176c2a98f3b14fa33cc0cd806501b245f41654cf397060a1c1ac838329d515060ec85db0b26292c33d867502a215021afc199107a065a04cc35f01320d724e3c2a90263131c25f80c0813322947034015807a07642ed86a10ad6335c01e8063263a271c00a85130d420cac2ed93eb07aa4f5c8d98067075e04c4a7c8d45218218cc19d834f21c643b46f18eef1eaa09b42068098802b15ac35081d90bb6005466bc3cb22d20a0469a40158ad61a840ec85db22ca0f549eb850b075e53e400190c1230e005419d8198938f00f498e856b0d42018c0ec85db07a60f242859169115e0a04001804500521524a9d90c126d6043c66b8221138e3fe47868fa910ae071c2f78a1c99af1a8401e83d30a164c742ed856b079245a400181d9050200a4a9d80631b96335c677c0ad017a088a66bc03d263a0f240ec86a10bb615ac8b48281115e0f4c2858003008a468c6a2863319ae20c4399826c99af00f42ed83c92346195c6a24ccf8c4e1104a014ccd92de228a657c62b0fcd2f0e020853695b718b43f44ac98c4e527201ec03d157f291465285e5155d096e013825a948b17742f58ab0911b17742f5862b15951bde37b8b0711191bde58386f6911b2b742f28d1a8e6f33cc2f28ac88def177444645c58e6e291439b8bc3157d0a7e6ed829f2029128e7f38ada84f3137c340403d903e1bdc01e8279195e128a2e1c3871175128e28486a103b2176c66789bd094509e640f86f7007a07642ed8279199a054c2e28d7707860a042e18d34999b207c37b803d04f2195c324864b0a1207642ed80c100be10f445c85db199a33ba2e2c3f7117222bc8624279903e1bdc01e85090d4207642ed82791a29128e2e783f71a6909e62e28ccf0b9d00f6689803d04f20e1c29c882284f30dbc01e86a10bb634f475785cf06ba19ec6e18209216e152201ec81f06de1bdc35085db007a02fc05e84c107f2128c6948eaf00360e841ae8dc311520f3413c403d807a15d61c38155904614fc677403d903e1bdc346836f0d421a0c0ec85db007a0a0468f86651a7a3abc2e7835d0ae615d435483cd100a335c5728155005134f60ec881f0dee176c1b7803d0b8b0a041fb85c51a6b2a0c2714d1f8bb60dbc37b86a1096234d4757835d1b8622a468f4d35903e0dbc20e9278807b1a8401e4d2f8982132406047f58fea289a695d2dd104d3466689866499cb1a34354880519ca1eac8da8cee99cb1a0c67287e68def3dec34686a9100a1eac67791b50dee3c2c6454d138c66346213cc64907f234a413c85ce95b72b6c6894d298c920fe425746df962a030457286de9a3f1a3468f8d278a7e46e268fccd52372290c56dc5eb15b5346659e8cee82f30d6c0bc83629a2f21ec2e84d158bb61a840ec85d1114e0d8c0a8887a995f0e1c6574cfd85c225624e3d18b1ad6271a67bc39707320302677caab0bd63252667c57719dd32c62a48551040a14d252accb114aa333a677c67b0aea04a427c437984120de2674c0410a5d33969e186f6996329543138cb099af2d343f34cd58d1a14f48dc4cd18c920fe42e94ccda776200c3da915f0d1a2c043f9853f070e18cc45385d307be431409c8506999712741db4cc9909a3092663c67b0ba1331614081c2998706c44b14cc189be1ce41e683c30052138c2b987a0996f0e1c5804caf8c6622ea62ecb0119290dde1c5892f0a7a06841bb4c4789a253dc9334c1d98ee305e5f28c168e6714f43994c17960231b2609c08d03b91dbe1c5915f0ede474429c8fc5033e22a2607c1211df92f965f4838b183d128e32694db09464e0a5edd06906c52f161259260974b2c1c5d24bc38bca3332097d085025d2f067a68ddb21b2435477490d1005a519a5c1c0ab22fd2dee1d48f8e94c73c9c73842ef857a298a04cc1f501e2026200ac01505dd1ebe00a87ae808b00540224041802a01025b5c01523a504a600a812891970054465489b802a226a46dc01511b5205e00a88168257005409545c7802a171a20fc015083d0fce00a83f2876b00541da487b802a21ea116c01504592d9600a922896ab00548ff4019802a00625a7c01522cd138e00a84e2969700548b14b3b802a4eda498c01512611f8e00a87e2962b0054854416f802a05ba587c01523d92bf600a9564915f00544574af1802a51c2525c0151495293e00a8a4e95db0054a514ae9802a5102573c0151d112b9600a92c495af00549ca4abd802a4e2a548c0152319030600a80c0805300540144a83802a4552540c01522b129ae4e2861c94af048405c4a558c56189465a4a538c5a18945a04a458bd617745604a418fee3e22518c56d0099286e00a93d30376115c20f4a0d9e8a18823bbc77719e927a633f8cf492770054020893b0051016600a83d727a606ec02c49c5802a4bb24e1c08d059926f61408b0e86f30de40ac49b9848223824d2c62b0fd1268e6ca8de50aaa37824cfc31104d20e24199499d90c2073443749958a2e1172481c48f120521561848854932702341674097812e015a4c4c4cf13d1) (ReplayFast.packedGroup 6 0x297c459931d04820f4c51c8a0114be0f4c03185ef002a1a0c54641b5836a221a546ca5d139a2ea45464a399472527253dd1bb260e4ff2500c0150bd228043498ca7122a5272500cb0d1402306a52fc81f263a0904547801514f64eec2f788050ec2297a547c81f263a090454785ef0d1a4eec65d88050ce21d841918b8e951f1a349dd8cbb100a19c43b0832314e929ee53d88e1151d2ade61a86b695632ac43388ab8956327ac9dd954923c5297e5fe89fd174528e647091e292c71d846a0495d8ad607642ed8cd68673163c19c48fb8d221a3c5e5435d82160d723cecb1503c11e062b594f9075e45a20bcc1791d761b722dcc3cb0b711b5636a87f28ea305440938cc28e032bbc5658ae31a9e2b522a0c541050d190619d834f033116e62b58d348adf142c0cc455d956e13a62f28cb283831f9c8c1862912b9061620684091ad1026614c8780807b07645764015802a00f41e8818501322ac401e8015079e07042b688890d1a1aa440287ab0ec2090430e863313d62cf456884ed0ce2347a0e0c18504820264558803d002a0f3c0ec83f30382232c01287a128fe157434684e88abb53149bc826c89d31aa440287ab0ec22134191867109da15bc51c41c18d1a11d4a4e91e3109a163452f85e5163d061604c8ab1007a00541e785db03b20fcc2c98d9f07a20f1433d867503821e842a481850c820dbc28780ff1dde3e6c87c4185807a005455880990bb60f4434683cf0382164c2b886750cf607641f98151024e04440d481af09d2061405f828707420d8a0c2c1d90bb615743328ae50309157683d92fb06c513a6354880d0f9a12c4214842d0aba303204cc015007a0f4404c8ab10a1e1d420e0c1d910822bb204cc015007a0f4404c41859f421c041b14099807a2ac404c868d0d52200c8af824104b22b443f98633295a233204cc099017a02fc01e8015079e2ac42ed81d907e6164c420867516760a1c0a88363070e0e8434686a9100a200c3d5915f0b72349a04cc03d002a07641f984e9119602640c2858f03821e7408783828f3b00940ec889b06f9070601e81850b1e0904558868d0382096456888fb1679096635488050f561d8465d91b50ce20c8c5ca41c1807a00541e78ab109d206140e0824103b20fcc465868d0d52200c8af815115fe044c66d879d12c60d8c12c83871a4d336e012845f033e336c0db855126e5336e346825915a227ac9d1881d9a12189c66d41c1a8b2517c0559388830b176c01e801503b20fcc1e78ab109d2232c04c8151004a164c6cf867b0cea117c40e83631c02061467b84c9060619920c2c5db0b2619ec0ec88cb030a0704088481da08e150617382c6830b176c0ec88cb004a10140c4818521920b32278c0dd0551026600a81d9007a13a446581510bb60f3c55883f30a82026434683750cee0904278916115fe044c0888f53036a1cc457282ca89e3090434685db007a29f440e811319e6340c1ac83870d52201440187ab22be13c4693d26515a1340e83d94ac99e71a3457f481d9ea620745c18cf295ff1aa440287ab09e227ac93b8965973a189c5d841c1840607048ea852e8b73110c27891b5022625945e385a7148d13a601e8015079e2ac42ed868d09d2367c9998241087e1c3c3198d030d5220143d587610d0632ec8da8671064627ec5d993bd15fd13a634686a9100a1eaca4e91e323f616e449484e90bca2762681cb3d15a3340c2f28ad09a3f0c8c68acbb30c5e2bfa679cf5329d60d6212cccbb09a2133c5e3867109a2133c12c8a4699774efc276454183b2176c2a08151167530360938dca95bf1a8432582830ba12aee20d800329f12ac601e80150e1a0f3c2ed81d907e61a842b58abb14fa0114a6a83d10a923dec55883c509c6133451c86331a8a0f7c26693bb100a1eac2868cff13d644d43018dbb1a092aee01e801507a20f3c0ec83f31ef643042668ab9a77627ac4028d4b23f52ac600a803d07a215ac35085db03b20fcc20b94f91a8a0a0431980452182133451ccc0d277527be3138b9c8aa71b3404782a889d327bc3178a38867313cc340401589d2005419c868d0bde178c2a98d2715bd29de464801a93a71dcc332433986722a9240ec28700062e0c0c945538bde178c25a8aca8a8319f440e44e989d2150400a803d00c60dbc01e83d30aa525ce6f18eef02d23f7240ec67501311d461b78553844204dc7778fdd074e179442b45418a2613a600a85db09d245dc03280d922fa02ac05689730cca18cc327848304da115c39944e9807a00541e98541103a163c9dd88050f560f240ec855302a20d24014919304ae1334274804d12e613b43a88cbc92e717bc2f18ab08aa700f4031801507a6150440e855303b20f24457850b0bb606545c1945912e619dc1b1838703fa22eca698131275925ce2a0803d00c600541e9881d0aa6142c0ca8b830b1e4eec40687cd03b20f2445791eb0bb6226c9d9883112e629f4014811103f23c14a6989c781b60b2a4b9c0631d4e470c332837d0c6622fc13685390a621cca2a9c9730aa520762a081d9007a0f2445783d30a16005403185db0b26292c6cf867b02a2154c088881d032a45dc03280e3055120760ec85db170607e478294d3138d154e9dd88050f5647ac285868d0bb6044c0c28f3b0aa620c42788ab90bca32ea3a8c9eb0c522ce22a9d3bb100a)))) (q (q (ReplayFast.packedGroup 6 0x376a0d4c1c10bb610542128ce502aa04a40ec88cb004a005400580bf017a0e8c53e87e30d1a1072005c0150382055420a842519ca04a40ec88cb08e600943d084630bb629f414480ef06ce07141ce88db06022b9432c81e30352216c380927503ba07fc2ba90d521a643647c8800b1cf51c060e085db002a10941ce81550252076467288cb004a1e8453e828906ce10c420b88770e01236e0e085db02520054346815503b2232c2398a7d083b0a241b386650c66107400a839d0bca41ac8258297214911ce0d794f0884b00540e085db082a0d9c0aa812903b2165421288cb0e1a29f498e80250f42117c239830106062b94939927511b6078cab7839d2416143c6f190ed20a643cc86b80d119f911ce09481c103b2232c2ed8a7d0e1a00541b381550cca18cc325828511661524239839d0596021c060814f241621b420e414f8352053caa9454d850a08ec43944259a261092264c285046a0b1a212c1c10b2a00542ed841506ce0ac409486650602109405e848507f233441d185d5050a0df4114882f21ba42243a5860513d510962ed81c10cca1654094801503b22b940f180b7114e174c8dd8873105e0e7428190d521a6412c86e842505c6376c0688958816f176c33281d903822b94180859505620054142823b004e08a4439845f105e0e7486a90d321ba422424680b6882b195c20a441d8d52200c8af8ab6882b176c0e08a8b14fa0054094815503b2232c01284c108be0d9c20a82890992101c20e830115ca153493a956f2416101428790e321da378c87e9053211e0ea414c8be091b70c74251454d880e45dc2a6842910ee438c87690fd20a62dec80d441d8bb607045458a7d002a04a40aa81d9119600943d084c108be0d9c20a828908e600541ce83670252176c42d841d086e21b4380c7010aea41da239c025110e06bc46d44158bb629f420380150b2a15ac98e841522ee10a42ea8a810d021a2c546865b08e621b487190ed1bc642ac4819052951b12c400a85db0ba647c487e91b90d66435a545c66303820b1c12e802707b50fde7ef85d284b3108400185d2801f003c86b4155802a07042ed812902aa132418180ad0156199432782590382176c094815509920c0c68c415582522a2c1e78abf151600541fb80bd017e176c09483a3079e19241fc8eaf06fa0552545c0150382176c09483f7151629ec00a81c10252130467781d91196009405f80bd074624c400a83670aea208c7eb855521a92a2e0e085db02520fdc00a8abf14f713043248cd10cca024404e4a6f83722f0a52fc1b914be14cc33f827c94bf06e429a481f8036120a251c87315c90fde00a88b3038204a40ec83f71196128c40f8887070e4a7400a81d902520704354880322be0d9c4658025080a176c53e828911761ae498481730b3a166c8264887804a24c240fc0151166176c09481c10d52200c8af8367073a07644658025080a29f4144857511761ae483b86330a7205cc020881f0cca130c983852e903f076446585db14fa01040128ae5079e06dc22f85368aeb005483585e51869128e1fb801504b34c7412088b304b22fb44708b9287ef2afc09481c103b2176c1fb8ae50182192c33282cb098602421fbc155002a22cc354880322be0fdc2ba86330d6e0e1c25145758bb6207c7ef86648947554429c8a6f09450fde09481550bb6196440f8a5f07ee00541b38575110e081493c4a6f803606e48ad853694bf055409485db082e207a4eec01b0a65221e0ec85db110e229c1bf4887a12249ca0aac82f02a9216e1ce905321ae43f42ce906a903f3abc4394503802a20bc28141738a7a05ca3fec85b0ff9070640f868d110e07024e9c1bb070515760dd94f0838327ac2ae85e503822b343178a6e8abb15740e08cf8903f04a440f83d1110e274a4ddc5d3237626ea40fc887103e274e5a689ea894714fc25149cd8cca1b3c2e949bb8a5e19dc663488782520f3c419c9eb0b6e2454653482f802a30d42f58936904b541c5a986291a19207e98e824115611606349949c8abb18bc3138b6c825304a4412882f103e04a441983d30aba221c3138580910f04a456185e519a516066788580905f207c09485c507a6178c2f7801515de2a5456586931591070634186a90382201240fc887105e04a440f482f905e221e031883382521712417c129104a04a44dd8129002a17bc2f18a950d261aa440287611e42277240fc8251376169c4194581802a2a2c2f28c008253160400a812914be15ac2ed859307a6090440f8c0317f61e1c5ff481f91c22e745d086271749160600a812917d21a4ca4e8c710c4a16044708b9c89a7134c59b86271681134e314862f196906d6a36898c8253221c2f78a5f002a07642ed881f00c64c7453e83cb06ce134c41789d3002a22cc0ec80291506090409481b5070606ec354880510061d848af89cd0c665544a6289fd2ad527360ec85db127a24c416583010745134e443881f14be0f2c2f784d3229a27324e9c8570a2608847ee49cd802a0d9c32c865705962efc51c44d3802a297c03185db14fa0f2c1b383d3263a0e7453d893d059602742e990110952134c289927889a707642ed812909a524f616289d289a70b2c04e917d0ba6404425480bd19de4dcc0c9893d027227644e784d3139928e66ee8de1081a4382500d0e3081a378a443c0151402) (q (ReplayFast.packedGroup 6 0xf3c34986a5100a1a0c21c8787a3062e4221cc76108724b747908a228873192c63c432d8e6e1a4c0058439079a1a94402876517320cb45c947658fea1a0c96144398e6e1a4c021800b08721d9435288050f560cdc34987e30fe91d9628493e30d261a9440287bf08fa1d9217ac38310e60bd221cc1130d26002c34186a5100a1d8496184388e6f1e1c03187368f0f1cdc1e7800b0d261e843c386a70c4e24a463d4787990e1e1c63c47378fee002c34986a5100a1d8439b8b990d4e27f448a882f8482270a3fbc7a10d26002c3f18c7f0c4e1a9a3f1c6a5100a18945838c7b0fee321a3d0c6f30f411f1626f8c3911511e8600586930d4a20343e68043025a1e843e28c5d126e11d4a0093db041e4f9464e47c58d263c2a3d0c73718fe1e1c64a476598fe3254a4a8c9c8b6b14fc4f04439a9022e62021c04317ee010c4d985b500161a4c35288050ec2010c21c8a2a8b6b010c00586930d4a20143b085b5194e1bcc5ce90a7191d16d60218ab300161a4c35288050ec22e74149c24f13f9010e14989a10b6a010c149800b140a2a245858b750232092430a45b580860a4c5448b751616002c93588050ec23c9423a8be2823b2a245ba85b517e5010e021829300162dd45028765151216d45f994b30c4e0f4c5f5404385260db400587a117e61bcc5ba8bed24d60474402884b24ee090402147a195122dd42dac5630c4a093c7b542938f420a4c00587c50b691bde8c7801a87e325fc1f889a88b6b16d403382410d261a94402876106da1f8c4fe822113ea265c5c782132a0916d611086930d4a202c3ec836d263a1bdc09b85151dde3f741d3885704d616d237bc36d0d261a9440287610a261bdc1e98701134e192c4cb47e3931629d4a4189d08f8b002c14985fd06da43ec3d3c3d10a1d1e86149800b0de60db403185fd0351010e031931d056217f40218a7d0511010e2be84070bfa43ec80f9057265610a46f3804321e91d3e28a90fa8a0b2c3caa7429380161a4c35288050ec20a4c3a58505135d1d2e005881a8e4329843be824b15ed0cde5ca91b517250a4e00586930d4a200c3b4836d0e962abc4d78b99061232543498141066e0a4c135872119491d2e00587378d2611f2390c14116c21d3c7ac45059732520c51344cf8c5e4c9a09dc4cf0d2604ea196c6251d8904ee2b2813b07d216b419685048e373c3c70581691ff51c063808d8516c11c065b0815d24de07ec4b946f793562e54a418a228ddb189c4f346b18b1a2c8221cd4831739096621c82588d3b0074443464b8d12460a2e2c5c5118d184634b86108be7031439043b5803e0ed21ffc0cd07fd15d61e48a4a8ad315dc4de44f5876613d22a6c0e90f890d3601287a080c31a0c03041a7869a069a13dc27b0c39140e34287e8899300e490a4425807237b220ec2072645105603a8b4e87ef10347f14365805e0d921e1d4ab16950a7e344869c853b52ac4984293a4de298a13fc00b296508ae86d81c1926e18b449241a98a1e43ea0afc56909ae1ac2094c2c52809027626a85470be502161708ee6806f30245be85a71411002e0058129079a002c09483d1010a00dc37b4085838209fc005812907a2165400a8367013a192c042882f073a06a2042c09d001604a41e88085002a097405b91b102ab080c95340b79332097204ec0850016070413f801506ce04a41e88155105e0e7411540858016070413f801506ce04a41e88595078620bc1ce829d002a07042ed827f0252002c1e1839d06ce0f44417901521aa165486e80850ba6412c14994e7241a1b5c20d871b1bb5021600a81c10bb609fc094800b010a0f0c1ce836707a220bc86a90dd091a199418183010b2a0ac4142809d138642240118027045215dc05b874b017a0fe4307815f0b9e434c33b846311923c4c298920b297e0a7c5e043c3aaea05562ed81d90cca0c041e1815519a2128a0aac54d050a0e8c4cc4085838209fc00a8367001604a41e88595010a20bc1ce815504560a7632581a98cb2435415890a509923ecc06b904b04520b540d4422ba1aa176c20381d90cca273486e8301060649d436783f9091a030473d904b03c6032c43f841b1bb50556115864b002a070413f8085073a002c09483d1105e0d9c80a90d50b2a196415890a509923ecc06b829d209608a40aa422b802a02141ce800b02520f444178367202a0f3400a81c10bb609fc042839d06ce002c09483d1105e435486e848d0cca0c0c2ca81d914f602dc0488ae5209639ec0f182e3052608ac03680cb246502160428659001604a41e685db03820054042830107860c0c09481d914f6128a042c00b02520f441fb83cd1b8a00540ec80850846009c0488bcd12610fde16381c0878719fc33c94cf114d09fe09481c1001600542ed83d10cc6195c1fb84c904fe3eca0d4c297234d055616a91a6810b0f0c014400b801604a40aa81c109860f041e7954f011a119c0ec81a9002a0e7441781c50562101c1b390d51cf6032c04286ed0f4e12ec24490d1082e140a0d4caf100361c641c14037911a1cdc3138aeb0bca34b2005c155038a07041588129080e00540ec85db082a0d9c2128ce5119629f401282890f42118c00580bf017a12141d187e30352107493a857521aa434c73d846b019600dc25d441d802a02fc05e83a30afa15d420390d721aa412c80a84310086) (ReplayFast.packedGroup 6 0x2b263158abb802a52ca558c51722f12a9e3158aa1954217aca594aa1954e18ac5838aaa84d71a0c13586671d552a5605d89f693df27bc5db44ef824213ba469c57d11a5105614a8414862f15dc18b495d87a22572375c6970dd51e76a35879c814b02946744a6f815e29ba543c4331575256e4218cc09277525c49d44158912256a06ec0dd082904be09793e295030c241858a8692a718844b8845c928f18ac9b3493184fa15422c1c92f1fce0e1c238c6331ae91046315858313c212d47da853d0a7e11c4964841090832c343698b1c8f77116400d470992a624c44a345419086137c271429fa63a0a7a15bcb0f19d10a7e3dd83d1053e1eec15b91e1119621042fe837515622a2438486750cfa19ec2a0838502a21d0c1b19285058d1c2654483750cfa19ec8f088cb0bfa06bc3a1838586de06a215bc7bb07a21eec14f8a890e120e14420867d0cea0adc1a691cb15010ade93582b704fd1eee031829e8b6b18cc7c1429f952a2a2434686a510161f643dd83d10b6a52cc14f8c828b6b2a54544868d0d4a1eec1e894b3101a1f343138c750b6a2b2214fc627053e2b2254fccd90c4e34123ddc68d15121eec54f86a68f772a843468a890d4a202c3c783850f76321c646914f18d52a863468a890d4a20143d58a89236a2a82564cc990c4e31ea561cc510c4e30f2550cb9513e2288a54fc7bb0c4e2e7451589f1191d1db605f876c95332ec44948bb28d7f54ec09a4317862e1afa53cca9f15362a648a78aa093e30484a3d90430d491bb637689f093f716bc53c41a1978e06844fd429ba036378c14d90aa957312b49e64ab794ce18bc5634ab180862a566db8d9e951f15b48a4862108ba02b405e89f6951b10bc2854a8b97b60dfa384c37500c51ac627691fa8b1b378c80d82910536414c85586550e11057e358858d02bd2a262ed8d9f001519b6348866c95032cec022489199f6224430f4a7b990a32b42208ca294d329a46984903955e2a9c5208aa891cb4da447247f78496240a0c8c18f03221fda534cd330bc22bca531c53b22dd215e42b8fdc949719d433b913b043528e634292e0940f187430f857908b922767fd8e0b1ee23a640b3889c92ef4ab44bb49f7845a187210dd0eb043614c2475c8eb239927d6014845b083d273631689e6937b1a443478d1a9343210c4d048eb8cf623aa4d9c62b0d5d234e9b488d29357404c6b749a98c5618b459349a1938a09e24cfc9b5042628b24cec37d10e60e8a4c5d54112b224a4acf47efa7e24c0c30d41638fde058c6b7497f8b8233324b9c1b309ca116c29a48a78af2229a4accbef0716309215dc2bb081e54d46fb4949929218ac3168b44929737c4887840b221125265a9862f19b922c64a48e61116124c6316894a923f473411686de922b14fc69049038d0a3bb246dd4e127e2187a463c53f1a4521fe2a4887e914f1154310488d894a187a443d0b70a6121fea9f90f890b74c0c4184439a25e10e47094565a26e159484f42e785ce533a425cff708163fba40dd087052a40e23f7c81b0fdd0cbe6f88d831ade355c6d0832f270d206e0b481671d511fde4ce88348feb4fc4a7093cc8fdb12542458df282c7058c6c147039b9237e46ec84950e050cbe6c1832f1b7d1cde39b8db08fc71f8c2ce859f21d11f8e826859b20b11e865388b3d14d11d9687195691bc51cde826840b20a11ca62aa8d7c8dbf187430f80791389183614c904d1f7e3cc482a905109fa0ffa2b2c60f2295140e016802b000110e62059144872344bc88d860f21350cde51c8de721ea102c873432da1d241642cf9102853f31a43068c808527137c3e283b10a69047618a87ed115d010e08e804317ed047614f811d0526010c005926b100a1eac1968b77236a2de2196c09f065a301c2d38a06865b49ac40287ab236a2fb214fc29307a60476021800b02390a4e00580432966189c5f5413b91661a92021c13b00862e74349800b0d4a20143b08b331a822aca135c6a5100e140a021c13b04d62e74021829307a60c24349800b053e28aa149c13b173a0a4c653429f981e323a149c69300161a94402876105262aca135c04302762e74349800b0d4a20343e68a2b0b4e323c1358c8319320f442da8c7484d704ec6418ca71dca3262021c13b193204ec0218c83138626e45ce40438276002c491891f038a010c0b086930d4a20343e6880322be14fc93287f321be15641c98391141612dc90342699a5e1b7a12ac8cb00c506d63138c4282bf189c58b413b865a1cdc005815f04aa1a4c35288050f560cdc2be86930d4a200c3da880b0fb220143b08683290227f43f38241006a18a498e813b1e4204546358c87120a32342b283e9036a0a7a09dca1d1446288409d8a2884ab057c00586930d4a2014341825523060f4c5c842558afa002c34986a510161f644028761100627f412083d3263a1a9ca4080350c52189c63488ff18f6320450f856507d20a7c08a81b58b5a135c135945704621ca412a415f80161a4c352880502be1d945c789f71731057e005869302be11f45cc415f80161a4c21c86a5100a1d84a4083c713fa00d44018769061227e440687cd1036325448b8a2718e2045455782430a7e15648dc8215042212cc0da815f241106d6349899f04d230a40da8387053910e635288050d061f9c8c1932e865b1cdc005832d07a2))) (q (ReplayFast.packedGroup 6 0x2c621abca151242284a182c3b100f20d5ca5680bf015a1294149853127d6139c40b8304863f08dc18f47df8126024412b892e8c1318246a4412f8a2604ba3bec16110da0cac27b8191106a1df484380a11e951df600a89150bce28d2150cab5002a49ac405878f14f209d453a42958efa0a546fc82971b690a56150829520cd1df685d8dcf053240fa3a7c681232604345874623819a0172304c657295916366e8858d05420a6481e458d9b9a0a5c6d944c59922188c5cf42f9807e01cc247923a81a7034c15e82f888ab11543be8b9904922cba140c213145104ae0958f7b001504ae7bd80430d423dec095926b100a1f4474894b30c56320a135d1dd0b1904ae7bd826b09be210c02184c504d6210c7bd8043131619f443d812b0e9e256c289426b84d6157c14089c3048244b493542819ef60a0431694b885034d7474885871cee2e72135c57d0b2a0a041e3826b09c60062262c3c709c50a067bd857d0cfe182490f801915060a043ef84c5259d1f7e90f8a832a9e098418b46098cfe15f42ca84c319961f7c541826b929a270c304826a8fbf0064a2482810ca6070a3eec41721f51d5e03182608beb0e0c33e86208b9352b4453829d15e20bc44ce4105900a200c3df915f0b69032606488d6819f3f8420680151b3e15b42be80cf1f9e04142fa85f1053216540ab8fbe820b52b41758fe1081a01247e48d9f03b20ec4457832b0fb61f7c90686e105f63efca2f85c9218249d4729878b114a2d54085810505e50bee2cf8d50819f3f246cf8fe103b20ec400a832b0afa0b4c06782a10bea1f6c3ee920d0eae47dc17d8fbf05622294753802890f30deca10472b8e0a1e0c27e849510f220e20f0c1e10e56077a3e5cd430f96102c7204b1f87064a0a58ec1e103be07e46c849598cee256258bc01523dd2c4694182ca91ab0bc4a56458598ee324465588d519350b6e35085f9106e2a1c6068816845f08bc16d85848f971f2c7c087cb1c8a3aca57ece0706f9291e29e8a4695df29f401447238e463db2395c1f90e550d761ae868095d3115c7de4add8d4217dc98e86d10f012b4e0988482954f18bc25a861694ff03a40c942bb85763832527c3d3053d291626f8e8c82af08d40ab49db94fe276c56e8d3915a528162ff806510ed27e63428cae93e72d6409089f29327553c21f900a9317137c39c892488f311e435c49598cf619fc8584925878e2bf23a8c3190ea1248669587f291ab1a541f488018a7e24823fcc53f23ad1a7667b869c8e9f05446614721838e4a1a327c2a708e9163618a8a4e88ab15f4390416d82da0d62093c1270f3910ee3658f130cf61fe2115c0bb017a193a0e0cfdb173904ee0d8812722d90066021811f0032023409d82cb060219644ce867d0c3904ee08f80190afa0704331813a8383047c02180190afa04ec32f83032a9e115422883670382305c03291a3066d07061b38019023e010c2be813b0cb225acaa7845100f22b94180839d011a0f34282956f11aa2ba428792788277023421189928033047c02180190276195c15391730c3d04ee00c84c3182e17a409d839d0afa0d9c13090db203e24941258c3482770064261857d0086194c2ff857320fe54dc8b940198032010c7bd8a448033010c2be822b00323dec2ff4019845607041b3811f008604ec30982a700321d3c1b2c3c7053908ae09d83c1023e010c14e82a7070e262c41141c18afa0d9c08f80430276184c1538f7b038217fc00c829d04c2407c01387a905121964147877c803343d48ec8bcd1aaa4ddc87f86650aaa00647f041c18276058408f8043054e1a342be826106ce07142a4898b21fe407487c843b238a197c6f290ad06ca556a09dc57d0276305c02183670382229c22b848320fe2efc2ff880083830d9c4ac413b86ce070409d88050bf608aa0e0c367008604ec40287d1073a15f42c690db20d6070477c458d8afa09841ce842f0866435c2c68c3492b30e742a4898b12b243624c5d4c51e562eb24acc57d038252ca115c57d073a08ac5b748d5811a2354a00442b885210ac87d42a7a7aa19ec153492f997e24ea42ac6331679200646d8336854f115ca9b8edf14be0a9a3fec5c109051fe6310861d094e3da23fbc02704b9160e31687f68aff14f4577852089b739b42d28e8e823f010c7bd8a45023d0e4e1e384df00b10c3e228861e81bb0b1c16688a700ea2bc414e91d901b9047e4c58aa7023e010c0a68387236e556a0a6c8a70539047e4c5858324d620343e688030ed2457c40287610d1a1a14a5987fd061e200442a929f061227e408f82470afe1fe44ac8fe7125e0ddc26d93e519aa0e4c476814c92b3309c1d58c92900349ac40287bf19be2fc45f1955b1e9225623fec801144a24bc50245838d1a1a94401915f0ffa010c5cb858316e91ff634686a5100a1dc43fe498b954e010c8e584571316137c9d893d3040a25bc116861e9317010c5538aff13162c36026955b0cf6447a585c53912f92bfe8e58a1a8b6b3f9c2da94a69437115c310867b14352bbe0e393e495d7137ca9b93c90c665552523c53f148d2a9e5508241154e2bac4708bea95d72a9c5c84aa195aa0a7c5508c7e95ab0a7c5508ad516212b8e21f862095ab0a7c550862f22822cba277ca1f18f22e442778c7a95432a848a089a8829b1b0c0a64ad182423cda565c57309c5) (q (ReplayFast.packedGroup 6 0x20c264805502c212f49468ed2810700ac3c9859107ce096c15880831a16119c76984f7042d034e0368db100721f3c3a9903b0f66034c80043f781d23efc0f5896f20a90f9e1eb91c108ce227c7694357914a302a1a3c5fd00c50b560d982d4865f0054aad43058362139c9e942fb84822a22148cecf1ade0a4476d42e1831e088216ac9671ca10b2604f923c855f270ca528dc50cb229aa150c4df15d10a56343902884f706ec4fa423b833e2eea117c3cf1cb5085e2c883dc83ef32e45d38121145d077629f92030fe5031e0638216837b0bb419f9273047626741ce41118cf619f4088419180e24d220bec32f02fa10342048d9a82fb3fa42078d9682f30334927862282db145c2a4416393e62c220acc7a70a25052600591ee825f1abc52c86a6825313542a39360821b1fdc22e40ed8ada504c13d804d2281035e3d5876115a1033e00a949a81431a842dc831526c90266350856b07920f4c8b486d1068d02160058f6a80d301a4004829f0bfa31da034c59100130ec4004923d08c500261d8860900121994253861908be164c32181570c120024332861901320ec4253845f0c8602140348593053a18cc454853907a2090405086bb104e22ec3b0951b173d02865f2906b2b3e178c42740998c12002433283b1094e117c321829d00d20f541b38099019e43ec82980a12155033e218886d1869028614b8c348133435c852904b21aa436c4b6843105aa035c8688ddb09120fda034c0850c12002433286190762129c22f86430c6602840348079115e117c04c836f20d901a630480090cca18cc25386190762117c3218085014233ec45483d112de144c03480ec814301e41d88cfb115e117c05088a907a214e44b7927d1272019404880ed09ee033c3e5826d1459033e1368c7681430f5404c867702f1026629886810a7225bc93e868b01320774444809281333d0c9c4826d014202643179098810b0ec430480090cca043416584a708be190c30c85930a5a1d3c0678cfb0d1639fc14e82410c6602141e88063025e4df41ac8ea7037a22fc054806501da04a415d82a10b1a13dc6bd832b032221bc14a8861145a01b424a80c70efa1cf4426816281db20c40944085853a0f54165859304821994323863301da0524042879d163902160be8f43010905266eb908502da04ca076c2cb0b26090433286470c8618cc36e850f0292060c8428f3b01da28fc48f41498a1e3d0c3ce937d06b20524042c159010905262878163156a0644501410d8c12002433283b1094e117c30c85930a5a1d3c067868b1cfe0a7412086330fbe030c06c810d07a205240becb9f02c72cf45ca4149829222240ac83571e9e312c59e8c5282b3213426241499e860524042c08502b2210a042cc59010a1b520acc9eb0c5e30f44908c3e829352849318767101e1aa404c862f0141043630486650c32164c1d884a708be190c67d8e7f053a0904300863300c602549be82b11af604342c68b1715690436086812998da2cf463b410d857607dc9c9810d0a7e2e52086c10d002a1aa4426880510161d843c787d9064629e4337830d052a16ac38183e7045e206a086c915002a213478b8c56819f182400486650762129c22f86190b2614b43a786650c861a8a004c3b100f20c1473f852d0ae200242b584e30d9e40cc22f84a7137500262b883051cfe0ec403c8009197e00347ca904508bd02865af892116b10266671892119d50216591862f1891003612b80288013058c2b8945f04820c1473f83b10c1201e40048257053a0c0c0148f3b26fa1964782810d295a46ec00683630d16021400586a70d4a20143b087ab01322e743138a9881330c8c931867109da2b0a042ca2d173e3d3c648400d86ce010c006917d10f500367a9811b1de100262b8830500123eb475381bc8013058c2b8945f02520c142968e7f0c1201e41b89309037204d400d86ab1efa1eec2b6904101824a2434093eb161e470c06184070452033c004836f02c206544b686a30656003420586d70e821c1490680a1010a05243958ed51e02026477b41499e223b7477f82fb1db1021607880851012051c0f98fe4814302840a485551e7e3d6c16e82ae82933db479e8f5d05f63cd2050cf291e3a3c7c17d8f22801b05640068d810e5235ca006c00d1bde37dc7028dc709120282006c0f10fda0214912800d1b7215546c7400d801a233c76b8dea801b07d427e8149001a167c1708df082b335646b68d6f1abe35942cf82c8810b03c471a40099ea6268c17984070a06102c36d930d00121b14042860d0aaa122c41f8fbf1dae3f5a067cb0f045205640b086dd12da05f4a0589a30a061b140428555019e3f62042d05521b243fc04290e48d8b435482890e121ea1b14773440b8a06015a197c84b1b41058e2b883b10cb252b422f816304ae3e520b1c3b10ae20c1432c94ad08be121405e80ad2376517c094852d1cfe182403c8029186e088c0779085020e0f448be88d70016010c0b1832b1f2a0ac419787230ab6140c068891d0816015c36b8705028e1554794440b81a210e44a5840b05ca233c62f8f6291af45f4a2f8f9505622ad443d8367065631dc15d89150bce25ec2aa872290f70cdc63b45718b260ec46cf845f0ae20c142968e7f1b3e02b461b8091059a3e52182c65906090a666ed904b0532436a421cb1b1242) (ReplayFast.packedGroup 6 0x36c401684070852414406880570dae02441d894d708be32fc0d881828317004c23f809107620f54379871c8063004c0189052830718040e2818b094a3e1c03c80110026076c0ff9037268e412c5488887140d02065788382808f144482a402ba0a600ac009803188620192015d05100223b4c01880331b62011c3c5802b0dae119c2358711209e01e40bc904d0306415473f900d1f0e145c2ec80811f7d060e01985550e563efc0b88f3082f3105c8c84047a0a236c42038737081e415c8f585bb0b620ebc285851309e6011c34040f988f603e2040c0111da6072c07986d70db21c4437281a500223b4c0e581f103de415482584a515ce02020b8c17102ee414a0b8c1fb00260892063c0111da6073401880331e6203c406386ff024613ac82984370a15056e798801122ea3f7c0cb904d044e37fa092c0130249031e06380111da6004c373889f08ce10b4092c72f0c0e38da063c1e700223b4c0e6803316e2489439280c681ff07140e687731ccd03e624d801302b503ae44f8e66811f198481d4081a06e17cc81d405d83da00cc38287110f9e483ca1582d107120cac1b8839b2095012682c82d9207500ae3c580c526a9004600880eb0852414a008d05301d6004420b904c802303fc0c18fbf02e23cc40f381871b6200e482880d501d6101c69d848907fe13f427d9055085e415c0ec81911f0e01bc00386e70e2a48ec008903b0092399c01581c9010211bc811942d22dd0046009801105ae4164548904a809303fc0c38db10072060c7df81711e62079c82880d501d60ffc27e9055085e06447c3806f0912101c003923b05a203e482b84fb09fe0f7c02480331a76017431186d70f061c14928808f200200bc0bc904f08fe0ec48068527024a530a0bcc3a91fa610942cb83130ce61b1c4b08ad8811f101c0f3808f038a05e202ed27510ed001e82b83df1b6200cc91c86db0f16015c02e8e67000e21b443b87f10fc60bac93a4191a0ae36c401c80eb080e00cc73f8205209e064436d878b00ba399c436887703aa023a0c8c1d90912004c17c816b85a203042569059032240da07fc0490a1d01562ff866100a903ae024933081cb441c3c540d98cba415a024c4f720a500ce82980491f7e0584019822080ff194c82c403381fe07140758e6701ca36c401580c5007201b4019905100923efc0b080d90ca6198482c903b05b205ac03f86e3248e15340f188a120a905ae15882bd0eae400206cc03320a203946d8905701b205a6206815d9fbe413206cc0ff038a01247df803320a203ac06c815d07fa1cd20aed05920ae0394019905100923efc0b085d30fc62b044368eb720961acc2a6905481b303ac73380e51b6200ac062803320a201247df865b094240ec94c80d908ce4d5207fc03308524142075c0491f7e03ac0eb8ed301fe36c40b28f3120a600cc236905081ff00cc828816129c610dc82940eb80923efc0b08013043e4b8c6d880491f7e05840fd8f3102ca4dc4769403380923efc0b08221006601247df81610026075c76980eb1b62059479c8f3081d74b8c019c0491f7e03ac0ff905503fa412c01986590d664162075c033009211947df4033a0a6004c0b0920b1b6212c40248fbf02d23cc40fd8033080e103c39b9057075e030c200815d12b24672019c0ff038a399c0098161241636c4015903b01d640043d9803325163ad2075c0ff038a399c0098161241636c481d80eb209e0ec40d3816b01b1069e217859104c252941eb40eb81fe0714733801302c2482c6d8802b08d6121c075416981fe0714733801302c2482c6d8802b207601247df81651da607447c381ed02d2415c436840f1d6a05ae36c86e50be640da0b4c4f71cce36c401584b1085e05ac8268737091205a41ee846701d505ae6d88039207601b4119881320b240043d98f6082d340ec733859120021ecc16782ee81ff058402482211f7d03ae06588830101034e0698f30809301246d880e582c2004c90540498092083c82981691da612f407f8161130903262aa905081870424139408383d2079c82581a71e6101562c887b2802725bc009904d015a3e748294013815202ac056805520a241542aa8fbf15ae399c072904f002602a405580ad00aa41442aa8fbf15ae399c073903b019202a405580ad00aa41442aa8fbf15ae399c0708db10916020c06188830fd5039602a90510aaa3efc073903b015202ac0568ad71cce03846d8848b01060ea423580c910321b9c37192390efe211429d844481930ad481b401381ce40ec0708db100da00fc02a90510916020c06180ad0152119c81b83b129aa0b4c22f860100261d1491a87490db61bc4a64878b03e23cc40b090cb1f0d004e15a82d3076200fc156940f0452004c8008b0f09ce039406481f103ea3e1c0838f3081cb48e436d83ed01b213f49ba816b1e6103663c9877a81a7370c7c34083a0a6020c0568f9c8107101c02a90510e6e4134204905701c640ec01f805520a212240708fbf01b2399c04186e501c640ec0708fbf01b2399c03680c3206e0b4c37881e7235a05ec798408381a6119c235904f0762020c1ea84f71da5034e44f8ed3030e46b2041c3e70df61644800405580aa195c82c4055a0a63f7c826849701d640ec16c80e51b6200e406f8e67005601b40748fbf018602a421483f71dc21bc436d86e501a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9743fb85ff232608e444d842f06aa2e02063c44f002e14ac03c80c7204a2b92009c007002632aa063c0c7002e14ac16391b1161d031e00b8453089e008c94e83c2802f525c50d801b2612525c72a8a5f0a6614bc9d886770cf619fc27280c501160a740148f05018e19641808ae50cc6197c1628f2d095e26740de83b5083a105c20d832b080e005c79d8f551fba3bbc4088de2818f3954299852f09ca525c062829d070e022c782930900524ec433f867714be286c1638f3b04ae08d4063933b0192033433286330c9205241208cab01b2034c21888ef1e8e20d454240d99a1e34442b086251471034e4778f06819b194420c84ae8193030467b82f106ce010ca6086651ea62a3408d8eee818f031472a8772818b266c16540c393d20e0a05ac3cf053d025e2b6862104ae458422d802881271344082408f999e2e72041c305138a2baa03fc19f070e53a202ec0fb0332261a02bc9c51529015634480b480a711dc0e0404983de4932023c04306ce0046655959f002100ce1d38eee8063004c018402da0e645142d29122805741d42cf9124802724241964011a0ee436a003d053000e105c0084007a0a600441d791a3095241547ef9051229a47ac0188db1000e3efc023904f0066004c06181771b864ba44ac8f87233a14dc28d9057081e26da009c011095241547ef9051090a165479880311b62034482c8047209e01cc81b949f05be16f4a644011800e3efc0b8904d000e3efc0098f31005a004427e905520a6063410e81c525ea001c7df8e67012600aa008c047209e413479880490022211420380f9005900460088ed301e2011c82783a9091e00cc00987850f121e548cf844710721c9c86790551f0e412c03b8a91293d00b6798904d008e413c0088ed3006636c4016805500ae014c42240579b62413406c873680ab36c40248f31209a001c7df84fd20aa07fc02a85c10e6d01560088ed3005a011c827904d091e00cc02a905101a21e9402b4055800e09dc7df40538f121e348cf86e1012e3672024cf3100a64144233904d000e3efc02e8e6700aa414c06280111da603c4023904f091e01cc01980130852181c092905501ca07d4206804924450176798805320a2119c0038fbf0ee6414c2149299094219742e9905700c61712029c467008e413c0038fbf08d6399c39886c9038a3e1c02980d100ab36c48c2905280a707b40088ed301e241340038fbf008e413c0298707244a1c4c17c81a505a2146c82a81ff15ae12b404740538962004476980f1008e413c826848f007e001c7df8073006620e482a905303fe46146d88737005a015c02e86d6800f001c02980c88093415c33086530091014e003820f00223b4c019808300a6101c02a8f3101e201fc5b887070dfa414c8bb8db1032600b409184eb0a2901fe27e815c80ab014c2038047209e001c24881eb00e60044769803322ee36c401680cd018e3e1c100816920ae3f7c03f904d0752034c26482f90a7648e41fa859500a9034e03b801305a20304250808fa0b20b7c81b407f800e3f7c826853f00a645dc6d8816920ae031c7c3808f008e413c1d4805322ee36c40b49057019a00e4003849103d601cc17c86f124721e541fa844b0c6a01fa047c20100ee004c16880c10942416416c808e818f36c406680111da6020c023904f000e07ac019851b1a6e1762029d05301a63e1c03b80c70402014c7568db080a7011c8278007092200447698033002600e401680cd00ae1b5c3c1877f00a60b4406084a1093a416482683a9108a3f4c29d86370895031e00380111da600cc79880c71b6200b406680570dae1cac0ae40c7a0a610a410780c71cce12040ad8c6c81a7414c0038047209e0044769803301e6146c1fd85d91b621c548ba922502f63cc441c815c8107004407f8ed2800f414c82a8e39000e020c07580d30e6e2efc73340eba0aa127c00380130996020c71c904d0902399c075932b02f6031a075cdb101b3103406c4083a0aa001c0088ed30066004c0bc8db1005a033402b86d90dca020c24f84cb08ce1204075408380660044769905502f236c401680cd00ae1b5c38887050db6011c8278e39209a123c01f807301a6399c0418f3101e2079c0a387cf02d608141058f8720960e249774083a0aa034c7338075000e31b471c904d008e413c24783a90066004476981791b6200b406680570dae1e0c1f7869b0db600fc03980131a7608240b581e5010607a47c3904b020e502c548835520b24ab42d0802904521af407a80f725ae0da20b5c075008e413c247803f00e6004c0b587ce82f3001c07cc01300c9034e0088ed3039a00aa003c407008e413c71c904d0752123c01f80111da600cc0098429086210bc8288db120ae0354016805703b2001c36b878307de1f8c548904b03d2493481b4093831a3d42023d05300223b4c01980931cce05e482680d320a200ac06581cd03963efc7c391851b621cdc20586d701f23cc4395804681f3041c13940d381f2414a049c3b120a600447698033002611fc04881c5006236c4016818b080e10a482880d100ae1b6437e809307b613ac284812301e203cc0694093a0a6062c217801308fe024c53e8b0f0306414c0c5842f02f2415c009847f012212942539055197e1f8c2e981728307414c0c5842f002611fc0498a7d161e00cc0088ed30062) (q (ReplayFast.packedGroup 6 0x1b4460892b0b4e0f4c482406d92560714550824100da2014460892b11c2099a036c92b038a2a8412088ff0d0601b4038874d0ec21dc48c1892304d60b04456426b92562a8412088ff00d6230411f89fd11ce005404b8975122d099e935801511cd096e34289b283c30d3412a4133859604cc0f0423f91da391c46041918afa010c00c814103223ddc98c823f0e16307211fcb0f047b28342fa81550c3d064608f8141032200642be804312864c647bb8b0f138a186c3198b3d18f508ce5c382d5176905060a08191847e514c4028019032224a463c41918c5624a49b38b928283514c401915f047e006412d8beb02820eac6104141823e010c11988050f7e200c11f8019087606445f88141135906469d1823d22a5050608f804304661ed43b4823f028246f45cb8191070e21546ba425b8c562c1c11fd44b00321f1c63d4233928608ca11ec19f087e17d211cc2d518fa14f4049867d2329062e935880d0f9a14fc4f088030f6a3c5caad82e50c22062cab6823787c21e5a119c97303660202114c57d04c1087e10f825c844f44dc74c846b227d087e013857b12a508766428cad14f642d208dc11b1d7908360ec807900ee083447a90f0842f15842f08582842708dc43191b083f72dcc5c641f1a3d620c20f7cb7d024228220d0c1a1171107ae4c8821313c5079625a89d4818706cc06141e3973a002c2eb41d787921fda0eac72112d107469e6839d001107364e182412219072e34991bf100e27f417d86a48393033428941c18a7a46520dfc45719624f220dec7d1049e445a0d3c6910d4a20343e693d91e2e14fc2d9863f0c7a393c2ab41a589be51cc9e281b3034a0ec44b388c8834b4f6c3274197aa26498a0c8c693066903d68a480f481b3036453b418d877a0d5a065c0cb2859062e3488bd283070c643a1417f894a1eea0bcd1cd13ed04d6081813482ef15dc6624171840621e2002c64d000905ae34285be82d31a844ae4163925e30da0aed497056d025e18a809705fd04be341812e82b7169c61941498b22293a092c01524d5048e6e281be81ff354415f40fb8ada45243108b0f0b92458207cccf71afd03de57193bc81eb025c07640f387922bba075c4db1d3903265eb8bcf01922ef2066c509019a0f444e480eb0c560f344df40eb8a1203341e889c9132e03ac127898e81d71a245b440e58ac628e206dc46715a9033606683d10a12036c4d785dd025626c206dc0cd07a20054284811f135d0336066850907a226ba06cc0130ded03361e6926b0a120332069c9f91009033640289f9134d03264328b9c818f2c245ac8163052902de26f93d6815733dc021408f917a21a2045c315151501865de808f17ad016650c908313fd005e31787e88027472c00983c7002e137c1e983cd00b22bc43278955016e09f44bf402d90da2ad2009caff002600b4030802707b2130c0458577016e005c32780c68117004c030802707b2130c016808b07be005c32780ab198a02dc063c48309e2228a055c0b709860c6c00b864f114602ac4ce40618aba472c58782b714be005c327897e802700b404583df23960f24578801313a615d2009d1cb07922bc451883830b1e06ec01488a5053a018425f84c70cae33dc2e9804306ce004a052c7e311e5018605b80170c9e228c00b864f179a070c2a9896f103d00b6016865d018e005c32788a301922664052402d802e197432780c7114602b452f8551002e197432780c711462f3418a848301b6495c57f80a50a5e1334546802d29da4bc41a8819b1fba299487c402d8bb61644030802d0d1a1a9440287ab0fce13b441240c788ae02de063801a8117033457f801b2396033498482b706362bfc045865d0bb6005c327852f114619dc33d80ad151a034c4cc8bcd01b208fc1208591016d036697890e281a710641db40cd8116032600b80c714be197432788491145031e8e580c88117005c045864f239625bc36680c70193115c22784530e324a74578837e818f297c3fe408b802e193c8e5930915fe022c72681b9056e009c18d8235047a22941ec829d09860bb41d1831706a6294424188a325220aa205bc02d016e49ac40287d1165e175c2c38b5d16ae199c40040b7a9662094314862d12523472045c08b002e472c13080b70cf619fc11f8040816f4f24866408b94620f3c00d852f0e7647ac28590e322520d9c00a858480bb2bd45398a5d04a22a4a016ccad10b232a200bc0c7018a005c016808d110a397c658402da396031c06280b7058a22140dd865f0aea005c25484ad097e121405f808d1cbe297c045822315fe14e428b846700ba0474135837d070e0334064917d080e0f34069802d2ab632aa016cebf005a25ec06a84bb0f461e5422487910721034e00a8cab156a17845ee837302fd03261be83870a7203241e68f3b01a600545348cab156a18d413340d381a60a44aad88ee81a7276caad885915e503361a985cc819317141be8387019a032421c955b195618d457940cd86fa0e1c133955b195618d465640c9aab62b1202ed1cb037615d411183a3281626741b3829d0cf217541e083c7230e0b9c8be850b0b8a281438d805c816f005c25680c7097e02fc52f8665058e164406483a3016d03268e580c7018a221404680171cbe02fc25f84ad0cca0b1c045917b0376297c111811d04d60df4a2c832b0b22) (ReplayFast.packedGroup 6 0x457c39687f2854b3c347fc8e97270e3dba141c1251006457c3f98b94848b0dbc09b82ac83c345242e4416780ca088c02440d98026036400d844d04fa152a0b2cb8319de1ebc1c141478606440209ccfc3145503ce09c81470ca20dbc9c49485062a03cc0a8869d079e33bc032850b05ea06520a3c0e302730f4c9c440e38c66090409c8125002a200c8af868d028e3f9c0714147802a53144274139973e28b4651802f0482048442e8328825f027c0f040c197ea325c1208cab13fa1d9c407915c810b4584999881727d501f600a812e805f2aa40608c89192200bc169807d0ada2ca40428c8d2a4a201408287610ce246a45c940c1992200bc5948085191a03046118aa92a4a20143b08f2517250306648802f05a601f42b68b290d06241c009808118f203dc510407d949a00be16b8c91010a323455485e52ab60e1c42788cd0c6635d4611838f07165504a92880d0f9a202c39f86350c7e084415886951202321c37491b901aa052c0b2807d0f321b6c91282df080e034423381391d020fac93f82a5048200bc82d829f02ce322c336824509b2030209ccc911552549440187b510161f642f28dbb05060eec26c8139028e098c44c835885bf32446438085191a31ac28589e103160fa463c8c890892115c8f5911885af14fc64342d399160b46594862d010a32345e28aa8810b02147bd8c8e810b2e4c300808518463244005827f2106189412082d0810b18045c982d705be322c2b182d3010a324216fc601192207b402142d78c4e189463c8c8b002617dc1e78c8918d62aa429e850b0a9232442f7914685a7093c55442d1a63a322a160c00b0bce32aa15fc4310a150a0e348850683db023c2b586a1062a1a040f6828323ba0afc54141ed83da2b74047856b0d420c5434084cd03da049440287ab002a477415f80450bee142c2a484ed19fe451a15fc257062d0ade2a4850b18da1ccc786813d03ed023e15b808e813330f44f88a10811f4fe4141931d04ae15ac15e81ed01320494402876124c61a843d5801506460ca43388307011e01142fb850b0a92451c276953c857b07b456e8099024a20143b08a4f0482498c15e801522920f4c47c898311e10af652782570b710ade0f6806285072b740f6c56b03da026405a825707a20494402876104820c8c183867124c60f3c35087ab0d061f9c7bd84ed153e2b0c8ee80451bea2072103cc3d125230fa0f6cf7b07a2026409288050ec202d412083230cd619c41e787ab0d624b9a04cc09907a215ac04c8a4f0d4200542fb83cb0f021504a628549228e43fc19d8338813307b41e7850b002a17dc87d81ed079e0dbc285856b0d42049440687cd0b2602640eb809f04ae45a435f834500060cec0ca90c1041e20ec02094c50ab107b67bd8015024a17dc401915f173a07b49328b3d070e18cc0048d452636105c2b241ed802a260c5d94027862a477414e80270089069e5918929163501ae035934c833301ac0d3417780d622da0b2c06b1125052e03586b481ff01ac90440ef80d6317a068c06b0ddd032e03586c0814701ac05140c780d61bc2060c06b0d8501f6035921c80930bcc0c989b4807b01240ec85f901820f1445790c102ee00f40878383078a01240ec88af0d4215ac2fc80c102ee005441b8a8703860a0c860803d02160d74a9d807d07a2143ca758f5281831a8441b8a87078a01240ec88af218200542fc856b082e01f457685690c860fe402481d90bf21a842b58015082e20dc54383c5115e430403e8aed0ad2052c1ad82f10f3e081c060800707a23d0c4bb800d04820f3c203857d0b2a0cac72d92430be2154429487db1caa2ad490680c7052e03fa024c56b06ea10ac2b585f9057a070c00180cb21ce05dc15b80490879032e15e82be80fb042ca9d8935033226d2024c5f90006379c21490f5009243c4253822e8093034424485f9007e101c2ca8fd307521e143c492390f2a1b948cf807d07e60d2c03b909321b601247cc407d87a217e42b586a1218203bc576897700ea145c7418445103201f406540ef865603bc085810f2a763d647cc8ef303da05940a342bf8bf215ac0bb83cf0d4245241e283f3008a254a15ec5f90fb90ade2fc87dd1a8907ae0f594e51ebd0ad60a289b5002a43ea157c6331029079e8ec929c830f2f547a4417b849e2ab2071c6a5100a1d849318a170b4e3132070c06721f601940708fe101c62efc0bd8f5903ce526c0c342ad8a1e3bba0c3c161177e061c741943f06623bca148ca3d19d6338c52b8c4884f709ec1c142778c5a5282139c09f055d09ae1b7811a810306cc23a89730101046e09b8221133e046a133c3e313261f249da423faa7e546465542118a8618f44274073842215142ac40718482293a037c0ed04820c8c18383d300db03d417f406b80d601b448b826b118101b6120806d10d624ac04f829e80d724ac03889230016099c48b8273100a1dc43df823f1256010c036886b00d601bc0398475062a1bcc04f8905053e149412b890f0082026a139c92b001649aa133c5d70fca4e72038c06d10d624ac037807104ce245c0c888c11f9623b418a82d506fa243c1c3853d065d099e460892b00da21ac03780711f9623b4a0988ad0eaa18bc04f88fe80db01b4460807100de099c7e588ed0026243c49593a31215099e4608267122e09ae127888a84cf))) (q (ReplayFast.packedGroup 6 0x6544748cef076d00b634084f5222a42847ba8e0f1e222ad416e81f301e201440778485263e3fac895848f227100ae0228279005900462b586a115be023c98e803d0f02018c001801121fe54fc01590db06960e840578044805743fca9f8c770d66440c45c83371a924ec46334011807a1a842b581d902d2046c28586bf0c82011443f400f8002009c4e08a7d00860d9c007818d24e65094332959f1a92436484490dd21a6183c463400f804e0d9c0218001138229f41ce959f21b2436ca9f81d90082003c20383cf00d214ba007c9c106ce003c03282991569003e1b390db000e0c0c8528297156900062a48027138229f400080bb0416082410281ff017a02a4057800f056204bc008800b0086023c143822b06c60bdc33a8593261a24f416586630a6a0024387941d08ce01942858831113900462a48001015e04bc01389c114fa02ec1058209017a003c0158047050e004417b8d4919610046351836729a20042023c9c114fa15ac02287731fbe1a84165828504e100ae2a48001015e009c4e08a7d0176082c054800f005615ac02286a12b3e0d9c1428ab50532019421890d68057000405e80af0056100c99b8025119500ae4e08001045602f46558a7d01760a1c2a4820b0412081405480a506ce0bdc29a870f283a01947b28c768003003c01389c114fa47542a491970aa2170405f84a9095a4ff40978287000219ec33a888726fa0d8c0234001938217042a884ad0cca29f401380bf09524ff41438549232e04bc25280ad001e0ac42c98045048249d4020868b0d46120c443889706564df405083d1015632ac75f80b3005600041488bbc805700ac2ce859b20c1000623588ef000102ce39180eb08d63212055c00b296602ac5ce862709dd02ae00594b324ee09d410386270df1028619582410142002c092880505ae09d4a598c210c4e30b2050cc77156a321416084b50e4500b6471895f1e9e2202007d197004e47544b780ad005a482c050836f004e27040ac82b5028a003a050c67d0cf20de2016c0ad0a9225bc4e0867d0b26009c01680a100ca02ac18f8209069e4cb42e081c3066e0ab2055c19b1f46064a050c8cb020604247a9402d805a0fcc1b3402d80ca04bc1b3833d115e0f2c1694027804e270401691970a9202b405080ab01be02cc49884ad025e0dbc0528cab00163f840d490fb05020722059c02d0a92009c4e08a7d232e19f418a831d0b26010c0f38b0f001a1ddc1e5826a814300b48cb80a0804f00b40568026814302cc33e831d11960282059c9c114fa09f449885c1095212b49fe8afc815b07fc4b78549232e04bc1114027805a1524013919711960c7427381bb04fa221a013c02d0a92004c05680b3004d037e6d185d3095a24c2013c02d0a92004c4b78607138202dc056817f095a33d4332853522fa06ec59d81bb1382164c00683cb230e0b4c285819d28160d241a08026815b152405b8e5b196102ae4e084a90aa224c40578679063a232c3c091ea805b2704056802d014202ac3c086790d42037c1d791a3017e267206fc367000e010ca1b85950ba618cc32484a301be2ad44368297107a45dc81040df800e038485790e710da379c20a81dd15c102ae056802d014227048f580df008602ac07983cb06ce142c48d8caa81e752ac4e0859307022bc4006810f2a2d02ae06f8043138200b48f580ad0b26006c53e91d9179a380403280f301560e8c5ad8b4325361992055d1d9015503ce5e691d9004200941e581d7273e132c332806304d62b9c16940df805a270405683151afe03cc1e583b3255a4ce41a180630a16461c1af80de81e70e6418a91dd1382164c0068383035e043c0838101113603cc032816702ca002c0c9815921f503ce18194d9127a0b2a06fc06704420ad2050c9c114fa0284144831515f902864e08a7d014250941be829d075e1752050c9c10b26000c53e91dd062a1a840f690c10b7202845aa953b021e042c04f837f242615bc08d402d938202b42c98a7d078a00b414e8e0723e2484c01e402d938229f4016808ba6120572016c0f3138202b406f870d07a20f3c203801b056200b410e8fdf083604e435081ed007a1afc045953f04d60d040ca81610e6203f210ec1c30273010c1b3887e805b3e7421885d3038619640218367005903ce1e280f281bf0f1406f80f38c26232c578947e81bf27041e283cf003629f407980df23b22f34202809116860e8c055c0af14de2bc405540df9382006c53e91dd1196037c0dd8bc281bf477405680f3072e0e6469788cb062a27042c981390eb61a040878b1f01be199209cc9c1079e47741cb83991a5e0c54203801b05620d5409c830309460c9432c821d02ca12bc00584170836089c44e413985524e22079c3c50539037ea6c80f2815b3d1405686590b1e0b1a056c67b003614bc06f91d9065602f405680bf070e19f4a1b856b13820ac411f91eb093a0f3c4658665051a090458f9275020e06bc080822307a200bc10e80150ab653147648138851b15ac14f821d995654fc10e423f815a12bc33184c1097e018c2c78091059d037e33e94370ad619d433d801b138229f417e94d10a5e02ac5728665047e33dc06f858f059d08fe021823e81570bf4a1b80a9073202ac11fc28d047d0b7e642862719590b5e341878717390b4e2858820855b31b463b915d1006) (q (ReplayFast.packedGroup 6 0x41ca56863314fa22942b687ef00a2080c178865700c619641d18095000e023c00a8cab0b3e179c73e87a0805b041c6cf9333146202dc8c9852b236200b2083ca31016e041c587893b02d232c2083ca31016e15b40b3852f1b3e14c43a786a31462008c05b81670a5e15b40458d9f0a621d3c0bd810714960d620bdcd9f0ada055a0b3cd9f02ce3a9a0b4c4591571059e51880b702ce008c681815d0ada0024525875b0739059e8a493cd0a6a06dc4b7822c82bb452450d80f482b74a741018530829f32c429741459a564992087c06f0599042e0a2810f1946042c02182c91939051665181910217053c085862902b5042e0a78ca3021e059c0ae814518b6027c085414582ba043c596814f0c02328c09288050ec205a4931824113860a7c0a2416982ba053c651810f17a2027c5da862713d5059e596810f029e18046518371062a056c312810b02cb0364046899b294905760a786010e96328a0a7c14f165a328c0878ca10592539464e415b9576328a0a7c14f193a043c0ad814f194604ac0ae8ca101c702341e680ef118a038c289808d01de231407183cd29120144492896b059617fc033865b10b505766518ac918f9056e0a78ca3002a0494087815b122232746508c27005e09cc520823882b7053c5cb810f1946049440287610d06498c12089c30fce32743158c7c829f328c09288050ec2043c04f829f048204e45cb9263184d0516651810f001634949359083100a09044e1864b19d904e6a098026821f2e5c6518139193a043c09288050ec2324c0a28c2702f6498a0a2c10f028732dc6bf4139972e28942d3802f07a2293c028824127762384402880317e21d843da8323192607b48db867123ae327a087c101023e3052085c601001652cc3138b491882009c6764109939a28da081c6750c3a191c310845b0c0219648f9829d0ca2195c02d90af293643d4915909282030cac08f804302022a841208b99253e3dec55f41018656047c64a8a271232010c5cc8dfd005e457477a8805100620343df87cd079a075464e839301fb1dbc61440fb8af6008c18d80b3009a218a079ca850d12101c5389333079e01a456783870c5e0abca5640d183de3022049c4df0135021e29e826680df021c6bf831519ee0e0c4b881af1389014663b8051012601bc638868301a2049440280630fce134c079862913ca2be42d383d3167103ce6388b9d1466169c1e98cbc81a331dc0288042812731dc0378c7100a21a0c0078027024a20143b087e701a2189c049829f186221c45d04093813e0f4c5c78c77024a20143b08093143a29b463540d1804e2e7461d926304820a7c1e989c3197a050c519406f80a231dc3418043024a200c406880722be1f3403784670fd2294c312893f01e628cc6368b010a7e1fcc9ec80730aae282c172821501a103ce0218b9d024a20143b087d100160732037cc7700a2010c09288050afa1a0c52a87e680a301446388c770322014463b8683024a201c3f48c710c5603cc63b8b8f00de307a079cc77024a200c8af80151ef635fc1c38c6918e6217c5868c6e81e3110c01740ef86025292071c12d0f3901be3ea8aa480a331dc3418051024a2014403876100de2e3c55282490652038c00b8c6881c70ac463b8125100a1d845528f25235219c40778ea700c6038c00982a10125038e63b8125100a1d8455291a90ce215b41e980e281df018c2b68c77053e293c049801301c704140fb409382b6283a037cb8f164a31dc0288125100a1d842b689c10b2609049318c1f13824524028856d18ee049440287610b26090419183070652044c031806f010a004c15b4051971e31dc0718a4f0482024c5f4869303964a7c41485db07a6014405d8be529260742028caa51ef60142071c09317d231dc03180e30482367c4e08af913ca169c59c40e398ee23845c7409381de31dc0718be90d2615b42ed85f7154a1a942c088050c5e1d846a08ba317422eac04986d3174e004c5c240ef98ee038c5f4856d01de03c45d18a3122ae024c5d340f18ada26e42c940ef98ee038c075d3eb2665038e5f48683149e09041e98b8f03964a7c00b8aa51ef613a206fc1b3052502ee4e08a7d01f6003a023c9ab030a011a059c31b070502b600a909681572c540ed40a583c62e62050d137228e146c7d5408f81c20cda028c5e50bde2cfa023cefb1aca103c7804045873a00f60049332805b292c004402b8d06010c09288070fd2000c14f8241004e003c092880322be002c3418011057a1a340158275185630b4313893312ad00ae09282d71009000e16f802700062e7c344802b294209048a0402b98b2319436a4011824a0a7c40282410ec21f9c008938517390046005926306521be431380988007003c0008027138229f42b5931d011e1a84120801106de000c0e185d10f02106c20b864907a208bc01680e3005619fc1f980770a6d00b62038161138215ac56f82b1038a00b403a81d9279d00b658a82da8007270453e80270002003c008836f0d4215ac56f931d00060cec19f802d080e1c341e8822f007a0114a4b812e808b1a044bb9205029e09a201ec161004e003c0478001263a09044e0856b0d4229f4158802b2a7e038c6a2893d1fbe3e7407e402d80220d1419f833b263a000c1b781610ad60904350808f0656018c015953f18ee00b40b4850b0d7e) (ReplayFast.packedGroup 6 0x2a6a023c125100a00540de4023804600648f08125100e1a0c0858abb134a011c3418125100e26944028015003201945c381bd1535019600c805f9722005400c857d0faa240a023c62500462a840928315021e14f48ca8ce0808300640928805002a27e45d881bd158d00ee622926317710066020874b003200540928805007606f45598041803200ec0208125100a0054120911c8083008c0208047138602b2023c04106de02fc0288169078e019c023804f00ca1984289805e80cb01442898764809f10048c8907e808f144c110829b10ad0106011804f058e198c0b48f7b0046006405f83030212014401d8125100a1efc00a857d0bfe47ac0478065008244740f8810b0a92062417082bb008e05f452381730642071c13285192781013e05f80190046035c18189c3009e04268ee8f7b01f203ac45388db08a2191425f84ae809f006409288050f560424020c457009e23ac02040d7858e008a05fc019002a0494402803b037a02fc1e6802f100a035c4e840bf8076006409288050fa2005401189c30482445a056c03b07e2091201dc0ad02820064461803b08ae004c0278041a0fe047402093d3279201340df937d23aa19d405f85cd06c500ee00c8141015a042c092880d0f9a200c3da915f100a1efc00a94c501ea3f9c1c382e51afe00ec2b9907f020a10fc26a81a10a4500ee0858fe7298a119c47d812d27ca33542d980d500d600ec01f850711a102b60118141011a00640928805118a05a401780ad07c613340df810a82d3008c2be812b01c5050600c8b9d0c4a2aea09dc22d061d04b60858b9b2ada015207ac1251006457c00a8b1723be3fc43198140816701342da810a811314bc08540839152042a011d4e515ee020c08f8125100a1d840118a6124c5008ea7280231625020e07a80890166020c1e680d2821303c408540d380aa24a40174083a9ca18040c880150046014406988ab034e2c64041810b03162c6a069d4e515ee15f407a876108aa498a059c19129ca04940698b26804715f4011819129ca2d8c059812d021618ac092880d0f9a004c084870917be2d1a096c1eb024a20343e693e481672d8c059810b0322049440687cd100a1efc3d5801513524f9429e8ff1041e172c1c38365005d02ce32789a8804702cc1688023025a08a45508601079a036c00994e500a2047c09288030f6a457c40287bf002a042c5d691df109e0b9459584d50c22475c11b9150825b008c08f8125100a022634185b70fcd008e01180b30afa0644a728015024a0c54a5989490c9e042c09e8b50804704b4a35819108ea06942a4821902760f1c1b2839702de008c2bd841f123e1144044879c82770644092880702160c54a7286830fd218ac09e8b46816702cc08f801529ca290409d811f02cf049440287ab0026055a09dc9e70b4e2bea059c61308ea059c0b4810b036604ec4b980b3005105a60c88315038204920b3c191024a20143d582a702af110c08541558c56162a0a9d149008a020604082c8829349b409241419616042a08dc689073d045e009810a81e70b6417182a280ab243464d8683172a01540288117019e049440287d10ec203cc63d8aa10482498c1918c250cde52c464a85af0c962cac04b8c9881e7046c64a8c9b00aa033c09288050ec22e540a0866f01e60c8a0a0cb95023632540798c9b00aa033c00a912d0249046e1e98b95022e288c03e8c9a822f01540a08c9b0d1a046c02a8051172a24342f48f2b022e2caa08dcc7b193601540678015023620343e6880b0f1e20143cd87d100a205242088c9482930154031414180c6325208dc055193603f609280ce81eb2014092819080ab03d464d8055192a03f45ca890d0d1a3cac9358b2b100a251c63d811788fa09cc64c4107905e498a07acc9b00aa32545ca8a23023e049440287610f5603d41e68ad1005d03d664d8055192a047c09288050ec21f445ca80fd18f62a84315824108690156555805514462e5464d83d100fb169c017405580aa2cac64d8b95013e0a7c12081391991015664d8b95049203d463d862f00fa01545f740f581ea0f3c64a40f581fa3e243e88ddf01ea325a07ec015028103d65ca8c9b049e1f442f585d71ef63262079c24f155503ae8ee8d7f01f22a4444640cf808602de01b80b7295a18cc3468a310d52042c401915f1fcd02de01b80eb006e052405b8f7b008502de01b804307a648f41b3802c806f064464a8bf30d26014435488030f6a20143df8101006e010c05b89af025a033c08581a501f9033e29d84d522a6475c21f907f194902de0b0836d0a261c02053cc1122ba200c8af804324ca2cf41c38471126d00de0538101006d029e02181c5005e2fcc5cc830927763bd44028803022e1d843b887ab0ed202dc49b8c29131a208c45d946f05c608c429c81f5014d02de9dd80b71009029e31984430c02042c053897d099e31fa05bc04305aa0f8c085408b8026315202fca0121f500f60858f7b005b15b4016861c80674524020821b01162bc4498402d9b3e15b40ab803d05e218cc01683d1146245243228659253a041c05b820321d60554297822d01ea0dec04d874f012a3cec34580cf10da0afc02f8033023617940d440cf8f42033c07941078a62392c1ce92fb12b2054c38b403d946200f205bc52d266500b65189333001228c405b802d0a62)))) (q (q (ReplayFast.packedGroup 6 0x14fc33680f31416437c06a8176807729240908d00805b006400b8261154205249ec808b148500ae0218021802e0064597801704c22a841e680fd100a1d8400885ff0b8a0064005803904923c940108013148615248184021878e0f3402888db18c2409c1f48c54802f00ac01c82490016005c02f8125100a1d8419186711006457c3df856d0165005e01080390056092400580110d0600b41e88051016e0494a568805100e18cc3b09263064619bc00b803b0b5230fa016c021007200ac1248683005a04944038017008d00b600580cf0bfa0112010c02b0d0600b400a8125100e019c010801709dd00860338aa123d200ac01c8249005a049440287610652044c00a800b229200441e880510fea01c452284df27c64dd40ac92fd001211641a18355004233da038c067154247a4547800a80cf002c015802d0ada004c0858039049204944028761064619c4082800a805b0d9c005801100be033c2fe802d247900ae01583d300872ca42d389e28057004401c802b0bca2cc2015caa10056010c0058407266601a4a5683871281010e9d58aa080570904008800b24d620143b0832902263a9c8f4856d22920f4402880cf0fea48f452284df27c64dd420f8159001252b422c815b06864ce41168021811e038453f401f96020152008cf7b0017019c13f800b003e00441e980d28023010c09288050ec21a0c015815f23c601c4008401f801609fc0338027003e00848f1906302421bb4314862f147500860b38042803f019c00f83d3005d007e033802724e209fa005c0670016009c23a400b80ce09fc0218125100a1d84005809f0de60a7c561824124c62592005c06700c609fc0218125100a1d8400583cf053e057c43891e28017019c13f801f09d60d1c0318043024a20143df87ab001604bc465810b0a1a0e1411d8182803f0d1c0318043024a20143d5800b00ee007c010807500f202bc05883cf26a622c4286800102c6522c085820d10a202840c7941680cf00646538067012a002c935880d0f9a20143b887612966015400c8b3d27b21814614884717310256005926b1006457c403868d00860c5404a810b1fce4f7430186a6812b002c00c8013130631fa033c0670032289a03ec019185101ae00c8b2f1e4a2e62033c0431066019c0358125062a200c8af807d021654540d9838727a2277203ec807003204f49ee8ce708823472035c043062a0592033c067006e049440280190d0601ac0338833003230a401b8125100a1d8400c81071731019e41980671386010c092880500321a0c035cca7230631fa033c833048200e40218125100a1a0c033810b2396371403587e700fa0234261842309060c04227813315ca2c540d68c1280fb002c00c89ef210606d4631406b8fee37141e684df0d961f1412e81ad046a237c3b6845f029d019e092880d0f9a200c8af880b0e7e201412084070ec21f4434187e7001600647f393e51fe2335407981e901aa019c63188f70c4e01aa033d263014900e603e8067007202540ae8026812b01f401c8067004e01ce085853d1d0e52b201cc06700e6045c934853d00e600e403e806706e24eec66a882304da2014406848d070e18cc17287bf0f9a4f9406a81e9012a10fc28f852309ba068c90880a306ca225204ac3d3279a11d44eb407380e64eec40287ab02ae4eec403807d053e00e40338683012a272c00b89d480e701f414f8f7900ce01cc032803900fa0f444eb409583664c42039c0390d0601449dd880700e6042c04a8ac7002e299a04ac0510072019c34180cf09be0c5404d89cb13aa2a9c4ec4073a77620343e6807d0a7a33544f081e50de62b1a01cc68d00fa1a0c4f58039053e090404c80cf024a201440687610f7e01cc3e685a724ee0c8c55b8671012a15fc085409580fa0a7c12080cf024a20143b08323061a044c033801523d2071404a84df148a4dd46a68051038a040c9f991f3053a016c4aa860b1cd2023a04cc9eb007201f434183d1156e169c9dd880500e727ec52d403980fa00e41e78050807301f404c926b101a1f34401915f10161e3c0338371077e01cc02f80130656042c66a8ff11fce12e417283950ef2028c01c803f0825026600a805e80fb0064557406780322abc53a809900ce033c09288050ec22a5c038c07124c5019e03393bb101a01f44eb87e113b101f603e8a74813329d403383d1015a02644298a88813349ac40287610132498a056ca75139e169c54e4099848202d2033c09f053e09043798a7500ce49ac40287610f56498c6cc8a9c80cf0a7c1208a75002a2a0434689ec80cb020423a405f879e033a020c043019e0d1c1e781528047137c270867b12a500660c88125100a27e400c805f0046047c0a18c7a8047008c02f80190256064402a804119020c5459e80930c6a019202fc0230032017c095868d008223f46108c7b190249ac2b08805100620343e887b50f9a2c0429f8211071e0e342c393d92372066406a91d7018e2e4426b84d904a6091c065406591fa042c0c5819880bf047c00c8aa10482005461090831721010600a81908047064400a8125100a1f4401182410bae1eac3b08019008205545c88c8315a2498c0338a1e808f04944028761002a498c04c4023802a52cc00c862b00be006455080230c4a18ac28b8065008e08cc5ce406784723082032cacd05aa) (q (ReplayFast.packedGroup 6 0x941a681110002174420291b72a32026a00cc1fd006202cc05f89c10031015e5c183a08033006405981fd074252945c14019800e07f401880b3073a02fc2ed82c3074214a43b680b117060b1c1208fdb008e015c3a88018817f4bec33240b383fa02cc05ac9c7044502ce05980b4816f09cc06c954e816b07f409c86f503a64d4a059c139016900c60fe80e9044600c409c80b3016b2d0c16381d326bd02ce0fe80e9044600c409c94850b8e34bc0988b6507ba187c01a4031806207f41d082ed0cba02be4368016806307f40748223290a171c1d0876d05da52941639299230209642108031013500de23b94a10bc200da050c53912aa46da049c0ad008e001c1e6805110b217b400b4035806a023404980130a92006c0624093806a02b402380071a0e024a04bc1b10215024e312804d00d21d8c083407f8ec2041a01ac047015a001c3128d07006a01fc02280690dd6015203fc0351166011c05680070ac6341c026804500aa0c2406f810b012e04a201ac0ad1a0e011c003805500fe158c312807300b2013403486970a7e1b54845830b2942490431d8639006a45ac123838f2542136426b84b701fd01fe0568047000e189402a83150126042c8db807f01421f0c34b882b28121ae203fc11b22be471c932807f250d02b61e986f30005029e34a885f10fa209a003c00719510296003826a8007001c0014049800e0122051c0071369028600380c880c3001c030409b800e32aa04cc00711c9025e0038a7a812b001c5d7408f800e234a045c007111d020600388ee80fb001cacf4077800e147203ac007129d01ce003892680e3001c496406b800e3162034c007185d019e0038ce280bf001c602405d800e33aa02cc007190901360038b9e808f001c6564045800e2fe2021c007166901060038c488077001c6294039800e28b201bc007154500ce0038ae0805b001c538402b800e280a00fc0071509005e0038ab4802332fc085400b89be042a003c00b002e004444480068033191c5034011800e005c0058011002a25ac12e89c2802b02346b1865908450046008801500f900463468019002200e4652891318fe2e6455f952521065244108880b10061a9c12682430f6a007c1c6838f004201541b491b908d212dc07f84d70ace0fac1d640218a7e015200bc0210022006465280170056008400a803900325494369880512c62e2a00bc021002e0054008803900322df45f3805d18321794841402b8042005c00a8011007200644208b668043005c0208006802f001c00580170ada0d1c04f86210c3a00ac0044017802a04944028761007201ac03e40158016005400394132292020200ac015004200b400b800b06ce09840088039006619fc33c867d10ce1874328828e80670df414587b308660a3a016c01700423eb45ad8f95001621d4003803906fa0e04130867d0366187431081790a9e195432d82b301ce097a010c017000e002c01083010606267433e861d02f218cc0d585c307010086a5282c705aa087a00bc00b062a001c1c1837d035e0e1c58b86330dbd005600b800b000e005401b8125100a1efc18a80190c3e0e0c21f819f0366042c5218522802f001c00a8037062a00e402885ef003218cc58b83872032290c427401580c6001e0058017005a45240198aa1000e025c05d40078042001c0198aa1048200540678125100a1d8440187b500a20c8c33887f900a9008600380331542090400a80cf024a20143b09263002230aa00ac02d002e00cc55082570482002c8a480070072101c4e083d115da021401280150bca549484188050ec21eac19180210ce24f342768633167a312a00ac00b005a45241e88033002e27040428aa10022090400380c1002a016484189f1189d00ce01683cf007201442f7800b005a0f4c93588050f5615b4022802e805b00b4092880d0f9a20143b08015003200444de8007002e0ac40058601006632944898c29192a498c12080db293a084429f8b3d160218c49ec90df05ca052a019c02d1afe0e1c00c8c5c805b006408080a6800f001c00c8b98800f002c003803b05050086034876d11aa00cca6a4007802200b45508da7002e00e401080430176001a021c0430216004401c804713fe0ddc5bf4043802200e40218b9b008f1b4c5ba4043802e002c010815d002200b45508da70072001e0fd8006805b00440058039003200b402f8bd911ba2df450d86d3171500b60168020800f0d9c003402d80e6002a010c0190085005e00c8017005a0084021c10116f90086016826101b6005c00c801117b223640108bc90086101c0cc4043803200b400b8bc9024a200c3da880b0fb200445ec868f04c22a84010800b00a217fc1f4956d0086042c2af867d0cea0aac58685ad22520e1c1318ebb0a25010e0288aa12ada010a022c44300870134085402d805a0084935880322be002c999845702163f9c01dc633295900b6346801700160084a568633167a3454353402b870e18cc58b40218016005c008803900321a0c00a85e517b22c144ff856d00be03dc5dc4017802200e400c801704c200840158249007600b400a85e50202306201dc019026e26041948ecb0ece0dac4078124805b058401c802b0492008400b826115420064005926b253e420c30a88051016203406887610e7e1f348d480f50ce200b40f4803b167a) (ReplayFast.packedGroup 6 0x157c1998f7b0c42026c55885610b32168c00389c12211002600a804d09a2009c00989c1009e0e1c00480590c4e4ccc023404f86164f8405184d10d5a2704053809b1ef64c742b58adf008e000c120862700c6492462380750e1a067c08980aa804f0064356805f00fa18ac3138007008e27047bd80a7013500560278015009a0c2c0298027000e1894023802f00ae0204985404f804e01240274057810e023402d84830cae1ea41ec4053804e013a00ac027002a013e003862d0085005600a8049803201a200ac055005e009c0038625008e01240268b03014600e404680ef118a049c00a404994ae013200ac4c3002a553c4b58b0e804f027c024804d00aa00bc01380388093012402386290032010a024c3cf0a160f24027805300923dec04d806d00a9014e02d9332809314f40b69126804f048405c80688037009c40b93d68033019c024800d0036001c0238625009a00bc0408294801b003403380070092011c31286850036002c02680930ffe016401c80550f9a00645ef8113009713e406680378052185a006c00d1afe012c0cf8067000e012402386250d0a006c026803701021abc29e87671e6622d201bc04d00ce001c02480470ac618943428093006e0152024c00d2956019c00d8d7f141a35d41be83810c8a19fc33c831d00a655d404781f90402015c05088a70eba0122047cd752956023c11640539ef6026c0068d7f0d2a0df418e8d750c66006c0268a0d2956014c06e914080a7044c33c83070cfe09045b5832700a61d7c29e93fe811f0df418e8381141a02a4802805315e1019e05d800d1afd01960728046803f006c23a8f7b0136001c033821700ca007a033c01b0085019603293e9000d019600d861300c900de26a80370882298a01bc05f0d3e09ba00dc01b006e012a00dc01b009700341c0401b833e04e4003801b014a14f4057808f006a012c03340af8a7a00347bd8a0d1aea026c21f86330d2a42349e040a58272001c315800d014a011c6ba804d0c6619a408d40a58272001c31580a5238e046c02640a588824f0200dc00d029a266430980a5011a2d0c05780d900360c7473f8505157a304a057c613011a2d0c04f8ad3090602f40d584c303be304c58a83b8814b00340a6809281431fdc4ca4095800e093c02640918136001c2f08016810b10fc83f809a80a30f94028407b8812014203cc4b900a101de259805080df17b4028406d87d20142030c5350215016e22b810a80af06e4085405388b6042a01bc1b30215009e273810a804b1a144d24019801a1fec183837c801b00640068093001a00641c380270132001c34280a113be015200cc00d003200947bd809b006e47741cc8315070601b40cf80070ac2014c16582cd06062b94a2f824101d605e411685790c3e224421f8459021646dc29195190f82176c6fd4053801a00640128037062a0e0c1cb839923ba01bc8a08945058a014c0dd827b13421b7c11a805b0ca202ba029c00d0032009401b91dd00de450418a806d072e0e64a0a4037801a006401291d9179a079c01b809105aa535411e4037801a476400c802516860b344ce867d06f6188445480bb021900967bd809b079a009402880370212090405d9199000d00660068019079a00dc0128109047a01e405d827301f60972012c3032821006600c831500da004a00cc0bb0027014c003400d80263dec04d801901da003402c8007002e17840b54013804e003404c8019058e0b3403d8301060647840098025133a079c33f837b003614da012ccf7004a05fc0614013808e009c0038563001a026400c82c7059a01ec1808387002626740128095021646dc1c38027001a011c003856300260e0c0cf85210f8620ac00c82c7060226742a4846123c211cc32c865f06c20cfc1a18d1708f1004e7a18307062a004a014c4b500a100660068019005227048a480848053001c01480538c560162014cf7b0136001c1208561147100660068241008e009c00380590e8e00ba009c10b236e01dc4598950801b004c00c800d0272304ca52948902e2198c05b400d801a014c0139489002637143fb82130051014e0068047004e001c2b186251e86004c08582c7059a01ec01784d1004a014c18388b322d5014e180899c804b3d0c18a83830d5e067c38f80390102073a006c00d079e5224012814701ba0e6409d80f8804b00341e79489114e0064012867f0cf219f418a831d026a18744b88bcd0eba0bc49ab804986ce0122012c3cf002621cc0918382801b004c00c82b1004a001c4e0802707924ccc6cf914903c252b4052800d065648fc0a88d5b08fe142c8db82a4804b0144009810b004a011c7bd809b0bbe158401780370482161c3eb87b1088500de0a3810901b9009630080248063499402a40258026042c02380270126001c68386250fd21eb4078401983fa00645ad81fd00320c0c012838729a600c418a91dd045a25ac1c1861f035e2c3a018c035005e051402a402585d200660fe80b300ae02cc00c81fd004a02fc2ed800725f652941638fb3048225ac04c8052804b52140598019000e1a140fe85c70cba0e7458894a5058e074c1208fb30fee15a44b593070136026415c803700c100660fe8019027202d200cc9c1003207f405f80e9044a088c0c08175013e52142e3806307420e743b68b1111960bb4a56834303a6))) (q (q (ReplayFast.packedGroup 4 0x190c39c85cf04ba17ec32f871d059d0076026800700b2005c04884988037000c00f8068802b001c009c04d27d2010a002c25104ed000e0018019000a001c342804d00720164034862b0616000402a87fb013a044c08c800b0095000e02180050116001c34280030fd200ac12885888007001402c80050116001c3428003002d00160028013002a010c003862d08aa162a00ac0050fa6001c3428adb0085004e0028001079a01ec0038001079a01bc342802d006618b430b400580020f34003800500de005a002c04900020f3402a803900da026c0008055009a001c00b80950eb2498c023875f238e3d2400240118002002c342808300c214e402d92410c4a011a002c005001f002c02d8cb10013016c0058088800300bc000898900a9000e1258217277a021403240018002000c31780428007005402c4001802a002400780470132189c03a80010006004412a400f8092003c0e2802f009a020409f400f801200540098059001e00e2009c01d290a196436f400f802a18ac00389c100c6006c01e881706de0d9c04b8182801300640048015008214f401d806b0956473a004c015005e1344004801906560e74009800f0131004e356801307161a6435b8633074a151c1888427295a1ef4003802500b9004e34c838b0622209c41484930ed6) (ReplayFast.packedGroup 3 0x15401c8011008e016c00786450c3d004634b830b0d0a158c31286172942422c8b5807900ee091c129811509ae03fa004c00700121a5c02a40098d0a0004008819f1dd61dd441686af0d72189429c8009008d0016002804c80171fa43dc8610800b007c034800700160014021400b803e01a40118001003e01a402a8071000601fc3db861100160f1c01a8acb01c5000e0038001007e000c0268015003600741e6807f0f92209c02a805100da14fc93287f30aae15641c6807b029621644bc402380fe209c03e8030803b016400e80550036001c342862b0dd6011200ec003002a00041ef803500460074350907f0ae6)) (q (ReplayFast.packedGroup 2 0x10c02a862f006e00041e88002800b000c1e980008007000c02c8015003201a4003804d04b61d9c931824f002d000e00180070d0a00240028055008618b400540058032002429e80050006015401c806909aa1a5c0c385008013001c0008009001a004a004c04d00d2001400083cd000e00241c7838d00e6) (ReplayFast.packedGroup 1 0x1800107a2001c0268005000600044e080ad1b3e0904003801900b200840348029032e155a003c007000a0162003c04d0d12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41972 : (runProg 6 (evenMask 217) (s41972,get4 s41972 0) p41972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h46 h48 h63 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41972 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R Z7491 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4948 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),Z5449,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,Z6872,Z2719,Z2719⟩⟩,⟨⟨Z269,(R Z4116 u124 124),Z7632,Z269⟩,⟨Z958,(R (R Z5083 u84 84) u90 90),Z958,Z958⟩,⟨(R u98 Z1963 98),(R (R Z5603 u32 32) u96 96),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z6997 u28 28) u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4429 u32 32) u96 96),(R Z7767 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1212 120),(R Z5200 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2210 u44 44),(R Z5755 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3417,Z7156,Z3417,Z3417⟩⟩,⟨⟨Z584,Z4745,Z584,Z584⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R Z5325 u90 90) u124 124),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨Z2573,Z6761,Z2573,Z2573⟩,⟨Z3627,Z7302,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7547,(R u65 Z30 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z4981 u32 32) u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1851,(R (R Z5510 u32 32) u96 96),Z1851,Z1851⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),Z6890,(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4168 u84 84),(R Z7685 u85 85),(R u7 Z316 7)⟩,⟨Z989,(R Z5110 u84 84),Z989,Z989⟩,⟨(R u71 Z2013 71),(R (R Z5628 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R Z7043 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R (R Z4454 u32 32) u96 96),Z7824,Z459⟩,⟨Z1296,Z5231,Z1296,Z1296⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5809 u107 107) u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3469,(R Z7192 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z609,(R (R Z4800 u32 32) u96 96),Z609,Z609⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5352 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2625,Z6791,Z2625,Z2625⟩,⟨Z3689,Z7378,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3986 u90 90),Z7583,(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,Z5016,Z864,Z864⟩,⟨Z1879,Z5534,Z1879,Z1879⟩,⟨(R Z2848 u56 56),Z6925,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7723 u44 44),(R u71 Z333 71)⟩,⟨(R Z1101 u30 30),(R Z5133 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2062 120),(R Z5672 u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3319,Z7076,Z3319,Z3319⟩⟩,⟨⟨Z503,Z4498,Z7846,Z503⟩,⟨Z1373,Z5254,Z1373,Z1373⟩,⟨(R u48 Z2408 48),Z6714,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3517,(R Z7236 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z649,Z4862,Z649,Z649⟩,⟨(R u98 Z1739 98),(R Z5377 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2651,Z6817,Z2651,Z2651⟩,⟨Z3737,Z7416,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4052 u84 84),Z7613,(R (R Z188 u66 66) u84 84)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z5060 u32 32) u84 84) u96 96),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1921,Z5572,Z1921,Z1921⟩,⟨(R u120 Z2923 120),Z6954,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4306 u90 90) u124 124),(R Z7749 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5713,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7118 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z546,(R Z4590 u107 107),Z546,Z546⟩,⟨Z1392,Z5286,Z1392,Z1392⟩,⟨(R u57 Z2509 57),Z6737,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7275,Z3564,Z3564⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4921 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1767,(R (R Z5413 u90 90) u124 124),Z1767,Z1767⟩,⟨Z2670,(R Z6843 u28 28),Z2670,Z2670⟩,⟨Z3801,(R Z7451 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7500,(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4960,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨Z2729,(R Z6878 u44 44),Z2729,Z2729⟩⟩,⟨⟨Z288,(R (R (R Z4138 u32 32) u84 84) u96 96),(R (R Z7643 u28 28) u85 85),Z288⟩,⟨(R Z967 u84 84),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7017,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4434 u32 32) u96 96) u107 107),Z7780,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5206 u90 90) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2283,Z5764,Z2283,Z2283⟩,⟨Z3425,Z7165,Z3425,Z3425⟩⟩,⟨⟨Z588,(R Z4754 u84 84),Z588,Z588⟩,⟨Z1564,(R (R Z5331 u90 90) u107 107),Z1564,Z1564⟩,⟨(R Z2585 u34 34),Z6774,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3647,Z7325,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3883,(R Z7557 u44 44),(R (R u65 Z34 65) u66 66)⟩,⟨Z811,(R (R Z4986 u32 32) u96 96),Z811,Z811⟩,⟨(R u98 Z1855 98),(R (R Z5515 u32 32) u96 96),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u62 Z2781 62),Z6895,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4182 u84 84) u124 124),(R Z7692 u28 28),(R u71 Z320 71)⟩,⟨Z1032,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7051,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z470,(R (R (R Z4462 u32 32) u96 96) u124 124),(R Z7828 u44 44),Z470⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5237 u32 32) u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,(R Z5830 u124 124),Z2334,Z2334⟩,⟨Z3488,Z7200,Z3488,Z3488⟩⟩,⟨⟨Z626,(R (R Z4828 u32 32) u96 96),Z626,Z626⟩,⟨(R u1 Z1672 1),(R Z5357 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z6803,Z2634,Z2634⟩,⟨Z3707,(R Z7392 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4002,Z7587,Z141⟩,⟨Z875,(R Z5023 u107 107),Z875,Z875⟩,⟨Z1895,(R Z5540 u124 124),Z1895,Z1895⟩,⟨(R u120 Z2857 120),Z6930,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4270 u90 90),(R Z7729 u44 44),(R u7 Z337 7)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5142 u84 84),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u120 Z2075 120),Z5683,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3325,Z7081,Z3325,Z3325⟩⟩,⟨⟨Z515,Z4532,(R Z7850 u44 44),Z515⟩,⟨Z1377,Z5260,Z1377,Z1377⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6720,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3524,(R Z7244 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z654,(R Z4892 u124 124),Z654,Z654⟩,⟨(R u98 Z1744 98),(R (R Z5384 u90 90) u107 107),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2657,(R Z6827 u85 85),Z2657,Z2657⟩,⟨Z3759,(R (R Z7424 u28 28) u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4068,Z7618,(R Z192 u84 84)⟩,⟨Z922,(R (R Z5064 u84 84) u107 107),Z922,Z922⟩,⟨Z1927,(R (R Z5587 u32 32) u96 96),Z1927,Z1927⟩,⟨(R u57 Z2940 57),Z6964,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4322,(R Z7753 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R Z5178 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),(R Z5721 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3376,(R Z7128 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z557,(R (R Z4614 u107 107) u124 124),Z557,Z557⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5299,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2524 57),Z6743,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,(R Z7283 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R (R Z5431 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2680,(R Z6847 u28 28),Z2680,Z2680⟩,⟨Z3817,Z7469,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,Z7517,(R u1 Z16 1)⟩,⟨(R u48 Z762 48),Z4968,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5475 u107 107),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2738,Z6882,Z2738,Z2738⟩⟩,⟨⟨(R Z295 u66 66),(R Z4144 u84 84),(R (R Z7649 u28 28) u85 85),(R Z295 u66 66)⟩,⟨Z973,(R Z5094 u84 84),Z973,Z973⟩,⟨(R u7 Z1992 7),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7021,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R (R Z4440 u32 32) u96 96),(R Z7792 u44 44),Z436⟩,⟨(R u57 Z1248 57),(R Z5220 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z5784 u124 124),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3441,Z7170,Z3441,Z3441⟩⟩,⟨⟨Z592,(R (R Z4771 u32 32) u96 96),Z592,Z592⟩,⟨(R u63 Z1571 63),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u98 Z2602 98),(R Z6781 u85 85),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3658,(R Z7353 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),Z7564,(R u1 Z40 1)⟩,⟨(R u1 Z825 1),Z4997,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1859 98),Z5521,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2795 u56 56),Z6899,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4212,(R Z7701 u44 44),(R u71 Z325 71)⟩,⟨Z1076,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1076,Z1076⟩,⟨Z2030,Z5657,Z2030,Z2030⟩,⟨(R u63 Z3228 63),Z7062,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z488 u66 66),Z4474,Z7834,(R Z488 u66 66)⟩,⟨Z1361,(R (R Z5242 u32 32) u96 96),Z1361,Z1361⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5858 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z632,(R (R Z4833 u32 32) u96 96),Z632,Z632⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5363 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2642,(R Z6808 u28 28),Z2642,Z2642⟩,⟨Z3713,(R Z7399 u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,Z4012,(R Z7592 u28 28),Z160⟩,⟨Z882,Z5043,Z882,Z882⟩,⟨Z1900,Z5547,Z1900,Z1900⟩,⟨(R u128 (R u120 Z2909 120) 128),Z6935,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4277 u90 90) u107 107),(R Z7734 u28 28),(R u7 Z341 7)⟩,⟨Z1129,(R (R Z5148 u84 84) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z5696 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩,⟨⟨Z522,(R Z4554 u107 107),Z522,Z522⟩,⟨Z1384,(R Z5268 u107 107),Z1384,Z1384⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6726,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3534,(R Z7251 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z679,(R (R (R Z4908 u32 32) u84 84) u96 96),Z679,Z679⟩,⟨(R u98 Z1752 98),(R Z5391 u90 90),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2661,Z6833,Z2661,Z2661⟩,⟨Z3776,Z7437,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4082,Z7624,(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R (R Z5071 u84 84) u124 124),Z935,Z935⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5592 u32 32) u96 96),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u57 Z2947 57),(R (R Z6978 u44 44) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4380,(R Z7757 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5185 u84 84) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z5730 u124 124),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3384,(R Z7134 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z576,Z4635,Z576,Z576⟩,⟨Z1447,(R Z5308 u124 124),Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z6747,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7288 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),Z4933,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,(R (R Z5435 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2687 u56 56),Z6854,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3824,Z7474,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7526 u28 28),(R u65 Z26 65)⟩,⟨Z785,Z4974,Z785,Z785⟩,⟨(R u98 Z1847 98),Z5494,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),(R Z4152 u84 84),(R Z7668 u85 85),(R u7 Z305 7)⟩,⟨Z980,(R Z5103 u84 84),Z980,Z980⟩,⟨(R u7 Z1997 7),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7032 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z452,(R (R Z4448 u32 32) u96 96),(R Z7819 u44 44),Z452⟩,⟨(R u121 Z1277 121),Z5225,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2306,(R (R Z5794 u107 107) u124 124),Z2306,Z2306⟩,⟨Z3447,Z7185,Z3447,Z3447⟩⟩,⟨⟨Z596,(R Z4787 u90 90),Z596,Z596⟩,⟨Z1591,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1591,Z1591⟩,⟨Z2617,Z6787,Z2617,Z2617⟩,⟨Z3670,(R Z7360 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R Z7576 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z5007,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z5527,Z1863,Z1863⟩,⟨(R u63 Z2839 63),(R Z6913 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4240,Z7715,(R u71 Z329 71)⟩,⟨Z1083,(R Z5128 u84 84),Z1083,Z1083⟩,⟨(R u48 Z2048 48),Z5664,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7068,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,Z4490,Z7840,Z493⟩,⟨Z1368,Z5248,Z1368,Z1368⟩,⟨Z2401,Z6149,Z2401,Z2401⟩,⟨Z3505,Z7224,Z3505,Z3505⟩⟩,⟨⟨Z641,Z4844,Z641,Z641⟩,⟨(R u65 Z1700 65),(R Z5368 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6813,Z2646,Z2646⟩,⟨Z3719,Z7406,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z164,Z4028,(R Z7596 u28 28),Z164⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5052 u124 124),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1911,(R (R Z5557 u107 107) u124 124),Z1911,Z1911⟩,⟨(R u128 (R u120 Z2913 120) 128),Z6941,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4289 u90 90),(R Z7738 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R Z5155 u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R Z5708 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3352,Z7104,Z3352,Z3352⟩⟩,⟨⟨(R Z541 u107 107),Z4572,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1388,(R Z5275 u124 124),Z1388,Z1388⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z6731,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3548,(R Z7255 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4912 u84 84) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5403 u90 90),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2665,Z6837,Z2665,Z2665⟩,⟨Z3789,(R Z7446 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4100,(R Z7628 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z942,(R (R Z5077 u84 84) u90 90),Z942,Z942⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5598 u32 32) u96 96),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u121 Z2957 121),Z6990,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R (R Z7763 u28 28) u44 44),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R Z5196 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5743,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3390,Z7140,Z3390,Z3390⟩⟩,⟨⟨Z580,Z4676,Z580,Z580⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5318 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z6754 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z7295 u85 85),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z733 71),(R Z4942 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1797,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1797,Z1797⟩,⟨Z2695,Z6867,Z2695,Z2695⟩,⟨Z3835,(R Z7483 u44 44),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7496,(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R (R Z4950 u90 90) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),Z5450,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2722,(R Z6874 u44 44),Z2722,Z2722⟩⟩,⟨⟨Z270,(R Z4124 u84 84),(R Z7636 u85 85),Z270⟩,⟨Z961,(R (R Z5084 u84 84) u90 90),Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5604 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4430 u32 32) u96 96),(R Z7768 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1224 120),(R Z5202 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2212 u44 44),(R Z5756 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3418,Z7158,Z3418,Z3418⟩⟩,⟨⟨Z585,Z4746,Z585,Z585⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R Z2581 u34 34),Z6762,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3642,(R Z7303 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7548 u44 44),(R u65 Z31 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z4982 u32 32) u96 96) u107 107),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1852,(R (R Z5511 u32 32) u96 96),Z1852,Z1852⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z6891 u28 28),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4170 u84 84),(R Z7686 u85 85),(R u7 Z317 7)⟩,⟨(R Z992 u28 28),(R (R Z5113 u84 84) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7046,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z462,(R (R Z4455 u32 32) u96 96),Z7825,Z462⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5233 u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5812 u107 107) u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3470,Z7195,Z3470,Z3470⟩⟩,⟨⟨Z620,(R (R Z4813 u32 32) u96 96),Z620,Z620⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5353 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2629,Z6792,Z2629,Z2629⟩,⟨Z3690,Z7380,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3988 u90 90),(R Z7584 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z5017,Z866,Z866⟩,⟨Z1883,Z5536,Z1883,Z1883⟩,⟨(R u120 Z2852 120),Z6926,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z334,(R (R (R Z4264 u32 32) u90 90) u96 96),Z7725,Z334⟩,⟨(R Z1102 u30 30),(R Z5134 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2068 120),(R Z5676 u107 107),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3321,Z7077,Z3321,Z3321⟩⟩,⟨⟨Z506,(R Z4506 u124 124),Z7847,Z506⟩,⟨Z1374,(R Z5256 u124 124),Z1374,Z1374⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6715,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3519,(R Z7238 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z651,Z4863,Z651,Z651⟩,⟨(R u98 Z1740 98),(R Z5378 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2652,(R (R Z6819 u28 28) u85 85),Z2652,Z2652⟩,⟨Z3739,Z7418,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4058 u90 90),(R Z7614 u44 44),(R Z189 u66 66)⟩,⟨Z917,(R Z5061 u84 84),Z917,Z917⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z6955 u44 44),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4308 u90 90) u124 124),(R (R Z7750 u28 28) u44 44),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5167 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5715 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩,⟨⟨Z547,(R Z4592 u107 107),Z547,Z547⟩,⟨Z1393,Z5288,Z1393,Z1393⟩,⟨(R u57 Z2512 57),(R Z6738 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7276,Z3566,Z3566⟩⟩,⟨⟨Z705,(R (R Z4924 u32 32) u96 96),Z705,Z705⟩,⟨Z1768,(R (R Z5418 u32 32) u96 96),Z1768,Z1768⟩,⟨Z2674,(R (R Z6844 u28 28) u44 44),Z2674,Z2674⟩,⟨Z3803,(R Z7452 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R Z7505 u85 85),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),Z4962,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,Z5469,Z1825,Z1825⟩,⟨Z2731,(R Z6879 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z289,(R (R (R Z4139 u32 32) u84 84) u96 96),(R (R Z7645 u28 28) u85 85),Z289⟩,⟨(R Z968 u84 84),(R Z5090 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7018 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4435 u32 32) u96 96) u107 107),(R Z7783 u44 44),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5209 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z5766 u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3427,Z7166,Z3427,Z3427⟩⟩,⟨⟨Z589,(R (R (R Z4755 u32 32) u84 84) u96 96),Z589,Z589⟩,⟨(R u63 Z1566 63),(R Z5334 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2586 u34 34),Z6776,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3649,(R Z7340 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7559,(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R (R Z4987 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1856 98),(R (R Z5516 u32 32) u96 96),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2789 62),Z6896,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4200,(R (R Z7693 u28 28) u44 44),(R u71 Z321 71)⟩,⟨Z1044,(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7056 u85 85),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z473,(R (R (R Z4463 u32 32) u96 96) u124 124),Z7830,Z473⟩,⟨Z1341,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1341,Z1341⟩,⟨Z2336,(R Z5833 u124 124),Z2336,Z2336⟩,⟨Z3489,(R Z7205 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z628,(R (R (R Z4829 u32 32) u96 96) u107 107),Z628,Z628⟩,⟨(R u1 Z1678 1),(R Z5358 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2635,Z6805,Z2635,Z2635⟩,⟨Z3708,(R Z7393 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z155,Z4004,(R Z7588 u28 28),Z155⟩,⟨Z877,(R Z5025 u107 107),Z877,Z877⟩,⟨Z1897,(R Z5542 u107 107),Z1897,Z1897⟩,⟨(R u120 Z2858 120),Z6932,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4272 u90 90),Z7730,(R u7 Z338 7)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z5143 u84 84),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R Z2078 u112 112),(R Z5685 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3326,(R Z7085 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z518,Z4536,(R Z7851 u44 44),Z518⟩,⟨Z1378,Z5262,Z1378,Z1378⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6721 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3525,Z7246,Z3525,Z3525⟩⟩,⟨⟨Z657,(R Z4904 u84 84),Z657,Z657⟩,⟨(R u98 Z1746 98),(R (R Z5385 u90 90) u107 107),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2658,(R Z6829 u28 28),Z2658,Z2658⟩,⟨Z3760,(R Z7427 u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4071 u32 32) u96 96),Z7621,Z194⟩,⟨Z926,(R Z5065 u84 84),Z926,Z926⟩,⟨Z1928,(R (R Z5588 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z6966,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4370 u32 32) u96 96),(R Z7754 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5179 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R (R Z5723 u107 107) u124 124),Z2136,Z2136⟩,⟨Z3378,(R Z7130 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z573,Z4626,Z573,Z573⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5301 u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u121 Z2535 121),(R Z6744 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7284,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),(R Z4928 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R (R Z5432 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2681,Z6849,Z2681,Z2681⟩,⟨Z3818,(R Z7470 u44 44),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R Z7518 u44 44),(R u1 Z17 1)⟩,⟨(R u48 Z771 48),Z4969,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R Z1842 u34 34) u44 44),(R (R Z5479 u107 107) u124 124),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R Z2740 u61 61),Z6883,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4148 u84 84),(R (R Z7650 u28 28) u85 85),(R Z296 u66 66)⟩,⟨Z974,(R Z5096 u84 84),Z974,Z974⟩,⟨(R u7 Z1993 7),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7028,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R (R Z4445 u32 32) u96 96),(R Z7793 u44 44),Z440⟩,⟨(R u57 Z1250 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z5790 u107 107),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3443,Z7172,Z3443,Z3443⟩⟩,⟨⟨Z593,Z4773,Z593,Z593⟩,⟨(R u63 Z1572 63),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6782,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3661,(R Z7355 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,Z7565,(R u1 Z41 1)⟩,⟨(R u1 Z827 1),Z4998,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1860 98),Z5522,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4230,Z7703,(R u71 Z326 71)⟩,⟨Z1077,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1077,Z1077⟩,⟨(R u48 Z2035 48),Z5658,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u63 Z3231 63),Z7063,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4478 u107 107),Z7835,(R (R Z490 u66 66) u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z5243 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5864 u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩,⟨⟨Z635,(R (R Z4834 u32 32) u96 96),Z635,Z635⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5364 u90 90) u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2643,Z6809,Z2643,Z2643⟩,⟨Z3715,Z7400,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,(R Z4014 u107 107),(R (R Z7593 u28 28) u44 44),Z161⟩,⟨Z884,(R Z5045 u124 124),Z884,Z884⟩,⟨Z1902,(R Z5549 u124 124),Z1902,Z1902⟩,⟨(R u120 Z2910 120),(R Z6936 u28 28),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4278 u90 90) u107 107),(R Z7735 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5151 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z5698,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z525,Z4560,Z525,Z525⟩,⟨Z1385,Z5271,Z1385,Z1385⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6727 u44 44),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3545,(R Z7252 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z680,(R Z4909 u84 84),Z680,Z680⟩,⟨(R u98 Z1755 98),(R Z5392 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2662,Z6834,Z2662,Z2662⟩,⟨Z3778,Z7439,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4084,Z7625,(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R (R Z5073 u84 84) u90 90),Z938,Z938⟩,⟨(R (R Z1946 u34 34) u46 46),(R (R Z5593 u32 32) u96 96),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6985,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4384,(R (R Z7759 u28 28) u44 44),(R u1 Z392 1)⟩,⟨(R Z1177 u85 85),(R (R Z5188 u84 84) u124 124),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u98 Z2164 98),Z5738,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3385,(R Z7135 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z577,Z4636,Z577,Z577⟩,⟨Z1461,(R Z5313 u90 90),Z1461,Z1461⟩,⟨(R u121 Z2544 121),Z6749,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,(R Z7289 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R Z4935 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R (R Z5437 u32 32) u96 96),Z1790,Z1790⟩,⟨(R Z2691 u56 56),Z6864,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3825,Z7477,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R (R Z7527 u28 28) u44 44),(R u65 Z27 65)⟩,⟨Z795,Z4975,Z795,Z795⟩,⟨(R u98 Z1848 98),Z5495,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6887,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4154 u84 84) u107 107),(R Z7671 u85 85),(R u7 Z306 7)⟩,⟨Z982,(R Z5104 u84 84),Z982,Z982⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7034,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,(R (R Z4450 u32 32) u96 96),Z7821,Z453⟩,⟨(R u121 Z1279 121),(R Z5226 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z5802 u107 107),Z2310,Z2310⟩,⟨Z3449,Z7186,Z3449,Z3449⟩⟩,⟨⟨Z597,(R Z4793 u90 90),Z597,Z597⟩,⟨(R Z1600 u96 96),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2619,Z6788,Z2619,Z2619⟩,⟨Z3672,(R Z7366 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),Z5008,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1864,Z5528,Z1864,Z1864⟩,⟨(R u63 Z2840 63),Z6915,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4254 u90 90),Z7716,(R u71 Z330 71)⟩,⟨Z1086,(R (R Z5129 u84 84) u107 107),Z1086,Z1086⟩,⟨(R Z2053 u56 56),Z5667,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7070 u85 85),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,Z4494,Z7842,Z496⟩,⟨Z1369,(R Z5249 u107 107),Z1369,Z1369⟩,⟨(R u48 Z2402 48),(R Z6409 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3506,Z7225,Z3506,Z3506⟩⟩,⟨⟨Z644,(R Z4847 u124 124),Z644,Z644⟩,⟨(R u65 Z1701 65),(R Z5369 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R Z6814 u44 44),Z2647,Z2647⟩,⟨Z3722,Z7409,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z165,Z4032,(R Z7601 u44 44),Z165⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5057 u84 84) u90 90),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1914,Z5560,Z1914,Z1914⟩,⟨(R u120 Z2914 120),(R Z6942 u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4290 u90 90),(R Z7739 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z5709,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,Z7105,Z3353,Z3353⟩⟩,⟨⟨(R Z543 u107 107),Z4576,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1389,(R Z5279 u107 107),Z1389,Z1389⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6732,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3550,Z7262,Z3550,Z3550⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4915 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z5404 u90 90),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2666,(R Z6839 u28 28),Z2666,Z2666⟩,⟨Z3793,(R Z7448 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z247,Z4102,(R Z7629 u44 44),Z247⟩,⟨Z943,(R (R Z5078 u84 84) u90 90),Z943,Z943⟩,⟨(R u98 Z1951 98),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2961 121),(R Z6992 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4422 u32 32) u96 96),(R (R Z7764 u28 28) u44 44),(R u1 Z401 1)⟩,⟨(R Z1205 u56 56),(R Z5197 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,(R Z5745 u124 124),Z2204,Z2204⟩,⟨Z3412,Z7153,Z3412,Z3412⟩⟩,⟨⟨Z581,Z4680,Z581,Z581⟩,⟨Z1485,(R Z5319 u90 90),Z1485,Z1485⟩,⟨(R u121 Z2551 121),Z6757,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,(R Z7297 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4943 u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1803,Z5443,Z1803,Z1803⟩,⟨(R u120 Z2698 120),Z6869,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3837,(R Z7484 u44 44),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R Z7497 u44 44),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R (R Z4953 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R Z5462 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2723,Z6875,Z2723,Z2723⟩⟩,⟨⟨Z271,(R (R Z4126 u84 84) u90 90),(R (R Z7639 u44 44) u85 85),Z271⟩,⟨(R Z964 u84 84),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7007,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4431 u32 32) u96 96),Z7777,(R u65 Z422 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5203 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2213 u44 44),(R Z5757 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,Z7161,Z3422,Z3422⟩⟩,⟨⟨Z586,(R Z4749 u124 124),Z586,Z586⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z5328 u90 90),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨Z2582,Z6764,Z2582,Z2582⟩,⟨Z3644,Z7305,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7549,(R u65 Z32 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4983 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1853,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1853,Z1853⟩,⟨(R u62 Z2777 62),Z6892,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4172 u84 84),(R Z7688 u28 28),(R u71 Z318 71)⟩,⟨(R Z995 u28 28),(R (R (R Z5115 u32 32) u84 84) u96 96),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2018 71),(R (R Z5638 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7048,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z464,(R (R Z4456 u32 32) u96 96),Z7826,Z464⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5235 u32 32) u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5824,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3471,Z7197,Z3471,Z3471⟩⟩,⟨⟨Z621,Z4821,Z621,Z621⟩,⟨(R Z1605 u127 127),(R (R Z5354 u90 90) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2632,(R Z6796 u28 28),Z2632,Z2632⟩,⟨Z3691,Z7381,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,Z7585,(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,(R Z5019 u124 124),Z868,Z868⟩,⟨Z1893,Z5537,Z1893,Z1893⟩,⟨(R u120 Z2854 120),Z6927,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4266 u90 90),(R Z7727 u44 44),(R u7 Z335 7)⟩,⟨Z1114,(R (R Z5136 u84 84) u124 124),Z1114,Z1114⟩,⟨Z2069,(R (R Z5678 u107 107) u124 124),Z2069,Z2069⟩,⟨Z3322,(R Z7078 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z512,(R Z4518 u107 107),Z7848,Z512⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6716,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3521,Z7241,Z3521,Z3521⟩⟩,⟨⟨Z652,(R Z4866 u124 124),Z652,Z652⟩,⟨(R u98 Z1741 98),(R (R Z5380 u90 90) u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2655,(R Z6824 u85 85),Z2655,Z2655⟩,⟨Z3756,Z7420,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4060 u90 90),Z7615,(R (R Z190 u66 66) u84 84)⟩,⟨Z919,(R Z5062 u84 84),Z919,Z919⟩,⟨Z1923,(R Z5579 u124 124),Z1923,Z1923⟩,⟨(R u120 (R Z2927 u118 118) 120),Z6960,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4318 u32 32) u96 96),(R Z7751 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z5168 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5717 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7123,Z3373,Z3373⟩⟩,⟨⟨Z548,(R Z4605 u107 107),Z548,Z548⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5290 u124 124),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7278,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),Z4925,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,Z5423,Z1770,Z1770⟩,⟨Z2675,(R Z6845 u28 28),Z2675,Z2675⟩,⟨Z3805,Z7458,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R (R Z7508 u44 44) u85 85),(R u1 Z14 1)⟩,⟨Z754,(R (R Z4966 u32 32) u96 96),Z754,Z754⟩,⟨Z1828,(R Z5471 u124 124),Z1828,Z1828⟩,⟨Z2732,(R Z6880 u44 44),Z2732,Z2732⟩⟩,⟨⟨Z293,(R (R (R Z4140 u32 32) u84 84) u96 96),(R (R Z7647 u28 28) u85 85),Z293⟩,⟨Z969,(R Z5091 u84 84),Z969,Z969⟩,⟨(R u7 Z1987 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7019,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4436 u32 32) u96 96) u107 107),Z7785,(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5216,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2290 u107 107) u112 112),Z5775,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3428,(R Z7167 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z590,(R Z4756 u84 84),Z590,Z590⟩,⟨(R u63 Z1568 63),(R Z5335 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u98 Z2589 98),Z6779,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3651,(R Z7341 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7561 u44 44),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1857 98),(R (R Z5517 u32 32) u96 96),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2790 62),(R Z6897 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4203 u32 32) u96 96),(R Z7694 u28 28),(R u71 Z322 71)⟩,⟨Z1046,(R (R (R Z5119 u32 32) u84 84) u96 96),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3188 62),(R Z7058 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z479,(R (R (R Z4464 u32 32) u96 96) u124 124),Z7831,Z479⟩,⟨Z1355,(R (R Z5239 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨Z3491,Z7210,Z3491,Z3491⟩⟩,⟨⟨Z629,(R (R Z4830 u32 32) u96 96),Z629,Z629⟩,⟨(R Z1680 u34 34),(R Z5359 u90 90),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2637,(R Z6806 u85 85),Z2637,Z2637⟩,⟨Z3710,(R Z7394 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z156,Z4008,(R Z7590 u28 28),Z156⟩,⟨Z878,(R (R Z5027 u107 107) u124 124),Z878,Z878⟩,⟨Z1898,Z5543,Z1898,Z1898⟩,⟨Z2863,Z6933,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z339 7),(R Z4274 u90 90),Z7731,(R u7 Z339 7)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5144 u84 84),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z3328,Z7090,Z3328,Z3328⟩⟩,⟨⟨Z519,Z4540,Z7852,Z519⟩,⟨Z1379,Z5264,Z1379,Z1379⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6724,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3528,(R Z7248 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z663,(R Z4906 u84 84),Z663,Z663⟩,⟨(R u98 Z1749 98),(R (R Z5386 u90 90) u107 107),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2659,Z6830,Z2659,Z2659⟩,⟨Z3762,(R Z7432 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4076,Z7622,(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,(R Z5068 u84 84),Z928,Z928⟩,⟨Z1934,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1934,Z1934⟩,⟨(R u57 Z2945 57),Z6969,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z386,(R (R Z4371 u32 32) u96 96),(R (R Z7755 u28 28) u44 44),Z386⟩,⟨(R u71 Z1172 71),(R (R Z5181 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z5726,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3380,(R Z7132 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z574,Z4628,Z574,Z574⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5303,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u121 Z2538 121),Z6745,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z7285,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),Z4931,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R (R Z5433 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2682,(R Z6852 u44 44),Z2682,Z2682⟩,⟨Z3821,Z7471,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7522 u28 28),(R u1 Z18 1)⟩,⟨(R u48 Z773 48),(R Z4970 u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u98 Z1845 98),Z5482,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2744 u61 61),Z6884,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4149 u84 84),(R Z7658 u85 85),(R Z298 u66 66)⟩,⟨Z976,(R Z5097 u84 84),Z976,Z976⟩,⟨(R u7 Z1995 7),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7029,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z446,(R (R Z4446 u32 32) u96 96),Z7794,Z446⟩,⟨(R u121 Z1274 121),Z5223,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5791 u107 107),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3445,Z7179,Z3445,Z3445⟩⟩,⟨⟨Z594,Z4778,Z594,Z594⟩,⟨(R Z1574 u32 32),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2613,(R Z6783 u28 28),Z2613,Z2613⟩,⟨Z3663,(R (R Z7358 u28 28) u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),Z7566,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z5000 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1861,(R Z5523 u107 107),Z1861,Z1861⟩,⟨(R u63 Z2836 63),Z6910,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4232,Z7713,(R u71 Z327 71)⟩,⟨Z1079,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z1079,Z1079⟩,⟨(R u48 Z2041 48),Z5659,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7064 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4482,(R Z7837 u44 44),(R (R Z491 u66 66) u90 90)⟩,⟨(R Z1364 u28 28),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6029,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7222,Z3501,Z3501⟩⟩,⟨⟨Z637,(R (R (R Z4836 u32 32) u96 96) u124 124),Z637,Z637⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5365 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2644,Z6811,Z2644,Z2644⟩,⟨Z3716,(R Z7401 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z162,Z4018,(R Z7594 u28 28),Z162⟩,⟨Z887,Z5047,Z887,Z887⟩,⟨Z1903,(R Z5553 u107 107),Z1903,Z1903⟩,⟨(R u120 Z2911 120),Z6939,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4282 u90 90),(R Z7736 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5152 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z5700 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z7100,Z3341,Z3341⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨Z1386,Z5272,Z1386,Z1386⟩,⟨(R u48 Z2463 48),Z6728,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3546,(R (R Z7253 u28 28) u44 44),Z3546,Z3546⟩⟩,⟨⟨Z683,(R Z4910 u84 84),Z683,Z683⟩,⟨(R u98 (R Z1760 u66 66) 98),(R Z5393 u90 90),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2663,(R Z6835 u44 44),Z2663,Z2663⟩,⟨Z3780,Z7442,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4088 u107 107),Z7626,(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z940,Z940⟩,⟨(R Z1948 u46 46),(R (R Z5594 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2955 121),(R Z6988 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4392,(R Z7761 u28 28),(R u1 Z395 1)⟩,⟨Z1182,(R Z5193 u90 90),Z1182,Z1182⟩,⟨(R u98 Z2171 98),Z5739,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3386,(R Z7136 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z578,(R Z4642 u124 124),Z578,Z578⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5314 u32 32) u90 90) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6751,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7290,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R (R Z5438 u32 32) u96 96),Z1791,Z1791⟩,⟨(R Z2692 u56 56),(R Z6865 u44 44),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3830,(R Z7479 u44 44),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7528 u28 28),(R u65 Z28 65)⟩,⟨(R Z805 u96 96),(R (R Z4979 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1849,(R Z5504 u124 124),Z1849,Z1849⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),Z6888,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4160 u84 84),(R (R Z7682 u44 44) u85 85),(R u7 Z314 7)⟩,⟨Z983,(R Z5105 u84 84),Z983,Z983⟩,⟨(R u71 Z2010 71),(R (R Z5626 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7036,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,(R (R Z4451 u32 32) u96 96),Z7822,Z456⟩,⟨(R u121 Z1280 121),Z5229,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,(R Z5803 u107 107),Z2313,Z2313⟩,⟨Z3451,Z7189,Z3451,Z3451⟩⟩,⟨⟨Z598,(R Z4794 u90 90),Z598,Z598⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R (R Z5348 u32 32) u90 90) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2620,(R Z6789 u44 44),Z2620,Z2620⟩,⟨Z3675,Z7367,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3978 u84 84),Z7579,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R Z5010 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1869,Z5532,Z1869,Z1869⟩,⟨(R u63 Z2842 63),(R Z6920 u85 85),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4260 u90 90),Z7718,(R u71 Z331 71)⟩,⟨Z1088,(R Z5130 u84 84),Z1088,Z1088⟩,⟨Z2057,Z5668,Z2057,Z2057⟩,⟨Z3317,(R Z7072 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z499,Z4496,(R Z7843 u44 44),Z499⟩,⟨Z1370,Z5250,Z1370,Z1370⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6689 u44 44),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3508,(R Z7233 u85 85),Z3508,Z3508⟩⟩,⟨⟨Z646,Z4853,Z646,Z646⟩,⟨(R u65 Z1703 65),(R (R Z5371 u90 90) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z6815,Z2648,Z2648⟩,⟨Z3733,Z7412,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z166,Z4036,Z7603,Z166⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5058 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1919,Z5562,Z1919,Z1919⟩,⟨(R u128 (R u120 Z2921 120) 128),Z6944,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4292 u90 90),(R Z7740 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z5711,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,(R Z7115 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R Z544 u107 107),(R Z4582 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1390,(R Z5281 u107 107),Z1390,Z1390⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z6733,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3551,Z7273,Z3551,Z3551⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4916 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5406 u90 90) u124 124),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2668,(R Z6841 u28 28),Z2668,Z2668⟩,⟨Z3795,(R (R Z7449 u28 28) u44 44),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z267,Z4104,Z7630,Z267⟩,⟨Z954,(R (R Z5080 u84 84) u90 90),Z954,Z954⟩,⟨Z1954,(R (R Z5600 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u121 Z2962 121),(R Z6994 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4425 u32 32) u96 96),(R (R Z7765 u28 28) u44 44),(R u1 Z402 1)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5198 u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2207,(R Z5748 u124 124),Z2207,Z2207⟩,⟨Z3413,(R Z7154 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z582,(R Z4702 u124 124),Z582,Z582⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z5321 u90 90),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2560,Z6759,Z2560,Z2560⟩,⟨Z3613,Z7300,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),(R Z4946 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),Z5444,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2704 120),(R Z6870 u44 44),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3839,Z7486,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,Z7498,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z4957 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R Z5464 u107 107),Z1818,Z1818⟩,⟨Z2725,Z6876,Z2725,Z2725⟩⟩,⟨⟨Z287,(R (R Z4128 u84 84) u90 90),(R Z7641 u85 85),Z287⟩,⟨(R Z966 u84 84),(R Z5088 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7016,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4432 u32 32) u96 96),(R Z7778 u44 44),(R u65 Z424 65)⟩,⟨Z1235,(R Z5204 u90 90),Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R (R Z5759 u107 107) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,(R Z7163 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z587,(R Z4753 u84 84),Z587,Z587⟩,⟨Z1553,(R Z5329 u90 90),Z1553,Z1553⟩,⟨(R Z2584 u34 34),(R Z6769 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3645,(R Z7322 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7550,(R u65 Z33 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z4985 u32 32) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1854,(R (R Z5513 u32 32) u96 96),Z1854,Z1854⟩,⟨(R u62 Z2780 62),Z6894,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4176 u84 84),(R Z7690 u28 28),(R u71 Z319 71)⟩,⟨(R Z996 u28 28),(R (R (R Z5116 u32 32) u84 84) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2019 71),(R (R Z5639 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7049 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z467,(R (R (R Z4461 u32 32) u96 96) u124 124),(R Z7827 u44 44),Z467⟩,⟨(R Z1312 u28 28),(R (R Z5236 u32 32) u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2332,(R Z5826 u124 124),Z2332,Z2332⟩,⟨Z3472,(R Z7198 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z625,(R (R Z4827 u32 32) u96 96),Z625,Z625⟩,⟨Z1659,(R Z5355 u90 90),Z1659,Z1659⟩,⟨Z2633,Z6801,Z2633,Z2633⟩,⟨Z3696,Z7385,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3998 u32 32) u96 96),Z7586,(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,(R Z5021 u107 107),Z873,Z873⟩,⟨Z1894,Z5538,Z1894,Z1894⟩,⟨(R u120 Z2855 120),(R Z6928 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4268 u90 90),(R Z7728 u44 44),(R u7 Z336 7)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5138 u84 84),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2072 120),Z5681,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩,⟨⟨Z514,Z4524,(R Z7849 u44 44),Z514⟩,⟨Z1376,(R Z5259 u107 107),Z1376,Z1376⟩,⟨(R u63 Z2413 63),Z6718,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3522,Z7243,Z3522,Z3522⟩⟩,⟨⟨Z653,(R Z4868 u107 107),Z653,Z653⟩,⟨(R u98 Z1743 98),(R (R Z5382 u90 90) u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2656,(R Z6826 u85 85),Z2656,Z2656⟩,⟨Z3758,Z7421,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4062,Z7616,(R (R Z191 u66 66) u84 84)⟩,⟨Z921,(R Z5063 u84 84),Z921,Z921⟩,⟨Z1924,(R Z5582 u124 124),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4319 u32 32) u96 96),(R Z7752 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5170 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5719 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7126,Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z4607 u107 107),Z551,Z551⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z5298,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2521 57),Z6742,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z7281,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),Z4926,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,Z5425,Z1771,Z1771⟩,⟨Z2676,(R Z6846 u28 28),Z2676,Z2676⟩,⟨Z3806,Z7459,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨Z758,Z4967,Z758,Z758⟩,⟨Z1837,(R Z5473 u107 107),Z1837,Z1837⟩,⟨Z2735,Z6881,Z2735,Z2735⟩⟩,⟨⟨(R Z294 u66 66),(R Z4142 u84 84),(R (R (R Z7648 u28 28) u44 44) u85 85),(R Z294 u66 66)⟩,⟨Z971,(R Z5092 u84 84),Z971,Z971⟩,⟨(R u7 Z1990 7),(R (R Z5613 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7020,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4439 u32 32) u96 96),Z7789,(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5218,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z5777 u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3430,(R Z7168 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z591,(R (R Z4766 u84 84) u124 124),Z591,Z591⟩,⟨(R u63 Z1569 63),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u98 Z2596 98),Z6780,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3656,Z7346,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3895,(R Z7563 u44 44),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z4994,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1858 98),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u62 Z2792 62),Z6898,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R Z7695 u28 28),(R u71 Z324 71)⟩,⟨Z1049,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1049,Z1049⟩,⟨Z2024,(R Z5654 u107 107),Z2024,Z2024⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7061,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4470,Z7832,(R (R Z487 u66 66) u90 90)⟩,⟨Z1358,(R (R Z5241 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5855 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3495,(R Z7211 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z631,(R (R Z4832 u32 32) u96 96),Z631,Z631⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5361 u90 90) u124 124),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2640,Z6807,Z2640,Z2640⟩,⟨Z3712,Z7398,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z158,Z4010,(R Z7591 u28 28),Z158⟩,⟨Z879,Z5032,Z879,Z879⟩,⟨Z1899,Z5546,Z1899,Z1899⟩,⟨(R Z2877 u127 127),(R Z6934 u85 85),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4276 u90 90),Z7732,(R u7 Z340 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5146 u84 84) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z5694,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,Z7093,Z3333,Z3333⟩⟩,⟨⟨Z520,(R Z4548 u124 124),Z520,Z520⟩,⟨Z1381,(R Z5266 u124 124),Z1381,Z1381⟩,⟨(R (R Z2451 u112 112) u127 127),Z6725,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3531,(R Z7250 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4907 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1750 98),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2660,Z6832,Z2660,Z2660⟩,⟨Z3763,(R Z7434 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4080,(R Z7623 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z932,(R Z5069 u84 84),Z932,Z932⟩,⟨Z1940,(R (R Z5590 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u57 Z2946 57),(R Z6975 u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4376,(R Z7756 u28 28),Z387⟩,⟨(R u71 Z1174 71),(R Z5183 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5728,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3382,(R (R Z7133 u28 28) u44 44),Z3382,Z3382⟩⟩,⟨⟨Z575,Z4632,Z575,Z575⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5305 u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u121 Z2541 121),Z6746,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7287 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),Z4932,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R (R (R Z5434 u32 32) u96 96) u107 107),Z1788,Z1788⟩,⟨Z2686,Z6853,Z2686,Z2686⟩,⟨Z3823,Z7472,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R Z7524 u28 28),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),Z4971,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 Z1846 98),(R Z5486 u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2745 u61 61),Z6885,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4150 u84 84),(R Z7667 u85 85),(R u7 Z304 7)⟩,⟨Z977,(R (R (R Z5102 u32 32) u84 84) u96 96),Z977,Z977⟩,⟨(R u7 Z1996 7),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7031 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z450,(R (R Z4447 u32 32) u96 96),Z7796,Z450⟩,⟨(R u121 Z1276 121),Z5224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5792 u107 107),Z2295,Z2295⟩,⟨Z3446,Z7181,Z3446,Z3446⟩⟩,⟨⟨Z595,(R (R (R Z4786 u32 32) u90 90) u96 96),Z595,Z595⟩,⟨Z1590,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1590,Z1590⟩,⟨Z2616,Z6786,Z2616,Z2616⟩,⟨Z3668,(R Z7359 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,(R Z3967 u124 124),(R (R Z7568 u28 28) u85 85),Z88⟩,⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1862,Z5524,Z1862,Z1862⟩,⟨Z2838,Z6912,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),Z4236,(R Z7714 u44 44),(R u71 Z328 71)⟩,⟨Z1082,(R Z5127 u84 84),Z1082,Z1082⟩,⟨(R u48 Z2045 48),(R Z5661 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7067,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4484,(R Z7838 u44 44),(R (R Z492 u66 66) u90 90)⟩,⟨(R Z1365 u28 28),Z5247,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u125 125),Z6073,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R Z7223 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z638,Z4841,Z638,Z638⟩,⟨(R u65 Z1698 65),(R Z5367 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6812,Z2645,Z2645⟩,⟨Z3718,Z7404,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z163,Z4020,(R Z7595 u28 28),Z163⟩,⟨Z897,(R Z5049 u124 124),Z897,Z897⟩,⟨Z1905,(R Z5554 u107 107),Z1905,Z1905⟩,⟨(R u128 (R u120 Z2912 120) 128),Z6940,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4284 u90 90),(R (R Z7737 u28 28) u44 44),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5153 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),(R Z5703 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,Z7102,Z3351,Z3351⟩⟩,⟨⟨Z540,Z4570,Z540,Z540⟩,⟨Z1387,Z5273,Z1387,Z1387⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z6729,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3547,(R Z7254 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z689,(R Z4911 u84 84),Z689,Z689⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5395 u90 90) u124 124),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2664,Z6836,Z2664,Z2664⟩,⟨Z3782,(R Z7444 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4092,(R Z7627 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z941,(R (R Z5076 u84 84) u90 90),Z941,Z941⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R (R Z5596 u32 32) u96 96) u124 124),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u121 Z2956 121),Z6989,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4397,(R Z7762 u28 28),(R u1 Z396 1)⟩,⟨Z1194,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1194,Z1194⟩,⟨(R u98 Z2177 98),(R Z5741 u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3388,Z7138,Z3388,Z3388⟩⟩,⟨⟨Z579,Z4674,Z579,Z579⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5317 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7292,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R Z4941 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R (R Z5439 u32 32) u96 96),Z1794,Z1794⟩,⟨(R u120 Z2693 120),Z6866,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3833,Z7481,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R Z7529 u28 28),(R u65 Z29 65)⟩,⟨(R Z806 u112 112),(R (R Z4980 u32 32) u96 96),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1850,(R (R Z5509 u32 32) u96 96),Z1850,Z1850⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R Z6889 u85 85),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4166 u84 84),(R (R Z7683 u44 44) u85 85),(R u7 Z315 7)⟩,⟨Z986,(R (R Z5106 u84 84) u107 107),Z986,Z986⟩,⟨(R u71 Z2012 71),(R (R Z5627 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7040,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z457,(R (R Z4453 u32 32) u96 96),(R Z7823 u44 44),Z457⟩,⟨(R Z1282 u90 90),Z5230,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5805 u107 107) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,(R Z7190 u85 85),Z3458,Z3458⟩⟩,⟨⟨Z599,(R (R Z4797 u90 90) u124 124),Z599,Z599⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2623,Z6790,Z2623,Z2623⟩,⟨Z3677,Z7377,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3979 u84 84),Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z859 u85 85),Z5015,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1871,(R Z5533 u107 107),Z1871,Z1871⟩,⟨(R u63 Z2843 63),(R Z6922 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4262 u32 32) u90 90) u96 96),Z7721,(R u71 Z332 71)⟩,⟨(R Z1098 u30 30),(R Z5132 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2059 120),(R Z5670 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨Z500,Z4497,(R Z7844 u44 44),Z500⟩,⟨Z1372,Z5253,Z1372,Z1372⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6713,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3512,(R Z7235 u85 85),Z3512,Z3512⟩⟩,⟨⟨Z647,(R Z4857 u124 124),Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5376 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z6816,Z2649,Z2649⟩,⟨Z3735,(R Z7413 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z185,(R Z4042 u124 124),Z7612,Z185⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5059 u84 84),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1920,(R Z5564 u124 124),Z1920,Z1920⟩,⟨(R u128 (R u120 Z2922 120) 128),Z6948,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4298 u90 90),(R Z7748 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5712,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z7116 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R Z545 u107 107),(R Z4584 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,(R (R Z5283 u107 107) u124 124),Z1391,Z1391⟩,⟨Z2507,Z6735,Z2507,Z2507⟩,⟨Z3563,(R Z7274 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4917 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5410 u90 90) u124 124),Z1765,Z1765⟩,⟨Z2669,(R Z6842 u28 28),Z2669,Z2669⟩,⟨Z3800,(R Z7450 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z268,Z4108,Z7631,Z268⟩,⟨Z956,(R (R Z5082 u84 84) u90 90),Z956,Z956⟩,⟨(R u98 Z1957 98),(R (R Z5602 u32 32) u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2963 121),(R Z6996 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4427 u32 32) u96 96),(R Z7766 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5199 u90 90) u107 107),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2209,(R Z5753 u107 107),Z2209,Z2209⟩,⟨Z3415,Z7155,Z3415,Z3415⟩⟩,⟨⟨Z583,(R (R Z4738 u32 32) u96 96),Z583,Z583⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5322 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2567,(R Z6760 u44 44),Z2567,Z2567⟩,⟨Z3620,Z7301,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z740 71),(R Z4947 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,(R Z5445 u107 107),Z1814,Z1814⟩,⟨(R (R Z2716 u84 84) u124 124),Z6871,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3840,Z7488,Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41972 ok41972)
