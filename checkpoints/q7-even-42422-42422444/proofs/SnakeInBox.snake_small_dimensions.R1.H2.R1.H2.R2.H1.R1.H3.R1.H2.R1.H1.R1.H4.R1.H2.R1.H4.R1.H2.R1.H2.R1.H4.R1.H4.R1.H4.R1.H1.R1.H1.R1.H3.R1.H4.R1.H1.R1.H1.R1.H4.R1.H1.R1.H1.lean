import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30158 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981890282084319296) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 125357211287616) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 1130525562998865952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 1071971072872398928) (lf 1728691) (lf 1728691))) (node (node (lf 11611119757) (lf 9150404801462079504412) (lf 11611119757) (lf 11611119757)) (node (lf 62125695672337) (lf 14630764634) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1103492971191943216) (lf 119311441649815) (lf 119311441649815)) (lf 3449251)) (node (node (lf 118209782145171) (lf 9150620983040286703660) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 1117018059967381604) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018385) (lf 936849886690279432) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 1826977) (lf 131953610063926) (lf 1826977) (lf 1826977)) (node (lf 15369576645) (lf 1103489670241091596) (lf 15369576645) (lf 15369576645)) (node (lf 8121016393) (lf 972881983452151834) (lf 8121016393) (lf 8121016393)) (lf 3252619))) (node (node (node (lf 1597587) (lf 1245290) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 8855473088855513284672) (lf 101166211170440) (lf 101166211170440)) (node (lf 129755929673868) (lf 1130514568150859812) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712130775) (lf 7969885260326791331908) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 16107044970) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987498056) (lf 134704671424600) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211535)) (node (node (lf 101715631349897) (lf 105565196386356) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559197) (lf 1130480481410842632) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564909264) (lf 5534689831825006821388) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178821)) (node (node (lf 12953329817) (lf 12885426234) (lf 12953329817) (lf 12953329817)) (node (lf 127008023060679) (lf 1103489670777962516) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 828759099599880230) (lf 1957999) (lf 1957999)) (lf 10469212171))) (node (node (node (lf 11074084997) (lf 1080987066072694880) (lf 11074084997) (lf 11074084997)) (node (lf 1400994) (lf 8486466154184659615816) (lf 1400994) (lf 1400994)) (node (lf 12396644407632502259728) (lf 1130514568285077542) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056429)) (node (node (lf 12013723795) (lf 11543199788) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1026938371241181270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454455960) (lf 1103496271069052996) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3244315)) (node (node (lf 10404368996933625331722) (lf 12080463924) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 141300197744817) (lf 138001058430984) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 828752500785184780) (lf 6778560549) (lf 6778560549)) (lf 3178833)) (node (node (lf 11476983971) (lf 1032250) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1130517865746268182) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 972878685991010346) (lf 1974385) (lf 1974385)) (lf 1035913686403563548))) (node (node (node (lf 1188989884648439812) (lf 7379472334386467536924) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936768500368374268044) (lf 1080973870188331080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 1103490771766001706) (lf 14698569923) (lf 14698569923)) (lf 17248952545)) (node (node (lf 810731505810817156) (lf 136350985551916) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 119855224012890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 1130525566220091472) (lf 69825498701915) (lf 69825498701915)) (lf 3195179)) (node (node (lf 88521223397517) (lf 9150666023434607001652) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1130484879725854732) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 828753600833699860) (lf 127008828350631) (lf 127008828350631)) (lf 3309929)) (node (node (lf 12148121765) (lf 1080990361923141690) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 1130525562596212762) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 130854635896942) (lf 811091) (lf 811091)) (lf 900818891721736244)))) (node (node (node (node (lf 286727) (lf 1080969473886650432) (lf 286727) (lf 286727)) (node (lf 12416508069) (lf 136352327729216) (lf 12416508069) (lf 12416508069)) (node (lf 15906513099) (lf 1103475378200330276) (lf 15906513099) (lf 15906513099)) (node (lf 2007221) (lf 891820491110137924) (lf 2007221) (lf 2007221))) (node (node (lf 385041) (lf 1008892084880883740) (lf 385041) (lf 385041)) (node (lf 11216124835161333661712) (lf 131956428636256) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8191327264458147414166) (lf 1103500667773452336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 84122774184073) (lf 9150666019036560490540) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 1117018060370149476) (lf 16711622837) (lf 16711622837)) (node (lf 6510288929) (lf 882809989696618504) (lf 6510288929) (lf 6510288929)) (lf 3359035)) (node (node (lf 1564823) (lf 963870384271835190) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 1103496267310956556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098313) (lf 936849888300892192) (lf 8121098313) (lf 8121098313)) (lf 3449251))) (node (node (node (lf 872488965) (lf 981902376712224854) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 9150666030031676768320) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 1103512761596231716) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 8781650087062056714310) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 131951865233436) (lf 5436088337) (lf 5436088337)) (node (lf 819754100241744018) (lf 16107159664) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622509721) (lf 138004682702958) (lf 123709622509721) (lf 123709622509721)) (lf 3326223)) (node (node (lf 6789122479188201341064) (lf 7896107282434980642868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864795044384964764) (lf 1130488177992351752) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214162190496) (lf 6124985642184786214924) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162439)) (node (node (lf 123705863938201) (lf 105560230330426) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035945575462789314) (lf 1130488178931875862) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826572574823) (lf 909828290939273254) (lf 69826572574823) (lf 69826572574823)) (lf 7114014727))) (node (node (node (lf 13221601413) (lf 1080989265095950436) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 8486529204579442917448) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078722576) (lf 1103503965637296166) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2105533)) (node (node (lf 10182836931262867980292) (lf 8043645201829859950636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 1117010363788755030) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1130534361507938372) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 120407060603027) (lf 8043744285419708792884) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545760) (lf 1103490769484300296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008066820260004) (lf 855777397084340236) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178841)) (node (node (lf 1351717) (lf 1117012562409111610) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1130493676758532122) (lf 44535120437257) (lf 44535120437257)) (node (lf 7583965233) (lf 1071961176328224810) (lf 7583965233) (lf 7583965233)) (lf 85772108546076))) (node (node (node (lf 13490135177) (lf 8486276978811053899804) (lf 13490135177) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 125358687682646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721043) (lf 1103500667370799146) (lf 52232775721043) (lf 52232775721043)) (lf 3162371)) (node (node (lf 1252030384766599174) (lf 963864886713696300) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653869361651826838) (lf 9150612004428334268512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418639) (lf 1130534363252768862) (lf 69825364418639) (lf 69825364418639)) (lf 3391789)) (node (node (lf 103914386186381) (lf 1026920777309962294) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 882806691967041556) (lf 135805189808295) (lf 135805189808295)) (lf 3441003)) (node (node (lf 15369412773) (lf 8456585274) (lf 15369412773) (lf 15369412773)) (node (lf 119310502109321) (lf 1103473178908606496) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 972885284000301124) (lf 2007267) (lf 2007267)) (lf 12215058486)))) (node (node (node (node (lf 286739) (lf 1008916277895102536) (lf 286739) (lf 286739)) (node (lf 12416508041) (lf 981890278997311552) (lf 12416508041) (lf 12416508041)) (node (lf 15906463885) (lf 134702523777060) (lf 15906463885) (lf 15906463885)) (node (lf 8121147447) (lf 972886383914582086) (lf 8121147447) (lf 8121147447))) (node (node (lf 385031) (lf 7896071240443822080028) (lf 385031) (lf 385031)) (node (lf 16174817457) (lf 15301689444) (lf 16174817457) (lf 16174817457)) (node (lf 9076798001593970114710) (lf 16845881528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 101715094462601) (lf 8264961099116549947444) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 9150666050922397696102) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 999903580008464392) (lf 123710025179297) (lf 123710025179297)) (lf 3522875)) (node (node (lf 1318945) (lf 1008906380545622070) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 1130488178797658132) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 828755800930730020) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 1008926173499752538) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 123158724870216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 134702523793446) (lf 7449731147) (lf 7449731147)) (lf 206716307161176)) (node (node (lf 1812111379) (lf 8486529180390187106332) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 981902373625217110) (lf 169328347742228) (lf 169328347742228)) (node (lf 136904298930377) (lf 138002266832970) (lf 136904298930377) (lf 136904298930377)) (lf 3162391)) (node (node (lf 7969822190145161576584) (lf 8486403092794760036404) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926222913568) (lf 1130493675550572552) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 855765302456254476) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 1335331) (lf 14362001466) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1130496975025029142) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324271) (lf 1071957877524906022) (lf 69826438324271) (lf 69826438324271)) (lf 16107044871))) (node (node (node (lf 73735) (lf 1080990364607578214) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1035937872572366920) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353737) (lf 1103478677137915946) (lf 132506252353737) (lf 132506252353737)) (lf 1153058959936815292)) (node (node (lf 99516339626131) (lf 109962706092076) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 9150593986731289870426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126021967331803290) (lf 1103500669249847366) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195173)) (node (node (lf 18143888236565) (lf 981883683269722164) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1103496267042521096) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 104465953816588) (lf 1892455) (lf 1892455)) (lf 3211615)) (node (node (lf 55528894275589) (lf 1080987063388209210) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352521) (lf 138001058578458) (lf 5973352521) (lf 5973352521)) (node (lf 132507191877809) (lf 1071957878195994672) (lf 132507191877809) (lf 132507191877809)) (lf 963864888458526764))) (node (node (node (lf 352267) (lf 7379508363183486566428) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 136353804124246) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 134702523875376) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 10268893331) (lf 8855446056262632734764) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 1035951068054077536) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321435) (lf 828747002958528520) (lf 15101321435) (lf 15101321435)) (lf 3211569)) (node (node (lf 720662262378037388) (lf 864791191127326774) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 1103475376589717516) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 828753600967917590) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309935)) (node (node (lf 1368103) (lf 7896107289032050409536) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 134702523744288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023651) (lf 972886383511928902) (lf 2023651) (lf 2023651)) (lf 100065759543350)))) (node (node (node (node (lf 1204357) (lf 14630977626) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 8855464081656258527296) (lf 12416589961) (lf 12416589961)) (node (lf 15906414733) (lf 1103489671851704356) (lf 15906414733) (lf 15906414733)) (node (lf 7986798679) (lf 972891881472720976) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 7896107269240841109532) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 15435907174) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 134703731900490) (lf 66526426882121) (lf 66526426882121)) (lf 3244301)) (node (node (lf 101715631349909) (lf 12080070708) (lf 101715631349909) (lf 101715631349909)) (node (lf 172627285327898) (lf 131949851967594) (lf 172627285327898) (lf 172627285327898)) (node (lf 141302345441489) (lf 7969876220142187741192) (lf 141302345441489) (lf 141302345441489)) (lf 3440961)) (node (node (lf 1297089473536073744) (lf 9150620988537844842550) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 98531217821735768226848774) (lf 134702523645972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 104465954013220) (lf 16175177901) (lf 16175177901)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 119856969007194) (lf 4630683653) (lf 4630683653)) (node (lf 11544125602) (lf 131954818023496) (lf 11544125602) (lf 11544125602)) (node (lf 1712209) (lf 1103489671985922086) (lf 1712209) (lf 1712209)) (lf 1121531563521802424)) (node (node (lf 10403094675) (lf 1116978477951549468) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8412724221582542372950) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570696) (lf 138004682752110) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3293463)) (node (node (lf 50029725442067) (lf 119858847760436) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691421873) (lf 1130496974085505032) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 7674512144379207122956) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 11208532131) (lf 15435874362) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 138001461198870) (lf 48933703852103) (lf 48933703852103)) (node (lf 16108085478) (lf 8191327237512327004198) (lf 16108085478) (lf 16108085478)) (lf 1035951066443415559))) (node (node (node (lf 1122313) (lf 136349643374698) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1080973869248757832) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 134702926479402) (lf 5839151123) (lf 5839151123)) (lf 210015244632158)) (node (node (lf 99516339626117) (lf 125355869110316) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 8855473103149164445786) (lf 135802505339063) (lf 135802505339063)) (node (lf 745501) (lf 1103496271471706186) (lf 745501) (lf 745501)) (lf 3260711)) (node (node (lf 18143888187405) (lf 1026919679543509044) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 1130525561388253192) (lf 5570650179) (lf 5570650179)) (node (lf 6912794663) (lf 972881982512627724) (lf 6912794663) (lf 6912794663)) (lf 3342687)) (node (node (lf 12148056227) (lf 1080989262411497530) (lf 12148056227) (lf 12148056227)) (node (lf 114912455614661) (lf 1130512368456482842) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153054011731607728) (lf 108864403341382) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 94568201404460))) (node (node (node (lf 9887580933094851559428) (lf 9150395794262824747036) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1103489672657010736) (lf 122610110881991) (lf 122610110881991)) (lf 3293443)) (node (node (lf 14429659287) (lf 8855464070661142249516) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184567) (lf 8855473108646722584676) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 104465953783816) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 846764701413179532) (lf 123157516910646) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459221259681832964) (lf 134702523580428) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8121016421) (lf 828753601236353050) (lf 8121016421) (lf 8121016421)) (lf 3359091)) (node (node (lf 10847144912193109417990) (lf 900825487046672448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1130511269347491872) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 999910180299456586) (lf 2056403) (lf 2056403)) (lf 10201415738))))) (node (node (node (node (node (lf 155653) (lf 1026926278358106176) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 1130534359092019232) (lf 14698504387) (lf 14698504387)) (node (lf 9224480056518695862450) (lf 999917876880851032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 94568470126724) (lf 819740902544556060) (lf 94568470126724) (lf 94568470126724)) (node (lf 11215908654132681342992) (lf 125359358771296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118211661586583) (lf 1130514568956166192) (lf 118211661586583) (lf 118211661586583)) (lf 3482023)) (node (node (lf 14429905047) (lf 1080958476085968940) (lf 14429905047) (lf 14429905047)) (node (lf 106115288703129) (lf 125352782151780) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690018337) (lf 972878683709308936) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 1269911) (lf 136351656640566) (lf 1269911) (lf 1269911)) (node (lf 13490495621) (lf 1103490769752735756) (lf 13490495621) (lf 13490495621)) (node (lf 8121098341) (lf 828753601639006240) (lf 8121098341) (lf 8121098341)) (lf 3375481))) (node (node (node (lf 1597603) (lf 16107372656) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 9150620994035402981440) (lf 101166882275464) (lf 101166882275464)) (node (lf 129756332327052) (lf 1103496268921569316) (lf 129756332327052) (lf 129756332327052)) (node (lf 16712130743) (lf 7969930296323065118788) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 16643981418) (lf 12148170899) (lf 12148170899)) (node (lf 1549304248956297288) (lf 138003206307928) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3244303)) (node (node (lf 119307817394313) (lf 8412580087702768582708) (lf 119307817394313) (lf 119307817394313)) (node (lf 12685058221) (lf 1103463281693196296) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976446263456) (lf 5682263784414951669772) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195205)) (node (node (lf 15100813465) (lf 981890277923356730) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1130514567077117972) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 104465954029606) (lf 62129856929895) (lf 62129856929895)) (lf 981879282806915079))) (node (node (node (lf 13221568645) (lf 123155503890528) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 981894677043822664) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 1103496269055787046) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056381)) (node (node (lf 14161207443) (lf 981879282807029804) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 9150621006130030886998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1103500669115629636) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 10404369013426299748362) (lf 131953475846196) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115288670369) (lf 134702926200840) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603336999258325028) (lf 7969732107153134878732) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244369)) (node (node (lf 12013887651) (lf 1008923970718318650) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 1130525562327777302) (lf 4899528713) (lf 4899528713)) (node (lf 7584211025) (lf 999900283755282474) (lf 7584211025) (lf 7584211025)) (lf 85772108382236))) (node (node (node (lf 1188989885118226438) (lf 94568469331996) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8707709976289488486564) (lf 1117002667207360584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 1130512369530224682) (lf 14698569875) (lf 14698569875)) (lf 17248952513)) (node (node (lf 810733704834072708) (lf 11543756844) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 1080983765792981082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 1103512764549021776) (lf 69825498701911) (lf 69825498701911)) (lf 3244331)) (node (node (lf 103914654638235) (lf 1116991672091082804) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235326147) (lf 1130485979237498892) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 855777397621211156) (lf 135805726941383) (lf 135805726941383)) (lf 3342697)) (node (node (lf 11611185285) (lf 1117019159478976570) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125705) (lf 1130534358689366042) (lf 119310502125705) (lf 119310502125705)) (node (lf 1666396739890462770) (lf 891820490707484740) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12080840756)))) (node (node (node (node (lf 548871) (lf 105563317846080) (lf 548871) (lf 548871)) (node (lf 11208532105) (lf 12885934144) (lf 11208532105) (lf 11208532105)) (node (lf 14027415693) (lf 1130496975964553252) (lf 14027415693) (lf 14027415693)) (node (lf 8523817079) (lf 936856487383924804) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 1116978477548388380) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 136354475212896) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571222) (lf 1130525564072607792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 119307280507029) (lf 1116987274044571692) (lf 119307280507029) (lf 119307280507029)) (node (lf 136901614280857) (lf 1080990361923174502) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287299617) (lf 891817188951375880) (lf 53332287299617) (lf 53332287299617)) (lf 3391803)) (node (node (lf 1826967) (lf 9150566945342316298294) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1130525561656688652) (lf 1630279) (lf 1630279)) (node (lf 1621357445350457416) (lf 1071957877122252832) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 1008923974476496982) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 1080969472141819968) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 1130534359360454692) (lf 7449747535) (lf 7449747535)) (node (lf 1117028512710705334) (lf 8191327257303536304202) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5436219409) (lf 136349911810076) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 16644030584) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 134703329296452) (lf 136903762043081) (lf 136903762043081)) (lf 3178773)) (node (node (lf 7969714099905612644488) (lf 8043681235024925491252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575607) (lf 1103469878763061256) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 6272559594774731063308) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 123708011454621) (lf 13422362682) (lf 123708011454621) (lf 123708011454621)) (node (lf 126458200129735) (lf 1130491477466808342) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129856897103) (lf 936849888703545382) (lf 62129856897103) (lf 62129856897103)) (lf 7114014731))) (node (node (node (lf 11074183301) (lf 1117018062114979940) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1026930673317609544) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 1130525563401519142) (lf 15101206729) (lf 15101206729)) (lf 2007277)) (node (node (lf 1243008891726479364) (lf 8412580083304722071596) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65424633159703) (lf 8412724223781565628506) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 1130514570432561222) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 14698111123) (lf 8412679166894570913844) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595480224) (lf 1130512367248523272) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099004218327990436) (lf 7969759128750899150860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211609)) (node (node (lf 55528894275619) (lf 119855223881786) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 1130494776270176282) (lf 5973286981) (lf 5973286981)) (node (lf 1657386792661942320) (lf 8191327239711350259754) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 819749700382408748))) (node (node (node (lf 109961364447364) (lf 8855211860285916020764) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488437388) (lf 126458199326806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587159) (lf 1130525563669954602) (lf 48934106587159) (lf 48934106587159)) (lf 3187075)) (node (node (lf 1252047976952643590) (lf 8412697176895033917484) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9076653868811560468630) (lf 1026943868799320160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756520526) (lf 5460866824533992112136) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3440941)) (node (node (lf 88521223348365) (lf 100062672142390) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1130493675819008012) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 891813891221798932) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457387)) (node (node (lf 15369281669) (lf 1117024657037197370) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013001) (lf 1130494776672829472) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007251) (lf 999906881764573252) (lf 2007251) (lf 2007251)) (lf 963870386016665654)))) (node (node (node (node (lf 548883) (lf 1026930676404617288) (lf 548883) (lf 548883)) (node (lf 12416589989) (lf 8486511185782886891584) (lf 12416589989) (lf 12416589989)) (node (lf 15906513093) (lf 138001058660388) (lf 15906513093) (lf 15906513093)) (node (lf 8523800679) (lf 999907981678854214) (lf 8523800679) (lf 8523800679))) (node (node (lf 647175) (lf 9150449837458353291292) (lf 647175) (lf 647175)) (node (lf 131954281685164) (lf 131956697071716) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777753) (lf 134703329247300) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 119307280507017) (lf 8412535051706494795828) (lf 119307280507017) (lf 119307280507017)) (node (lf 9150449853405433594008) (lf 1080990362862747750) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 141302345490641) (lf 1071961174046523400) (lf 141302345490641) (lf 141302345490641)) (lf 3350935)) (node (node (lf 53330676293661) (lf 1026920777712959542) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 1103469879568367636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 7969759141945038684196) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1026940572009267290) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 125357748158536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 138001058676774) (lf 6375989319) (lf 6375989319)) (lf 1153058410315284696)) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 8855419057754612645974) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622395033) (lf 138002669486160) (lf 123709622395033) (lf 123709622395033)) (lf 3211543)) (node (node (lf 7969822190145161560200) (lf 8855337974269622157364) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 21475369008) (lf 1103473177297993736) (lf 21475369008) (lf 21475369008)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 2617548835) (lf 14630469690) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1130500273559961622) (lf 48933166964805) (lf 48933166964805)) (node (lf 110620845065368920025317422) (lf 891817190964641830) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 16107044875))) (node (node (node (lf 188423) (lf 1117019161626607718) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 8855473093253559795784) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430984) (lf 1130500274902138922) (lf 131956429430984) (lf 131956429430984)) (lf 1720444884563640414)) (node (node (lf 86321931657349) (lf 117659287601196) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 9150612001129799385178) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 1130525565549002822) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162407)) (node (node (lf 18143888236557) (lf 9150593965840568942644) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1130517864806744072) (lf 4765294659) (lf 4765294659)) (node (lf 6913024039) (lf 891813890684928012) (lf 6913024039) (lf 6913024039)) (lf 3244383)) (node (node (lf 10773132750418740527108) (lf 1117015860944044090) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 138001461231642) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011731837136) (lf 972881984928546864) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 981879286968041516))) (node (node (node (lf 614411) (lf 98966515908636) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 14362329174) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 138001058758704) (lf 52232641470487) (lf 52232641470487)) (lf 3252619)) (node (node (lf 100615582834835) (lf 1008900882987483180) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614297269) (lf 1080987063388291168) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321431) (lf 7674566185375712411656) (lf 15101321431) (lf 15101321431)) (lf 3244337)) (node (node (lf 846764701413228692) (lf 109963377180726) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459205866317692932) (lf 1130496974353940492) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365720617126) (lf 104465953898518) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342703)) (node (node (lf 10846928735012479320070) (lf 8043681241621995257920) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 138001058627616) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 100065759707190)))) (node (node (node (node (lf 1335429) (lf 15033630816) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 9150611986836148224064) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129756332376260) (lf 1130511269615927332) (lf 129756332376260) (lf 129756332376260)) (node (lf 7986798647) (lf 999917877283504216) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 900805695837372444) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 138002266783818) (lf 66526963769417) (lf 66526963769417)) (lf 3260685)) (node (node (lf 119307817394325) (lf 1008905279020417076) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414162721943142426) (lf 136347898544234) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622460577) (lf 7674737322161552801800) (lf 123709622460577) (lf 123709622460577)) (lf 3473729)) (node (node (lf 10805813401) (lf 1035927978309894198) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821735768159698950) (lf 138001058529300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941733) (lf 972881984123240484) (lf 1941733) (lf 1941733)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 1026943870544150624) (lf 4630814725) (lf 4630814725)) (node (lf 11544125602) (lf 136352864600136) (lf 11544125602) (lf 11544125602)) (node (lf 53331750412361) (lf 1130511269750145062) (lf 53331750412361) (lf 53331750412361)) (lf 1153058410180837560)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 8486511197877514797142) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008925627905540248) (lf 1103490773510832196) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326231)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 1103478674856214536) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 7969660049559096819724) (lf 15504007331) (lf 15504007331)) (lf 3260747)) (node (node (lf 11476967587) (lf 868410) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1130511268676403222) (lf 5436416071) (lf 5436416071)) (node (lf 1966319) (lf 828759099868315690) (lf 1966319) (lf 1966319)) (lf 10470227996))) (node (node (node (lf 1188959098322862084) (lf 10201579626) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915728511117) (lf 1117002666804592712) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 138001461362730) (lf 14698602707) (lf 14698602707)) (lf 17249018097)) (node (node (lf 6641530511650192507012) (lf 126455380754476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 9150621008329054142554) (lf 135802102669463) (lf 135802102669463)) (node (lf 794653) (lf 1130525565817438282) (lf 794653) (lf 794653)) (lf 3309863)) (node (node (lf 2214830101) (lf 8855473082258443518004) (lf 2214830101) (lf 2214830101)) (node (lf 6644392003) (lf 1103512759717183496) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 1071961174314958860) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 15369281699) (lf 1117018059967332410) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125765) (lf 1130514567479771162) (lf 119310502125765) (lf 119310502125765)) (node (lf 1153054011597390000) (lf 114361961480272) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1080958478770372652))) (node (node (node (lf 9887652990688889487364) (lf 810733703289798684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 14630600794) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653084887) (lf 1130511270421233712) (lf 135804653084887) (lf 135804653084887)) (lf 3318163)) (node (node (lf 118209782161559) (lf 9150611975841031946284) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9150621013826612281444) (lf 12416639129) (lf 12416639129)) (node (lf 6510338137) (lf 882806691161735176) (lf 6510338137) (lf 6510338137)) (lf 3391797)) (node (node (lf 1319067) (lf 125356540198966) (lf 1319067) (lf 1319067)) (node (lf 13490495683) (lf 138001058463756) (lf 13490495683) (lf 13490495683)) (node (lf 6913040457) (lf 882806692369694746) (lf 6913040457) (lf 6913040457)) (lf 3391859)) (node (node (lf 88859811120685952352403462) (lf 117660629778496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 1130512368859136032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056371) (lf 1071967774337515594) (lf 2056371) (lf 2056371)) (lf 136349643374650))))) (node (node (node (node (node (lf 286725) (lf 1035933477612863552) (lf 286725) (lf 286725)) (node (lf 126456052375714) (lf 12885770304) (lf 126456052375714) (lf 126456052375714)) (node (lf 14631395522) (lf 1103473179177041956) (lf 14631395522) (lf 14631395522)) (node (lf 2040053) (lf 1071975470918910040) (lf 2040053) (lf 2040053))) (node (node (lf 139275) (lf 864776894657544220) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 126458870415456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 1103496269726875696) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 963870386017198226) (lf 1116987273641803820) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 136902151184565) (lf 9150666049822886068324) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332689952801) (lf 999900281473581064) (lf 53332689952801) (lf 53332689952801)) (lf 3424567)) (node (node (lf 1564827) (lf 12214845494) (lf 1564827) (lf 1564827)) (node (lf 125907571875973) (lf 1130512367516958732) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584129097) (lf 104465953980448) (lf 7584129097) (lf 7584129097)) (lf 3408249))) (node (node (node (lf 106663500726404) (lf 16644243576) (lf 106663500726404) (lf 106663500726404)) (node (lf 101166882259080) (lf 1080969471202246720) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465227) (lf 1103500666968145956) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 7969930297422576746566) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 1032298) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509769) (lf 138003608961118) (lf 123709622509769) (lf 123709622509769)) (lf 3260687)) (node (node (lf 119309428072601) (lf 864790091615698996) (lf 119309428072601) (lf 119309428072601)) (node (lf 12685058205) (lf 1103464381204840456) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564909216) (lf 5903624713299868942348) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227973)) (node (node (lf 15101075617) (lf 1026926274868150330) (lf 15101075617) (lf 15101075617)) (node (lf 117661167575234) (lf 1130525562193559572) (lf 117661167575234) (lf 117661167575234)) (node (lf 69826572574827) (lf 882806693175001126) (lf 69826572574827) (lf 69826572574827)) (lf 1026919677798285319))) (node (node (node (lf 10000375941) (lf 1035953268822163556) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8855419050058031251528) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 1130517866820010022) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105589)) (node (node (lf 7748434236364146507923) (lf 94565114003500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1035945570495938646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376087579) (lf 1130525565414785092) (lf 6376087579) (lf 6376087579)) (lf 3326235)) (node (node (lf 10537361555) (lf 136351522422836) (lf 10537361555) (lf 10537361555)) (node (lf 7121298999747529801888) (lf 138001461084168) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 125909316706469) (lf 828753600296828940) (lf 125909316706469) (lf 125909316706469)) (lf 3260753)) (node (node (lf 15235113123) (lf 1035947767908483130) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1130534358420930582) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584210993) (lf 1071957877793341482) (lf 7584210993) (lf 7584210993)) (lf 1080949682677350428))) (node (node (node (lf 10268778629) (lf 7895981168451274506268) (lf 10268778629) (lf 10268778629)) (node (lf 8707655931444491223180) (lf 119861129461846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981902380672499858) (lf 1130514568553513002) (lf 981902380672499858) (lf 981902380672499858)) (lf 17248821441)) (node (node (lf 810733705035423876) (lf 8043744281021662281772) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651925142) (lf 1117012562812010586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 1130534362313244752) (lf 69825364451415) (lf 69825364451415)) (lf 3260715)) (node (node (lf 86322065875085) (lf 12214288438) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 855780696156143636) (lf 135805726941351) (lf 135805726941351)) (lf 3359083)) (node (node (lf 15369347237) (lf 131948912394298) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013061) (lf 1103472079396962336) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023669) (lf 909834889216999492) (lf 2023669) (lf 2023669)) (lf 98966247915572)))) (node (node (node (node (lf 286731) (lf 13423018056) (lf 286731) (lf 286731)) (node (lf 12416589991) (lf 8043744292016778559552) (lf 12416589991) (lf 12416589991)) (node (lf 15906463941) (lf 1103478676735262756) (lf 15906463941) (lf 15906463941)) (node (lf 8121147495) (lf 972885284402954308) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 85770363158556) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 15033417824) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 1103512762401538096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 88520954929289) (lf 100067638165556) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 1117019159479009382) (lf 12953526425) (lf 12953526425)) (node (lf 123710025179345) (lf 936853185225162760) (lf 123710025179345) (lf 123710025179345)) (lf 3440955)) (node (node (lf 1827007) (lf 981884782781349942) (lf 1827007) (lf 1827007)) (node (lf 47834058006599) (lf 1130534357749841932) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068073544) (lf 972881983854805024) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1035945572240769110) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1130496976098770982) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 8781650096957661364312) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 10470015004) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 8412697199984778100822) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441666201) (lf 138001864179780) (lf 119311441666201) (lf 119311441666201)) (lf 3195157)) (node (node (lf 7969822190145161576596) (lf 8265042163909842763828) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12886466742) (lf 1130491476527284232) (lf 12886466742) (lf 12886466742)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 123708011454617) (lf 963880277192015930) (lf 123708011454617) (lf 123708011454617)) (node (lf 126458200121538) (lf 1130493676490096662) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826438324327) (lf 972878685722574886) (lf 69826438324327) (lf 69826438324327)) (lf 1008916274136809479))) (node (node (node (lf 13221666949) (lf 125354527146084) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 8855464086054305038408) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948553) (lf 1103512761730449446) (lf 16174948553) (lf 16174948553)) (lf 2007229)) (node (node (lf 86321931657363) (lf 8486367059599694495788) (lf 86321931657363) (lf 86321931657363)) (node (lf 1396180759362289702) (lf 8486511200076538052698) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1126021967331868874) (lf 1103496271203270726) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277089)) (node (node (lf 119857237680274) (lf 963869284760207412) (lf 119857237680274) (lf 119857237680274)) (node (lf 9445602264933327044768) (lf 1103492968507588616) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074083391570215076) (lf 828759097855049740) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277145)) (node (node (lf 29140078338053) (lf 1026943867054456890) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 1130496975293464602) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303419363537) (lf 104465954111536) (lf 141303419363537) (lf 141303419363537)) (lf 864785696656195628))) (node (node (node (lf 106507) (lf 6715425576528734748700) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 14362165334) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 1103512761998884906) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 1252047979033059334) (lf 981879283881033772) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 106115288719541) (lf 8855473106447699329120) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288357382577635406) (lf 828743704423596040) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3457325)) (node (node (lf 103914654638221) (lf 105565330604086) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235375299) (lf 1103473177566429196) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 936849887495585812) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539307)) (node (node (lf 125906229436549) (lf 136347898544186) (lf 125906229436549) (lf 125906229436549)) (node (lf 972891882211819716) (lf 1130496975696117792) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007219) (lf 1071964475802632260) (lf 2007219) (lf 2007219)) (lf 981884784526180406)))) (node (node (node (node (lf 548899) (lf 109961364357192) (lf 548899) (lf 548899)) (node (lf 11879620745) (lf 1008911878103760960) (lf 11879620745) (lf 11879620745)) (node (lf 14027366541) (lf 134702926430244) (lf 14027366541) (lf 14027366541)) (node (lf 8523800663) (lf 1071965575716913222) (lf 8523800663) (lf 8523800663))) (node (node (lf 647215) (lf 864776898818342940) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 134703463465030) (lf 53332287348809) (lf 53332287348809)) (lf 3178765)) (node (node (lf 119309428007063) (lf 819754095341912116) (lf 119309428007063) (lf 119309428007063)) (node (lf 172627285393450) (lf 1117019159881777254) (lf 172627285393450) (lf 172627285393450)) (node (lf 123710025113761) (lf 7305793433487435923464) (lf 123710025113761) (lf 123710025113761)) (lf 3375425)) (node (node (lf 1297071879269613584) (lf 8855464076158700388406) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 98531217785703672605851654) (lf 1130493676355878932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 828759099465662500) (lf 16175177957) (lf 16175177957)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 119856968843354) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 126457259802696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 134702926446630) (lf 7449731143) (lf 7449731143)) (lf 1153058410315284664)) (node (node (lf 5570224147) (lf 8855473069064303984668) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995733) (lf 9150566962934502342742) (lf 103915996995733) (lf 103915996995733)) (node (lf 136904298930329) (lf 138003206357080) (lf 136904298930329) (lf 136904298930329)) (lf 3227927)) (node (node (lf 1269787) (lf 900818889976905780) (lf 1269787) (lf 1269787)) (node (lf 21475368992) (lf 1130494775062216712) (lf 21475368992) (lf 21475368992)) (node (lf 15369789635) (lf 7305577262904345001996) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 2885984291) (lf 15033172026) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 134702523662358) (lf 4899528773) (lf 4899528773)) (node (lf 16108085478) (lf 972881984257458214) (lf 16108085478) (lf 16108085478)) (lf 16643981323))) (node (node (node (lf 319495) (lf 126454038773862) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 9150620998433449492552) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 134702523826218) (lf 1728595) (lf 1728595)) (lf 210015244697710)) (node (node (lf 99516339658901) (lf 119858310889516) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091751) (lf 1026940570264436826) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 1103512763877933126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211559)) (node (node (lf 2214830107) (lf 1008905281033994292) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 1103500665089097736) (lf 5033730115) (lf 5033730115)) (node (lf 7449927751) (lf 936849886958714892) (lf 7449927751) (lf 7449927751)) (lf 3277151)) (node (node (lf 10773348923200854310916) (lf 123153758814266) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436416009) (lf 1103489671180615706) (lf 5436416009) (lf 5436416009)) (node (lf 1153054011731837104) (lf 8191327243009885143088) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1026915283241828396))) (node (node (node (lf 1155085) (lf 8264952078723155656732) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 134702926528560) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 118207768879251) (lf 8486529189186280128556) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 1080987064327864416) (lf 12953526455) (lf 12953526455)) (node (lf 14967070935) (lf 7674584199774221926408) (lf 14967070935) (lf 14967070935)) (lf 3260721)) (node (node (lf 846764701413228684) (lf 900819989488533558) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940559313576148996) (lf 1103478675124649996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 972878684648833046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393)) (node (node (lf 10847144907794593103878) (lf 8265042170506912530496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972891882211819656) (lf 138001461280800) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023603) (lf 936859785516154954) (lf 2023603) (lf 2023603)) (lf 1245242)))) (node (node (node (node (lf 1597573) (lf 15302066276) (lf 1597573) (lf 1597573)) (node (lf 101166882275492) (lf 1026926276613275712) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362766885004) (lf 1103490771363348516) (lf 114362766885004) (lf 114362766885004)) (node (lf 7986667575) (lf 1071975471321563224) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 136354877866086) (lf 3959840787) (lf 3959840787)) (node (lf 1549291054346977352) (lf 134704134553680) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3326221)) (node (node (lf 119307280490633) (lf 1026919677798334516) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 1117024657439916144) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441441) (lf 7969885227341442498568) (lf 141302345441441) (lf 141302345441441)) (lf 3522881)) (node (node (lf 12953329821) (lf 9150666024534118629430) (lf 12953329821) (lf 12953329821)) (node (lf 118210990497987) (lf 134702926299156) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676909) (lf 1071961175925571620) (lf 15906676909) (lf 15906676909)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 1035951069798908000) (lf 9463472261) (lf 9463472261)) (node (lf 1409195) (lf 13422805064) (lf 1409195) (lf 1409195)) (node (lf 62127843434569) (lf 1103490771497566246) (lf 62127843434569) (lf 62127843434569)) (lf 2056411)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 8855446079352376918102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454570648) (lf 1130512371275055172) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162395)) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389089) (lf 1130500272620437512) (lf 106115691389089) (lf 106115691389089)) (node (lf 1035953273856082082) (lf 8191020978444014092300) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293515)) (node (node (lf 12013838499) (lf 16107044922) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1130512368188047382) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108085478) (lf 7969786166841337839658) (lf 16108085478) (lf 16108085478)) (lf 981870490875019292))) (node (node (node (lf 9740205138888510980100) (lf 1117024659184746608) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 109959619362888) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 1103489672254357546) (lf 14430134467) (lf 14430134467)) (lf 17249018081)) (node (node (lf 702645114753925252) (lf 11543593004) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015642742935) (lf 1035947769519194202) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1130534361910591562) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1946329101) (lf 1035926878798266420) (lf 1946329101) (lf 1946329101)) (node (lf 13356277955) (lf 1130534357481406472) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 855766402504769556) (lf 131407143526599) (lf 131407143526599)) (lf 3539301)) (node (node (lf 125905692565667) (lf 125352782102586) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1130517866014703642) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 118760007991384) (lf 974947) (lf 974947)) (lf 1116987275789402156))) (node (node (node (lf 10537246853) (lf 819740897981153308) (lf 10537246853) (lf 10537246853)) (node (lf 35737416605713) (lf 131956025983066) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881943) (lf 1103490772168654896) (lf 122610110881943) (lf 122610110881943)) (lf 3350935)) (node (node (lf 12282159251) (lf 1026915281496997932) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1035953267077333092) (lf 16711622839) (lf 16711622839)) (node (lf 6510338129) (lf 891813890416492552) (lf 6510338129) (lf 6510338129)) (lf 3424565)) (node (node (lf 1319063) (lf 126456051843126) (lf 1319063) (lf 1319063)) (node (lf 125907571876035) (lf 134702926233612) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121098343) (lf 936849887898239002) (lf 8121098343) (lf 8121098343)) (lf 3424627)) (node (node (lf 12282290339) (lf 119859653066816) (lf 12282290339) (lf 12282290339)) (node (lf 12175328513094792527882) (lf 1130514567882424352) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859795) (lf 972891881070067792) (lf 1859795) (lf 1859795)) (lf 900825488791502912))))) (node (node (node (node (node (lf 548869) (lf 105563317682240) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 131954281152576) (lf 11879637157) (lf 11879637157)) (node (lf 14027415749) (lf 1130494776941264932) (lf 14027415749) (lf 14027415749)) (node (lf 2007269) (lf 1071978769453793374) (lf 2007269) (lf 2007269))) (node (node (lf 139271) (lf 10469457948) (lf 139271) (lf 139271)) (node (lf 11216124835161333678096) (lf 15033253984) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571270) (lf 1130517867491098672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3383707)) (node (node (lf 88520954929301) (lf 94566456573996) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622745) (lf 1080989263351119972) (lf 12416622745) (lf 12416622745)) (node (lf 6510288977) (lf 1071957875511640072) (lf 6510288977) (lf 6510288977)) (lf 3522871)) (node (node (lf 1826971) (lf 9150548930943806783542) (lf 1826971) (lf 1826971)) (node (lf 15369543813) (lf 1130514566540247052) (lf 15369543813) (lf 15369543813)) (node (lf 8121000009) (lf 891813892027105312) (lf 8121000009) (lf 8121000009)) (lf 3424633))) (node (node (node (lf 1089541) (lf 1245310) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 105561572851776) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130525563267301412) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 8191327255104513048646) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 10469851164) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 134706147819630) (lf 136904298930391) (lf 136904298930391)) (lf 3293455)) (node (node (lf 119309428007049) (lf 109963242962996) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 1130485978969063432) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564843680) (lf 6051198665889813790732) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342661)) (node (node (lf 106113677893785) (lf 1035933474257109050) (lf 106113677893785) (lf 106113677893785)) (node (lf 126457260597442) (lf 1130534358286712852) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129856929839) (lf 891813892429758502) (lf 62129856929839) (lf 62129856929839)) (lf 1026919677798285323))) (node (node (node (lf 11074117765) (lf 125354526982244) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8855446071655795523656) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 1103500667102363686) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2105581)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1080981566769725526) (lf 1499191) (lf 1499191)) (node (lf 6107521051) (lf 1103512763743715396) (lf 6107521051) (lf 6107521051)) (lf 3178785)) (node (node (lf 14698127515) (lf 12080627764) (lf 14698127515) (lf 14698127515)) (node (lf 9445602264933595545776) (lf 1103489669972656136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820260036) (lf 828755799320117260) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 119853881704506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1130491477735243802) (lf 5436416069) (lf 5436416069)) (node (lf 62129856716849) (lf 972881984525893674) (lf 62129856716849) (lf 62129856716849)) (lf 1116978479696379932))) (node (node (node (lf 13490004101) (lf 8043555121041219354652) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 123159664394326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 1130517867088445482) (lf 1761367) (lf 1761367)) (lf 1157561459784024256)) (node (node (lf 1237015) (lf 8265105209906579554348) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1026943867457142880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 1103512765085892696) (lf 69825364451407) (lf 69825364451407)) (lf 3375405)) (node (node (lf 103914386186389) (lf 981884780365168694) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 1130491476795719692) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 104465953882132) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 12148056197) (lf 136347495776314) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 1130493677161185312) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056437) (lf 936856486981271620) (lf 2056437) (lf 2056437)) (lf 900819991233364022)))) (node (node (node (node (lf 548875) (lf 963880281621315656) (lf 548875) (lf 548875)) (node (lf 11879637129) (lf 8486484164185122619456) (lf 11879637129) (lf 11879637129)) (node (lf 13624713357) (lf 1130500274499485732) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 936857586895552582) (lf 8121147479) (lf 8121147479))) (node (node (lf 647179) (lf 105563585773596) (lf 647179) (lf 647179)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 1130534360165761072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681)) (node (node (lf 101715631349911) (lf 8043600170231632674868) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 126452293779558) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490649) (lf 972881982244192264) (lf 141302345490649) (lf 141302345490649)) (lf 3473723)) (node (node (lf 999903581619568790) (lf 8855446061760190873654) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 56630151028807) (lf 1130485979774369812) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 828753601907441700) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 117657945587798) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1130500274633703462) (lf 6375989323) (lf 6375989323)) (lf 8121147481)) (node (node (lf 1543675923) (lf 9150566931048665137180) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 8486484176279750525014) (lf 169328347856916) (lf 169328347856916)) (node (lf 136903762043033) (lf 138001998397510) (lf 136903762043033) (lf 136903762043033)) (lf 3227925)) (node (node (lf 7969822186296669536392) (lf 8412616116499787612212) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 1103472077786349576) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 828743704692031500) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 1008911880453062808) (lf 981894675969933370) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (node (lf 69826438324303) (lf 999900283486847014) (lf 69826438324303) (lf 69826438324303)) (lf 15435874315))) (node (node (node (lf 13221798021) (lf 126454038610022) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 9150611991234194735176) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16175079633) (lf 1130534359494672422) (lf 16175079633) (lf 16175079633)) (lf 1941693)) (node (node (lf 99516071190675) (lf 864785693569187884) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396180759362289686) (lf 8855446081551400173658) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1126021967331868826) (lf 1130517868967493702) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326241)) (node (node (lf 1286173) (lf 9150566944242804670516) (lf 1286173) (lf 1286173)) (node (lf 9445602263833815416992) (lf 1130514566271811592) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008066820014244) (lf 7969786150348663422988) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342681)) (node (node (lf 55528894341157) (lf 1035951066443415610) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512329) (lf 1130500273828397082) (lf 4899512329) (lf 4899512329)) (node (lf 141303419363505) (lf 972878686393663536) (lf 141303419363505) (lf 141303419363505)) (lf 11543969836))) (node (node (node (lf 221195) (lf 7084360458003596869660) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 131955757547606) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 1130534359763107882) (lf 52232775720983) (lf 52232775720983)) (lf 3219847)) (node (node (lf 10256777044238822162438) (lf 981879285223211052) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 9150621011627589025888) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195735) (lf 855765302187819016) (lf 123710025195735) (lf 123710025195735)) (lf 3178801)) (node (node (lf 103914386137229) (lf 8412580088802280210486) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1130494775330652172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 972881983049498644) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 109964048269376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7969930299079227113608) (lf 1130500274231050272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056439) (lf 936857586492899398) (lf 2056439) (lf 2056439)) (lf 1026920780799967286)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362542166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 1026926275271098432) (lf 12416491657) (lf 12416491657)) (node (lf 15906513037) (lf 138001461313572) (lf 15906513037) (lf 15906513037)) (node (lf 8523800631) (lf 972888582937837642) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961593105863934033926) (lf 109961632350236) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3691421747) (lf 15301853284) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 138001998348358) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)) (node (node (lf 88520954912905) (lf 900818886352912436) (lf 88520954912905) (lf 88520954912905)) (node (lf 172627285393434) (lf 1117024657037197418) (lf 172627285393434) (lf 172627285393434)) (node (lf 141302345490593) (lf 7674728314962298044424) (lf 141302345490593) (lf 141302345490593)) (lf 3408193)) (node (node (lf 1297089471455658000) (lf 1026920779055136822) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217821732469624815622) (lf 1103473178103300116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974509) (lf 7969786163542802956324) (lf 1974509) (lf 1974509)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1080983767537811546) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 13422641224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 138001461329958) (lf 7449862223) (lf 7449862223)) (lf 9445854497302812229816)) (node (node (lf 10134659219) (lf 1035913684658733084) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 981902374967394390) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903761928345) (lf 138003609010270) (lf 136903761928345) (lf 136903761928345)) (lf 3277079)) (node (node (lf 32437539397651) (lf 117659824472116) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926222913568) (lf 1103475376321282056) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 7453151215494289850380) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 2886000675) (lf 15301640250) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 138001058545686) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108085478) (lf 1071961176059789350) (lf 16108085478) (lf 16108085478)) (lf 1008923970718318603))) (node (node (node (lf 581639) (lf 131951596798058) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 1035937873914544200) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839151171) (lf 138001058709546) (lf 5839151171) (lf 5839151171)) (lf 210015244697694)) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091735) (lf 1035947768177016922) (lf 105015777091735) (lf 105015777091735)) (node (lf 794715) (lf 1130534361642156102) (lf 794715) (lf 794715)) (lf 3227943)) (node (node (lf 15944730714125) (lf 8486529193584326639668) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1130522262853320712) (lf 5033746499) (lf 5033746499)) (node (lf 7449927719) (lf 1071957875780075532) (lf 7449927719) (lf 7449927719)) (lf 3318163)) (node (node (lf 11611185315) (lf 125351439925306) (lf 11611185315) (lf 11611185315)) (node (lf 5973286921) (lf 1130511268944838682) (lf 5973286921) (lf 5973286921)) (node (lf 1085498367919390896) (lf 107764891713604) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1035922482496585772))) (node (node (node (lf 80999653353768227677749252) (lf 8486313007608072929308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 138001461411888) (lf 119311441748167) (lf 119311441748167)) (lf 3285391)) (node (node (lf 12282175639) (lf 1026915280154820652) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 1117015861346893920) (lf 106115288719513) (lf 106115288719513)) (node (lf 123160269373654) (lf 828753600028393480) (lf 123160269373654) (lf 123160269373654)) (lf 3309873)) (node (node (lf 846763051944411276) (lf 119858981978166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940559313576148996) (lf 1130500272888872972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145509) (lf 972881983183716374) (lf 7584145509) (lf 7584145509)) (lf 3482023)) (node (node (lf 10847144912192639614982) (lf 8486403099391829803072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972891882211803272) (lf 1103489671583268896) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2056419) (lf 972888582535184458) (lf 2056419) (lf 2056419)) (lf 117657945423930)))) (node (node (node (node (lf 1335443) (lf 15436284006) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 1035933474525855808) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756332376204) (lf 1130512369127571492) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712130791) (lf 7674737355146901635140) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 119857237147676) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 15436071014) (lf 12282405043) (lf 12282405043)) (node (lf 1549304248486510664) (lf 138002669437008) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3162383)) (node (node (lf 119309428007061) (lf 98964502691892) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 1103458883646619656) (lf 12953559213) (lf 12953559213)) (node (lf 141302345375905) (lf 7969930263337716285448) (lf 141302345375905) (lf 141302345375905)) (lf 3547567)) (node (node (lf 15100813469) (lf 1080963974583681078) (lf 15100813469) (lf 15100813469)) (node (lf 127007083520195) (lf 138001461182484) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941677) (lf 828755801064947750) (lf 1941677) (lf 1941677)) (lf 1245195))) (node (node (node (lf 10000343173) (lf 123155503726688) (lf 10000343173) (lf 10000343173)) (node (lf 11544125602) (lf 8043744296414825070664) (lf 11544125602) (lf 11544125602)) (node (lf 62128917192777) (lf 1130512369261789222) (lf 62128917192777) (lf 62128917192777)) (lf 2105595)) (node (node (lf 10403111059) (lf 8412535047308448284716) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 9150593984532266614870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962432152) (lf 1103492972534120516) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3195163)) (node (node (lf 10404224881745549475850) (lf 126455917625396) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 106115691323553) (lf 134702523547656) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 15235063971) (lf 16643981370) (lf 15235063971) (lf 15235063971)) (node (lf 5973286983) (lf 1130514567211335702) (lf 5973286983) (lf 5973286983)) (node (lf 1958118) (lf 104465954062378) (lf 1958118) (lf 1958118)) (lf 1026906487148806172))) (node (node (node (lf 9740205138888510980100) (lf 136349643423864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 9150666034429723279432) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1130511270018580522) (lf 14430134419) (lf 14430134419)) (lf 17249018049)) (node (node (lf 810733705035423890) (lf 131952938975276) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802505322663) (lf 1080983764853407834) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 1103500669920936016) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 88521223397525) (lf 1080962874132480052) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 855768601528057876) (lf 131407143526567) (lf 131407143526567)) (lf 3178857)) (node (node (lf 125906229436579) (lf 126450951569466) (lf 125906229436579) (lf 125906229436579)) (node (lf 119311039013063) (lf 1130522264061280282) (lf 119311039013063) (lf 119311039013063)) (node (lf 974899) (lf 122058542874718) (lf 974899) (lf 974899)) (lf 94568201568300))) (node (node (node (lf 11610988677) (lf 100066027552796) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446957) (lf 136354072559706) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415303) (lf 1130512369932877872) (lf 135804250415303) (lf 135804250415303)) (lf 3416479)) (node (node (lf 14429642899) (lf 1035922479409578028) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 1080989262411546724) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510338081) (lf 909828288926007304) (lf 6510338081) (lf 6510338081)) (lf 3473717)) (node (node (lf 1564833) (lf 12214681654) (lf 1564833) (lf 1564833)) (node (lf 15369543875) (lf 138001461116940) (lf 15369543875) (lf 15369543875)) (node (lf 7584145481) (lf 972878684917268506) (lf 7584145481) (lf 7584145481)) (lf 3539315)) (node (node (lf 15503515811) (lf 123158187999296) (lf 15503515811) (lf 15503515811)) (node (lf 12175328519692063694858) (lf 1130517866417356832) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1859763) (lf 999913478834339920) (lf 1859763) (lf 1859763)) (lf 12886147136))))))
set_option maxRecDepth 524288 in
private def p30158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c31e85f70bde091404385c705aa0cb4102832f050615ac3778e790cd61b7c119858f177e014c75845c78b8e021e04380a7015623b45ff840b17f9171e13a80710b8e1bbc335869f1dcf2edc6528053086e025a2e3c275050a171c5db8c9f00a623b42058c9a9dc305fc0c28189031a314c5e68bb118d62fb4138806f00a610dc05380970d3e19ac3778c5704e20b54196832f0b8a0a1a4f4c76f0d8523b613a80710c7a10c42c788ed04661b8433786a1012e029c5e384c91801002e0c280230036190c3208ee304c61e8c31f863d03fa07fc196832f010606340c4817f029e10141a782110baa002c4f48bb3175a2ea45df8bc3048a163c26488ec93d3014c758858f13d2241c48185a911fd27a62c784310c7a27a41228bc9184e13242e28ade93d32fbc5e78b3d191602844f4400b80162ec260dcc1b16620edc60f4eb184ea01c46418c2117fa336c12280a7086e3af2005cbed18a62f346358c65014e09c403780b3086e132400547a38c8619043d18eb1189e3b84772c2631dc707041204ee1989e3b1c6544ed78aa20e6a763c33b191f0b541964c4f989e3b846478ee30f463b5c1298c6f04e601c402a818d19d21dd404b86a30ce61b5c75f82c71d8d3b8e7708c8f02fe300c0508b5d03123b8c763cec706593b8e2fd85ef04320b9a770ceb11856313c0d987a3048606145f1806f1dc23b7c053817f18053b863ba818d19d13b7e1378055012e3af4351832f0ce60cb436b82c703e53ac676b87a30486095412c8c6f191e01c4136818d031205fc6748bc518061dd402980a7012e1a8c33986d71d62313c75e8ebf1dbb0cbc163832c9d633b5c3d1825518de01c412c8c8f04da0634674877503122f14029817f1806029c04b869f0cd61bbc1218283065e3ac41964edb8f1a1b4a76bcb8d0f463b540bf8c03013601b432186411dae31bc134818d031206146748bc517c6054c0298775087a025c1398207189d3b663c786be9daf2e343d18ed502fe300c04d806d048618f412882411856008c019818517c6054c03b86950cd61af40c68189080a33a45e28cdd016613240a04ed58c861904769c26704d63b460dd82408cef1e34394400b82821afc361866f0cee1a8439d809700160fea3d1c7a319513b3e361876f0e7527a6059805300e218f421e8097045208ac4f4813f138e1af4270866b1d9b1b1c0cb443d8166014c21e47a3847a31bc0bf8c030f46323c19d832d058e0b5c16a8bc5189e014c0db8273042608640f98c2b16ba1b4c01680a119cb19ac344805a8f4708f463787a3048a30ac1238b8d008e300c10b8b5d19ca053c0414ce580a2029c1368071031a06240c28ce9178a2f8c3ba8cc98166025c21ec69f0d421a8c335866f0ce61b1c35f86b5032e050426f80ea871f029c02a81950d8e1b2c366866b0ce619dc34f86d30d1a1bd404b81f500c6016c1438551071e10f40178cd719ca39446644ecb8d6e1dbc36c4ec981d2016c762c6b10f1a1a22433c6c910cb1e3c35647a390ca18f43d1823d18de17e42f7818d031206140bf8ce9178a2f8c059886719ba39e466b849108ea2392432c8650c7a17e42f7818d031206146748bc517c6132466e8e791d8a335a763c33b19513b16248847511d12e9e33d86da91cf06ac29348658c8618fc31e85f90bde06340c4818502fe33a45f18c0309ca13842648ba719ba39e4248886511ce05d420585269d871e5c3b3c7910ecd3b0636d80970cf61a9a75fc1b703e53af61418ebb812e3ae637788c38f1a1a7a433cbe318062e9c3ba806f0c8618f426488ed118608bc433814102ea1afc361866f0cee1a8439d83fb012e0d540548cc9082a33925d3c14f02a2054c5d38b8d1d6f011404147758c7a10cc2178cd71cf23372341c6830ee93ad62fb85ef040215b2759c1e91ced3ac616a8ca89d5f112c2e947078b7e1752342c6850e0d3a3674687089d5b3a5c343c6870f253aae07d82e69d53182c32b4e879d0e1c22753c631055e3a963c28ea38f221bea74fc6091d3d1a063c386810e320cca343c6870f0618c2750c3250ca13a7e14f82be9d3b181432d86348c67181432d86329d37182c31841bf837e009274cc6870e293a5e30b86569d2b1a1c38a83349d270cd41678e918e2a1c0e3ca87028dfb1bf419a86810e313a3e3c98e8d8f2a1be2745c297055d3a2603483f48efb1df42f14e878f2a1e0a742c6050c653a0e3408705059d3a063c486fc9cff007c010853c9cfb17dc2f48e409cf7185c1664e7986ca101273bc60906020c7415e4e759cea347c1dd8d1c8c77197431d4e7587a20efc68d4e73850a39c6369878d0ddd39be18f86509cdb0e9c31283a49cd7045c0354e698e5e399e3b786b6837f06f40df8602891318941d384889ccb188427b4465817a119272bc5f10bfa122a221ce570885398e32f863a9cc3187c31c4e5f82460fa40354107820e397605b80dc9cb712c431d4e598c0a18ea72bc7290f1a1d02247c48f0be61222289c5130ca139565a784c916b1394e30481e90a9d39461ec8e4f86ba0e9a726c3e1074d392e1f3806a9c930f841d24e4787c2114a722c45d08be18042f582bd03bf07b40ef80249c870c9c3284e418642194271fc1c1047138f632a8e3b8f0638e63ca87929c6f2a2424b8a6e9c6b18443184e338c62177c1564e3185360c52717c1c10409) (ReplayFast.packedGroup 6 0x1440388185031206340bf8ba917c22f1c05080e90d621adc3c6876f0d121a9404b8433085e10a478c8bda922b0bd418089149e570a6c18b47938f2a1e4c7544f298d5a1e3c3454f27979a163c5ed4e559caa2ca2144c28904f2190c31f8f271dfe0cb2793c2891e3617ec2f78f2583120b9a791c5f70bde3c862b885be9e3b09b41378c2c9e3709e404286430c7e2d2c77fc17f069d2d2e19682010b7d0a2611e82790c7e190477f808502fe06240c2818d0b7e16ec5d685c10bb610e478d82110402159c33f832d065e0a2437987810d1a3c745d88b27178609b40288b4b1d753c7633f8b5980a63c7c1368ebb1696334c78e8b589e3f014c59c8c631e3b0f0c0314b4b886610bc5a58f1919953c6e31e85f70bde2ebc6168beb189615c4029826d014e39e475d842f188115d6219842f0ae93bfe6058f1f1e3605fc0f8823d0bee17bc78e809d0156029c2df8b6717fe3bfc2b84f1f9e3605fc11e867f1e3b09bc0f880550bee17bc0c685bf0b7617040c28571175a0e2c78e8ebb1e2a10bc6354f1d84de01542df85bb0aa217047398c729e3709e40424f1385323c4a78ccb0b1e2f00a402d4f158c7a319473c8c629e1f2c2c786c02900f13c263c086d69d631b2c37dc7810d1919ce02a86fa8aeb310473c8c3e81df014c04b8eed01dd0b760598eb0810b002c3d1863d0bee17bc04281890ce63c346208baf1e1239e42ba8c3f1e1e30b4038843500a609c4320863f0baa17142aa82dd1d753c360c4800b1e1a1e8c042800b0c8218fc2fb85ef181617542b685c50aae2142789c2ad1d1a0c5a788c7950e113c3e31e824100461012783c35f08453b7e036824b00f53ac60c28bca961718f473c8f068cff029c0518b2c8ce71e8c339858f0cfe02140058b0a9443287c51085a9144d302e18688b185f60cb2339cf0f0cfe01543d1843100e6021413888b1047a3b7c04b86a30ce61b5c7588b39042e302c2ab81b303e93ac602a866b812e1a8c33986d70d3e19ac344805b000a3ac276fc23d014e05fc5f648b19e1e19fc02a87a3086201cc04282710c86190412188b104c6085c59c85c501463aea458ced5048619fc3d1843100e6021400586410c7e17dc2f7824102fe06c40c28edf014e2f1c2ea856d0b8a155c4584b0b8c8218fc2fb85ef0baa15b42e2855716153c3e00581891e1b05fc33d4e6b88de2ac24afc03f1cd519fe005867f18651bee015805a8cff1e8c005808503123c34616858f1e1e2fac19e832d05fa0bbc320863f0bee17bc2f385d50ada171458589e5162e257c510857905320cd457f87170a9219fc0e486fb05593c3e3d1800b010a06247868c2d0b1e2ebc029843100e609c4320863f014e025c34f866b0dde17542e28287065e0cb417d88569e1b2ebc029843100e609c411e824302fe2fac5b5c0a716d53c2e3c786969d773aec1424f0981560274622840b16dd3c1e667840b17093c1631e8bcb17b6156c73c8bd89e07011c0414f0180e201540db8c7304661b543c786e09dff00f41f0806a93c306ac1a748b580aa31ca16ec2dd161522c604088b490ef00f4041486990d221dc0e788b0916f169445b48b58c7a2b644f0813b11693bf62188435199519f639980970cfa1aa277dc6a3012d3be604b869f0d4619ac33986890e5a1b7e36f805e9def1e043964ef39dd60a12641c1b1048131ce0db81f4810b0624042466f8b1e13241ff42dd845a2782042cbb31de6021463987a305ba002c61782770bee17bc0c6818502fe322c5e78bef016602a40508c87167a19ec10b856d0aae19ba33dc6430c7e17ec2f782e7069e0cb2337c055181e06cc0fa86d50db619bc33d866d0e62320c1a880170076105463d4c838c7a10147268c8318fe3bd61ab847507353bce3d182dd001630bc13b8055030a2f3c03780970d4619cc36b855703ea06c40db824118a53b862ad839498e71e8c16e800b185e09dc02a8ed516ee08f46298c73036e09dc02a86a30ce61b5c758c55703e931ce036817f012e026c5f742dd8c7a10c421a8c831cf231fa049c58f06ae1324200400b8f463b84005817f0c8618fc049834f065a0b740c68c7304ea01c45bd8247013a32945db843700a62dae04b869f0cd61bbc2e28284812709d40388ed5047a082416a8211065a0cbc0c6818901263ac40048b6716c62dac4618b209d632fbc6078b3d11862eca004c071048e027400440938c7a024c2188437086a3ac473c8cd29dc3002c76a823d1dc21e8a778c0b3030a2f32777cbd91cf22f6a773c05b000603a2378c6970f1e1bc2005c00b0412002c77187a30c8618fc0c68189030a05fc1a7832d058e082c5db8c73175a3b9a515c7810d6928865158a250b5a2882776c6b50f021a8a773cb4100a609c40518bd11dce02cc3528e6701d13bae33d86f68dbf001c1ca400984e218f41418ebd0dde002402980570cd62ec45de86df1cf208cc774c58f177d2eb6037807117992e560b58eb691db1e34358400b8c86190477182630f4606340c4818502fe3b8403882750016303c5d68bc917ce309c05384371992053c0a88083008a2e52005c7a31dc63b8413a807102fe06240c6800b17de2ecc6458437118623b459e4cc980a63322476c21118e5230e029802d0142171e02d8087812e230c344400b8f463b8c0058ee1036a09d4038817f030a06240c686430c82)) (q (ReplayFast.packedGroup 6 0x2e1403680991e191fde31f86410bb6179c483817b0c8618f42fb84050816101c01082670a8e05340f7817901aa1fdc3e8822d18ad306e02880590c7a308473c8405183e0d441af847518360e4a77ac22900a206141638ef51daf18f46588e79080a32bc011835108ea3b5c1024ef59dc604d406481851dea3cb62c78c5a9e4730ac1048ca89deb08a40c28cb90b7e01442a88ef50fe13c6e1db83948dbf01442df85670aa22ef41e186de9dcf14142234ed1814219fc5f74ea59d7e07cc74ccc8317d93a560288e730eae1b6c0f98011000a3b22739c0510d221ae47734ce5886e1dd2629c14f032d2f9e5f6825117cd02360468229830a08a2627cce50d3d303e5128b6297b718f42178433177e39e45de408d82f60614028863d1e5e2fd4050805b0d121a2c3c6878f0d3e1ac434b8b7b011a09bc1398c7718b608f4512824104862dfc00f8077029e05325bdc18502f62fd40508187196e014431e8b7b173e02bc0758475195e39e46588073085e025a5bdc18502f62fd40508187196e014431e8f2d01722dfc0a6806d029e025c217842908663c3c6584b6b94561b025a5c18905c52c666078ed118a50b5e16b87d884a306ec12847258f021c92587c6a907321cce3898732944b094c11e49e78d42025a4f2c8c5066d277e0a78153119e2dea128c251047d275e75881949353014404c807700ba25ae37d8698922b02cc07449078c8618f400c804b008e0534482c17b02f1240e20a8ce091ff1e5c385c7910e1523de02880a1032a03a451586ca8dcb1dbc372469d8e8e1c4c34e48cf84b23c0a462c7870e31230e2e885ba8fb30cec19647099d2a1c223c3c7890f0d0c665e9822983062ee20fcc299055d032631e80c9045207e418c818318ee2ee4029817b17ea029c0c38cb70fb2316c1208ee3004630dc202826f196201cc2178ebb0b821fe62dd85c519711f66053807104da1f6465c85bb0b7e17042a88ebb1e0210cc61b87f18ace32ba3ecc4370fb11f962028cb08fb309b40388b6a8f57082464844e78482316a18ccbd303f308a40648085030a2f3c18c8bcb00aa09bc273832d0b7e0b1c0bf85510b762f1c0fc85c1014e39ca273c229019206145e78319010a0cbc5e5826f00aa18f40bf818d178e3c8c5f080a71cf22f6c039842f1d790c6614486430c823b8c78d820904c508a60648229030a03241148319065a0cec5e8431981920c6411485e70bde18fc273828b06760a4411e8903179a1eac100863511fe15f448247ab979609cc78085510b5216dc62744e7819208a42f385fb0bee17bc320818909ce0b9c605821305fa152442387d910b20a342c1885689cf06345f08189175205fc5e38207041e2d2c7718bc916521e8c5e68bad086e09d446143198452179c2fd85f70bde1904483828d05162c6419681890632139c173422984522f4a273c20704021524587857716050c662f385f70c82084c17e85491e662c6a114cc91030617ec2f7820d05d608a44bf831904f20a6c3568316845317dc2f382130c821524273820d0bde233c50b828d144a15dc1148a1e8d5b0ccc74c870889cf0a2c1878291120623dc2c189048633231414684e7192227942f385f70bde190410682130a92275c2bb89df045316ec2b640c98192061435640c9863208a40648bd28dc7081c17140c99922060c13c85e70bf617dc2f78641041a084c175854912d6275c06489a9061e0a444f3858313c90326121823d03060ccc5dc8c5b186e1c5c13982c91d46032218cc22909ce1ab463b86430c7e1b8c18c89a88f533a9415646e3992209f413d8243047a1eac3d48c5b1e76091461b8c17036e085c11b8b450dc63cbc3c0868d00b51ab61148bd309cf06145e88c0b0ff108a6356818504522f4214ec61509c6195a114c6ad048608f479a829d0e121e5437c863d181605fc0c48185031a2f1c5d48bcd175a2f841148f311652216c3f8883505de139c3f288c31e7d1ab679a829d0e121e5438a86ad18ee32441098c1706662452356cf3517a6060c5dc8243047a316c114829d0e121e5437c8245048e2dfc7968b9f015e1ab479fc29905593cd614e87090f2a1be4121829b1e6a061411e8c5b0452032461b8f3d99223cee104820d182e091463b40c9830a090c11e8c5b00e2060c5dc8c91019209141248c7704322d140c3817b196e2fd4461842f086610a479ccb0b19613cde6588431197103266488243182e0ab410b8213168a31dc0648b7f048e316c339c1bb047d03260518f2f03062ee47968b9f015e19cc79480c89e6b0a6c163829d0e121e5437c824317a608f41968bcd17a2302c180833b179e091415687e4932708f45e64971879e2496017805e922b179c2fb86410a9224944b88993039e2452492c2f505de24940e78a169e67160c581431982f60d2a14ec31706320a7414d829904521ab278ccb95069d1ab63568f19030a2ca45e88f318432085c5e7824517913c661218bd3168a3c645bf818317723cb45cf805301d21ac435b878d0ede1aac36c80c91d7e00dc61b820b182d3c661248247182e085463b46ad9e322f4c356817b17e91ab60508f2f00a2090c02d86890d161e343c786d30d5a3afc61b80c916fe09241238c17040e31da064c63d1e5a2e7c064814f029a00640414f2d8c7a3cb2797c63d005200ac5bf8b9f1e5b02e40b2814c9e33) (ReplayFast.packedGroup 6 0x54c3db80eb0de61bdc33487810eae322c5c5868d0d4e09bc02d8063012e00bc21d8903198923de5e48be10a0619a45ef80eb015a02bc5c8804b0572047c06d47f18c7e07dc163832d0c86064421e834f0142023402885750d121a343c687810d621b2c3798199032a1edc5e7826f0506090c12289928f6f053c0c680b302a2054c075866919162e2c5d2826f0506090c75b46698c7a137c2718c0b107110f60fb82c7031a028404680510fb22f44652806f016610f4609802d036615d4344868d0f1a1e0433486b10d96005c075819906a2119c23a846f0a0a325c6518c9f07be0e9221ec08d17a201bc050805104a2277c62b8195087a09cc36680970ede10a421784330d363c3c64d457580a215d21c6c0ed01420234028838d186e1edc5e98c770166245447b86b1029e054c3c68c1f16fe1a2402e88cf005a305a1c6c0ed071a30da338c0b300de1fc409f438d8322023405080510c8618fc5e98c9109ce01bc0598c21029e05d45b9819506961b2c3668a250f021dbc62d86710d1a1ad4352827301d6025c2338c4100ba005c1d7838d06a20e946574c41805a084c60b4c21811a2f4c03784e70142014460f8c21196630fc0138029005a00bc5bf8c17195a020c4678243081e31dc658826f084a3af2076c0a1011a0144197808f058e0cb40768bd300de2dcc60f84e7184232cc61f8029005a00bc5bf8c17195a233c2078c77196209bc212808700c530fe0468bd3016601bc0c880e7031e0284028863d0c7e0174344878d0cd21ac400b80eb06a2119c20284f7196214a41aa8357195a32bc617c3db0749308660f808d17a602cc037819101ce063c05080510c7a2d9c02e86890f1a19a4358801701d60d44233840509ee32c427c8c2096cf00a40178b6716fd30860468bd300de0284028805d0d121a343c687810cd21b2c00b819706aa30bc65644e7836206dc2734c1f8322039c046818f0c7a0ebc6108cb3183e32b41db83cd195e32d423c850d09ed30861de83d3184232bc23c8cb4983f02345e980b300de0644073818f0142014460f80eb0d621e3434a8c2f082a3c345bf4c2f82a610545bf4c1f8c7a119c27b850d196a11c46038cae96e70234163832d17a602cc0c880e7031e0284028863d029e2dcc0cb86cb0f021a3435a8b5901d60ebc23384f7184232cc2868cb508e20f3460f4c21875e0ef41e48c1f995e32b4603c35d07492dce3218191011a05d4163832d17a602cc073818f00a218f427c84f708ce03ac358878d0d122d645b98cb508f232bc1db83bd195a10546594b738a1632cc1e68b67882a32b25acc0a11353014403147f18c7a1b0435f87810f1e1ad436480eb0cff065c115c46709f213da076c32f011e0b1c1968c36811f0284046805101da07dc5e5806f122a1ac435b878d0ede1a24352808f012e08ac6038575805a016a115c0a100a2016c013802916de233c0418c2f04aa3c72114c0290fe1023e2ba808e83ef028404687b704522f3c0fb8bc904a208ac5e641f78142023402881b31d2a39cc13b875717c61b6c0fb42298f6e08a40508051122a1ac43c686890cfe3c5c5bb47b7814209bc74a467f80a2245435b876f0db21ac43c68689014219fc74a805b04ee001401687b703ef07dc492c5510b7d1fc60a980768f6f31bc1288c2a8cff0284115c2731d2903b60768643032202340ba822980a208a448a86b10f1a1a2435b876f0db202840288e9500b609bc1398277000a00b458c81f7144a15442df8c6e845302840468e9504de09cc5e78a25179903b63218191011a05d40a780a100a218f45e5806f0166245435886b50f1a1e0434486c1028203b46208e790816103c61f8c4518760ef449240ed8992023e625818d186d02360c2808d186e08a40bd8187030a060c7718c1f01da023c21b84330eea1fc42df40ed8c7a17bc31f85f900e201b40398bed16e6319478a8e79081611d4248852718ce14143db408f9dc6061462d81851e5e08ac047822900a218f4076814d015a3b22115c17b00b2028433f809904562fba076c17b00b203b4768818501da08bc34bc0510b8d08be1368c7681db307c1148135019205ec0c38185030601442f7863f0bf203b41158697012e09d41178bf5197216fc2dd85d10ace149c6598491195e141423a89c28d2f0144627422b826a03240bd80a1014a2ffc5b3840b16b22ff2076c14f026a0324028809901da08ac2e340ed8132307c0478229030a014403b89a90d321a5c1d787810f1e1ad435080ed012e119c23a8275195e32e42b383aa983f061c0c28cb6811f061c0c2808f196d2dee216843119a633a44b8c5670b7d023e0468185011e30da3fbc05112e115d631e8574811f18f477187f7011e10bc21b842908661dd478a85bf0b76159c6658ccf080a2c2c20385d1004200a465e8c7f029a0f3c123814f13511fde0bd818500a23bd4394878d0d121fdc0168bf50142016a5acc58f1186300a3fbc1850fee082460b47f7830a305c0c282291dc6315c77a872f0ede1adc39687810d461ca43c686890d2a0b1c09a80c902f6061c02c863f0c8206e410282070fee326c039858f1e4616ec2b385c10bb610e45fa8b7b18ee02841158b58920f18fc32087f10ba91fde11481350192061c0c1863d0bee17bc31f86410bf239e420284910ad600842dd814d0bb61fdc0a7840b08ea))) (q (q (ReplayFast.packedGroup 6 0x3aec62d8245182d002600085bf0ace02347718bad00a20024647832f03ee09b4047809683ef0004647832f03123b8c028805917623bc40fb8f1e801300040c481911dc6190c31f834f065a0b1c004826d18ad002604680011dc62eb402880970d3e1a8c3c687810d121cb435a86df122a2f42000c0090312000461b42298a0a0f5422341f38c7a10bc2198eee811f3ae41434001845207cc2df8551001205f40c4808f0002014418c8bf509ce32dc03780a106860b2631e842f086632c473c8cae845307cc2dd800903120b24137827318b608a463b42c98012062461b4229851a08f20f9c009031207cc65c8277186d07ce0048189197200240c4808f196e0cc4004818900a210dc11481f3059201bc04b86a30f021cb41ac8c3706b60624273435b886e014403780970d4a1dbc3aa869f0f1a1bbc0c483430ab6154421b8cb1195e316c63b84c9048208f40118243075a0a1423385a909d90b260048189011a2f4a0f9c009031202340f98bd2845310dc198808d00a218f411480c917960b245d68bcd1e4e025c2c78e79080a1a8c7828bd906a20d7c3c08bd70e5a3c6a164c08d00a20904512802303622d940368029012e0d0c34f85510ab61e345ec8689059108a621b8331001205f4028806f012e1a7c3c6868903e608a42ba8be6845310dc198805100de025c0f9869f0f1a1a54004818900de316c11e8a25048608a45bf435980a218f41fc840500460d441af824118be30b41ad8f1483e710dc198805100de025c35187810dae1cb4350878f0e6e1afc34f878d0d2a00240be81890c7a07cc73c840506a20d641af843908160e341cd838f170a054c787439b80de30ec5b7802f02a601e21c7c0510ab631ca1c6c05117d62fec5fc835b8ab63c6a1acc63d001206240be843700a201bc04b86a10f1e1afc39b81f3080a0d4473c86a30f021cb41ac8beb17fe2fec1de8ee086b300240be863d031210dc028806f012e1a843c786bf0e6e07cc73c869f0f1a1d046598caf0a0a0ef422041f380de10dc5fa8cb10992163c0f94331801205f40c480ed81422fd2004c08f000202340288ba9175e2f0c037800917b603b45d88331178a09dc2ab8343014602646078bb2866300040468ba9011e2f0c0768bb1175e08f45ed800900de01442df85bb0aa20cc41a1826f051a2eca1a1cec103e903b6000808f17862f6c5d78009011a2ea4037805104e603b45e285bf0b7615440fa86db0eae1a9c04b8331814602945d985d1178103b60008baf04e6023c5e18bdb011a2ea4037805101da2efc264858f177205fc5d580a1012e1a843c786bf0e6e07ce200801302aa0502076c009011a2ea403780510c7a39e42028bbd004200741a8835f0ab62eec01783b7072a1cac396878f0f0219b43518017012e02c40508099171e2eac5b18bb7023205ac06e408f8002062c0c68bb8801306c40db82411761000604680ed17a600045fa808f09ce039c16582dd03e601446488009068632e41ac8c7701460cc21acc5bb0b7e18f42fb85ef0ae239e465884c913462844146823d119208b462d4343811a2f4c03784e700a218f413b8437068631dc2ab81f50db61d5c3538731012e0d6c04c8cb116fe13245128f2d14210d0e13b80510146025c34f86a30f1a1e0437786d7050e07d42e085a30aa22882004c08d17a601bc2738051033a0d0c63b80a304de0cc465c84371d7a090c11e8c5b001209145bf8f03182d0cc613785bf0b7615442e081f51ce20a1a076c00103e6023c046817f178e03b4198826f04e609dc5f78bed180608f414785ba866301445f9833b17de028c1988c030b7e16ec2a885c1050e1bcc3c086d703ea31cc74c43318b4202120f9c001011a0b2c0f98bd302fe2f1a165c181031a2fd20f9c00105ba0cbc04780ed071a139c03780510c7a07cc65980a50852025c34f86a10d461e343c787810d121cdc36b81f50aa216fc65c855b195e39e465884c907f60d4400382c9874e017e1d7805e83e707cc16582c909ce02cc028835903ea1b6c3ab873106b632c4217833086b718f473c8405195e0d4423a843307350d662a885bf0aae32e2198c06f00a21a9c33c809701462d9c19880170e2e0d641ad82838f221dec2f141f389ce01441c6828303e50e36137827304ee31dc62d838d197103b6047800102fe0cb416380ed04de09cc13b8bef17da300c1c6c23d051a16ea076c05101d90a0e36d875705050b7665b817f18010a0e35c891481db245435b876f0db23a92047c00117d605fc61b400181da0e340008283011e0b1c3ec8c3285070e340c680ed0002312c16e80a10322039c028863f0c8219ec04285bb0bb607dc02d87f7005230ec20a8b6e83ef1a24346878d0f021ac436580eb0cd20662000c18d0142014421e87f103ee1b2c36687810ede1a3435a86d70d4a1bd402d8051000603ac23380a100a2018c1d780011632322c1398c7308ea15441d58c7e800300a40028001004e0284028826f05060a1c04b81f5029e17042d585bb071d07de21e818d014201440cc8195029e07dc35886b70f1a1dbc34486ef0d4a1b6402d802700020014014802f0506322c282843a850709bc1418287012e07d412185c10b56020c2dd8b8c88772ddc63d8415190d07de0508195029e06643f8863f03ee0b1c1968643032210f41a7818d011a014447b806f0166) (ReplayFast.packedGroup 6 0x4e62648139027618fc5fd8bbd199610f40a98b0b09be139421c852713a908d60048001011a063c763800b12e2325a115c00b031203ba114c63d045233946698b7b06b108a62dd89710ba2334c2148cce83e7300473c815102a6336c5d28b8b0b1e3adc1218234826f002c00480010b7625c42e085d119a62fec1148cce81df18f46578cb71cf2132465840939e2a1324635400b811a00047718bad00a2002c1c6809317c62f342738275012d024e00580011dc618f411580ef03e6271c049818d18b632e409b82cb8b1e32c2049c63d045603bc0f989c71396024c005838b011a17dc2f7818f0f4616b42b589c483e708ac077809300a207cc1ad818d059619c45dc435b8456024c1c6800b011a00047718bad00a2063c3d1835b012e09d433780b317610d6e0f9822b071d07ce1158093071a002c09c81f3031a19bc276422b8126002c1c580011dc618f42f785f9032205fc0c0822b18b632e409b8bb9092211d4658858f09922ac2077c0ef01260e34005808d00023b8c5d680510cd20d6c04b8679071618f42f785f90922063c2d587a286b7024c004808d00023b8c5d686a10f1e1afc0a080b306b62ee2334c0ef01260e34005808d00023b8c5d68051027a19a404b866f0cf3063462d8275197119be0008ee3011a014431e818f0f4609d45d88c6b08ea132421e8c650d6e10143b7835106be1cbc1c983b718bd19a631e869f0d461e343c086c70d6a0e3c26e818d0596018e031867f08790e3e35187810d6a1a7c3c686c701260024000808d00a2063c7638bf3071e06560ca8edd12290e3e049863d178613245df8405071e0d7c5dd4093871a002c04680011dc62eb402880e70312018c62d8cb904ea025c350878f0e6e04dc0498cb0826f02340008ee3175a0e34028800b1972316c13a80970c7a10141c7835f195903be005838b011a00047718bad00a218f42f785f9027604dc334819102fa05fc0c0822b1772124462d8cb908ea09d4558858f01dd19a60f9818d001607cc3d1818907160004771863d0bde17e424884ed0b5709d45d88c6b08ea2ac42d88ab689db07cc0c4800900023b1c1c6808d1dc62eb402880970d461e0435a8bb7087a11d465241f3829e0e340058009011a00047718bad00a2316c65c8bf504ea05440a98097173e2dfc35088cf1d6e1e3c60b82430cda1b840f94231811a00047718bad046208d40da8c2b184e163c60d44e78016023431e8401080a0e3c1af8bd688870124041443d80a203aa21dc35f080910060008ee3011a03247938be28737163c200438f8d3e1e343448051005e0edc02e438d801610d416ec7a31971002e00485bb0ba2002c219842719c20634659400b80120004046800b17a63b1c5e8400b801216ec2e885c10b7e154402883c3001608ac16e8bf5196605f45dc847508860e6216ec00900023b1c0bf8bf284570b2c16e400b878600242dd85d10b8216fc2a880510c7a002c26e818d00c632cc059838d072a1ca4397878d0ede1d0435b8447045603aa1c6c007002a30fa005c0090002002c65b8ec71949002e1e180090b7617442e085bf0aa201441c78189071a02cc005438f8c7a32cc28284470e861e04396839506a20d5c3f2438d83220024000808d031e0d6e7638bb686331bec3a1400b80a20c62004c001011a01440048bcf18ee06240c6800b1766322c2df89710166154463f83c308660c6623a80eb1cd20e620fbc3c300a23be2004c319000216fc2b38551001202347718bad00a20b2c0fb8bed17ea2fec600826d03120f0c2198bab012e11d458741f780120b2c18c80010b7e159c2a8808d1dc62eb4028817d02fe2ee40fb8caf196e0f0c23a84330cfa0e6218cc009011a00047718bad00a2002c0fb831886b339e466d431985962fd45e98cb918b632dc0be82c91772025c05986a10f1e1cdc33780ef8592025c35187810e5a18f46588ed71cf20b1c657847501dd07ce0008ee318b602345d680510c7a00b40da801704660d442c787e48013002400085bb00161fe400080090b76002c0f98ee31e7a316a0f9c0011dc600242dd800b03ee190c0c8808d0c8207cc5e9807502a605d4133886a83e732e40f9842b086210d479c41f3811a00047718bad00a23aea004c63f0c8200242ea408f9dfa335c2168cdc80c732dc0c58bb88013002404680011dc62eb4028863f0c8216fc2b385db011e07cc1368247063206345c5806308161a2466d878d16f60cc634f80968633023c0f982470c7e190400085db0b7e159c031808f03e6091c136863f0c8200042ed85bf011a3b8c5d680510d121e3434f8097120e10b45bf822f881632c2031c05100c61fdc1e18cbd082a2e120f9c00100123b8c635818d18b5023e31f86410002176c2df8567001217040468ee3175a014432181f304ce102c0478c6b18c631940c6842d03ee3aea047c63f0c8200042ed86431dc607cc133840b00121704136822f031a023a117c0010b7e159c0468ee3175a01446698cdb085a3aea0f9c0010b823b8c14481f7011f00042df856700a232bc1e182850dee018c3ab8690801306440008ee3011a190c31f8641001210a421b842f086607cc3ba8f150b7e159c2ed8ccb0816101c585844d02ea099c65e8153048e0f3c43040098b8218fc32085d5011a00047718bad00a200240fb87ab011d07de1178c5a811f)) (q (ReplayFast.packedGroup 6 0x181431c46378c0a18da26ac63d09a9025e1fc80968cd30d941d245b78086397a000c00116ad16ae0008b4e89db000459e44e780022ce2263c0011641100620b865087ff166c328439b93ae016a1c7c6670ca10d363bb86ec868b19842ed42c98b3e098a11bc59f0835065601080e2826f1b9436140c9869a19241a24097801206140048097065a18f42fb85ef026e032457082910b762b7c2b682370f45032609b80c90012025c0ca41378012025c3ec8bd10012025c196863d0bee17bc16482910b7604da16bc4e311c90b260048195831a1f640ca4097801217ec2f780971e4908de2d48ad683e71c4c39f41378ada1e8c09b85a5046d025e10c82c7012e00240c680010c7a39546058834812f07cc004818d02fe01cc04b8251144a08f4121821900022ca45968e5516622c84059803302a6026c03b81410d2a07de3c686bc812f00240bf821900022cd459c82730b1e025c5ae41f380120b5c0008219164d0026648800903ee32c41ad8211042e05ec0c181f300e630dc5fa8c77182e09bc05381b3030e32dc16483430aa2155c2df82dc86b700045a24359804200641f3838883f700045a041f380a601545d7409780e6015400088c316a607cc21280970d461e0436b892503f606c40db8241167100260048001168a0844648413986ba0e22077c3a1091900265e981f7196204e40c08359030230dc0378cb7085e13246488001168a179c2fb86410242085c07781f5195a15341ad800904820f841c6c01b00d50d6e60b8c770c8618f43208c5b04c609142a088ea83eb010c72540ef98ee00045a28217182e06cc13780550c7e190465980ab06861544077413983ee32c409c84c703e90d6665b84c903eb0b7463b85f70bde18fc32085d50ada171409b4139992231dc5fa80a7186e09bc02a8001168a085c60b81b30b7617042df855103ea1b4c3c686ef050a090c122813885972c1c2bc8b12846f168c56e423580aa07d2118c6a5012d08be25484a500d508ae24083a4845312cc29441f780022d1410c8c9083e7000459680a916a506562648ca4827f1444246413d8cee1a2209cc23d18b504de31e8ae315be16b456c40ef8bb616da076c2731d7d024e3c78736811f025c77680ea811b0f242204063889e176a02fc02900f5004605184330ab207da005c63d080900262fb85ef1dc63c82000c08d0012028c04c80a500022f3c5b28bdd0816230c2004001801605fc0c08cb7011e000400480a3014a0044031805f01322c2c005818102fe05f431e85ef0bf22ee465c8cb10b1e024c2458e6b1969024e005817f0002002405180a50022018c0478cb901322c2c658858f16fe32cc657805f0c7a0f7c5218415079e32b2047c001001605fc09c40638b7625c463f85d1199d0046005818102fe05f400480a501320004771801100be316c2fc85ef0716124431e8cb7177232e46598b7f08ea102c1658ab080bf002c0c0817f0012029404c8cb719662dfc264822e8023002c0bf8009014a028c2dd8cb30ba231da005c009014602840008bef00163b1c5f9400b81da0026000808d0c7a002c0048bd91cf225c420040098016002404680011dc62eb4028801100be05fc0c080630452025c350878f0e6e32bc4b880ee80bf0044005808d00023b8c5d680510c7a017c0c6818b00c6024c047813d1cf204dc35f878f0d423cdc04b4137828202cc5dc408f8126017c0c6800b0c7a04dc0478e791e6d023e66b8bfb011e10ac0a98b0a826f04dc04980010016017c0c68063031600440468ee3175a014431e80970d3e1a843c6878f0d121cdc65c8caf1cf22ee45fa8cb1183e0e6c003805c826f065402f40938002017c4b8813c80bf0004771805f0126002c03187a304ea00247638c5680bf024c0008009001608a4008808d1dc62eb40288097026e3b1c0c487a3011a00047718bad00a2025c350878f0e6e004431e813f03e639e402f801301660e6c5df405f83e604fc31e8e79011a00047718bad00a2025c35187810d6a1a843c787370d3e1e343448011176e10f4233805f0736326a02fc05106a2001c02f83a483e7002c64b413f80023b8c62b41378d421e3c39b8bad01df18f462d8cb9195e39e4658858f07fd024e0008009001608a40468ee3175a014409b82350e8e062438980630d52025a008c00b002205fc0c080ee8023002c000863d012606340318011027a39e44b88f36827b06340058cae80c704e413a8caf12e232e2008c4d90126062c0c6800b011a00047718bad00a218f404b86a10f1e1afc3708caf1cf225c40ca8063027e004405982371dd22f12031c09309b21a8c3c086b50d3e1e34363818d09ba18f409e806317e906560c6800102733b8c62d40938016002404680011dc62eb40288093045208ac0c782350f4609d404b869f0d461e343c086c70d6a04e40f98bc3032a30020f9c13900023b8c0058093011a08ac0c782350f4609d40048229175a18f426481f31cf22ff46648bbe83e7002c04680011dc62eb45fd8cc9177904e604680011dc62eb4004800b04520144049822b031e08d43d18275012e1a843c786e10c7a053c09d813903e6334a09cc13b029e02340008ee3175a0024005822900a2024c115818f046a1e8c13a80970d461e0435a872d0d421e3c370863d099204e473c8bfd177e05440a98ba3170e233c75b82430461) (ReplayFast.packedGroup 6 0x2e2e5c58140987715642ab8e28986f3a5c617c333185b1b343ce4b57864e2d5a2a6c54d05791cbe2998570800f1a3c39783bd0726001c02e4c2b84de0d0a39ec5fd0c02071a393c35307660e4a38fc1b304ee08d2370c4410e3e1d0a34fc03d00d516ce1fe85b30d3e1cf236ec45d0d630db430145d984a638fa2ebc5d70c8e17622adc0b302a21c9a140c55b00e6163c0db8343046a1b8436e82810d6216ca613c6611843113c2944c1f8c52180a60dc6651cdd305e1d683f29827188c17e8636981f0bc45b24c0b88b61334598849098070c3c5f14c018a66151a5ffc3270b3e02041334bfd86fa0e140124bfb860e01a40974bf99bda341c1db8df297eb33dc6d283b71b4d2c9e30f8be28ebb2c9c3ae4bf383c20b125f7c06904492fb618e82bc97d7092c6a34be78c3e18d25f1c65f0c692f862538bbc97bf06b41a74bdd8b2a19425edc2910bb52f660f4854897af12b42454bd39d023cfa5e8c7851d463cfa5e7c6bd0e1d2f3601488c9885a2322342c6110d092f2e6b781571ab12f2674187988d0b0b3c31886850f1528463048a10978f36046c681531ab12f16308829b055e1bb41674bc38c123a825e0c44b0a512efe308829b1d252ef63108636969f1b6c3cc41c5863e2d3a0e1c1c3038a180a5ddc0b3011d2ee60728404976f01cc2178330976706cc0e94bb181ae0b125d7c6130ca92eb638b87191d461e1c7194bab808201aa5d4c6610b2e17525d3c5870b06294a526c57d0b0215e452647938f261e0a5d2c52f0a852e8e4628e3496e718845b94b9f8ff20e4a250c4a10d4a1a4a5c8c427077a1fe41cc4b8f89920fea5c6c56704092e2e4f48b878d3601e25b9c4a716e51bc601986f080ef25ac03b4b858b36151a5bfc03901952dde1e68b7700b92dee05780b31a452dde79480ca811f014c0474b738cba3a125b7c12300d52dae29c86270c051bc6125807b0de20a125b3c47907552d9614f8325057d2d8e740871896bb08b42d28dc896af02040bc430b86160afa5a9c4b50c752d3e145834e968b0c3c3374b4181aa0afa59ec1e105792ce632f865081cb116c26740df81ca006406f4b358b4a19523bbc6050cb61dda598c365074d2cb632d8650965316542ed4b278d7e0ab22a6c5ff0a992c860c8852496330c0c1624b0f893618c2585c0fb15c318a42484adf8c520b9256bc6630522175255bc31d03d20b12558c1810a41290e3308650944b1984228852894430a5c1674a11863a19424efc29f0581275e3868e8103f1272e31480fb05c9271e0d58348938b14dc01249a38c9e19242e9499380d20fda4b8c66305220d3a492c60707fd24563318650920f14dc29a80249207067c29348c5918a0cd218dc299063523de14583468e631e1c318400d80aa1cc477b8ba71df6003411a48eb86ba30ba472cf07080923261ab83c30ff20e52435c8ed0d29218601780a3079e01723fcc13d00b91fc622d84cc8fcb167c21047d98966148a3dbc45b09de1332169c48107be041416983a48f5702040ba4563805a017216dc021017602f41d6855d0ac6180a169c2d305b61e8e1b483670c051e5619282bc8f230f7c1d5478f816e042406e478d89be065a3c4c5f10c691e0614f82bc8eff0f8c035477d80520f243bdc2e900b9178e2f18685059d173e2cb85cf0ca11de604c802900b51dde2cb86508eeb037407280bb05791dce28584408ee30d4c1c9476f832e1dae03c8f0b0d911bd637a83888ecb08d400a83948ec71abc34c4761863211023adceb1032d1d66174805a8eaf0a6418a47559e7e3a3418a474f855a1d36751871706651d1e28581968e7f03ac733801684bf097c12e86508e6f23b4355473586623b32396c01f03dd1ca606881d900491c9e0758b6b02811c8e1ae83ac8e3f1bec02e471d8c12181418943458cea1be2132c44b06890986132864f04c11c4e22685da808f011c12e816d82da020a388c01f01820afc0f740ed81da3b2c07447058df626a2380c6fb00b51bde36683348deb0d8c1b086028ddf016c76280e88ddb1c0c37c46e98cb63962372c2b900960382174c68b1e1601e2170c2e10bea0ba20cac01d03290d0e02a8342802309bc00844898912122a046c0a5011901b62148ee680bf01b402f46e184e63c0236fc6051cb5016e028805a80c30144030405d80a2017203dc06d00f508ce0388232828301bc0a0414380de050a1cbc057072d0e5602b839480ef01b403b43fd80e60ff21c9c05707250e6602b839881d7014c07543fb80e60fea03cc06d00f11b6e3c4877c8daf1e2438246d38f221ba2357c7810d5d0cc63c683308da31e3439a46cd8e3e1c72361c71f0e211afe38f87008d7b1ddc3b546b78eee1d6a33ac7950ce91ad63ca87648d631c4c3b946a98e261d8a353c7130eb11a96389874e8d471c4c3a346a18e261c9a34fc7570ee11a363ab87608cff1dbc3a6467d8ede1b32336c78f0cd919ee3c787228cf31e3c36845e38efe178a33ac7790bc5005e33a80168cdb19b400b439b814201441cd40ed80aa03b2074c0b300a603a231dc6050c7519c63028e608cdf181473145498c0e1522160c60905810b0e30482c2899f18f426744d18c7a1342269c63d09a5133631e84cc8a8f181c2a3454f8c0e153a2a5c6070a951536303854c857f182415f42c58c120b1215ec609057918d630286348c73)))) (q (q (q (ReplayFast.packedGroup 6 0x2ace27084e31565235626b88d485af138416b4fb79d2e3a3c358482989c2138c4144a0d89c22832735ce6b1f6b14bc2c94b6396c60aba7d9c5db042a0fc27d8c17302ea01140704495892a203271ece3d0c613ebe1838b409f5b0c0c5a04fab83d2152a7d4c45d0c05125624a88169f4f03640f682c29f4b18d472c862109753e8e18886349f432ff42a34f9f8b4a3b7a7cec2fd0c713e6e26b8a80870b0e142a54f998b462bc27cbc3a107e93e560ff85709f2714cc2a54f8d8c4e3e327c8c59518b53e3e2ca854e9f1b0e842b84f8b861a04ca7c4c9e9002d3c5e2ca8f16886307ac2a742819bee381421882809f0f126c5424f858a6216b42c94f8389ae28ba7c0ca8d093628f27bfc70303e23df614b86110599373e6e789fe9d43251449d849b124d373e24d89ee927324ec26b89389337373c750899a9ef7135c53e4f779b9e3ddc4124dcf94ce2a2c24c8a30850338146f88dad1b9e37041408df6933729c424a8a3a8c1b182c308860d1335253629885a30b2525264a4895109be25324a4c4e309c225227bcc34904260d2a7bbc4970936203a7bac40508413dce0658867032d3dc631382010a6615b2506c4e3141930be61786549edf0e942b84ec78b363b1a7b6c5a50b22177432a4f6b896e19c253dca7b150d2bfe43b83f094f7136c4534a59950e135c53d4a4b94b2160c2c48a4a94b32bfc2c38a589ed309fc0e7874e9ecf16842ea4aad89c22ab27b2c4db10f53d8e2988afa9ec3083c2b74f5f8c4e14ec3014ad395a6135c5744abf89ca138455f4ea7852e3a9a7aec87708452ae62728ab89eb714dc0ed85489eb31894301495392a6136c43c4f579e2a13ee28484fb1eab0cd46168e969e2b38d45d1878309fe38e474b4ecf8b2a3b3a761c5ad1e2a3b0c5d74f1d8b2a3c725edc66317b53d4e4bb84d712f13d467a884d709b222827a8ca7509b6227a7a7c56f041e0fd2774cee913f93d3653f84d7151529de53b84d71505194e78a8ec30ca53d2e02783888ca716b430986529e9317942f4856a9e8f11d469e4f458426176a7a1c4db151527162a78549070e27127a0c291068d3cf62d08f209e77161c5184f3989b624ea79bc4db15193cd625786211d093cce0e787a98f5238d2798c65b1e453cbe31480fb09153cb622785269e53113c2904f27889e174a792c44d0ba53c8e31182fd0c6918ce25886329e4309e42eb4f1f839e1ac614b82ac86d70dac3584f1d8cb6174a78dc56f040e175a78bc1c918b53c5629885ad0b213c3e2d08ad69dfb0a3477e4f0d826a0392783c6250ad53c161f6804307e93c0637b879c9dfb079413147a9852e1ea277cc1f9055e0a5c4b4483b832620ea3e1c1930f852ab62718aac9deb160c2c28a5a9de31c34398c60b0e613bbe18f8b389ddb008400e80e09dd3135c4ff4ee78c0a19743284ee388ba00924f2c9e50c613b86146826a9dbf185c32a4edd818e04d40bb4ed786da1012768ce8d0ead3b3e1b6835f0a8d3b3622f80249d933a3c32a4ec787023002760c44b0a4d3afe36e84049d733ae45504ebd8c3e15aa75cc5a91531294e2d285ad14a53ac62d285ad15d93ab62d285ad15353a9627084e314c93a8624b849b14593a6623286029d2b117c3014e9389ca2aea531cae5162a298c564839109be389a741c45f02022b82596c605165939d633085269ce717943284b398c0a2ce218dc31b1d1a3cfa738c5a3153d1e4e3c9863094ab295452c4e6f8706108a735c6bd0f361952731c44d07020fc2730c5a9175d397e0f2854e9cb701a40954e558172038a725c497102d16ce21885b2850309b41404e338c2e3ab2394c1e70e510b4e08a82d28e2302dc3884c7b813631ea003c0a5000d38a60508196972302945c84c878162321a019c0331dbd19b602a866c98d70f0c6354bb3805a2eca5d3c579174d37e604f80788e27165c389477d813e1df2036c0a900d92d061928b40992f00c464b4ab786022ada02fc09900bd1b7e32e86de9b8706140044be18cba2f82607c0d5181d35be0378071063535661888e589a8f0064010838899d317fc2b84ce58c020b9a1cbc353072d338602580e297972f2c6c046198c32183c30a8b1499bb206426c87ba99b716142bf858915f5317e52a8a570b46297252ac5a90b4a2942527ce750786317a526c5770b0a160c52a4a49949e29345244cd782260fac34f478f807e1e3a669c53b0049333e01d83c70a820dd2665c1b9040933161298442997b0fec76781409973133c20246878d0e194a63dc03118f532de36a8234996b056c0cb408f814e023a659c5190ca11d6e050802b0eb532c67038df90b1e370a657c47501d532b61098548994b02843ad4c9b879e32ea380c7010d95325e0ac8c968cdb01c40db866c992f026c03c4c8f8b2e1522645c62905d5321e0188157019531fe35786c098f705643b74c4f8062026c6274c778c8e108a200c51908011d6e3ad805a98e7165460046a789d61a9c35d4c6f845a38c2635c3cf07ae3882633c1b7068522d613988b498c7318c68e4c65812e16aa631c3b51a31317e1ea83d71c49316e29985488ae717f42f8848c8adf15cc2f8856e98af0edc6f34c4f82b21d8a265c4cb081e05c23b1c0790ec6032a625cc4119f931162ca854698830ef41e48de285f3188c17c8be28e9f0a5c3a74345868a0ab261fc67b06e5) (ReplayFast.packedGroup 6 0x165408785470a6a17fc2fe8f5b20a60094066814511e5043e82985951eb60dfc08785fd0bfe0a0401280cd029223ce07880c48503043c2a2837f0b2a271414080cd0bfe17f44cd80f5028a0312140c595021e15141bf89c513920a022d9c0f305cd0a062ca810f0a8a0dfc4e280cd0bfe17f473e85b3018a03cc07a88f3134616847cd84f709720cb44a4828091e716544e280cd20a63d6c80f45b38b2a043c2a2837f028a271218dc0fb1e5e180456f4281956a386a0b8cdcb1c4e38b46dc8e2b0ab20d5c2d9416393ee160450784d71425043e82985951eb60dfc0128549021e058c231814920a2134a0b1c649015a053c20281710972266c27b81630502380c6fb8d7f085e13240a086c503e60fec1ab83a51be10a0610989c90bb5058e06680bf02c63ffa0b8c649019a05c420a80470bb6085410988f2821f414c2ca8f5b06fe0094066810f08c605247ed84d2821f414c2ca8f5b06fe00940668549047e39f418d84b91336353c08782fb01e6413c09783a9041608542df8280821f03341968a0d02ee05cc20a892d021e3772496c32d20aa377419684f70392084c10482170bae386c2d083a5149e3dbc496897513a524b64968ab4a0ab17cc2fa80c4941b033405f8a0d025a058482a4a0d842e283482a431ba0a616547ad837f004a03342a4845f01ea0c6c17d8dd315be0614062431b804a0c6c4e4c41502e10c6e4e4819b01ea03340e4817311e604b409a82150926175c2d0831a939303340e48213042e415420a85d70b42066c07a80cd02e604ac09a849306370c6c4a489c91e26251282ac19b02f10c6e568831aa0a716541c38430a0a3103c0b8903a9cfb165430383210cc60a4473e86510bb6151c20a8407158605fc004504f8c4e08047b7504d864206ac4b8504b85c2081c2a490498bfe17c417250478626411603582209fff3ffc096490b9db21a2a30cc60b0c310c6e485831a8acb15943015043864206ac0bc504189ba14927d4c11f023a088a767c4cd030e134a764c6270ae12b464a387a9130927b64f6898283bb14dc0ee8548957f01340704ab5957e2ad45684e9588ba0dba0f6c6291f51077e0f681de96d70a7c5b544ed9d923cfa126c22d0499131e27780e4851313b414484c69b7b09143ab4d978c4a3a526c8c64902f12fae6dd8beb1b21364e32485d49a9f3b3c2024d4b8c7a41026a1cd431b7a353c1248d969a87350c122824b1a95350e6a182471b2541066e98c1e93ef27dc4fa503f8b2a153c4e284070292268c0ba50138292404a60fc45b183d40f611683149b9b37346a8824b1b31139e0278546851308f4144824709cd37e601a8df8958705d40bc8ac301720614026800920770d7c012502ba05626d281cc0af01d540de1d3848c9587008c0c2800b801600224f6c979093625ca37ec6fd055920c632b8e971061186630c8ac283bf0c940ef490b93da242a510c617144140d623a8bbaa067100c20d50318166023a376c6b10dda288261dc147099d274e27b89d2935b08b476841df83be408461d492d8d0e3a6c4968bd1135925d649a87a912e930ee06882be941b058409549f7941a27dc61d8db88b67163c2d946b58d6a164a817c35d204140b60c58128a057126c4d54f9b9f362a32814c2e70186180a4f6cb1b045a27b2813c6291d2940962a485ff0a6a14dc161902381a20092810c2a1054600926e9c2a51ba53a960c581309c7b03e409448f381ea04a2477c4f31ce923a647988ef09be23a26e9c2a7004936d62df85d69293182c71e492d929224b2008ce171a1e374c6da8e1100e60042343c60b0d0d142e6ed850b1b092d2e5a582e6956b138c55a482b9d4a20aa80fc025033605140b9501d8292134a0b8c145019a066c0b84f818c52117c153860299173e045554a63831a13dc0c58c8a93a7298c57b49c993a6135c4e4501b8c523aaa4b1c9c11e7e251a18dc9ed0636258a6e7c081083d2c2e07d82e094eb035416249af89822c2c25c49ad935e13944d649999b9e2822418c613133120ae53384e514e920a6414883109ca20aa570c10315c1406605d80bd0c05261e3058986a02f06040b94ed19da23cfa80ac0b902e9404e23184cea023239420f500f93de12644fd4a6594ca1264517500d8c4a15b2805c48d0316121a4cfc60b0c22267a804c18302e5256e2bc858312b52b0e3098ac2a00f0d741d450058a5e1642801c22317560872800c57b16213ffe10b812a9ffb0c044b84ffb8c4e15b27fccfd505793fde050805c9feb12cc5124bc1894a2f027f9c4170a4d3fc648481cf12c13fae30b8fea9fdf112c7f6c06909660fda7f5c5a504fe30ba4c3c6150c2e261a7f4c30506913f9e61686549fcb187c7f1c65d09623a127f0c44b04513f7e24b8a689fbb13843c94fdb881e05da7ecc6250c06334e29c8cd29f2b14ec7ca4f5f9ebe009279ec333089a3cf27ebc6a30d9d1e4e305879297b7165c2268bda9e83198c7a04731853a1cc43cc4ba5892e234a3aec75d17493f560ec81e700493f4e31382010a720e7c2b84fd1852e185c36d4fcf861a25c27e6c3a107d93f2e2268fc98b2e108a7e3c45d16d53f1634e84409f8701a41f946d18da21a527ccc21705850d1614b83449d633ac47cc8af49f833c7c46f4fbf826a05ca396c04b0e593ef61878b269f7712ac31c4fb9861218e22a1c3710a85)) (q (ReplayFast.packedGroup 6 0x2142843ca95154e15dc54e50858bca17ac1d0900aa107069c7c5410f85f6043a83fc60720fe42062be8583151d41fe303907d952641ee2bc8a9a94db17942f580f920f6122a242c8d3092617942f5848501f2122a242ca6d00d2031c242907b830204aa83cc60520f215dc55350798c0a2a72536c5eb0bca402a469c60514e2181c322864b0c1229a449b85830b0e29bc516844d0bb60a3453688d3039e26b44d84bd980722f6283bc3011e8123de18788f6a0eb11e43345073a0320092838c1870999287e0f2859d0a9127264e480248ba716542e949a7843a087c0348312919b233450f822d134d33ce05180a7015633ca837c64f02e941b631e86509ee702bc7b9506b80160d7c00450698daa3c2c01950678b36153a832c0b9017a133a831c2ef0f014186227841aa0bf19340b9505d9bb215646d1505b88060dba82cc4712071415e04c805ca0ab1ab47184e2985ea38a2828c31d05720d3a380c0290e01412e05980eaa08f02cc0a0439b865e0e6a0e1c1c3047140fe1ec8c06872b0d5c21683948cdb09cc3364f9d8c463e7281bc65d0a511d1e0548746a04f00fc0704015820a0064035400f86ca0eb2006c00d072a003c00a8342996f202c42181930f911dce1dc877295af165456b42d180a60154168466d8cda32da812c64f0bb5407e05b81049fff03ec0984fcf834e0c847e74ffd9e5e374c80d4fdb809e07ba7ddc6211f751e2618481e91fb60af432786490f1215227edc5f50bfe18d4323854886c70c1c1b14731892e1cc27d3d021004a033c15f468180d21a027c1c1e90a660af432785489e5f14e41d1857086c716540f48f5b1ca615241608363009a033c0124b4f969e195a77fc63d16593b5e30085f509152dae3048b6a8ea313ac0a08ed90ea139f60d0832b0191372e18e8dca9c570c740f48dca9c53080410e4e2788be12326fbceff068d37c62b383f2839b073479f4de985da3a7a6e5c2ed0f011bb630b86ec9b7313246bc4bc98c2e2f2474b4d4f86aa00ec00b4d43805602c40a880a10282242c02e4d0388de40e2393c4330e4d332621384710e4d32f62168357072531ae058814098c7140c7144b7780562dda5ecc35307660dca5b1cb630e2d2eee74781f8973f072410f4b638e162cf614c831694eb04d47954a41861a04c2507c29b059928362cc8663051e17524fbc1c30481001e21380068fcb02043f24975864a29d2496c31d1ff9239e2ca843085ff19944734033813a00ca0eec59d03b90b5e311865d05fe0b5a479c06f199123be1e4802f00b923a600383bd1cce10f40098003173d20a60378bba8d4301040df4681874212b41fa4545851a07841124487807e01aa232c32316790dd62a38f5b17f90b7e191865085af12d431b417196c60cd20b1c5bf0ba505162998bd8821f01a407d84ad025d00462ca8011064a07a42a485ff1f4e4092008c59500220c9c04081e51dc10046008810f0b2a198422785d318e616fa087c5950022113c0b190531eb60dfc0128145021e12fa0a2c5950cc2176c0b185d3019a12a40a280f120aa16fc62d8533040e3dba0b1c661033e14a2087c19f11dd004608784c11cfa414c2ca8f5b002231cc2a78547039217fc2f88535074e058c0b8899b004a404c0c589f70503063416c41718be217f426084870ae6009426e81010501058e2ca801118e6151c29a83a71eb608fc2a7810f20a6170429f8f75004a058c0a282d709821a7c4cd82df09ee02b40a781711bd2340c6f88e031bee35fc0178353099205041ba86a10d890b7e6358c6282e3082427b899b098216fc16a817085af165476b854685ab20a47cd41639eb6151c29a8025074e130407f85728023043c73e90530b2a3d6c1bf8025002217f4299854502c6404c0a484d3081e06042df903e82c70b7c11f85f10bfe17f401284c108ca0ea40a28ed709ee266c05684c1029e058c6f88e031bee35fc2198357099232f20b1c0fd09ee266c26085c105ae0b54035821f04f216fc0b88f9b13362ad430586310d02058a0b8cdcb1b7209cc0b8462b9f0628c216bc4f713361304175820d1b6a10546a18e1b11d20b5c46b446585be040481b42df840a411a008c10f002216547ad90531cfa0dfc01284630292134c203901309ba15240e484650c56413c16f462b89ea404a232c4dd0b2a15240e482df031a03f42df892d0bad0b7e260828186260cb46ee80c39d42322c7db89ec8183040417340118b2a15240e4810f12ea16547ad90531cfa043c1bf80250982181c00880c1209e27da060c45f0c4a030c08080c1062623ca061c45f080a122c0c680090c06374c1898ddc802316547ad90531cfa043c1bf80250982181c50680110186030407e862a80230dfc50683a90b2a3d6c140854920a639f408780250982181c4fb8dd3002217cc2fc846505b20b7c109820720510b7e0bf85bf1b2605ca16cc2e504120baa008c4f70b2a1524260860700222eac000860305be0b646d68d751c0637c4681855908ea0f0c52040118b2a15242608d4f1bba085c1048595125a13dc26080111c3528362ca8f5b20a639f4087837f004a1304506810113ed283622f89f70c5240da4fbc31313a70cb46ee49c99ba6409a4d1c17f209525d675088250f9e20844d6902a925b084c825462b862618ac479cca30c050a062ca8f5b20a60dfc0a28024821f) (ReplayFast.packedGroup 6 0x6146908d2316f626a434781550f19044605486ee81d3003469a83651a6206140c68bb880ab001469c81c11a52015469b835508821d0c3a087250662333c139826f0286349a006c00d012b34840c48d3081170ec43b8400d801a11d45c6400d800a34e48868d250152109c0e08d2900aa34c40c28d2300de00340458efb1dee0eec1cc408b838234a41378d2d000a34e48868d25084e02a4474808a801b07042ac8d28800b003469680050117111c675400d800a33ac8868d25038234a413780a701160ebc1f08d350ab2320c006408b81160704694826f000a33ac0fa806b1756433400d801d004e349c0d98095046a1b5433c81d50486091411d8d2a812b15442ac8e4d1a69022e0e08d29000a33ac8818d27036609e410e910d1a4a029c1378055024e044469d8d21011634c40c2818d1a4634f4037846f1df64454641842f046a34d469b85511661022e0e08d2904de28ac78482350aa215646988d35030a0eac5bd846701d5001600280a10ddd00160028d35078634c44308ec5135100160dd80951a6e01cc0e08d29087a34f4045866b1a7e03a43fb857500b634cc69380051ca215441a18c2b04e6050e69682511a5503a60e08d2900aa1a2434788ed03ee2edc33e827304de34c4696817f0312061407485d11a4a3484691845316f6132427c814320aa06620ddc43d1a7a0ebc1ef8d3b13521a244768d3103120614690846f16f603aa04ac1c11a52022c04a83af07b234cc4d4802f0d1619ec2e38273037634aa2e3c1c11a5201542e3837980de444c69141bb87b234cc1d78241037643341bc409586ca07046948b6116be2cc43348e6d0aa2101c699802f079e01743448edb116a34ac73c845b13ed022e21e8d3d085e34dc04583cf2209022e045843d1a7a10cc69a80950d1210bc69b805d005e4412641c433171b34f421ec18d1a61025676d8095038234a421e8551116a08d46418d2a887b23b46988189030a06346908b7b1a7a10f42178467001e34da377d10d1a49070669886ef11da44040c4818510c234845bd8d35038203ac69f8f47171921860c48185031a34845bd8caf1a791bbe34490350dde44040518861135215d469983d70786349c69d8d351996159c4758d3f090207046905101a202349c377911719d600b416380a300b61a244768d3101d306240c280e91a410706698817f0382349281ad11719d51bbe81a8d2c8383445c0c68d3d086e0614691806f19d602840e086ee81d303a46915035841a34ba377d035223634d20e0cceb011209d41388d2b1a6234b40e0817f031206140c68d211a462dec69e82071a4e00b402d86ef0d121a4416388ed0d1a081421e8caf041a1544233846f1a6a04a469d856111d634cc2a590cd079e204c2c583df0b8634e288dc06f10521a5c233846f005e34ec4758d328cd7014413b866a9e8f446c2b38f46a237119c01183ad1e8f3d1c69a51198ace0eb21fec42506aa0ff288bc2111a5d445636c8e6701d62dec889c1851a6144461b28e48a21f00b48874f47831a3d1a887c0a500b944360bf8d30a21734b4223c2191a5d02ae05585c9088d4426122828498cf01c46335107824e34ba882c4071a65440e10b8d2ea203082469749d793ae2cf209fc13f092143fe87f8d19077a388a87fc3b1076e347a87ec82521f7203424d881aa1f30af474f804b01b93f9e2cc828d1fcd11fe23f84770c0543de6658224a1eb040c314848aa1e7028c3774cd582d6313602280e293d30134071478d9cce27a433e80eb0f1a050261ecc3d0aae156466a4c3d989a155461e50a180924282878c3bb07aa2d22877c013072543b61d9880ca1d712d425784f6a1d30f642a343458c220d12873c291044943960d48ff4a1c7073c4d650e18402088a86fc22d04fe415286ec59b0289436e71a8e871c6143662cb8f24a1af0a342ea4e438b3e390a373c5f50bfe15aa35ac24d045a1ad437350d5845a4152869c6490c6905c614c8170a1a317fc2a550cf8b36316a674c5f519d1433669385411a65432e3318a10a193054c0cb50c781260fea4e2c59b13890e36100828d043a087c17d869f04c20e3412050c583c225d2861c5991659430644384db136942fe2308ecea17b27fc26d888ea177136c45150b9936613644434fe7864607841314b639fce0cd24b5cb630669017e4b5805ea16f0fe480250b58c0a2172859c6450c96176a858c0a501463212857c6770e9104f609e8cbca15b0a3438950ab83561492851c26f046942767858c96806700cc5c4505f884e1102390c6770e41086e102821a91df02944774a6d8c8a234e0d1908c890b234c24290a30926031c2f285eb01f2122c27a905f1ea11216469848514da427440650a38926428c854c645214f1484852c1810a51428e242844f21294276303909694db181484e83bf079629b4412509f808604e2536c493018e17942f58a6d00ca427c85090a30916063465550a38222324a850c6070271427e24985e50bd612340888c94a13b181451d505f8336061c82f5095a12a421630386052109425630390952137161c84cc5891525425e2c3881ca12b181c849ca330b0628e2842ca95154e161451d448591a6121484250918c0e1814843508d89e61492842c493210a4234844508f8afa2122846c6072117207c2bc881ca113181441250798c0e207483c85830af2))) (q (q (ReplayFast.packedGroup 6 0x12b4191831f092604d441390c1217a1bdc800893a871b40d4193855e81d3060c605845b0ab613342488365091640d41c681e31ba603a417d84c0871b116c0c18c0b0ab6122c81a838d09820bec2dd886e81d3193432180e890df40d410084c1203617fc806455b864e116c0c1848b092604d481a83230ab6254c437895512223f0c48d486f864e0c8c7b2832706460c7c437455b863e0c9c81a84930ab62a2c44289d513222cf47438e34910b4004860455b8986119c26d88851116220444988b91a52156a442c4db20ae184431887850e16221459e888c910b136c7958f151109415e43e9001110521be26d86f710dd40d619386491e6a2dcc81a4f399e7221ca81ac7bb09b6206a79bcf3711593e862ff82a71f4140a617e8bbca013280c2d68a04a0033bc459e4fe9886e1a9a462c8c51d353f0e30b87930c6213743c28a7581ca1c2c53a455b8536156c74b4fbf9e8613bc290844b1f7d20fe277880681d303a417347c38f8620fa404c8411012064c3e24fbf88b603940c1848897772eec7544f1383923c4a7afc151066927de26384ef02f6149a23ec47d030603922f6c5f50bda27da765cf2b062a412c76588b49eb317d44fbc5fb0c0227da4c4c6110c1626227a3cab515c903be31280ee955f07a45574f43880642fa47bc31f11ed3d0605189a89e5f0f548874f2d8cca42aa712c59f1c49022e213808a922b189448a4ed58ace16e20fbc11d03ed0a2676a82889e530c1c8624f258b2e4182790d07f212129b62548a6c9dfb00a482b4ee78c4a3cba393c46d0e4d31ae0a88c6a9cfb0bdc73e4e218b2e3882771c3eb163120c675488308de30a9c814409d813a1bc2561c64315853b8605188c88e2300643884c1f8c7a307a69bcd3710493b6e2ce8efc9c43196c79246a78d4e40e270fd0f7044506fe02581be9a37026c8644d15834203221a0c32704710ce619c83410ca133962f98ce48cd719ac87f83c107720ecc68b466b8cd634541e683c51a35345670f83d31a2919ae3358e209897312c6f74ec58b36112c755c3810835201e3308f288f871f0c4034bdd8c0e2f72748c61f18b60824397472387ee1c8c1fa4e8f826a134a73dc3272185195e30a8333185a195a728c18d0d5d392e0638fbe9c4b0e0472f4de9896a0c4431d4dcf8cc23cb2335c66b1c493566572813b11712c466ac8b110b5a2c5a6acc5a50b522c3258dcb15163a168c58d4d3f89ea30ea69ec24104c125c618f8f4102fe25c269dc381188934e63328a109a6f203424c8816892b125440d4d35809a0e22285c50b1bb91e062998f588cdb07c473d42f385e61e020dbc1b70cd934ce15e85f50c6d34c674882cc9a5f136c4314d2d85360a0a37bce9b0f261e2c27f86f69a57182c69486570f261e7428486f68ab72f243cb879d1d461c2c366855b03f134a626e84ff01ca349e09a896a8ab70cd42ad831697a32f4474d48e9884e23a2692c5ff054e0a945fe8c449a47196c86b4d218cbe0c747f44d1d8702419a675d0710299336e1928ee6999f01347768388999701d41238bea99071e8c1d24c678036007c06e4c2b803e008c4e28388979f03640688cd28deb013437a4bb786062fb2433c4330a0611b41c990af09391d1e3a3886716fd2dde0588b768ff30edc3fc4b8f885e2e3a5d3c175008a05ca3fcc7f919792e36116894c971702f47714af985f62be22c9c593179e0c525bdc5470a6a3dd25b5c29f16d63d7a5b0c6092042002c3014af98c4a08047558b0b01f618040c6848a81df12b40774af7956a2bda0ddc1bb19b62d842c3858115f12d8666d8b050a7e336c8004b5f806a026c0a98b8a963304742434aed8cb63562571c30712e92b3e2568fc2959b165c52144318b32078c770437586ea3d6c4838bfd08612b1e3588e8f1dbd2abe8688eb294bf0c7458c43858a660e12526c31d1b96012c6f442f1853e0bc406b82c094930a7c17889ca938f0c9c0b948d38c92234a48ac539074615aa430c29f05e2406a414c28d0b32018a3fbc2ef053e08045a542df8b3e0b7a371c32303c2418a1a3c31d053e372c17686e3068d1dfe22584228ee7137c5634765955e138c56646ef959e2acc57146d595da138458946b5904a392c40d46af8cca0c844e3466ba1fe0f2468e427384e6319a2e3c13509a60fe476142df8c120b7a2a2c3070a8908ce35780ca8283029c75d41379c623cac1198137028115d674d878b12921b342d085659e420cca2b0d0090251157e7a188aa888f191c21ec08308410e662cf8dce86f3168c29886b4868716740f28c5a86630c8448a423586420d2a0fbc03f0efd07562e8829283830c746f441bb94922e9c5268a5e8287125c4fd411184da4422055c26f084e0eec2ac80ab0e863bdc784876481d315842b48602812b157c2b240558d261a8c046400d884e1dca002cb8d012a444c0748ceb038234a4002826f2215001669180051a7210a40748ceb00aa0ebc088800d1a6a20a4233846f074a34ec697801d024e01aa074c055000a0f5469c4055800a34e402a8429171901560028d39221a34946988189030a06346908b7b1a7a141402a8d3b08de03ac35d86a5093901560a18ceb220e050c675800d1a6a0f8c0028d39221a3494698818d1a7a1414088837900d6007402183a51a6603a402a4143a21a34940028d39022210f469e8d310312) (ReplayFast.packedGroup 6 0x4b24f2c22d12812416482817693131ea430881c91312279239ec1ff0e7935060cd813295170c9c5454d3d808601aa69cc18502fe240c20b906e9a63319c1614d2b889e42944034d2988aa0fe47474d238c122b32677ce8d1e3d302e26d8a30974b2e945184bff8a5e2fce1168592979705ec0bb4bc58666089c13c8bfe974b136c44b4b658b4242da58dc3210eed2c460d68d3696133f3c87e4ae7912e136451742eb95ce020a0b6c44f0b2e14a4808816d05d62b9e00e84049573167c7774ab1809205b2545c59f010209a2540c5991a451b6e14d86110db528fe2648a3e9497166c2114a1581b2408a4fec6611d5d080e1018ffa93c317d431a49d586060c7433281ad069127362cd8d389393199419089e0938f165c86549918b36394a4c6c4270725262e22583f0931309e44bbc3270102167c135496b87022e124b3cba511ad257632586450ba9256e573822d1399255e11b887692ab292c5808ef5162d254e1228d4092a3433c1c4494f8c5212342b985f90c0207b2307c60f131124ce2cc826483db07b44e44931873e1b9a497c03906ed24ae31e8603121f118c48740ef81de117476649118352271a487c46100491dfe2cf877e921702f467049019c6e2a9a47fcc6b121621b2469c05d1dfa00ac00248af86462fca44fc4630189224e72b900c911311bc825488795722baa442ce351c763b7a441c03f20e522060a584f501c9122e22d848a90f72c5458e8577161121e648089090aee23ea438c32d1bb521be734904a90db00ac050805a80e301c41368efa90332c4458d4709889e0baa35cc2ef16c9156e180904c8a433c0473044438bea17fc2b642eb883e110c20d42af83463f820b8c649096611445588ff481d334c419a40cb851a192432781e510da397a037c7091e5500de01b80e9064e3d4201bc0e908ce0c9c19184f900de124c4498b7305d622240b882af0ab61ae4437870b1e56148444f849310de1c2c79580b11d461ac401b829b019613147aa40cb892619240c88525019613743558bc911da40e235cc819104d156e4a3849309f221bc3858f2b10e61486308813b02a22d8c7aa8fe9177d0abe324849308ce21e455582af12d63d5444384c5115d0abe14d84f90322149426e8e97186e2f243cb80a720721c2c5158f2b0d96221c0cb417185d6224c444829b16e603a423383270646148443c82af0df23a8c71c87031e221c5c7188f2b1ade356430b81710caa3a5c5108333086e09d4818452185d6224c444829b01d21924037849316e6119c19383230c9e090c30886b910e221ec4408191066a2d8c2ad8bbf0e32137407386d70a42123c72b82cd08a20e84874855712b6255a440c493211921be32487170f2e0cd44378ea890e3090c233889305d6222435c832310e216242be858312620d0c49748718486119c037889305d6222435c88810c220a6c3248493064621c42c38883110a3aa426e852503220cd45df87170e321c2c36b8ecb059922164ac834312b9220e14d87970f321c2c36b82cd1d960b3a438c24308ce224c17588890d7203a4193832310e213644954881864619242bc8581126624bc43ec1e5051a3e3c436c1dd1652105469e46b985362f1415786f91d461c0c78887171efa3cac19a833304de02cc05380eb1d961ae42be8ef285d7224c19182eb064e03a40378b7310fa220c47f84dd10da22145dd888109b2262a442c86d10fe234c4c18151110923fe32484930a4a0644436887f11a725dc09d896a90db243c26c886c917313cc87a488b8c924092443c13b14fd0bae40c82ea8ab705c419a87151c723aa443c42eb81d20c9c17588870f910bae19388931172156c41282eb09ba3aa43ce86cd066a056c3dd42eb904a18a403784930c921494081817f1dae395c1758201143e422a2adc88906460c9c03788b901be18a416384930c92222c26e85250ab6040c0bf90f51dae2b7c6af8d5d05d6117c22e8211041a07f40128cef1aca009c879488b91161f8a43cc94f09b221e2445cbbb104921ee445887a917319240378493205122561d3857291270c7c07489fd064e0c7c26c888e80df2064037488981d20c9c85c487d92ce136443e4883931a136444148198952234a0f1c1d703c60092037c4f306460c9c06f88891032119c324855b0a4214940be817f1b0201bc6bb8bcb00a602cc825840b04ae097420a8e671c2e371c6cd8e0d036a353a446c567074e11442de488b89b22542444c3270f7521be0c8904090330c9c3dd886f094e0c8c07487e3104a1fd4800813b103121be074886f110f1364540487589b229fa437c3271159156e324817b0a4903a643780e90ab612a42498323098e04d43f1882720021fd2437d03501d2156c25488248ab719247df80e9a06a0c7c193832301d23cdc2ad84db0abe221c695888e81d303a481a86250be22a2c5428a1f0af22a0a074c32701d23cda1c6c89509b62852074c38d063e0c9c85e832301d224ec07483270646156e26d887281d30c9c07484db1a56221a074c45b01d2133c26e83270ab63aa414c88850f2e1e7475186cd055e0cd40a888a08ab70c9c86040e9826a03a426e838d0ab60c7c193832310de136c43a8323127521d644290c090df21bc43a8889110b3aa447f8b3c90df42f44398d2b2181156e1938f3681d30c9c81a855f08b60c9c0c1848b01d2)) (q (ReplayFast.packedGroup 6 0x4ec0bf892c8ffb24dc17b47f7910e2b2a2d9c45b1a7d0bae2cb82eb0e110bd66ec8b9119f10ac67ef8a8281ef193c6c940d38c4e0bdc10080d31dce03dc17a8291043a43840208dd305c503de07b80d301da0ac42d947e18cc234aa158c0d30fc208043fb82b1092640342fe88b88fef034c3f084f305ee03dc3f088430b421984158862f092619543ce86cd16420cd23f0c2b101ee034c07690fa8c5719842cb8f2685630ac407b88908b67200c2c387fc856303dc15885b305ee3a6c3c586cd0c5638ec19a45b381a603b440a438d8cc2018a158c0f7071a0ac42d9862b89ba1e4a2d9c0d301da18b42608201201a17f487a438d8b422524158c84301ef034c10083a119d203dc27984f514c503de45a85fd07422b82076c2010c4e03ec17d8ffd16160194110817f009604a2069c94b01a603dc3fb892901da12643f040ed81a6252c3fb80ed0561048e48b8587123903de069894b0b6624d2069c94b05ee18ac069900f05ee18ac4a580d3071a03b6091894881a70aac4a5862d01da34dc31682f70c56034c4a5880f0c5e124c100862705f60a9c42189fb0f3a1b3419a8333032209e410e8ce101ee04b24fdc6550b4215b42b785390749203e2498d370cc2203c0d48489831a1492076c94b05ee18ac06980ed102a1224091c5a10245122617b868709ba18b425f8806824708043138eb5088615b42b785e9190503b64a582f70c56034c17d880f01da28440918488929727ec4a54933851a24ca4fdc2f70c56034c228849312b31984853494b85ee18ac069894b12b227ec74d87850ece198440e88210b2e42b486c8b650e1127ee22886611206137434385a10b2e27f24fcc19f1449256617b862b01a6209c4a5c2fb0966203c034817f031204c2315c2f5052225c471490e10c562eac49bc2911cf918ae02082f50402189c7e9862b162207ba494c9290b0e252a49ac9270b0e24f2158c9350b0e2562069c0d305621fdc49d42b181a60ac43fb893685631cc406987f7128d034e06989fb0562034c39889fe81a7034c4fc8a3d14d2161c5164a3d8e623cec54149f981a6210e51e8587152d205642685871029034e069862d0d6a0bdc1588e9b0f161b3479e89488f93210c26d87c88563209c069c2b101a62246500858713dd0e364fc85871439034e40782fb04023f4c03480d3071a27fc39884db11210ac63168b09101e0bec100806921c2088450882790392124c19987171d460ac40638ae696230a94171c32b05c516ce17d82010c4e16ca584c4b91336203c076c2fb194208046d68ca30c4e0a9c1638a1100ca334c8278ec90f4606242f681851aea37040768d7e94230804870822104f207245084ae782fe04ca069c62702fe03dc173812901a6374a407c2fb0402203a4f9ca8909b622a217bc9f30b060bdc83d45b3853e03dc17342f795ce0bdc4f985870b06208c2d98a3895f3404c7d84ae793e629d62c1882294a312a457c4a2f8b7615ba4f9ca93145e207417b89f30b1228ca4f9c81d0b673f4c100862705f601a4870822113e60a9e15385b28e9b1d3479f4a318966356244fc32b0d5d20460a4889e8fef189c3fb42f785ee2042517c57d151d28465d6833293e7078c14949f18b4225224ccc2010c4e23ce14f8b4a8c570a7c0e0862b016e0b9a45ac2011f192046100832b101f03dc17047e783fa076411042f183ce0bc23a9c4e3092e1a1a315cfd51b9514b685d8a8288bb11747ec44eb81720372166c30d1ab10a76186860a82ab01bc51d40e58522018e2cb806280df2f7c037829d01ca225c605849315ce20fc5888c2681cb28f44b9829d13563a6c3c2870b1e5604d414d87830e06184416681f11c6613745198ae701ca1344267866908aa17cc2fe8d2d0ae214b42978a5082770c7483b40e989de122a037c29d17be05544b98a3d00de40ac4cd89991466119c3158897032628c2037c9ab112e28cc4f784f909261f9c14d8611066a3d545b18bbf00de03a438b8579086e11bc09d870b09d638c43a98f0911691f9e0c88c268c570a6c3088335177e03a438b85790e163b2a0aac973147a3a6c3c2870b13563cac4f78ba302aa23ca244c18d1b9d0a764f98bdf13e22c245ef89f113e61f9c51e8fcf1c66137474d87831c720a74244862a853b204414e880e93eb165c508448981ca116c24487f093e727c45ef87e713e63f3c4fa84931a6e13cc79649f5835635da4f9cfcf10291f9e4f88bdf1f9e1f9a4f8c9730c2228f44d58bbb145e26644fa8e330c621cc426e84e10f0a27c453a89f2945f053c518873111e628b451785091ea928be26e850309c201bc7868a2e977726ac5ef8973147a19845198bbb0ffa06a46bb849318412eee70b866109f20a6c0a78927101a06a447984930a4a13745e48c371eaa2eec7db80a703a23dca479c29b1c6a38cc44288c50d0a1e143c584370e161b347188317066609b44794e178cc220341928e169c7706446e74d779aee38ca70bc1a901aa05cc09a8f2b0e1a1b0c3c3879d1d363aa42499040891313040c1848f09120e8c5984d81864e1eaa6bbc4dd1b9d35961168e6a91e7029c47942358cca06ac11a4d5f860222ba5efd0931475182e3328bde84e70a6c30588851c6a2e8c3c287830f1638cc38587030d9a10dc71882cd0666029c1394d5d8f2e2cd26acce511e59353e0d481730306) (ReplayFast.packedGroup 6 0xc1c7f38f590579029e4498843018218b436c81230486119c060862d0ea604bc1478e9b0f0a1e0c3c58ea31c721c0c36687a502aa16240538a188f4b1d4c091828f1d361e2c36687830e0638e43c28ea30486119c2e08891014f3a5c442843717460ccc0538271050a1bcc51588d50f4e1e9475d48d59d1640e4510489182461d4c0978a00851f03044bd412f806e0304316812f21320552097c59912e20a3c331812f03420d2a091c893018218b4037858702462a5a342c22d21b5048e060862d00de16242c381230936124c3424123818218b4091806f0b12161c2a8889115260cb40d0892c9123235447c8273818218b40378587136e09cc44848f9818218b4037858712f52356060862d00de16242c3813b1525048e421812311271d4c40e4123818218b436c8123018218b446a889302a92356060832c912724d43a988811de22352440c30d01820a444bd87a91d3607243c18f7f04391d4e060862d0b0e0552091c0c10c5a055484b80c10c5a048c36cc6d902a91c7e14b81cf1e3e2b1c7db86ed0df2168426e80e70e0619b444946d98926161c2c4849b0d0b2a4c3f08a8282470304316815508ce161c2a880c11d361e143c18ea30e161c0c46a8753129222fc342888102451a163d48f7d052e3be438f86850db2399c81c48bf92d225bc48982f7117d1d4e186875291ab16242c380c10c5a25544ca88f918de2762440c27312451d4e1488d148dab046c08f834886ef14d41bb40cb81963b6a29fc8d10b02236a1c3c8d511ad0dde1bf8b84821f406406e40d38b360e1a060c6d50afa22042c48a35153e2a642d2810f018216d406983810afa207c2c48a3500d20bec53580d30a7e37b43a98d07005e2a1403084b30d16305c33d835106ed245e1c08fee81e7374c01280f31023033440846d58182220408780d30daa2a6c554858114723b141c0844b07f2003c1f880691d86215a485c6651c811b5644080c1021e2a245548aa11d5a1b5244ac3f1001e106a440c0c11216034a36ac75314dd0c6e0f49062821f034c060810f12160c6c2a7c57d103d0c6e0608823021f03ec17d862901a60c6c0f581db0a9e01a408784ad02622e2c0c08bd68a9f0304069890b0a9e15f42c48a348a9f2a6c2c08a3886370c6c069859b05f603ec06985492092030448588950952124c29a8f5b0a9e009444089170daa16045238a611fba291236acb1315b21b543c9454f8a9e0194026817f0251245e2be858918be252452b490b8b763dc2244c1eb03b6009207ecc5b1eb607ac01240ed89120d22060c0d30b2a030407682651a4a03f422886610b2a058a07ec59506ea189c7c88201042603f2473c325148522e6278852681db034c060866110fa034c060862d002203b43fe40fd81fa0b9a076c62718e614cc100837f1ede3e442ca8661089e176c4678c73009e14cc3038d4b11ca1c22060c0ed01a618b406047c180d20bec1124479942a1ae219dc33b14250b5616a8e02854f26c424b89b485032a3424b8a728287050c4ff40c19a4a16541c08ec71a76347422685f106ea106c14083f707da085c10580c1001d0a061c08595089a34748298e5f116a020c20d8375054e349425e87c108f20a0474144799cf211e480948b58b2a108a153cd3b0a6a17c42268d1d070201a417d89931cc60a9c25682072232175a3e0c4bd1a7614d42f885f70bfa181c08084810d42398a19dc7c1032620f2097c66306763d9c4a440ed825e03b44068581103d117e012890706fe31121c3c54f06fe2712140c629050104be31680d30b2a117c25c88b506fe0e1c6e98f5b05f6009407988e7117204bc096820b02f6339406248b98c5a034c2ca88e7116a0e1c1bf8f5b004a03cc17d8dd306c600444858e551172082c170818d099e3d4245cc62d01a622d41c3859506fe117c25c8f5b004a03cc17d80ed026222e46da8595134522e606988e70c5a22d41c3837f0022374c1b18e55121622e2473c0d3116a0e1c1bf85951eb6009407982fb0c5a117c25c85492092239c0bf812c91cf18b4008818d118b41947a848b9880e134c7a848b58c5a117c06985950972419c2a385ff0be2239c17d8907054e03cc105813102fe0b9222fc0d301da03ec2ca860708be2254622837f070e3d6c1d3894e912b14d444a445f81a603b4316859511720dfc1c38dd31eb60bec01289cb08be22d245cc0fb0c5203b406985950c5a419c2a385fd0bfe14d416c88b5874e06344d740ed81da22e406940ed8c5a034c6398f91009e0dfc6e980ed098243f445a804f0a66181c0ed81ec917331cc299837f209d22d65d58000905339fc80c44e98cc220a217bce9b0f161b343c2870b17a236f419940d385ee13a406987fc914b12943f0481589261f823fec5bf0c551ee626b8a788f5f39fc7c044e989d22a0c27487af152e1cc453447af89d220743d7858109d20c6c51947af89d2034c54744e989d215e4069881e89d315e40698a9f102a0c6c2bc80d309d22a142bc80d3092e29aa274c81505ee0c6c06985790f5e17043fe88a51d361e143c5870b0d9a1bdc4e787b9157623143c98bd10eae0ccc4a484e9039e09d40a048a58af2034c4528c0f127d22962bc80d3150a15e4069888789b622923fec7fd0af2034c501431b80d20bec2568fff02fe060418d48158b0e15e40698a348ffb1ff4069908a901f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0478188b4842315d485e40b580c63b1c05a41c78b2a181c19840b5816a018c0e3849313f2071c05a80630c5a084422682eb066d084603180b5038e18bc0a780c10c5a11345ed832d047a08d41088280846b18b410881cd8286259c11a84fb054e2a1c0e6893a846b259c4bf897b054e438c4864211892618941d086811f9a3e543e783131fb6376c6df8d990a0e256c0e789e51235071e0608063016a071c8728451046a198431587e10e26168425282791206183c26e86310d0e1e2c36683331015071e05a8063018218b4376832d05ea182419284991f36282c22682eb0c7a08f42d984bd0aca173c38f81871bba405c0688bcf05720acc16183f507da08441bd81c71429159630786310f161b342b2449985ea030405a86ed065a018c31682eb1292168424c84bd0b5d126e29f81e703b2126a38fc44d047a0c94304863d2026173c1618f0507da0dec7ea80250e7a30ea161c39f0ace3f5410f82c300ce40822d7c44d0b2e175c7a7839f0b5e101420f841b1bba01f48178213058516be22685d7064a0e7c0a385af0302405c5d3872920420b0a2d7cddd1876084c30082c285eb18b406086ed016a018c17a860f0c621e143c1878b1d461c0c366871f14160ccc4c282790b5e07c44d381c912c51c7e4f88063016a1bb417a844d0b2e175c3c984dd1056404c38f856f1ec207fc1f8837b0706009238fd013073e30ec2f985fd0ada07fc012807d1cdd0bd622680c105ea16cc7cd42f593e21a0431683130742119c19685510bae3c6c7b08ddb1b3233e401682f48ddb2f6c0314685831a124211ac45105fe0a440c682348ceb180480545af941e3df448f42c3864a0b0c5e7839f142a07fc2c0c23d038d14fe1928795058a036481044998c4a0e847ca84990ade082419289150dce2854161449b864a285481082be89330c9448a86e7142a0afa239c18d0312123a19bc32509261ad47e68f970c4a0e84021837b1f2a408450a8f99057d0bae22680691f5e2b8c15082a303ce0094132c37b073e0fc205ac0631d8e11cc03180c10b2e113405a862b0e121f8425282650b420fe4249860f04f218c43c586cd09320cdc0c88e7509e20bac47244998c621e143b38949143a401451340b59e6e11cc85e8f5100c611343168575092602d435a86250742116c80540b588e642f406082f71eae018c2268575016a0c1c3408967065a430411e8dbf045a2a1a239c80f01690d161508d3084f7007404140b580c63b1c06080b5121a251c43984db127618ac3f085a10926221205ac0c100c62f6c23987a110fe22b445188a710c6223c14b852f039e3ccc7db86fd0e9e0d1456386ed04f611a42d780b5011d11ce060806317b6136c24c8611052e126c35887a90df2124c38181db0fc22a1c46b8a8d1f6e14bc38f8a210cea11cc533449b89b6126c284849303b61f840e788d68a131844753815b1745126e46381cf1401126645e897b12fe073c4d6896484fb124c1fb41db8fc214b2037c17f0275018e031827d0a7e09f403781db09d22e9413ec0630b12160454d81db09d2076c031827d0b02161c547828d03ca25da13ec0630b0209ce4438a8483b709cc0ed827d00c6205429f427d83b6126446889ab0d0a28da0edc27300c616242c081db09261f8454d41cd845a0a5c71890550e1a1c2c13e8e810dae1c5c0fc81cd059e0cd42848f7284e709cc24d806300de14fe51a857d147101be060862d002201ba24dc27317491266060897284e7018c2c08f8703b7018c2c080c112fa018c54c853f0d0a26e2074c1e915c5039656a84df1581030e4658a17045a2692053c66301c9018e0538343014e437403188d1124e03044b980c303921ac43988a3680c7029c86e80630b122a8446f80c113021ecc3d880a712861264503827309f2030c0e481db03d61ac40748ea30e2e2aa43a78ac7066a09f413d85af0e6909ce544849b04e512660318589128603044c08611014e126486781c90d621afc3c587a50ea61ea23d2cb0f15111d4e2498d59061a208a24cc0630b12250c0608981014e22a486781c903b607ac074c4db151214cc3d4849309321364537882314fa18943db80e9170a03d481d46f7866630b459a448b95e6263c478868513a109ce3d481c9219d030e86780a680c7029c1a180a71f2207a403184930c5a09cc0318493014e3e440e4862d002203043f08625092618b44f680c319163a8437684dd01ce122c7a84063814e3e440f4806285ef25e426d887e80c7018c0538f91039231cc060862d0022181c196832920d62b3417b894712761bdc49042f78f5225b44b288bd05ee2612398c6f91e2231bc4d546d984f2117e2d080f680c7198c1488063014e31cc33182911652101c31680111ea23e44639804f0b2a3d6c0a0845e851f3d440a0c90f0296134a053c0c10c5a029c84d8154824722140a08792814f029c3168123092609ce3f0899a82471d4c0918599014e03044bd884314d20a3444287310b421b6454141238ea6048c139828e8b6318247d78325025f17ec5664123901e1d4c09180c1025e09ce1398b0311fa1a144ee42738aa209ca097c8bf132d048e3a9881d0ea624d44408842814f048c01b80a7018218b43a981550b1220740978a92828316c40a046d98cc2175221bc5bb1229050671a878b0d9a221421b8ba302820cca097c60903c2) (ReplayFast.packedGroup 6 0x2272159c3010a6607a47d58ab704fb01343ba41f1848209a20f5c181100d076e31e845b1fb1040614f862705de0804173860902023f1c7ea41d783ce013416241cd874619d2091c06901aa0732078c38714b208b4077c9b309ae26d2062cf431ea1030e4d484250ec1018e18390210585003e0318265001d01fe062857d00fe03044be81eb001f01fc00780c280ff03bc062857d0b06003c031827d01e201fc54740f184fa124c078812301de1844062858300c624f454882b300d20b340ed41cd86420c340d3856081e303bc0628583001e018c0e681d701e201fe03f881c81e3075c0e680ef0c2203142c18063056603c41838faf09360e7c71a8ce90f0607c43818a0f136d0b3e29c839f06f6118482d41d7839a018c13e849303ae0ace07780c50b0620720ebc2cf03ad09f607780c50b062a4407780c50b062a5c2d28948839b03bc84080c481df018c763806301de01a4062857d039a09f407882b30702166c5c2849306ea17fc29a8c1701ea2a1440887b8856734740e487a9127d07360318ec700c6245c077c54f018b003c060898100c6003c15981cd018a41f403f800f05ea03bc17580c50c2218c4198878503223a8c4a18a07152626247e040ef85660bac0d38063001e0734062907d066201fe077807e8663003c17580c505ea184431887851d46250c5498ea71e3e031c5ab88de85eb0bac159806301aa0c1c17a80690926350217ac1cd001e030403182b305d60314183907d09360e7c7d785ff0c023ca42458f7b06f6416a127c1890251031603182b305d60734007824f092638dc1c0859b170a0dd42fe85ff019a03d472d8811018a05845bd424f80c6184400786310f0a3894385824e85d7073407842c39f4e007c7fc41cd801e03044c080630566003c0e682eb01de41f20e6c2eb05660b0c09180c1001e267c0318aa114de250c5498aa90a5e0a5c0e681a9133e12cc7538f33018e237c72d818312210bae159891700c50b0e03182b309660b0c167c0d503520c940b9818317f50b0e1598063096601a40eb844b0e450ace0078822854f0c046ac42818bfe0a841518bfd1f5509f6031826583d234720ebc12300c6075c09180f100c612cc034800f060e03bc10882650b06112c4c98e89070640bc23280c31522280446c90df136d099600780f100c612cc060899f02460c1c22589931d120e0c817846504ca1c343c386d701862a4c5508a6f137a14bc71a829b0db611ac1674265801e030c127caa111be31bc4de4211835a27540c48a4083af14cc18381d71f563e0c1be90208283079c06b8a5e8247048c10881410afa24fa108c0631d8e048c0a0858312790506091800f1285048e0a080630182048c108857d0b062a3c4be83811a3a389452581c910ee09f43d4421181e205040078063153615e454983811fda208a091c12303d73b1c03141d783d60e12091c1230b062074091858301e2003c03180c100d2050c0eb862f12f62a440edca01152e0a5c2d286f71dbe2b1c13c87990392087c36b866c83af160c451858301861424500412381e2050400780630182208c4cf86810286048c5498981154229bc14b852f155207360e6846f08d2178a0e6cb4f08d62f22091c9810f622a843d98a93140e3ccc0918aa8828719940d68fe08283018c22580f1801e018c0a089f31d8e03c20a0c9f30afa09ca095c1ad1f1503be31280ee81e3160c29640ef87422b3c7ca837b0706009407a80ee818703044c0858312f501fe71b85830561003e03f800f01020c9c06140b5899223fa03fc00f00c63894031800f126618b403f844d016a124c84586b51f9a18941d0837b07063e5401280ff1c4d02d6007806300fe42b432480b51fce07841a28240816b003c0318bdb089a42b432480c10c5a003c14685d70b42018c2cc80b5039203c205acee5134d01fe05a800f00c601a42a2828d0b320304856844d0c92175c2d081cd039201fc391849301e32524568407f801e1664146806300d242b432481cd089a175c2d086450c7e030405a860f12662f6c0a081e301e201fc24981431d120b6c095819116c60a0203fc063001e24cc03f8f5082831134132407f801e018c8568649051a11342eb80c300fe166403481cd03ae07242d080c10a8a3d0c48781e30282052c65c84dd0d0e2b420e6cee5043d030e14685991da502d60078063016a0a342268db4816b1134340400f8186165405a8063001e11443308162831f1d942708e92801f030c0ed80b500c6165422683811d56063c0e683ed001e16cc73c41cd9a7614d422685951d5618b425e85b30809063e4c98069095a2252061c0b50422030c05a908a8187076c03180c300d20c1c24d8597089a0dec20d90331cf20fc2061c0c103b6018c8728fcf065a02d40a7860d0b2e11341538493039a058c3248db500c6113403483f706f643947e780b5018218b413c818f033613742d9818710620e1c0ba87970f3a01d436986cd049e0ccc46685790185063e2268597033616cc07c818f080a396c0b2841e854f02d474d89490f16168436685d704f20ccc80441db816a1ff40ed42358846003c57f41db816a018c11a81db04232a7c2bc8a9683b7018c05a82350422124c37680c105ee42f47ab82a703b5084605a8063042208d454f857921762baa153c57915090846031844d0dda084211ac44d1a3a)) (q (ReplayFast.packedGroup 6 0x25c180806f027e069c06a8e3c827f17d4300830100de0c74195815521fa1304270845303ae0c0a04bc31d06020b9c2fd82bd03c20c7418082e70bf60af40f48096827705f409f4097863a0c04182866505ce17ec15e82bf0a8a025c173830100de0c145f0813b0c7a39e42fb85ef0b7615ac0dd42e78aca38ac2b2806f0c520c0414f8305068e1834173831d0c16182410087af06e9183618e860b0c190d1e03785650c520c143328641067e0d1a320c565060a0c04037864109523ffa320c629053e372c18e85af040e0b9a2b2c31d060a348c182866506020c742b281a5069d18c677381ba8acb0c140378565067e18c425480f9148118c618289cd060a01bc1808be10bf305542f1c07f0cd916ae47d858512111596180831d060a0d2633281a5069111fe59881d708390c1618081fb06090a26320906b084504ee18e85fb057e0af402581e101060a44144813a812f00242d58289040e025a182c30100de0c14195c62117c50c1623f830500de0c0418e860906361ebc1ba832b149111fe1828dcb020201ba182c9c708fe0c14180837d03b2178a182c565060201bc18e83a3060a0b1415f82a31fa911fe2b28301063a114c23f82c5057e233c15181d7083a0d947ea447f8aca0c14598828b1d6e17e40f481e70272114c20e430588a61594037862506020c7430490dd02aa0c1415e86f503b2079c23f82ec860b01bc86e81550aca0e8c180831d03ae40840a083048acb203c2b286311d6606ea318c06f0bea18042708141063a031606280628bf30c0422e4565901e01bc180831d0aca07640f385f90ab60afa2fcc6250c120adc5c58fd9019e13822b2c30117da156e2dd86e688ff1824260847f06d23e9a22ecbed06ff0884150820486fb0c0411241d783ae40ba1b0c63d1cf217bc2fc850d081612440c18174800343f4000430b8c620e22182c4c105db0c0c1eb83cb07a2345a153c2a70dee0edc1e48e0e854f382c68483bd1c1103466cb845d004901be18e80d1060201bc108830a849f2eac2b2406f86020344037824f1ab2272410a8975097d093e068806f0972093c06a80d900d5093e18080d100de0c741628215049e0d3c0648d91031204b434f424f834e2eaa068c06f01a20a9c32f824f060a12ec3578be30bde336c171c18d1a710a9e068806f0972199412784be81a319d403782a7060203441bf81de81a301bc153830105da35647bb800101a2013c2ad838900420d84171837d03750b8e15380d1009e01bc18082e281a301bc18e8301058a0344069831d054e0c040eb806f1b960b8e6ac855b071205541ae8453149d0a9e55782a70cca266c17142ed81aa420a153c06f054e01bc1278d3705c7156c380830302aa06ec17682e28e03156c229430386060f1c1e78d1e8ab71c04331806f049e156c25d47018cc60c04037824f1ab2125400089f4849f069c06a824e8def342c1d88d0c8cdf19bc67b42e384020b8a336c66d10b91bbe334841c8a8b233c78c443f887e1512376c20f19d11b6e1c4835f083d1b562f9836e8da7081411046818d02155c2ac8df28d03369c2aa8db08cdf369c1de8daa8aeb1f143df85830f8d15964af82c48607388c1ea8d1882370134087406f860601bc08d4303925a046a0d0c3030cc60c7410a81a1069d093e181831d049e0d22185cbe30bea2eac15e421186060c743378be3023a17d4185411b823608442b2811b06022c9c3c485748423046c34082110d0f01fc5514681823629ea2bac5751541166642b8599109d159603f85648ceb0c14337463186ba293a317c021003a0372313c775058915362cd837f0a99046e03f832f0235183614f85ae85c70a7c31382e2800b00ac0148004887f317c21f45e3840a088a2ebc18d0a4d139662585d718ae34020d9c1b320d2428a159c60d09c9046e08d85e30566124c69b83050c750ace3178a3b060218c431784bf09320c74159866d8b0a212a318c85d0c5f20344118fbd0f1218462c285348bc70c042af84bb0cdd10fe5298a608237046c1088a3b023610fc10885e321ba183e2c28a948bc70c0c40c85b5195227340dd45cf845a23822d1c875115510fe5538211863a0c0c3058665096a34cc10a82108237157c181866f06062c9c2da811b0b6a178c18185cf1152114c2d18e071c0210fc44c84e31135168e2d188b68bc73ef42f144e5957a2bd427286ee8c1b2acc3b986ee8bc716d426d811b9d62197c181831d17c617d45db82bf023604741a78d8b1a0e233c0508d570e0206622ebcc41076233ea2e7c65f06060c740c686d513c20afa2d7c2bd057e012c72e45998aee211a2baca990aee2a4224cc8190931159652d8b17063a25542bf82b3161915860268d350a9f008406e427d84fa0b122a2ca5514b914ee30f83090c69114622889588a6b15fc422427b967a3d7c0fc416d895218242cb8661089e20fc0b6832d0ca2404413d800a8a130dc43bf450789b6299a1b1c36303d217fc64744fb8806134a270c4c1201512b641480dc893316d470244978bea19d41ce902089171824473446b8f7e20ec401446985de1f9a006c0a90019101605088e8840714ec10143ed889e3f221c2c65f11ed0e0e321803d007e24121bec60916d50dd614f90f8866f02cc3c64331805e1fe217ac27919950bae00d8c2a83bf077c29f42cd808a3dd2161c8a1092e) (ReplayFast.packedGroup 6 0xaf43ba827d0bea00747c983a7027509a609181c102f612fc2638b950a36010419681550ac2107473c82a68383070416282bf03b2079c15180251e8633720e0c21b0f12158440686090246086c32e853b00820cb40e0850d06b619442048cdd1e863b3c83286011ff1093e40c8de0843701fc41242118cba34ca0e6ce191a1e0ef470841c189ca06865b385268287119415081e10a7609043238268828317d40e6413f8082199c16f4123824604fc15f85f5008218e40a0413f81f2010409f86e9028343f44e9413f80820cb403f81af0c12157c1ad87890ce22e942da813f03ce037473f90190c4212546c68e1d196e1f0c2d28808827f09f43ba801d074e114c3354123823613043c48ba50a5a16144f9411b897613043108e9c821f343c1db8e1081db0a4c10d409785260892020c09701da050c02040ed812e050418e80631e86025c7a88123008103a6165857d0b062bf2072c0e50565025e0208bdb063a0c0404b80410c1203b455b88af03820b1415f81e70bf617d4074902103422f8c041813f06f6112c20e83f900fe206455182110d7a1e6c55589870ca903b604b831d060219946fb80ed012e043c19f818d012e01043328ec0821f0c7433281a51ef103b604b831d00820c043048e770bf617d42ff81a1021e019c1be809706020c74332811b06920cfc076411b86020c7404b80410c1239dc2ff85f50bf6068408780670236093c19f818d012e0104332898b07be149a127c301063a0d2404b4211a00a3d8c2c841a18cca1abc0d5890b030a06347f9817481d3129424b409780822f6c180831d04220afc2fa8be301d2079c8108097049e12f40d0424f863a0c0410882bf008203a40f39021027e17d45f181e900fe0a045534097863a0c0410882bf01d2079c8108041073a025c2fa8601049d025e1808041063a03a40f38211057e408404b85ff05fe0854482839d06f63a5420583f0849f0624342421180822f6c07481d9049e285415b80e9042207a418182cf14ee15dc3dc42cf859e2a0a181cf7b10810b3e2bb8a84842303a4127872900820b3c1278301164e03a439484370d6a12f410884f700fe2a9c0eb8dd50b8a16ec71642ff833a032216ac2230ad20fca140ca9d0aee2ba426d88b2849f0844180831d1bee197c037421181d208443948301049e0a045a281a18d6a068415bc461051f051c27d4281849e084418084bd17c617cc140819d18760634690428181d2084412782510e520c0407484bd17c639940f48b27033a16f46908185104603942cc828106ca32c2140c30117c617c42f785f30082197c18e837b178605d4208836e849f03a410882070e5201041808fbb1dce0e742de807f0d02214a108c24f05020844180828f164e0eb2147c0e9049e08447ea8301097a1ad47a89065031a3772127c24f05a90a0607482111faa07640f3821500820a041f983f5080e0a3a140c0e9063a0adc25e865f05aa060414040e585fe063c2bb8aad01c9063e0c78add09be2b1217fc2ed0aee1fda176c18f15e10ade15b847b05ab03a410888c51fa90ade074830103c20c740f482111faa1c4405e824f09210a060c68f78849f13d47a8421181d2079c2a740e9901e03a20ebcab515ee3d1c26f8ac881d30c040eb821d17da372c07482a1040a0c04304831d058a2fb42fd85f50bfe0a84441813f0081075e020830117da03a4304831d058a17ec2fa85ff0542220c0eb8be3042212f435a807f09310846020821106022fb40748609063a0b142fd85f50bfe0a8444181d717c60a042d9807f154e2b4c2bb8aef09ae2b6a108c301063a0b14074804100ce1dd20ebc39f0dd903a618090e700820c045f68dcb01d214fc09f845c834313dc16a413f873e156a074c30117da025e2fa8be300df01fc2af404181d2010404b806f063a0c0407c860b095208546ac82c517da1e3c080c4f31dad03e65d5806b007e0b12074c5fb0c7e025c18e83011cee0afc10a895f20a10106180809700de01046e58a4d04162184035404181f2010407c809700de126c080821112ea03a410586308203126c00e806b012d03e64968097063a257c12781a105890106020809700de0c743048eb303d22adc72285f50bfe03e408e8109091a075c2a540f9807e043a020c041012e01bc18e860903c211941458d5f0bea17fc150895f11060d3c0648647043a09ac102869f074604742394041812e04041058215008221dc037831d027e0afc30085f520423b9c15b8d1501f2391c23f40f981f21a1215bcbab012d04fe037832b027e18940dd413f812e0404020806f03b22e2c15b831d0c1204fc08e8fa70212069e3d1848c827f025c5d5810197da025c18e82c5007e408415085f50c02257c0378101043a0324102818907461a12080cbed012e0c74162803f204217d4300887700de083c0358ee7023a0424246845308fd025e1808097027e227c09f8097181e040417c81a68203271c09f8e2b027e01bc6e5810105f206ea173c43f1ba237cc6838ded1bf6028c198413f812e0c04037831d027e06ac6ac89c905ce17ec15e84f3040e0bfc1b08c6485cf025c09f83010d5e199430482e3121504fe0378301012e04fc2fd8fad0656069e2608000827f025c180813f03be0c740f4854c827f271c04b831d060204fc15f80d91f5a01bc19584c102aa114c18582ec827f))) (q (q (ReplayFast.packedGroup 6 0x76c14a810e80170024324813b001627841604145a076107a005c0ed0276002c3c48009064a192469a862f096a3962005c0ed02761e2403280090c92002c16085f50c6e035625a86111045002e09d800906460c94324864f028a0104032813b01da2f84196800b0756035428d81cd03b7382468483c11c1907362da829503ae387206ac06501da01040048323064a19240e685251d4a03520e6c00900ca03b409d8325096a319c36941459eba3b8c72c413b849e019607680090c9e09f4032814502a9019603f80ed04fa0024192806503d2079c09d81db071104ee0048325064601940f3864f087a0194076827d00120c8c33982bb008201fc19683250276102c14088ab1ac605746a441c380fe168a09dc6490c9e04ec73c8669084613bc023852680cb0104076827d001201fc19683250c92193c62d8065039a070c1928d3503b73d0c2d141cd880e0d7c69a838900860a2404ac407012a19a425f8d370399025620389f70875019600480ed04fa01fc1928065012a070e16086011d9e168a04ac065001203b4020807f065a0ad4327827d06460c943218609012a035c21e4095812a0114210409598ce08fc06e80bd012a0842032c00901da09f403f8325056e076c16081c300ca0af20e1c04100120c8c076827d03b60b0430086090c8617d40e1807f0589076e0048325056e03b413e807f0c120ad401f8487019e076c33485a31e8600940ff8a2e857b408420185a2856f00240208323012d076e321862503b63afa14ac3cd0766342a144c1a3205a149a04ac0952089048e2da812284d3002403f83250abd03b600480f9008203b207cc07f064a192429d855e81db0cb42da829481ab319c07640c5a1fa3772005c3ab054d00260058041018a182406a85b10cc20cb407c8009159a17bc74e87e106b612fc10a8712825f243c2674009818a035445280410016031430480d5065a16c43308597159a113c836800906b61a7c47240f9818a182406a812f05790356020807f018a035436f832d056e0a2206ac2cb018a002c07c80d5096a353a07cc041056e03e4167846504d10b3e06282cb0cba2782165c2b7049f16d4020807f065a093a15bc041056e11940058795018a09f45a0807f0ce60b1619685bb04210ade062800b056e03544ba81a902e6060c094820b0b76110a15bc00b093617fc062827d0ab60d741cf8fab0bf109f632e853a818b002c24d827d056e031471082b706f609f415b807f0b2e113416542b784fa0adc23285ed1fcd0ade005827d018a0ada15fce150786344a15bc023047e010403f832d056e0afc167891505890b3e4cd84b90502371a15bc6e91d3a0adc08d42cba0663d32162caa3153a16b455542bf8502372213ec0c5008209f415f40e581ca13dc70342bf865a0a560eb8de085032a8c2e789be83af075c7568eb884fb0314005853905020dec1cf82951d7a09f2140c0c521ba002c03f828102aa183c55342818a723af429d828106ba191c229841a856f17d45a042b38aae15546d942958a721b542b5427d86be0db42b789311e0e15ac3ca8b41097a082c10382d4827704ec70483c71c1d0316020832d001609f4140800909360d7406285971786173420d40c5808201fc1b3835d065a16d41cf83a308a6106c323853b1d9e0312140c365093509f62d08041065a002c13e80090b76165c3bb8bc30b9a107c1cc841b09360dec1bb815500fe0a045a08295152a2a8c4df8bff11c10a0634f84c1149d09f62dd82810016126c03f84031e99075e5548e711549063e0c782ec83a712dc7dc413f954e169455540c58972266c27b81d71c35018e01680610d1619e40e98bb3036a36dc7178dc88017002c062813f16a601fc03185a283c30a4c5f740c5801604fc06240639e86018a09fc1e71761019e0348f6b096e2bb4134400b801604fc36f806703c222bc13e8627008a1dfa033c13f00ce0104196860919222b32033c067054707a4150c82514ea2072144c5b5049d03a6074887a842321643fd885d0fba2d7442f40678082002c3138067012d04fe09f81e100de076411f821105033a742f78776842301043fa832d13e629ec2dd87c916ba1f3a0e0c52d13e615dc13941438d6a37720a0c57710b904fe00582c5057a0d1413e86270bf601140338141086208841028143027d050603385ff1f56010419685f5035e08941108205028207047dc86b51b3638346c6854108d507060338225008217d425e8e9d052505061d08f0703aa0fc2005c0f9001504ee1dd83b51c15048e21f8de08203163c4aa400b80820cb4091813b001611940f088af042205046ee81011a6d05063ba80450c5e09f40c1901f098e167c7ba400b8276048c00582bf0bea050432e86368283002c16282bf03ce40842fd813b02461824566804103d20cb414481410375002e00581e904fa419a005c13b024618ec020862f02760cb40e0817d0302002c14082899a6e3772140c6090501070609d8123184e0702140ced71cae123c7fc8d97074d0706020832d0276048c0e081e7012d070606e8083017215d45e38d37098e337209dc13b115e078413e84650bf6048c16f8775008a191c28c84228277048c0e0851102760afc300817b099e337209dc1c102760104091851d0a76146c1968b950512182456682698526387a09dc1c1024612fc13481e91c8a) (ReplayFast.packedGroup 6 0xc644d440679d461c2c03340bd81020c9c5ab80bd02e9033e04d876e817b02e455f4095831a061457c40858bde39ca033c1f91c962cf2032c64705c5017e1528fa080830a2c042400f80be1de2004c90712550006033800113320252000c001012a3e7400083090012188474e800f012a1b8c0208789064a0bcc35c849b181e0a7c00e84670c1212ac03580651e4604ec31f82070dba1e8c2da82e70b6a075c5fc40658dea18fc31a400f8012000404a800f00ca3cd443080cf0c7e04ca032c065012a003c00080090f1218240f380dd1e4618fc3d740658002025414f800906122f84831816d1ea1002e3248f2280130004184878900120c9404a8f310d720bcc06c81d902e2126c2da80fb03ae0392004c00106121e2430480950dc60a7c311800f00120bc40e980cf1e4618e431f811d0dea11a40324009812a003c00580010c460a7c18487890c1202f40048f230c7e043a007c001001e025205ec4bb1f39003e311830921a63a7a005c0950002188c18480bc8003182406a83250016025414f8c0f0d72418c31480d903b2003c3fe84791716048c260806b0002040c0d3400f81aa0c9404a831b001e421a005c0d5064a003c02080950dc60bbc35c831b20c603640e481d90016035c24d8f4d01f7243c14740d78b2e0c94831829f05de122c06b85ef1695002e40c800b163a27ac4848b05162e18646b2400b8016206407d81430aee2c5458686191cd5050e07d81c110f215dc1168b0c81f7276c57d88fb160209fc1bc40d581aa003c3fe855e81af081c1c640d5812a0a7c007860901ae03ec0ec81e901aa168a07dc1db012a035c31482ef0c12418c479864f0c8607f407d862f031e12b40a1804d0599063e06b81db012a0bbc007829f0b46116c0768adf016e034a07dc0fb0129035e00781cd001e421c04a81db001e1b8c14f82ef04ca063c7a181e1019e035c01281fd0a6e16020f0cd37097e12620edc09505de003c4ef81cd83d2421a087c62f18ce043a0e0c9e313b615dc4f5418f801e168a032c065088d05c631180bd8cba18d2004c009053e188c79181d30c9216bc1ba8e9f05ca02f4076416d88b6192460980ed08fa2b7a0a1c29f0c12319c06a40fb819e03ea09dc293044504ce0fe80fa8247165c226837b073a106c7d9863f0db9046e02280dc81f718a414f860905e2292407d818d03da2e2c01283690921043e29e8e9881f3062c26740ed830a063426740d59e8614f460f40c58f722a1204bcf7b15110256004806786120c1c10d406380fe2822005ca230aee286a004c009012a018c005817100120c9404a832300c60104033409580c6002c1b1800b012a1ff400483250646002c04a864f018a21dc04b80ed07d9025e00483250016018c04a8323012e031406a864f05820e3438486690dd9035608e895f184d03160048041065a002c031809516a6055404b80c50c92113c14440c586460c94321864f0c120ad415d80d70442031408780d512a103162b48c82812f0104191832502d902560048325174a002400582691d3a17d404a82c10c9214ec3278097042a1c1a04bc009001609a474e85f5012a0b040f38041064a192429d878900c63cd4374832d0c9e387c10388cf012e401c1c4835f1e86107c87585d1057e0314159818e818b384c1e18d10812f043c5988420812b010400483250c9209a429d80631e6a002c374832d05760474369802305d60e940878ba480c7002c00486490c9e03e4031844d02c5018e062809701f2002c0048323064a192432780631f4a34f4076811a80c7002c04b8123018a002419183250c9e018c227809510ee010c36d40958016025c0918063089e0104004832302aa031419686490c9e04cc5588095083d04ce6138dcf09e612fa031c04100c6002a091c1e9191e17fc160411b86fe0b02062c0f90016002419183250c92031422687131f9221dc467808300361b4a062c00b1322025c00483250c92193c0628e9d0bea0b047d2844f0846233c1c6410f821e34241e18e08821f0f3c1da8d0a818b0104004832301f20c940058063018a0554196844f1e4a2cc4153409781f2002c0208009065a0c94324864f0576025c026811b0276043c6478f5b01ba048c36980b707ba07042b98142821f00241928097009a192400582bb023603e4020832d18ce037409186d306b21c4c1ee81c1041e06bc285905d0676361204bc00900160c8c1928097021d046e004832518ce0aec07c84870da5043e004832518ce0aec005906701f20104191810f0da621dc7e5410f8c5e0cb408d86e902aa0e9c243810e81f30024324853b043503b60f481e7071203561af8708818b21dc1f640979d6e0fb2031c32d02360312005c00b012e03b4259806902660024005809701da1b7c03480f9008203541d7832d06460c9415582bb009a020c03f85b51032344c6ce8d5b00c6092411e8dc880cf019c03740f98016025c034804100120c8c07c84b303c20aec099c1a3026503e607c8008812f010400486490016035407681c10dbe0c8c151809683830fa40fa90a68277192472c853b064a0aec633812387d21b4a06ac00b00120c94324864f1ca6035436f853b03810356004800b0c9e394c1348fef054101961b580248017002c0208065065a048a005c00900ca002c0f481bb0c923964032800b03d206ec06a80ec821f)) (q (ReplayFast.packedGroup 6 0x169418a85930d8617743ce8b3481f3031431e806f064203e459c819d137e051c005419d80de0c84062863d01f22ce44df8299018a01bc190863d1672002c4df8aa30a5e08b4787859281f3067400581cf0b2e078c14c80f9045a1d5207ccaa10aee03e20f1c9bd0aee3ef44dc41cb849a2f4c375419d8016165c4df8147954614bc1168299039e1d5c2c9870f069a09342e28aa681f33ef454c40c581f2165c2cd809714ee01fc7a68fbd0aee031207cc06f064201fc7a6865f00830c3c0428be2801703e4020800b01ef03047a6400b80de002c07b8321033a051c3d540f9808203e409ac07f155503e607b8041001601fc4c18617154626fc07c81351e561b0c3ce8655166a16845068aa681f301bc07b800b064206743d540f781da0106020800b00de1814190865f01ee237c07c88db070e18f41ff857711b103e67de800a8083002c55c8fbd03ce0e142da80408017002c0e580f883a3000448c41cb80fe2824000806f064e25140ff89be833700044a24177921e407401241379d8e004207cc00b01db01fc47040e58532184c2d68531175e1e5c3858283167a11542e3400b82ee03e407288db00de237400588d901a60524231901309a613741fc865311c5002e0bb88dd1182039446380ed001622f400088bb026e237a005c8db11be238c00088bb00de230473085210f2e0644005806681cb03e40cd82fd01c9066e0bb806f01f2230400088bb053203b446f88c7117a066c46c88dd026f238c2d281368337187c31e86050b36316c0698533180207240a484632026406437e84d30322132a0bbc0f900de02040008327028e1eac0bb818103363bb480981e301c22a2c00d824081f30e1c77480ef039608d403740ed8c0a01bc32d80ed01ee39ec31e80ef00de39ec31e80f90397000449c40f980de39ec31e82351dd103de1c3859720d903b607685a101f201bc1938325117603dc46c8f31117a238c09bc3871dbe1e5c3cc88dd0e161d9c29790051e5634a47e840f781da16840378327064a22ec1c388c70c9e196c3028f311eb622f407b82790bb600240e48ac711c500268299067191e101c2fe85ff0be2134c0a4800881ef3cc445e83330e2a38e476f88e281db03e40378327064a22ec1c388c70cb603b446c8f1d01ee09e479188bd0e9e0ccc0e4871720ce323c38584070bfa3a3c79540ed80de0c9c0768f31117903b60378327118e238c07c861701da30bc13c80f681f301bc19388c081db01bc193832511760e1c261814f01ee09e41998c370e9a415438b871909ba072c13a8ea30e1607e47958c3b0162115409b852f1fa101be03f855f00de16840e889f301f22a0407640f981f201fc2af81d113e6165c7a8863d165a01bc2d082f7044e42f453d80f704f20ccc38b870b18de4302113c1d113e6165c787806e83a301bc79b85a514f501be7a8863d01f201bc296807f0abe074485e82f71e6e29ec55c80ed2182185c6b241d180de14b453d852f1e6e03e417b8edf0f2e1e64127870b01da089c19180371e72430414482971fa20c5c09a81d0844f3cdc07c82f71dbe093c076861700de14b453d8e6b044e000479c8ac7185e072413c82c8849f1e5c751806f0a5a03e417b8f1f051501be07c82f71e6e185c7a8863d00de01fc2af8ab901da430412786550f2e1c2c6378a7a849f01bc79b85a114f6169456b89f280df01bc85e82730c920004127832884e703e417b80011e723cdc7a8863d0eee27cc13e82730b522b1c0e48d1d0afe2e9213ec59b01f20bdc1a18c5b01da072413f874e83a303e417b861d1ea211542f0845708b2134c53d83f90b221da43b68e810dae1b3436180f905ee0a5c7a884c3063e42f486086b11e563a2c6b782d1066a07440e58f8918d5034e1bb848901a503e67a8863d04fa03e43bb828e81f303e4147c0c10abd03e607c852d13e60bf47a8857701ca09ca07cc9f31ea218f413e859b1e6e0bf407c82730b52184c7ad80011e722ce485e90c109da30bc0e4827904fe03b412082c88517000479c427d8c92030413e42898a0e227213ecf230abd09ee30f8625097d09961a1887d1c4a09944118269903e15fc4064265943e17c443e8fa31c4a0d0c03f8a9d147615fc553424f9c4a093c01b8a1f0be207741328fa300dd099625d8e8500dd093e303859d0ca217dc50f41dd81020c9c2ce81e503ba07c211ac235018e07e437c8ea31e221c5c5e28756846b02041938b5702ee06446934211a026043a0ffc08103fe1c5c751870b03f23b7459e41ff866a0ccc0c882790f5625dc09a8f1283fb0d545c786d100f107b603f899c83d302c4264875083cf0c3c4b841e18d9a1afc361827a80b70b0c4554005800a016a0edc05700e610b477d41d982f205d405c902683af33fc68284c919e1074e1d683f0839b0e04008408d884a02320e0c8ed0cee11d421990ef195d069e34f902712be40520c7c6491796364209dc2f9027505b61f681ba8287007c00c81ee8277030441241338cba3c8a091cec708963b142cd83810469043e2ca8f5b20a60ddc01240f38b2a3d6c829837701e5040e2998377209d03ee29a881281f3188c31a86471802316c31f85330c0a080439786f106ba1222076cd2f11ad039610080e5030603e431186011695039610082e119ca03b206cc669180e1082025c04b03dd035e0d4822881ab) (ReplayFast.packedGroup 6 0x104c03c85130d3636bc33e8c6282bf017c6c1800319ee00a404c8009029e13e43b58d1a80bf000c01a8da5029e00240af8d7900be064a0bacdab19ee0f4c33784811b59017e0ba85150a3636bc6d688890d663b6482384c900bd05d667b8dab01df00a41ea82a080070024001819f1b05000e0018dab001200d46d280ef049e36b403a814f09f20644294864902ea06746d383b9084e06a60d480e11ae106a60cb8471051e1b1a0cec3dd047d000e00480351b4a03bc0a784f907ce07444af8d711b06065c3658a2b0006369c1ae823f047a0672001c0351b4a07446b8814f001213e407783e712be360c0cb86c91e161b2c515824f1b5a11c4075800300f103be04f809b1b56360c0d481f4806b002401a809f0132026c6d58cf71b06112c4af4035829e002427c82a51b5a00d477181f7163236ac6d383af084e03ba01ac035029e13e467b877d1b56146c15142a5829e0a946b882ad01c233da156c035079a0a82152c2a508de36bc01a814f001213e403c869b0cfa065c153c1811b050a9601a814f170e053c00484f91cce19f482581971af2057c6c142a38ede360a150cefd01320ba214fc0b70002313214ac18d1b4501860308cf6851f19dc4768393002603aa061c40f018636a2145c0a900521dea06ac0a901a90a26435904a81c302dc01f810901c10a0e3828cf684fb21bc04542738a0612847fb41638b2a196c5f38162849f0474087413d99ee10546a284071b520f0c09e424d800227a211fc04d027202e41ae859b01fa0e9a11ec4670749089e0a48d828423412c6b841f992ae10720f3c46d08e236bc0c58d7082830504847884a828315e40a041e387620f246d381f719ed074608481f4838f0f0409e419da09635e209ec13d1df9066e0be8d82832705f46b84177885205260c08dae81e303c46cf41478312368a087c3e90086411410a900281ef000406f40f3830635e2070c00101c103c6129823a80e3014421480710df62d62077cfc51bf103966a18d78812f00040714095830635c2037c2550ce5017e2038da88017206c0c987ba801303c400480e500be03bc079800b012a31bc3858717066a0644004822d20aa0314361879d012e166c13c829b00de196c2ea85db0b423b7c5f9852b0a8e10545618bc3128d03ce00480f2812f002407880c5012e03960008942818b01fc0cd40978002196c2cb80ef00be002c04a822d20aa09e4637870f0d7a002449e8f671f69025600480f100fe01bc52c8aa112822a8c31e85970cb62f0a004c00901de017c062800b012e02545008cef18dd025e04b85970012017c03f800b01ca29645518aa515223bfc0e7874f0db22b1a072c0970b2e0024077805f00fe002c637822d0e1a1b0c82a8e810f3a09e478f8a77152e2a5477f845f1dbd025e00480ef01e2002c55090e31525002607780f10016166c004809715522a844d680e50392316c54d400981de01bc005805f018a00247748a0b012a31bc361879d1d2e13741084009818a01bc005824300be0b1c196859b0c0e03bc03f8f5b047e03dc52c8aa3154a3bfc087901309ba3edc61b81c904f2002444540f78b3631bc116870d20aa3a0413c8f3f0392092c68e90671a92004420a865b0bb503be07889bd01ee26dc02f807f00de26fc1bb80ef0b2e3bfc1928919137627040878f5b20a6404c0bb84dd07f2194c7db8f17137103de02f806f001603bc07889bd0b2e031403f89bf1dfe0c9448c89a11e3e1be47518e390e2e270474b833509fe26d2078c0f103a2002c06280f1134209fc02f829701ee166c0a382ad0392316c4dc819d1381051e02f80f113761be471c8f9f138103de02f800b018a03c44d08f69136d03c6005824300be051c13f9055045a03c407b8aa4828f017c14d800b018a282c07c809481e700040e3405f8292017c07989811ea603dc4c240f381e6017c000890d001625944d6897e81e7017c000890d028e03cc00581c9039e3e444bd414980be03144b6414780be00044868f53130a2594072897e81e725f402fc05f000203cc0a389bd1552250c0a48a9b01ca2a820a4c0011286002c4de8aa1135a07240e790cf1525051e00580c5028e282c13f800b04862704552822d018a052417e823d052636ea0a4c0c11555051e0058001018a051c4d08095038e08b40f3414781e603de005827f00020ccc38b871b0e2a1d9c3418e391cc2052407b8941045a2cd42ef8146829326ec2d28f6d166a172c32c83f90c2a137427e87f1138503de19987170e16002c3a687570392073c1168a91219e2a62079c0010016090c04b8f9b1272296407881e701dd02560628a0480bf03dc798800b018226fc000805f128a2a540e789ad1545017e00085970016090c037801101e604dc0e6810f089a347469d805f0292404c45a85f102c6192480b80b7172a025416c40f79e6203da0e3c0c51241067630d85a9185d03e61168146818b01fc07c819b05f2067403780c50c7a2c6c07c80011282250c486829b033a002c11683150e1e1af407c894d1f7a24fa0cec1d101f3031431e806f064203e430381c7033a26fa0e3c06f018a18f407c81c703c62a9c551800b045a03e40f18aab03cf0a640a341e380de031431e86070642067632f83fe81f303e454a830f00de03140058243136e2a44116863d16362a4c54b85a5047a37147de85b4828f)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc01a8d830a461d1c0a881871af100d600c8d711b5a06040d18daf08de205a00cc17d0316148a001c003006a01346d280191ae202dc01f8dab0f1e33dc038805f1a8a10a40228daf020e3a9406e403f8166369c00c8d71016e000c6188c3300c2025c1d28e6d09061e3c01f4097800603aa030c44b001100fe0df8220803302cc6d3804d1b4a002401f8021017235e404b801919ee00bc0688dab00c21a24476904b089608f2068c01919ee00fc05c8d790166369c0268da5186230cc02f88ef08561a246d888ed05b6119c8254019807e000c07b801900d202cc6d38009009a000c05c8021074a131c73c81f88033002401f800301ee025c05d80210032007c0598da7186230cc1f08e491c9a2f8480d80d10a66055204bc04d1b4a00d41e58dac807f01346d280351b5a000c01f83cd012d00fe073800301de35e401f810b012f025c67b410b9b0601346d280350006002427c805901c204c4347867d1a36046c6a2403f80060024619810b1b5e145c28a8dab007e33dc0388d451d6e0b7c66a403f807e045c00080da821703bc6bc80351b5a000c4448e670d1e042c67b811701ed042e0268da50006002461988ef1dfa36ac6a2851f1d6e0b7c62640ef82f6061c6d780351b5a11bc0268da50006360c04b8cf7005e01fc1394097807e025a070c02f1fed02ce00180b31a8a038414f8d7081c3000c00480351b5a01346d283b3071611c40708a2d089636ac1f7827d01ee35e408b81870fb1038601a80e7071604f400440b3806a36b40268da507660e2c00480b31b56112c0a680351b5a01346d283b300061e3c67b8efd0d1219dc393818b1b5d02ce01a8dad009a36941d9800909f2109c04f805f088233dc3a180e11dee33246b8404d806a36b40268da7016636ac20a8d4501de36a40858cf703ce071a085c10b009a369c0598dab006a36b400483e703a205366b88471145a04f6279848e821701346d38035077e36b2077c0b30187101c6d540b3809a369c01a8dad084e0ee406187430e821bec0598da9081e351477e8cf701c235c4238828e818701346d380351b5a0ee4213800909f203bc0618cf681df01346d380351b5a000c07b8117001a360a075c0010329030e0528440816700d46d683b91dee079c65e4071806a36b41e98efd0d261a8c347867d0132002427c8441085236bc0c38d791a3605dc6c1404d800609341ae804d0006002427c80711a8a3adc20a8dab015a0e241a183a6815b0ebc1ee8cf7014a030a038c0b71ae202e46bc835d006a36b403883af07ba0f6467b8dab1dfa03bc344815311da360c444814880e302dc6b880b91af202b401a8dad001213e411e80eb1456399c365868f1a36360c4af8cf707ae3bf201ac003186230cc0858071016600d46d2804d06ba093409c80bb0b3603641d385331b2d00d60048003006a33dc0388d450052026409e8dab0a3614346c18daf02be36a4217835502ce35e40a6816f0e71053605c8da900060fec261814c82df1bec3bc416782a607f20afc009021602cc0018669095203da09ec0b30216000c01a8cf700be10a42128daf20ea36a2038c009000600d467b8c3118663adc2cf80711b1e00b409e8dab0a3614342058cb31b0636bc6d4825b04ae028421780731b42367c1368696827b10e400480031d6e042c01a8cf7186604f46d2823700be10a46d7850f20ea0b7c25980de827b01c4022810b06ba0f6c4a88e4e80e300240018eb70b3e00d467b8c311866233c12a825d027a097c6d08d9f196636bc28e8cf31b56360c1ea807082170024001803519ee13e46d3810b1b5619bc21380a508820a0c3a1413d8a1e097a085cda70012000c01a850d1b5e057c6d28167021635c423a813c82cf000c20a8d45009a00242868daf0a36360c27580dd080e35e48328da902a613243de415f8012146c6c1850d1b5e000c01a8cf70142369c1db802f00ba1a240a3c1c1023b051c6b840b38012000c25980f680bf002402ac4f900aa23ba01ac11d01ed000e01a8da500be36ac0018d4502d6360c00484f9029e02a40cb86cf0d4605bc6188c33159a02cc6d683c5088210ac084c5bb1b6103362618e78816700d46d2805f1b56000c6a2816b1b06002427c814f0152065c36586fb11de33dc36786a303ee078c82f8da680bf00d46d280031a8a05ac6c1816f0012053c27c8c311866017c67b802f0142065c36586fb00ba0f342008dac80bf000c6a281651af205bc022814f00123b8c6d6805f07c201ac0848d71016613e46188c330816105c6d485131b5e1324237842f0ea1017e7718dad006a36940018d4502ca35e40b78045001230c46198da70766102c22584171b5201ac28981091b5e1344247846d147d00d60018d45082a000c6a2816b1b06053c00484f91b5602a40cb86cb0df600d402f8cf70cde2d6202fcdab006a369c21380031a8a05ac6c1800909f2053c054824f1b5a0ee40d44035800635140b5804500120d7401a8cf7049e0f74294806b0c8e0e9c06680fd027100d60018d4502d6360c00484f9029e36ac05481970d961bec5ac83d51b55000e004814f006a36940018cf700be360c0af8d790172059c6d5828b075e19bc1e9835d1b5a34d40ef8abf0952301a0b3c15f1af2059c02f8d83000633dc01a8da5001230c4619819d1b5a104c659419d829e00a404c8c311866) (ReplayFast.packedGroup 6 0x360c0018d6102b201e40038da50072024c02d8cf6802702546c180371a8a000c6b08159002601e201bc40b1b5602546c180cd1b5e141421480b7015210440038da5003230c461980e7029e0664197808b00be1a243a088ef0882111467b83af0b8200f443b869f045e00dc257838e8117102c6d580951b0603346d785050852022c6d380a90032027c334844107c6035467b40cd8116369c04a8d830032000c6b09075030e0ebc1f18d7919ee03346a140e7812a360c0548daf016e14140cb408b852a102c6d580071b4a0ec421380951b0602a40018d611b5e02dc2828197088205443a18d791dee00fc04540b7800e369400c86cb0d8e1bec02f88ef19ee02dc6d383e30cd102de363805f013e051c6d7409f800e36941d783b10cd2369a04ac17f1b45017e23380071b4a006433b88ed011600346d3405b97ea0a82026ccaf08ea1aec39983b50ee1004e02f8018800f00640018d61081e351400380131b4e101c6d58079013e05646c185b719ee19bc469868902fa35c40e08148803302dc6a280f50032053c04a8d79009a36bc0018d61016202dc6a28dad16fe1aac4768d031ae2102c6d587470335006607380b71a8a01346d780951af236b40018d610816103c6d58da5078a1404075849d0946119c237862d003235c402d817d02a2360a075c0031ac202c43a5874910ca23b45bf8d0302a2066c6b840e7816e35140268daf1b5a000c6b08da708da102c2078dab1b4a022c3908bd8809b000c6b080951af201340a882a6809b02dc6a2840f1b4a0a9c0018d611b5a02546bc80b10e8e01346d5409581fa03ac6d580b71a8a36b40018d610a0203bc07381611b0602a40cb80950d9503d62078da481cf03bc05b8d4507f203ac6d580e71b5a103c6d283c5112e01a43dd40ef816e35140758dab1b5a140421480031ac2103c6d283c501de11043a1809594560252077c0eb1b5636b40018d610a0210a40548d8302fa35c423784d90d4d039e67b80a501cd03ae05b840b1a8902de0018d6101d6360c0778d79030602da077c0eb1b0603d46d780031ac2056403c8dad009b062c02640eb87f203bc075814881df000c6b080f706ca03bc724817d08ce35c40bd8d79190e1cdc82540ef9b5a000c6b0807902ae35e40be8d7101de03f60c38dae81df11bc07740f781fa369420380f681fb369c6d68107021235c41d980fc821336b4086806b008643b46d241079b4e36b40018d61075e03dc2038da501fa35c40c08daf0e4e1cac4328c8701e503f66d383530006358423880fd072e40e435986bb0cf61a944978579093d03f60188c3f0e5503de0018d6102ba01e207ac0031ac200c46d6809b02b2140c3b740eb99ee0264073405f89ba0f7c334800d0d663c2c075817b00be360a075c36507be2ee433440e79b5a36a40018d6119ee00ac0738dab07a6140421486e081cb000c6b0817d030603946c140e79b5a33dc0018d610056102c2038d451b4a0f3402e82a10d12055c4768d79012b340c04a40c381321d6203cc0031ac201e46d5809f00063584018876280f302bc05880f31ae1004e1ed8668801b000c6b084670902025a003c467001a0ebc1ed83e907ca369c67b8dab1dfa109c34486770726004c0038d7101ee066a006c467000635840068079090235c481c86b31cce3c2c3478efd19ee16dc075400d8186039c0068cf681cf039c07b80f51b0503de0018d6102b20a2a07ac4671b4e039c04f80031ac200c402e84270d1219dc1c980130326001e0038e67080a32bc113400d881e35140738da7084e119c0018d61008601ac07a8dad01ee04346c18c970d3a003207bc003091e060409640f5800635842db81131b0635c464b828f0d29039e21c84671b4e000c6b083b90cde36b420785b7021e35146c18113192e35c434c8a2b207101e61d7866908ce2cc41af80031ac203dc6bc80e7080e103420780431b563514035803102ae027c03c83890d3203f451580f5042103de1d7866908ce2cc41af8407081a103c6a280ef1ae205d405f804301fa0e22077c0031ac240e4359817b1e1603ae64b8d8281cf33dc1d7866908ce000c6b0802b1af2101c2078dab02ea351404f8d7102ae0a2403c40dd8006358405bc159006235c40578233016d034632d8be6816f000c6b08699192d02ce0018d6120724274359409380063584203840b00be36946a286990d3628ac33e80b31af2024c0c191111ae2119c81c40b3800635840588d1b09ae2d7a049c1870125025e81c8d708127369c0018d611b5e00fc046d039012901c6001886d1ac1017e0018d610816015664b8d44809b000c6b0804d19ee02845bb84071b4901360c88003092604b46b88d61016207d46d28b7f0d5623b482c904b1b4e119c888403f88ea025200cc01906ba00fc1ee83a4807f00641ae83a51b5633dc05280031ac200ac1d783db00ba1a2434788ed0cfa36b427c80031ac200fc6d785231a06064a01fc0031ac2060402a401989f236ac0018d611b4a006401f8cf711de0294347867d009a10a46d7851100ab061c6c18d7902a2065a026cdab00aa33da01fcda509f236ac0018d6107c619a41d28da9003a01cc2128b6f00d6360c08980a918f635c46a2805312ae053c0cb87350d921b3c04986a307fa11142d385c1021100d64778319011900660018d611b4a36ac6d680191ae2)) (q (ReplayFast.packedGroup 6 0x91c606409997d60bd41248d94812b04541ef8481012a00841698605097d025e37282b90e5902561ef822a8127438c3fa409180fe00243da8de90f3d023e2588450811b0a44004844f0cc606942eb80c881171294004408997322e6c32840878002016a03cc14110a2211403bc5831539002e00587fe80e7000418940718b0a2032037c80d09d201bc2bd87d680df13a45b987d10c3e1f7c30a838d0c5609e42d08c03185e1f3202fcec70205016e03f896080af04cc00440558a36114a029c0c102822a72028c09900ee234a026c07f153901262588008808f12c45a240458022002201fc191206d005e406881f0722205a009c4e70a9100460228c27089e16540088b731e3a058c00b85be8023113c0228661007e00440e681371782004c68e403f807e011422785950cc2011c45c9010808f113c2ca8661119e176a022c6610b2a07ac28d85db007e0944022800104260a44065821503f62f740238329039a0fb2022c44f0b2a011433085db1e3a32b45f385be808b00fc2ca86610be23a1431a851b1e8900fe22786610ba63e442df403d8c0e1e0201bc44f001100d623a87d0804b1a7c0ec4023808a02e40b280da80333f9400440178a66151c4758e9080272ca410a8595188a3ecc1b481d2801b008c00e81ee800f14c42d6822d0536164a001c003012a360a001c00d006e351400b803d1b56141426e81910006014c0288d7119ee1a7c0898dad0a460f443d64003807a00346d585050152001c6d4842f00e6000c6b0801302b61cd2009c00d006e35140098da50092005c01e8dab0a0a02a40038da9085e13746188c33003235c401a804d007e36c413882751b42367c0128cc50b82053c2228fd7032d013600b800d006e35146d58da7009a19bc1dc806f0d3d01360038da906ae3bdc0068dab0116263201fc35d1c9e0e94312855d031212042418b610c0643d407f8951037a0aa201ac00d007a36ac28280a9000635843658079032d0066006803d1b56141405480031ac2006451586cb196900660018d61015e004c6d28017003200f2012c00d006e35140098da5186230cc13a8da31b3e094c20c83390525006681c8caf08ce301c6d34013801a00dc6a2803d1b5614140038da9085e00d467b83c706e202a422087450cfa004a00bc03d001a36ac28280a9000e36a421780031ac20ebc00b8da500720d5422087430e4a0dca00bc0171b4e003401b8d45007a36ac28280ac802f0ebc0038da906ae00f40068dab0a0a02a421784410e86022c77b898c801b001c6d480031ac200646d28039004a016c00683af07d60f7c67b8da70142017437d81da801b00f40018d6100be015c0068d45192e31ec34c84df14560232006c05f00b6009400c803d000e36a40018d61001a369c02681db010e28ac01f8bf4801b017c02d8025000e36a400c8da506aa000c6b08039007a10bc0398c31186601c42338481001a35c47338053015e08c400b808f0142368402a8cf6810f00940038da9009a076c77b809080af017c02d80071b5200646d283550006358401e842f010e35140448da7218e015a048c08b197902260038da9085e30c46198071001a431c359408786aa325c36883fa80e30e941b38021082e01c40b48cea80e332cc32884530cb612e202bc025000e36a401e842f00e6015c02689e680bf001c6d480191b4a0d5401e80031ac235e42648c6b0d8a07cc5c7403f99ae00fc04b404d80b600646d280071b5200f421780031ac2026c0508d4519ee335c6b880af0099016e01280071b5200646d2803d085e01cc0018d611b5a017c67b805b1af201c40038da900e600646d2803d085e009402f8cf706aa0ebc1f088671b4d01c60c1808680b702c40a884c916fe31fc6354025807a13740038da900b6119c0128cf700e2022c6d383a507560d9c0448dad010e19c40c18d7909aa13245328a7e811302246bc81851b4502260128cf7007a016c03884670116369c1d2801d00d6044c6b88089000e36a400c8da506aa000c6b08151066e1cec5c7408b807a11d408e407187c20fac6d3846d1b59009604480031ac200646d28039007a009404583af00ba1a240488da7038201c2048c3af000635841ef8dad1a0601c60388d70811700646d283cf00b2000c01e819100e204a44064071800e36a40c18db901c901be0898dac80b7047404880071b5200646d283550006358401c8073015e40e439f802519ee02cc6a280551b4209b46cf806f043901560d882151b1e06d407840259cce1a3c0384019803200940798cf7000635840038da9016a00f2012c08b000e36a401e842f000635840fa81131b5a140c02d802503d235e2012c04300aa0ebc6188c33017e024c6d3835d207e39b401284830d420baa049c1f5022636b41df805480b7119c236903f1b4d015602a8d790306006202ac0551b5a00f40038da90006358405884c91a8631ac67b86c103ea28ac0898d71195e40e46d38467207d0156045803d0a0601540cb809b00b501563648f0b082a000c02a8d608117000c6b0815900b5021e0018d61032235c409680af0d3e313c6a2407982a203ca02fc051079a028404380e080b710546a2403d852a36ba01bc0031ac2056403c4019882a03746a2401398a6255a003c0031ac2006404a8d83006e35140ac8079000e0f7c00990751b5d001e01b8d45012a) (ReplayFast.packedGroup 6 0x80402a80b30bd6032420584530a1a01fc26680cd16ae168a066c07f001e181c3028e3f0b560cb460a8c75048a3162064c64b016e036203ac027001e087c326864b082a09ac03f8e3f012a01d2058cb2f0a822d1a029c5bb00a5026e2598008812b003c04d8b7516d209145b8405387be0164013800f0c0e17a42f2864d0c0a192c2b5809504c638bc3e08052812b009c1ef80590bca17a42b5800f0c0e181403f8e3f10f2020e40c8c8d185209146364059804e016203ac60511c1018609f8aa280b3003c10f403b82122d1c01d8b2e804f01640278051004e082430285e50bd215c403f8a9d0b6a30f202cc0610166041c02c80270166003c30385e70c0a0f3c0dd83cb041215445aa8b33012a2c9403a8fa9024a2c8c59580af08a600e4303860909f212a41d28351001a06dc63d8b3704aa2c7a03ac0b30c0e18142f14059804e02cc303860500b20c342f140598166181c30285e305f60cb46554027804e2cfc649804f00a2325402c85510aaa16e465340599926013c0288c95001e31c40518c93080e03945e68c9880a3181c1ec8138804f009c007860518e2329c2e2804b80fe2a9a013c00f044601d4013840b010616e2013c1b900ea0dc400786070c9a19143258609016207bc339804b004e31c459f8b7918aa022402c824702ba0142058c00f0c9a192c1208266810715440078c71167e325464c802f1dc101d60078ed50445003e303864b0c12032406d808301620e9406680d9001e088412c800c801f036c30280c9001e033405980b100ea301c5a383cb16aa12fc32580f10ba203640418b33074a0d441d585510bce084c08f830d012a2cbc5918293164a00ec12980af036e2cda066c0b101ee086464e80db019202c410c8c07019a02ca058c08300ea003c06d86070bd217943028571037617440588b49199a085407980ea816301d406d86070c0a06ec2e8800f01660eec07a8b508107003c0414075801e01d4041c20f041a2cfa03ac07501b603241d5807501c2036c05986070c0a06ec61e828d153a161c47a40758bd217942b68f490c96032406d800f041e081c5ad8b2f01b201fc00780c901b619a45a686070c0a42842ec8b47166e15042c78b00801f036c05983cf001e036c064864b0cd2036485083a5004217ac03a87e504a633ac12c8109003a182407183510756154407f8c5d17422f542b380b1036e30e203ac00f01b60324325866901b2428420d83a500ea181c304800d010503fe00780db0192192c06c90a10cd232fc20d80750c0e181466380ff040e17640418c5d051a040207fc00f01b603241d585e90bca15b2072cc93082a2de2007c0db0166016406d80e101660f541e18ccd082a003c5c1405980b2041a070c0db0166032430385e90bca182412180e1001a08547a582071ede0ea408340e18486032407080e501fe040c81f8083168e036c05980c90c0a0f2c5aa84b9097e113c149830d167d020e06d80c902060e9400e903f016604241e780c901b6181405983d7021612e428d8b8117ee020c227814f07360a4a085c3cf19850426017802d1831040e07f80db0166040c20a8107820e326c5a44107876a0f0c5a3410397060f0c58f40ff841e03dc2f285e90ae2036c30386050376174461e804c81ef083c06d80c90bd217941d588c30ad9039607b80e501eb086464e40e581ee038407280db016603d45a880fd8786333207bc0e101ca036c05980f321e203d606d80c90c9603d2079c0db0192192c07980f58cd2428420d40f38432325406d80e7877602ca072c0db01660324303864b171203945c080d9083e2e0c1af83bd0712010c58f40e581b60f1c05940e181c201d412180e701c903c61e780ef878e2d42075c0b30c0e192c66683c707aa32ec0758b4881cb036c05980c90c0e17a42f2860501de039465d83cf07962d24668820f097215c40b640ef81b6032432580d881cf036c05983c300ea036c05986070c960ed41dd80e719822d44075cd4705d6010c0a240e781b602cc1df83b5071601d406486070bd2179432686050c1203945a38c191986083c25c8b190a3615c461c8ba102f22fdc2ac815910d1039606d82eb0471038603a80db0166032430385e90bca181432580e11a8e036407283c305d6039c10780430ae240ec0dd807f083e2a742e88c3c81cf2cdc1248b2e81c301d406d80b30192192c07080d9076a039660e824918c1038660c824918b903761588a9481b7181410d80d58012191415740cd878e324a065c6050435032603f908914da002205fc5b51032329a05cc57b016502de25480088167203404f80b2816b39840f0879c816701fc51d40678c2e019c6ae409997d602644a98d4c815b20b40048de90099006600c80b500ae282200cc0ad140e02cc50180190afe27ba05ac0ad140e00642c489ee816702b4503801913de02cc2c28a00816700041a188c7140a02cc505401980fe282400c80091fc617c44b540b3815a281c4b68921052e03e44d0401980c602cc00c8a02816702b45038577140102b60048011015a28246f487fe815b28040568579140502b6031800901a2187c0008a0512423cc44b682970c6627bc0088a0109d20e3422788c7016608640e780ac8123024434b40b384263a72056c75d079e0f1c67a40a980fe2b9441c809f9bd2002204dc09b0492092c628409b9812))) (q (q (ReplayFast.packedGroup 6 0x16603286ae80ab1ab459e402f8b3e00ba029cdeb1bca13246bd40518faa01c43ed4005800a242a020c005067100e60028e42805f001460d402d89e2052c097400f805e003c01c8800801f0024016800f0642197c18786af00ca0102027c4e5016500be0008039005e1f8a021c29b01f100ee16b8008805f00bc01cc09f005900de2bf80b2805f02a401b87d3106a024c41a80370fa600bc41987ed008a3fac41b4037801e00ce19381ff0fe900be0048133005b01fc53f40298b0a02ca011c27f0e99003e03f85a3001237a466e400d8afe162454e400581b64254002800f12b90016302807f104a03540118005001a032c093807f0012309c842402380fe0034002800f0c9a18143258121042e01ac34f801b04d61f7411d8094801b00240028607001a327401180b3078e0eec649909f1929008e0078c71001a327401184f9000a181c30285c900520f8c1f48c95192602ac001820b1822150403f8b04805342a4006c44b0c96001401180b309f21934322800d192603940218051192a0efc6508ee300aa022463d8bf0801b181401186070376154400280b3001e1934322864b0c120ed41e58c951942159c7718003043a400c04484a9022600e472480d9176a0d440068255015e06dc62a4023889e008a013c0a1012100160028037000a008e00790b2800b002403f80050046009c01d804f00a6032c014812509f2172400790b113521a3c33f84a319bd00a6013803b0166032c00486450451008e0078033044601cc304800f004e013c858803b000a00cc303802304de00a4197830d050e1bcc37d856300ba00ac0178b5917ca2e4c5fb80df017a025a014c075000a009c019803b009e01cc011826f0c0a182402d800f216202cc30382fb13521a447758285048600b401484dd0fb20022014c029160a3fc47db8b1c805b18140f64029801e013c0028033007602cc5cf86050c12016c3038fb7160e15e402c4023801e42c46218023186a22c4411402397d2003c3268645061a0d2c011805d0d261a8c036818d1891008e3038609005600a40168b9716da301406f80231b02025a039c00f004e013c858803b000a00cc0298073065e0c3419e8c3504de0a1c37986fb1dfa01740158b9d0c12037c0b58b7c80e7003c019821f00a601cc03a80270066310c029800f009e42c401d8605023204944d48b97188e1a4c24286a308ce240427c844880eb1c7406090b480e7014c302807f00e6267417d90b480e7181c3028027000a00ec059804f00a601fc582860900b6072416386b100e6016437f81250aa61adc2a183f680a7003c0198222809f014c0278033001e088c17d830d065a2d0a029c005004e17245a8404f80fe42d201dc033001e087c1d786070076013c5a3802716a23d2c1ae83bb1691013e01380ef0077009c1ea803b01e2330201dc02707aa0ebc07e8607004e00cc621800506ba42847a583a71712308c2a881b2800b009c0078c8516760f540078027190a2cec85880050d1e19fc30280cb00fe00ec45584db0166003c00484a30966322201dc0270166191406b8008800b26a400788ef18f2181c1d783bd18fa0d748508d35000900ce019803b00a601d403f907905f6013a03ac0530066181c30280751c5e0bec03c40758076003c019864d0c96098c303860500fe21e2029c03b001e0892027ce2f001e18142da8082807700cc104807f0c0a02fa019c03b001e00cc1048c70807700ec00780331676009c64283d50aa2303479786910d1a033201dc00f00662cec0138c8507aa02cc05285510c9a192c2e18c8d0ace31f41f8803b04123034797802d0d1623247858c81081e2dd41358e3f012a01ea01dc00f18e200ce2a880270076013c2e285c919c6159c0138ccd078602cc1f8800f2162014c016856311921a2c66c8f0b081e00ca027c5510076009c0278059875e033435486931e81014e61182091939013e30380b301e20f0c1ea8ccd198204e42b390a1009e338c5c48053184500ee013860716a2172401d80b301e20eec5a38b49214204e42b38b1f009e2d6c597805384e2027201dc02716a217242a8803b00fe2d541d7802716a2172400786070c9a181432586090b1a2c143af8677167e082459780b11fe20f6c1358b49081e0e545a6403b804e191430284931f2e429c4804027801e181c0138053019201d401d8b3b0162087c02c8df116b617145494059804e003c03a803b167602c4303860500fe2c142e285bd16b500ee02980c900ea0fcc013800f0c0e181401d8c89181a31e42a0821f00b201fc58280a3073a0024302807f153a003c30380e9111a16a464640a3801e30342a086070c0a037202cc3f30c0e18141d080dc8077009c007821f00b203241d7802700ea00ec051805d0d221a3402983f30c0e18147908df1074203842e28c29198e150406ec44b01b903862a883af019b01fc2c640778aee01da02cc0c9075e009c03a803b01460174348868d1dd6014c1f98c251986150402c80cd01c2171476a8ce681c3181c3028b05022203047178c68819b0ebc2a88df10b16171467340c980a6009c00780b3043e03840668415019103861e583cf16a903365a383d719850326325800f0c9a09ac303860500fe38fc0664053804e003c303860500a602cc112821f00ea041c2f1811f061a0322066c0950b55032630386050376) (ReplayFast.packedGroup 6 0x15c652400780de019c002881f00d2003c001855900de019c03484f9000d003e34f8e2f0416083c04c82610f9d001e34f8dd91aa600c40bf8d8702b2033a002c00100de019c00280df00e601a400340058026003c00d806f00ce01a40398005003a001c021851b029e13e467c875b1b09007603780670002010c28680c7157e01940098059098a377a007c01b00e601bc0028061001e007402085f1170a01bc034804f089e01bc03480670095007603480610f220682007c06f0a36002c288800500e601a400e8161009e19a4029800e803b01bc28d800500e601a4377804e800b01bc03480671a7a001200dc06f00e6019c03480a4800b01bc033806900e60184009803500d6028c00e83a9000a020c005400580de019c034806b003a01cc03080a307520e0c00d8215041e004c34f80010a36076401c8341000a1a046cc8d511b7e09243eb4035802601bc03380690d3e01cc00080870a1a146c0ec806b17560c9c00e83a500e601bc0338d731b9a377c01a8dd8810f002c009806f00ce01a434f8073083a19a4041cdd7013e3762021c06f00e6019c03480610146010a040cde31a7a33f203fc073001101be037800880fb0184004400d81a2003203dc171001901e674e800c800b00140ea40779fc6003203acfe5001901ce5f0800c80df18ec006406989620032033c4b50019018e253800c80c31974006405f8c42003202ec61f00190066002801880b700144014049800a2012020c635001900fe024800c807b003401f852080770c44006402f80ba1eea016cb730019004e002832c8017003402f800d002600ec0054013800a21c2005c02f1bfa002c0318dee80170034016800b005e00040098d010d3e0eac5de8649034e063a009c02f002637f2016c00d005e19c2005c005005a3624005800d005a00bc81b402d800a00340178dfd035e19745f086370c3e0eac6f78093005a340469e8de6805f00140068061005e06bc5f080670756005c6f7402f807a00346f3806100b600bc6f78d010d3e2dbc00e8c77074a188431a403d80c200f46b685b71a0200ac2db8d01029e06040618d55081e05840204067801a2f840524061801a00245f0865d00c2208c051826880c300340048be101a2005c6e78b671bdd00f60068061193e000406f80670c3e18d432e84bb08ee00f46f3802f1a0231dc03e806a807b2afc66780bb0079019e03080011dda0e9a030cdef090e01b2020c041001d017e36f800880bb002402b800d1bd2209a02bc00d1bd200043f1800d00ba017c4118fe500ae207a02fc08f00190176002800d009a006402e804500be1fa440e806f039e2b1c050874e80bf00043f1405d80021f8c002804d104600643f48057103e01747f5882080bb1f3c1a180711039015e0028019016a1fd2026c05700190016004800d01560012021c06d200e010a025c04b109202e4428404b805203ea023c01f02861b4a021ccfd002301b400840378f96073c3f74025907a215427180ac802301dc6f7400d801a004419080370b82010c0048665004a0a7403485bb05ba2492021c09d002200dc004805d004a28c40144037801200dc02e8010806f0044046804a80230034000807300fe011c0218687006e0224193859f03ba020414c809d001216ec02681c9002207c2026c75d0a1200a201bc687000201cc02380ed011200dc02180730012438c04e821b14a2017a01bc687009a2e342bb8769013a3a0479f81c91a3a00da023c07f00f201fc043807f012201d43438299055608d403d89ad207a08b40e480970e1e027435e859b1f0a011a021c0c500fe01cc02581350032020c30b8043064e1a1c030806703222d8a021c0ed00861a1a03fc019000200340398089046a03b40398243008a02740e780951da1014e029807f03ad01b603680e71a01029e04f807f19f90176186802480b31f8c4eb87f4808f316c0264041815237d2012c21b000b011c1878001000a06ac190802513921abc0fd8059008100165a284a7008e3ef41878001000a037c003c0071ad2401c6b5806d1a7a33b2003c05b075635aa002c0a7000a06b410d8fbd103e01740574005800a02ac00387f4815f00dc4114007800a02ac332830f038a3ef4003813b0fd1001e3e78827103e001c4104005800a003202ec0c7008e017410d40ab896a2d12002c0c7208619940d580ab0a4e0c840b980050816370a002c0c7208619940d580ab0a4e105c00240ab818e06ac190818702e502a66ff84c91af9029625f865d014712fc13d86348143168413c8ba8813f0ec40594093878202ca03fc3c9016501de1ea80b280db0f0c0594063877e02ca02dc3b5016500be1e780b2805b0ecc059401387ae02ca007c4d1001d00461018076801b1a1c0068073026a004c02585a50012070c31e8011005e031404e806300da07843b6879d200a19541fc86150f6e024a009c00909d2004634380ed001a027406290e300e500360e1859b00120044025800d1eb614cc009802d01a5003600481c3001a112c02d8d1d03ca048a006c00d0165018603f8060813b01fc54a409780fe3fc204ac07f0501024e03f8a70812301fc514408980fe2512041c07f130501ee03f890880f301fc58e407580fe27aa039c07f137d01b603f88aa80d301fc148806080cb404c007405d80d212cc095405b89de131c252817b0a45)) (q (ReplayFast.packedGroup 4 0x1f3a007c003039e003c4d68820801f000c3fa400d80062072005c0030fc5001e02280058006001c00c800900c2208c00282650fbe09fc02687f310b643543fa40058002001c00c8009005a208c005800d0fc600bc3fa87cf04fe015432b84c5000900363e8800d009a1faa006cfeb105d002e003800900c20992003c009104600bc00087e3001a001c426800b0fea1f7c13f81cf0396216a006c05b0aee012403a802880170184193859f00e2021403b4007805e00043f1803300021f8c0178823000e1fd4026803700461f2a003c03300163da4003400b80a201d42258069007a1f5a003c7d51fd6211a002c4dd00ca034a001c03b000601ec004400380de001c04d808b00d2000c006800b004a00140c4818b1bbd002e001806f000e001404d808b020a008400f800d040a0eb42df8680800f01bc0088003001a0114002806f000201e402f800b020a011c1468e1e800700140378003090202dc0458063001e114c003400380de000c008c0670011000e03e8005020a008400f817d0312407c007804100ba08142de83ad0006378467c8d671bb2361421a82770056009a007c07f00de001401f800b82260052003c06d0016029c0088080800b002400d807300de01a41d5806f00ce0014413807300d213e4003801719fa3764015817f1b0e) (ReplayFast.packedGroup 0 0x2001c005800d00120014001800f09d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30158 : (runProg 6 (evenMask 217) (s30158,get4 s30158 0) p30158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h42 h46 h52 h64 h79 h84 h93 h102 h106 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s30158 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4830 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R (R Z5611 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z6340,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z7762 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u102 Z293 102),Z4964,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1198,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1198,Z1198⟩,⟨Z2224,Z6510,Z2224,Z2224⟩,Z3333⟩,⟨⟨Z535,Z5305,Z535,Z535⟩,⟨(R u84 Z1431 84),(R Z5858 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2459,(R Z6843 u28 28),Z2459,Z2459⟩,Z3570⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5470 u42 42) u106 106),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u102 Z1750 102),Z6070,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2674 52),(R Z7366 u31 31),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4864 u12 12) u42 42) u106 106) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5644,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6380,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3047 121),Z7799,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5014 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5783 u42 42) u106 106) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u12 12),(R Z6554 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3384⟩,⟨⟨Z589,(R (R Z5342 u42 42) u106 106),Z589,Z589⟩,⟨(R u126 Z1542 126),Z5956,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2501 u110 110),Z6884,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3632⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1799,Z6138,Z1799,Z1799⟩,⟨Z2825,(R Z7578 u28 28),Z2825,Z2825⟩,(R (R Z4083 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4886 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5675,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2052 u38 38),Z6428,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5806 u127 127),Z1338,Z1338⟩,⟨(R Z2294 u106 106),Z6610,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3445⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5378 u42 42) u106 106) u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1641,(R Z5992 u28 28),Z1641,Z1641⟩,⟨(R u52 Z2576 52),(R Z6949 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z6216,Z1827,Z1827⟩,⟨Z2878,(R Z7648 u28 28),Z2878,Z2878⟩,(R Z4746 u12 12)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4925,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1123,(R Z5706 u127 127),Z1123,Z1123⟩,⟨(R u121 Z2126 121),Z6466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z490 u106 106),(R (R Z5275 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1388,(R (R Z5834 u117 117) u127 127),Z1388,Z1388⟩,⟨Z2404,Z6680,Z2404,Z2404⟩,Z3519⟩,⟨⟨Z680,Z5415,Z680,Z680⟩,⟨(R u65 Z1694 65),Z6032,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z7097 u28 28),Z2655,Z2655⟩,Z3799⟩,⟨⟨(R u84 Z901 84),(R Z5578 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1851,Z6284,Z1851,Z1851⟩,⟨(R u57 Z2945 57),(R (R Z7740 u28 28) u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4787 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4835 u12 12),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z998 84),(R (R Z5615 u42 42) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1953 102),Z6354,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7769 u31 31),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4972 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1208 u20 20),(R (R Z5771 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2237,Z6518,Z2237,Z2237⟩,Z3351⟩,⟨⟨Z574,Z5310,Z574,Z574⟩,⟨(R u84 Z1435 84),(R Z5862 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2467 46),(R Z6848 u31 31),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3589⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5480 u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1762 u106 106),Z6082,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2683 52),(R Z7448 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4868 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z5650,Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z6398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z7831,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5018 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u93 93),(R (R (R Z5787 u42 42) u106 106) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2275,(R Z6568 u28 28),Z2275,Z2275⟩,Z3390⟩,⟨⟨Z593,Z5354,Z593,Z593⟩,⟨(R Z1547 u93 93),Z5968,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2506 u110 110),Z6888,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3642⟩,⟨⟨Z797,(R (R Z5517 u93 93) u117 117),Z797,Z797⟩,⟨(R Z1815 u67 67),Z6172,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2830,(R Z7591 u28 28),Z2830,Z2830⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4891 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5693,Z1082,Z1082⟩,⟨(R Z2056 u38 38),Z6438,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z461 u12 12),Z5239,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1355,(R Z5816 u127 127),Z1355,Z1355⟩,⟨Z2310,Z6628,Z2310,Z2310⟩,Z3470⟩,⟨⟨Z632,Z5382,Z632,Z632⟩,⟨Z1655,Z6002,Z1655,Z1655⟩,⟨(R Z2608 u116 116),(R Z6973 u31 31),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3725⟩,⟨⟨Z864,(R Z5564 u93 93),Z864,Z864⟩,⟨Z1831,Z6240,Z1831,Z1831⟩,⟨(R u52 Z2897 52),(R Z7659 u31 31),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R (R Z4750 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4932,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1127,(R (R Z5755 u42 42) u106 106),Z1127,Z1127⟩,⟨Z2190,Z6478,Z2190,Z2190⟩,Z3317⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5284 u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1392,Z5841,Z1392,Z1392⟩,⟨Z2418,Z6708,Z2418,Z2418⟩,Z3528⟩,⟨⟨Z686,(R Z5425 u93 93),Z686,Z686⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z7129 u28 28),Z2659,Z2659⟩,Z3805⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1859,Z6298,Z1859,Z1859⟩,⟨(R u121 Z2951 121),(R Z7744 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4803 u12 12) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4842 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),(R Z5628 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1960 102),(R Z6362 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3022 57),(R Z7778 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4982,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1226 84),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2241,(R (R Z6536 u28 28) u31 31),Z2241,Z2241⟩,Z3357⟩,⟨⟨Z580,Z5320,Z580,Z580⟩,⟨(R u84 Z1440 84),Z5866,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2487,(R Z6853 u31 31),Z2487,Z2487⟩,Z3596⟩,⟨⟨Z758,(R Z5493 u127 127),Z758,Z758⟩,⟨Z1773,Z6108,Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7502 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4876 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5665 u42 42) u106 106),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z6410 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),Z5042,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5792 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2285,(R Z6580 u31 31),Z2285,Z2285⟩,Z3422⟩,⟨⟨Z597,Z5358,Z597,Z597⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5976,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R u57 Z2518 57),(R Z6892 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨Z811,(R (R (R Z5542 u42 42) u93 93) u106 106),Z811,Z811⟩,⟨Z1819,Z6188,Z1819,Z1819⟩,⟨Z2840,(R Z7596 u28 28),Z2840,Z2840⟩,(R (R Z4577 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4895 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5698 u117 117),Z1103,Z1103⟩,⟨Z2073,Z6450,Z2073,Z2073⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨Z472,(R (R Z5248 u42 42) u106 106),Z472,Z472⟩,⟨(R Z1365 u28 28),Z5821,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u110 110),Z6638,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3489⟩,⟨⟨Z653,(R Z5396 u127 127),Z653,Z653⟩,⟨Z1659,Z6010,Z1659,Z1659⟩,⟨Z2613,(R (R Z6992 u28 28) u31 31),Z2613,Z2613⟩,Z3752⟩,⟨⟨Z884,(R Z5569 u93 93),Z884,Z884⟩,⟨(R u52 Z1835 52),(R Z6256 u28 28),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2914,(R Z7696 u28 28),Z2914,Z2914⟩,(R Z4775 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4940,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5759 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z6494 u28 28),Z2198,Z2198⟩,Z3321⟩,⟨⟨(R u79 Z520 79),Z5295,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1423,(R Z5846 u127 127),Z1423,Z1423⟩,⟨(R u79 Z2431 79),(R Z6769 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3546⟩,⟨⟨(R Z700 u110 110),(R Z5439 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨(R Z2663 u116 116),(R Z7217 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3824⟩,⟨⟨Z917,Z5589,Z917,Z917⟩,⟨(R Z1867 u116 116),(R Z6310 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2955 121),(R Z7750 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4809 u12 12) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4860 u12 12) u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),Z5640,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1969 102),Z6370,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3032 57),(R Z7787 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4993,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R Z6546 u28 28),Z2250,Z2250⟩,Z3375⟩,⟨⟨Z584,(R (R (R Z5330 u42 42) u93 93) u106 106),Z584,Z584⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5870 u117 117) u127 127),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2497,Z6859,Z2497,Z2497⟩,Z3616⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5501,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1790,(R Z6130 u28 28),Z1790,Z1790⟩,⟨(R u126 Z2813 126),(R (R Z7522 u28 28) u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4882 u12 12) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5669 u42 42) u106 106),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,(R Z3121 u116 116)⟩,⟨⟨(R u65 Z418 65),(R Z5056 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5796,Z1328,Z1328⟩,⟨(R Z2289 u106 106),(R Z6600 u31 31),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3428⟩,⟨⟨Z606,(R (R Z5374 u42 42) u106 106),Z606,Z606⟩,⟨Z1634,Z5984,Z1634,Z1634⟩,⟨(R u121 Z2547 121),Z6896,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R Z6200 u31 31),Z1823,Z1823⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z7627,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4653⟩⟩,⟨⟨⟨Z141,(R (R Z4899 u12 12) u117 117),Z141,Z141⟩,⟨Z1114,(R Z5702 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z6458 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨Z483,(R (R Z5271 u42 42) u106 106),Z483,Z483⟩,⟨Z1374,Z5829,Z1374,Z1374⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6654,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3503⟩,⟨⟨Z663,(R Z5407 u127 127),Z663,Z663⟩,⟨(R u1 Z1677 1),Z6020,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2623 52),(R Z7005 u31 31),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3757⟩,⟨⟨(R u84 Z892 84),(R Z5574 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1845,Z6268,Z1845,Z1845⟩,⟨(R Z2929 u116 116),(R (R Z7734 u28 28) u31 31),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R Z4780 u12 12) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4950,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1182,(R (R Z5763 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2220,Z6502,Z2220,Z2220⟩,Z3325⟩,⟨⟨(R u79 Z526 79),Z5300,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1427,Z5854,Z1427,Z1427⟩,⟨Z2454,(R (R Z6839 u28 28) u31 31),Z2454,Z2454⟩,Z3563⟩,⟨⟨(R Z704 u110 110),(R (R Z5466 u42 42) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z6062 u28 28),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u52 Z2668 52),(R Z7322 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3833⟩,⟨⟨(R Z942 u20 20),(R Z5597 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,Z6320,Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z7756 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4822 u12 12) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4832 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R (R Z5612 u42 42) u106 106),Z958,Z958⟩,⟨(R u102 Z1902 102),Z6348,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2964 121),(R Z7763 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4965 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1203 u20 20),(R (R Z5768 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,Z3335⟩,⟨⟨(R u79 Z538 79),(R Z5307 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1432,(R (R Z5859 u117 117) u127 127),Z1432,Z1432⟩,⟨Z2461,(R Z6844 u28 28),Z2461,Z2461⟩,Z3572⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5471 u42 42) u106 106),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u102 Z1751 102),Z6074,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2677 52),(R Z7413 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4865 u12 12) u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5645,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6382,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z3048 121),Z7808,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5015 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6556 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3385⟩,⟨⟨Z590,Z5346,Z590,Z590⟩,⟨(R u126 Z1544 126),Z5958,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2502 u110 110),Z6885,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3633⟩,⟨⟨(R u79 Z791 79),(R Z5513 u93 93),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1805,Z6148,Z1805,Z1805⟩,⟨Z2826,(R (R Z7588 u28 28) u31 31),Z2826,Z2826⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4888 u12 12) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5683 u117 117),Z1076,Z1076⟩,⟨(R Z2053 u38 38),Z6430,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z428 65),(R Z5227 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z5809,Z1339,Z1339⟩,⟨Z2295,Z6614,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R Z625 u15 15),(R (R Z5379 u42 42) u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1649,(R Z5994 u31 31),Z1649,Z1649⟩,⟨(R (R Z2585 u54 54) u58 58),Z6955,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R Z5552 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1828 52),Z6224,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2884 52),(R Z7649 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4747 u12 12) u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4927 u42 42) u106 106),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1124,(R Z5707 u127 127),Z1124,Z1124⟩,⟨(R u121 Z2128 121),Z6468,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z491 u106 106),(R (R (R Z5276 u42 42) u106 106) u127 127),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1389,(R Z5836 u127 127),Z1389,Z1389⟩,⟨Z2407,Z6686,Z2407,Z2407⟩,Z3521⟩,⟨⟨Z681,(R Z5417 u127 127),Z681,Z681⟩,⟨(R u65 Z1695 65),Z6036,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,(R Z7109 u31 31),Z2656,Z2656⟩,Z3800⟩,⟨⟨(R u84 Z902 84),(R Z5579 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1853,Z6292,Z1853,Z1853⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7741 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4789 u12 12) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4837 u12 12) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1954 102),Z6356,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3019 57),(R Z7771 u31 31),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4977 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1219 84),(R (R Z5772 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2238,Z6524,Z2238,Z2238⟩,Z3352⟩,⟨⟨Z576,(R Z5312 u127 127),Z576,Z576⟩,⟨Z1436,(R Z5863 u117 117),Z1436,Z1436⟩,⟨Z2472,(R Z6849 u31 31),Z2472,Z2472⟩,Z3591⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5486,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7452 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4869 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z5651 u127 127),Z1027,Z1027⟩,⟨(R u7 Z1987 7),Z6400,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3069 u127 127),Z7837,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5019 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1288,Z1288⟩,⟨Z2276,(R Z6570 u31 31),Z2276,Z2276⟩,Z3412⟩,⟨⟨Z594,Z5355,Z594,Z594⟩,⟨(R u79 Z1585 79),Z5970,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2507,Z6889,Z2507,Z2507⟩,Z3644⟩,⟨⟨Z800,(R (R (R Z5522 u42 42) u93 93) u106 106),Z800,Z800⟩,⟨(R (R Z1816 u67 67) u103 103),Z6176,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2831,(R Z7592 u28 28),Z2831,Z2831⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4892 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5694 u117 117),Z1088,Z1088⟩,⟨(R u102 Z2067 102),Z6440,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z5241,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1361,Z5817,Z1361,Z1361⟩,⟨Z2336,Z6632,Z2336,Z2336⟩,Z3471⟩,⟨⟨(R u79 Z638 79),Z5384,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1656,Z6004,Z1656,Z1656⟩,⟨(R Z2610 u116 116),Z6978,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3726⟩,⟨⟨Z873,(R (R Z5565 u93 93) u127 127),Z873,Z873⟩,⟨(R u52 Z1832 52),Z6244,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7682,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4769 u12 12)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4934,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1128,(R (R Z5756 u42 42) u106 106),Z1128,Z1128⟩,⟨Z2193,Z6484,Z2193,Z2193⟩,Z3318⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5286,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1393,(R Z5842 u127 127),Z1393,Z1393⟩,⟨(R Z2423 u15 15),Z6713,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3530⟩,⟨⟨Z689,(R (R Z5427 u93 93) u117 117),Z689,Z689⟩,⟨(R u65 Z1703 65),Z6048,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z7130 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3806⟩,⟨⟨(R u84 Z906 84),(R Z5584 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1862,Z6300,Z1862,Z1862⟩,⟨(R u121 Z2952 121),(R Z7745 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4804 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4843 u12 12),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1007 84),Z5633,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1962 102),(R Z6364 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z3029 57),(R Z7779 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z313 7),Z4989,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5776 u42 42) u106 106),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2242,(R Z6538 u28 28),Z2242,Z2242⟩,Z3359⟩,⟨⟨Z581,Z5321,Z581,Z581⟩,⟨Z1443,(R Z5867 u127 127),Z1443,Z1443⟩,⟨Z2488,(R Z6855 u31 31),Z2488,Z2488⟩,Z3613⟩,⟨⟨Z774,(R Z5495 u117 117),Z774,Z774⟩,⟨Z1787,Z6110,Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z7508,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4877 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z5666 u42 42) u106 106),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z6412 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u1 Z398 1),Z5045,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z5793,Z1317,Z1317⟩,⟨Z2286,(R Z6584 u31 31),Z2286,Z2286⟩,Z3424⟩,⟨⟨Z598,Z5360,Z598,Z598⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5978,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z6192,Z1820,Z1820⟩,⟨Z2848,(R Z7598 u31 31),Z2848,Z2848⟩,(R (R Z4579 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4896 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5699,Z1105,Z1105⟩,⟨(R (R Z2081 u72 72) u103 103),Z6452,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z477,(R (R Z5268 u42 42) u106 106),Z477,Z477⟩,⟨Z1370,Z5826,Z1370,Z1370⟩,⟨(R Z2346 u110 110),Z6644,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3498⟩,⟨⟨Z654,Z5401,Z654,Z654⟩,⟨(R u1 Z1663 1),Z6012,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2617 52),(R Z6994 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3753⟩,⟨⟨(R Z885 u20 20),(R Z5570 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1836,(R Z6260 u31 31),Z1836,Z1836⟩,⟨(R Z2925 u116 116),(R Z7701 u31 31),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4776 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4942 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,(R Z6496 u28 28),Z2202,Z2202⟩,Z3322⟩,⟨⟨Z522,(R Z5297 u127 127),Z522,Z522⟩,⟨Z1424,(R Z5847 u117 117),Z1424,Z1424⟩,⟨(R u79 Z2434 79),Z6788,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3547⟩,⟨⟨(R Z701 u110 110),(R (R Z5444 u42 42) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6056,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2664 u116 116),(R (R Z7248 u28 28) u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3825⟩,⟨⟨(R Z938 u20 20),Z5590,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u116 116),(R Z6312 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4812 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4861 u12 12) u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z5641,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6372,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z3033 57),(R Z7791 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5001 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5780 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z6548 u28 28),Z2259,Z2259⟩,Z3376⟩,⟨⟨Z585,(R Z5333 u93 93),Z585,Z585⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5871 u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2498,Z6864,Z2498,Z2498⟩,Z3617⟩,⟨⟨(R u79 Z785 79),(R Z5502 u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1791,(R Z6132 u28 28),Z1791,Z1791⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7535 u31 31),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4883 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5670 u42 42) u106 106),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2035,Z6420,Z2035,Z2035⟩,(R Z3123 u116 116)⟩,⟨⟨(R u65 Z421 65),(R (R Z5198 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z5797,Z1331,Z1331⟩,⟨(R Z2290 u106 106),Z6602,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3430⟩,⟨⟨Z609,(R (R Z5375 u42 42) u106 106),Z609,Z609⟩,⟨Z1637,Z5986,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6897,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3666⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1824 52),Z6204,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z7633 u28 28),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R (R (R Z4741 u12 12) u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4900 u12 12) u117 117) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1116,(R Z5703 u117 117),Z1116,Z1116⟩,⟨(R u121 Z2121 121),(R Z6460 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3301 126)⟩,⟨⟨Z487,(R (R Z5272 u42 42) u106 106),Z487,Z487⟩,⟨Z1377,Z5830,Z1377,Z1377⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6664,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3505⟩,⟨⟨(R u46 Z665 46),Z5409,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1678 1),Z6026,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,(R Z7008 u31 31),Z2632,Z2632⟩,Z3780⟩,⟨⟨(R u84 Z894 84),(R Z5575 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1846,Z6272,Z1846,Z1846⟩,⟨(R Z2930 u116 116),(R (R Z7736 u28 28) u31 31),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4781 u12 12)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4951 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1184,(R (R (R Z5764 u42 42) u106 106) u117 117),Z1184,Z1184⟩,⟨Z2221,Z6504,Z2221,Z2221⟩,Z3326⟩,⟨⟨Z529,Z5301,Z529,Z529⟩,⟨(R u84 Z1428 84),Z5855,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2455 46),(R Z6840 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3564⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5467 u42 42) u106 106),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u102 Z1739 102),(R Z6064 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2669 52),(R Z7354 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3835⟩,⟨⟨Z943,(R (R Z5608 u42 42) u106 106),Z943,Z943⟩,⟨(R Z1893 u38 38),Z6324,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2960 121),(R Z7758 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4824 u12 12) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4833 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5613 u42 42) u106 106) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6350,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7765 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4966 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),(R (R Z5769 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,Z3339⟩,⟨⟨(R Z543 u67 67),(R Z5308 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1433,Z5860,Z1433,Z1433⟩,⟨Z2463,(R Z6845 u28 28),Z2463,Z2463⟩,Z3575⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1754,Z6076,Z1754,Z1754⟩,⟨(R u52 Z2678 52),(R (R Z7444 u28 28) u31 31),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4866 u12 12) u42 42) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5647 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6386,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z7823,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5016 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2273,(R Z6560 u28 28),Z2273,Z2273⟩,Z3386⟩,⟨⟨Z591,(R Z5348 u117 117),Z591,Z591⟩,⟨(R u126 Z1545 126),Z5962,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2503 u110 110),Z6886,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3635⟩,⟨⟨(R u79 Z794 79),(R Z5515 u93 93),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6160,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2827,(R Z7589 u28 28),Z2827,Z2827⟩,Z4289⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4889 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5684,Z1077,Z1077⟩,⟨(R Z2054 u38 38),Z6432,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u126 Z3200 126)⟩,⟨⟨Z436,(R (R Z5231 u93 93) u117 117),Z436,Z436⟩,⟨Z1340,(R Z5810 u127 127),Z1340,Z1340⟩,⟨(R u46 Z2299 46),Z6620,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3449⟩,⟨⟨(R u79 Z626 79),(R (R Z5380 u42 42) u106 106),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1653,(R Z5996 u31 31),Z1653,Z1653⟩,⟨Z2596,(R Z6961 u28 28),Z2596,Z2596⟩,Z3692⟩,⟨⟨(R u65 Z856 65),(R Z5561 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6232,Z1829,Z1829⟩,⟨(R u52 Z2885 52),(R Z7651 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4748 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4928,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1125,(R (R Z5753 u42 42) u106 106),Z1125,Z1125⟩,⟨(R Z2131 u106 106),Z6472,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z492 u106 106),Z5277,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1390,(R Z5837 u127 127),Z1390,Z1390⟩,⟨Z2413,Z6688,Z2413,Z2413⟩,Z3522⟩,⟨⟨Z683,(R (R (R Z5421 u42 42) u93 93) u106 106),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,(R Z7119 u31 31),Z2657,Z2657⟩,Z3801⟩,⟨⟨(R u84 Z903 84),(R (R Z5581 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1855,Z6294,Z1855,Z1855⟩,⟨(R u121 Z2949 121),(R Z7742 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4795 u12 12) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4839 u12 12) u42 42) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1001 84),Z5617,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1956 102),Z6358,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z3020 57),(R Z7772 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4978 u93 93) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1221 84),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2239,Z6530,Z2239,Z2239⟩,Z3353⟩,⟨⟨Z577,(R (R Z5317 u42 42) u106 106),Z577,Z577⟩,⟨(R u84 Z1437 84),(R Z5864 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2485,(R Z6851 u31 31),Z2485,Z2485⟩,Z3593⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5487 u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1770,Z6100,Z1770,Z1770⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7457 u31 31),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4871 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5663 u42 42) u106 106),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z6404,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7850,Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R (R Z5020 u42 42) u106 106) u127 127),Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5790,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2277,(R Z6572 u31 31),Z2277,Z2277⟩,Z3413⟩,⟨⟨Z595,Z5356,Z595,Z595⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5972,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨Z803,(R Z5523 u93 93),Z803,Z803⟩,⟨(R (R Z1817 u67 67) u103 103),Z6180,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2836,(R Z7593 u28 28),Z2836,Z2836⟩,Z4485⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4893 u12 12) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5695,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2068 102),Z6446,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u126 Z3206 126)⟩,⟨⟨Z467,Z5242,Z467,Z467⟩,⟨(R (R Z1363 u28 28) u31 31),Z5818,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2342 u110 110),Z6634,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3472⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5389 u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1657,Z6006,Z1657,Z1657⟩,⟨Z2611,(R Z6982 u28 28),Z2611,Z2611⟩,Z3729⟩,⟨⟨Z881,(R Z5566 u93 93),Z881,Z881⟩,⟨Z1833,Z6248,Z1833,Z1833⟩,⟨Z2912,(R (R Z7688 u28 28) u31 31),Z2912,Z2912⟩,(R Z4771 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4937,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5757 u42 42) u106 106) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z6490,Z2194,Z2194⟩,Z3319⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5288 u117 117),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1421,Z5844,Z1421,Z1421⟩,⟨(R Z2427 u15 15),(R Z6738 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3531⟩,⟨⟨Z692,(R (R Z5433 u42 42) u106 106),Z692,Z692⟩,⟨(R u65 Z1704 65),Z6050,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z7132 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3809⟩,⟨⟨Z910,(R (R Z5586 u93 93) u127 127),Z910,Z910⟩,⟨(R Z1865 u116 116),Z6304,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2953 121),(R Z7747 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4805 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4848 u12 12) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),(R Z5637 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1963 102),(R Z6366 u31 31),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3030 57),(R Z7781 u31 31),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4990 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R Z5777 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2247,(R Z6542 u28 28),Z2247,Z2247⟩,Z3372⟩,⟨⟨Z582,(R Z5323 u117 117),Z582,Z582⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5868 u127 127),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2489,Z6856,Z2489,Z2489⟩,Z3614⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5496,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1788,Z6116,Z1788,Z1788⟩,⟨(R u126 Z2809 126),(R Z7512 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4879 u12 12) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z5667 u42 42) u106 106),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z6414 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u1 Z402 1),Z5048,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1320,Z5794,Z1320,Z1320⟩,⟨Z2287,(R Z6588 u31 31),Z2287,Z2287⟩,Z3425⟩,⟨⟨Z599,(R Z5362 u127 127),Z599,Z599⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5980,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2541 121),Z6894,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1821 52),(R Z6194 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7601 u31 31),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4583 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4897 u12 12) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5700,Z1108,Z1108⟩,⟨Z2083,(R Z6454 u28 28),Z2083,Z2083⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨Z478,(R (R Z5269 u42 42) u106 106),Z478,Z478⟩,⟨Z1372,(R Z5827 u127 127),Z1372,Z1372⟩,⟨Z2347,Z6650,Z2347,Z2347⟩,Z3500⟩,⟨⟨(R u46 Z656 46),(R Z5402 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1666 1),Z6014,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2619 52),(R Z6996 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3754⟩,⟨⟨(R Z887 u20 20),(R (R Z5571 u93 93) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1837 52),Z6262,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2926 u116 116),Z7727,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4778 u12 12)⟩⟩,⟨⟨⟨Z247,Z4945,Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5761 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z6498 u31 31),Z2207,Z2207⟩,Z3323⟩,⟨⟨Z523,Z5298,Z523,Z523⟩,⟨(R u84 Z1425 84),(R Z5851 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u79 Z2440 79),Z6801,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3548⟩,⟨⟨(R Z702 u110 110),(R Z5453 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1735 u38 38),Z6058,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,(R Z7253 u28 28),Z2665,Z2665⟩,Z3829⟩,⟨⟨(R Z940 u20 20),Z5591,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1869 u116 116),(R Z6316 u31 31),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2957 121),(R Z7754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R (R Z4816 u12 12) u42 42) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4862 u12 12) u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5642 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6374,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3034 57),(R Z7793 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5012 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R (R Z5781 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6550 u28 28),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3380⟩,⟨⟨Z587,(R Z5334 u93 93),Z587,Z587⟩,⟨(R u126 Z1539 126),(R Z5872 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2499,Z6865,Z2499,Z2499⟩,Z3619⟩,⟨⟨(R u79 Z787 79),Z5506,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1793,(R Z6134 u31 31),Z1793,Z1793⟩,⟨(R u126 Z2816 126),(R Z7538 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4884 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R Z5671 u42 42) u106 106) u127 127),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2036,Z6422,Z2036,Z2036⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5212 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z5799,Z1336,Z1336⟩,⟨(R Z2291 u106 106),Z6604,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3441⟩,⟨⟨Z618,(R (R Z5376 u42 42) u106 106),Z618,Z618⟩,⟨Z1638,Z5988,Z1638,Z1638⟩,⟨(R Z2556 u117 117),Z6898,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3668⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z6208,Z1825,Z1825⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7639,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4743 u12 12)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4901 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1119,(R (R Z5704 u117 117) u127 127),Z1119,Z1119⟩,⟨(R u121 Z2123 121),Z6462,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z488 u106 106),(R (R (R Z5273 u42 42) u106 106) u117 117),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1384,(R Z5831 u127 127),Z1384,Z1384⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,Z3506⟩,⟨⟨(R u46 Z670 46),(R Z5411 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1689 65),Z6028,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z7044 u31 31),Z2651,Z2651⟩,Z3783⟩,⟨⟨Z897,(R (R Z5576 u93 93) u127 127),Z897,Z897⟩,⟨Z1848,Z6276,Z1848,Z1848⟩,⟨(R u57 Z2939 57),(R (R Z7737 u28 28) u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4782 u12 12)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4952 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1196,(R (R Z5765 u42 42) u106 106),Z1196,Z1196⟩,⟨Z2222,Z6506,Z2222,Z2222⟩,Z3328⟩,⟨⟨(R u79 Z531 79),(R Z5302 u127 127),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u84 Z1429 84),(R Z5856 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2456 46),(R Z6841 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3566⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5468 u42 42) u106 106),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1741,(R Z6066 u31 31),Z1741,Z1741⟩,⟨(R u52 Z2671 52),(R Z7357 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3837⟩,⟨⟨(R u84 Z945 84),(R (R Z5609 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1894 u38 38),Z6328,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2961 121),(R Z7759 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4826 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4834 u12 12) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R (R Z5614 u42 42) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1951 102),Z6352,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5770 u42 42) u106 106) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2236,Z6516,Z2236,Z2236⟩,Z3341⟩,⟨⟨Z573,(R (R Z5309 u117 117) u127 127),Z573,Z573⟩,⟨(R u84 Z1434 84),(R Z5861 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2465 46),(R Z6847 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3579⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5479,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u102 Z1757 102),Z6080,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2680 52),(R Z7446 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3860⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4867 u12 12) u42 42) u106 106) u127 127),Z35,Z35⟩,⟨Z1023,(R (R Z5649 u117 117) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6392,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z7827,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R Z5786 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,(R Z6566 u28 28),Z2274,Z2274⟩,Z3388⟩,⟨⟨Z592,(R (R Z5353 u42 42) u106 106),Z592,Z592⟩,⟨(R u126 Z1546 126),Z5964,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u110 110),Z6887,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3641⟩,⟨⟨Z796,(R Z5516 u93 93),Z796,Z796⟩,⟨(R (R Z1814 u67 67) u103 103),Z6168,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2829,(R Z7590 u28 28),Z2829,Z2829⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4890 u12 12) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5690,Z1079,Z1079⟩,⟨Z2055,Z6434,Z2055,Z2055⟩,(R u126 Z3201 126)⟩,⟨⟨Z440,(R (R Z5237 u42 42) u106 106),Z440,Z440⟩,⟨Z1341,(R Z5815 u127 127),Z1341,Z1341⟩,⟨(R u46 Z2304 46),Z6626,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3469⟩,⟨⟨(R u79 Z629 79),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1654,Z5998,Z1654,Z1654⟩,⟨(R Z2607 u116 116),(R Z6972 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3696⟩,⟨⟨Z859,(R (R Z5562 u93 93) u117 117),Z859,Z859⟩,⟨(R u52 Z1830 52),Z6236,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2888,(R Z7656 u31 31),Z2888,Z2888⟩,(R Z4749 u12 12)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4929,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1126,(R (R Z5754 u42 42) u106 106),Z1126,Z1126⟩,⟨Z2189,Z6476,Z2189,Z2189⟩,(R Z3315 u127 127)⟩,⟨⟨Z493,Z5278,Z493,Z493⟩,⟨Z1391,(R Z5839 u117 117),Z1391,Z1391⟩,⟨Z2415,Z6698,Z2415,Z2415⟩,Z3527⟩,⟨⟨Z684,(R Z5423 u93 93),Z684,Z684⟩,⟨(R u65 Z1700 65),Z6044,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R (R Z7128 u28 28) u31 31),Z2658,Z2658⟩,Z3803⟩,⟨⟨(R u84 Z904 84),(R (R Z5582 u93 93) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,Z6296,Z1857,Z1857⟩,⟨(R u121 Z2950 121),(R Z7743 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4801 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4840 u12 12),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1002 84),Z5627,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1957 102),Z6360,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3021 57),(R Z7777 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4981 u42 42) u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1223,(R (R Z5774 u42 42) u106 106),Z1223,Z1223⟩,⟨Z2240,Z6532,Z2240,Z2240⟩,Z3355⟩,⟨⟨Z578,Z5319,Z578,Z578⟩,⟨(R u84 Z1438 84),(R (R Z5865 u117 117) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2486,(R Z6852 u31 31),Z2486,Z2486⟩,Z3594⟩,⟨⟨(R u79 Z754 79),Z5491,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1771,Z6104,Z1771,Z1771⟩,⟨Z2735,(R Z7491 u28 28),Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4872 u12 12) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5664 u42 42) u106 106),Z1038,Z1038⟩,⟨(R u7 Z1992 7),Z6408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u52 Z3079 52)⟩,⟨⟨(R u1 Z389 1),Z5034,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5791,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2278,(R Z6576 u31 31),Z2278,Z2278⟩,Z3415⟩,⟨⟨Z596,Z5357,Z596,Z596⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z6891 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R Z810 u72 72),(R Z5524 u93 93),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨Z2839,(R Z7594 u28 28),Z2839,Z2839⟩,(R (R Z4571 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4894 u12 12) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5696,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2070 102),Z6448,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u126 Z3208 126)⟩,⟨⟨Z469,(R Z5243 u117 117),Z469,Z469⟩,⟨(R (R Z1364 u28 28) u31 31),Z5820,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2344 u110 110),Z6636,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3475⟩,⟨⟨Z652,Z5395,Z652,Z652⟩,⟨Z1658,Z6008,Z1658,Z1658⟩,⟨(R Z2612 u116 116),Z6988,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3732⟩,⟨⟨Z882,(R Z5567 u93 93),Z882,Z882⟩,⟨(R u52 Z1834 52),Z6252,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2913,(R Z7693 u28 28),Z2913,Z2913⟩,(R (R (R Z4774 u12 12) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4939,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5758 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z6492,Z2196,Z2196⟩,Z3320⟩,⟨⟨(R Z519 u15 15),(R Z5291 u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u84 Z1422 84),Z5845,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2428,(R Z6739 u31 31),Z2428,Z2428⟩,Z3545⟩,⟨⟨Z695,Z5437,Z695,Z695⟩,⟨Z1706,Z6052,Z1706,Z1706⟩,⟨(R Z2662 u116 116),(R Z7141 u31 31),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3823⟩,⟨⟨Z915,(R (R Z5588 u42 42) u106 106),Z915,Z915⟩,⟨Z1866,Z6308,Z1866,Z1866⟩,⟨(R u121 Z2954 121),(R Z7749 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4807 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4859 u12 12) u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),(R Z5639 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1966 102),(R Z6368 u31 31),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z3031 57),(R Z7783 u31 31),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4992 u42 42) u106 106),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1239 57),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z6544 u28 28),Z2248,Z2248⟩,Z3373⟩,⟨⟨Z583,(R Z5328 u93 93),Z583,Z583⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5869 u117 117),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2490,Z6858,Z2490,Z2490⟩,Z3615⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5498 u127 127),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7518,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4880 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R (R (R Z5668 u42 42) u106 106) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z6416 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3120⟩,⟨⟨(R u65 Z415 65),(R Z5050 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5795 u127 127),Z1322,Z1322⟩,⟨Z2288,(R Z6592 u31 31),Z2288,Z2288⟩,Z3427⟩,⟨⟨Z605,(R (R Z5373 u42 42) u106 106),Z605,Z605⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5982,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6895,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R Z6196 u28 28),Z1822,Z1822⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7604 u31 31),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4898 u12 12) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R Z5701 u127 127),Z1110,Z1110⟩,⟨(R u57 Z2097 57),(R Z6456 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨Z480,(R (R Z5270 u42 42) u106 106),Z480,Z480⟩,⟨Z1373,(R Z5828 u117 117),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6652,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3501⟩,⟨⟨Z657,Z5403,Z657,Z657⟩,⟨(R u1 Z1672 1),Z6016,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2620 52),(R Z7000 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3756⟩,⟨⟨(R u84 Z891 84),(R (R Z5573 u93 93) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1838 52),Z6264,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2927 u116 116),(R (R Z7733 u28 28) u31 31),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4779 u12 12)⟩⟩,⟨⟨⟨Z268,Z4947,Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5762 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,(R Z6500 u31 31),Z2217,Z2217⟩,Z3324⟩,⟨⟨(R u79 Z525 79),(R Z5299 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1426,(R Z5852 u127 127),Z1426,Z1426⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6808 u28 28),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3550⟩,⟨⟨(R Z703 u110 110),(R (R Z5465 u42 42) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1736 u42 42),Z6060,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2667 52),(R Z7261 u31 31),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3830⟩,⟨⟨(R Z941 u20 20),Z5593,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1870 u116 116),Z6318,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2958 121),(R Z7755 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4817 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4863 u12 12) u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5643 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6376,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z3046 121),Z7798,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5013 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6552 u28 28),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3382⟩,⟨⟨Z588,(R (R Z5339 u93 93) u127 127),Z588,Z588⟩,⟨(R u126 Z1541 126),Z5954,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2500,Z6874,Z2500,Z2500⟩,Z3620⟩,⟨⟨(R u79 Z788 79),(R Z5507 u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1794,(R Z6136 u31 31),Z1794,Z1794⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7568 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R (R Z4011 u12 12) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4885 u12 12) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5672,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2047,Z6424,Z2047,Z2047⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z424 65),Z5216,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z5800,Z1337,Z1337⟩,⟨(R Z2292 u106 106),Z6606,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3443⟩,⟨⟨(R Z620 u15 15),(R (R Z5377 u42 42) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1640,(R Z5990 u28 28),Z1640,Z1640⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1826 52),Z6212,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z7643 u28 28) u31 31),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4745 u12 12)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4903 u12 12) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1121,Z5705,Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z6464,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z489 u106 106),(R (R Z5274 u42 42) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1385,(R Z5832 u117 117),Z1385,Z1385⟩,⟨Z2402,Z6674,Z2402,Z2402⟩,Z3517⟩,⟨⟨Z679,(R Z5412 u117 117),Z679,Z679⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z7059 u31 31),Z2652,Z2652⟩,Z3793⟩,⟨⟨Z899,(R (R Z5577 u93 93) u117 117),Z899,Z899⟩,⟨Z1849,Z6280,Z1849,Z1849⟩,⟨(R u57 Z2941 57),(R (R Z7738 u28 28) u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4783 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4956 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1197,(R (R Z5766 u42 42) u106 106),Z1197,Z1197⟩,⟨Z2223,Z6508,Z2223,Z2223⟩,Z3331⟩,⟨⟨(R u79 Z532 79),(R Z5303 u117 117),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1430,(R Z5857 u117 117),Z1430,Z1430⟩,⟨(R u46 Z2458 46),(R Z6842 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3568⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5469 u42 42) u106 106) u117 117),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u102 Z1744 102),(R Z6068 u31 31),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2672 52),(R Z7358 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3841⟩,⟨⟨(R u84 Z947 84),(R (R Z5610 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1895 u38 38),Z6332,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2962 121),(R Z7760 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4828 u12 12) u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30158 ok30158)
