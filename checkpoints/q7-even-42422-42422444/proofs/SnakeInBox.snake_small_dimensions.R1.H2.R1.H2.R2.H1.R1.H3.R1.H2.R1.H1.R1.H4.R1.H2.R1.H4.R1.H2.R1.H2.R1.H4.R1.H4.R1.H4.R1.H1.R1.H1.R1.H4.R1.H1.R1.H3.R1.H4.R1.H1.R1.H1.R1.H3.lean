import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s33053 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026920777309929483) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 7822230229749414133804) (lf 15235113123) (lf 15235113123)) (node (lf 14832738445) (lf 1117024657037197370) (lf 14832738445) (lf 14832738445)) (node (lf 1859763) (lf 1130511269615927332) (lf 1859763) (lf 1859763))) (node (node (lf 9740205143287027277830) (lf 1117019159478976523) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 819754093060210740) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865737) (lf 119855223881800) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 1103500669115629636) (lf 3293455) (lf 3293455))) (node (node (lf 83418980732527781374738436) (lf 918817891968155672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499289) (lf 981883683269722164) (lf 1499289) (lf 1499289)) (node (lf 7181475939) (lf 1035953265735155812) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 8560289124092278980616) (lf 3457357) (lf 3457357))) (node (node (lf 120407060603027) (lf 918820090991296540) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681115943859833552900) (lf 1026920779055136822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 1103492968776024076) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506559) (lf 7305658340891777351716) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597573) (lf 9060565050) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 94562832302124) (lf 15369412773) (lf 15369412773)) (node (lf 1966304) (lf 8855355995265201438784) (lf 1966304) (lf 1966304)) (node (lf 2023655) (lf 1103490771497566246) (lf 2023655) (lf 2023655))) (node (node (lf 95118293049477) (lf 8264843990133075312664) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1026919677798334516) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 1117024657037197384) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 1130534361642156102) (lf 3326235) (lf 3326235))) (node (node (lf 7822122132367603810436) (lf 9150539907251877609496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 32439015923739) (lf 9150666023434607001652) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474425509) (lf 1117024657439916144) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342687) (lf 7969669056758351577100) (lf 3342687) (lf 3342687))) (node (node (lf 14832345237) (lf 8855301932278463594524) (lf 14832345237) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 1080969471201902650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 137998641790996) (lf 15906676941) (lf 15906676941)) (node (lf 85765799510027) (lf 8560172046994641551398) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1409392645) (lf 1116998270033264704) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8855301941074556616748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972254741) (lf 1008911876761583680) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329968348) (lf 1103500667370799146) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 647215) (lf 6715425574329711493144) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 864790092957876276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832804045) (lf 1008922871877861460) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 1103512766159634536) (lf 3178801) (lf 3178801))) (node (node (lf 1253401) (lf 7084324429206577840156) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 7527136373262611120182) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608643271) (lf 1103486371437723656) (lf 128108608643271) (lf 128108608643271)) (node (lf 3441003) (lf 7231871355800711905300) (lf 3441003) (lf 3441003))) (node (node (lf 12819095707) (lf 918820094346887196) (lf 12819095707) (lf 12819095707)) (node (lf 12101532535098123534404) (lf 1080976068271767610) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131957436235950) (lf 137998776008726) (lf 131957436235950) (lf 131957436235950)) (node (lf 1035922479140667403) (lf 972886377069330480) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 7231862348606289805445) (lf 119856096591962) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 8412697176895033917484) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564352199) (lf 1116998269160849472) (lf 14564352199) (lf 14564352199)) (node (lf 3547567) (lf 138004279394352) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 819738703521300504) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 918833287144243252) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967070879) (lf 8412724223781565628506) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 7969741112153366380552) (lf 3162439) (lf 3162439))) (node (node (lf 14563877013) (lf 810733701947621404) (lf 14563877013) (lf 14563877013)) (node (lf 5033730115) (lf 1080963973643829302) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 1103463281961631756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506547) (lf 7305649325995941199894) (lf 3506547) (lf 3506547))) (node (node (lf 123155906789528) (lf 9150611967044938924060) (lf 123155906789528) (lf 123155906789528)) (node (lf 119860392116362) (lf 1026943867054456890) (lf 119860392116362) (lf 119860392116362)) (node (lf 811059) (lf 1130507970409906202) (lf 811059) (lf 811059)) (node (lf 954862086377865268) (lf 8191327254005001420868) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 286727) (lf 105557411708939) (lf 286727) (lf 286727)) (node (lf 10773348927599370608674) (lf 8486313016404165951532) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8707854107422429315212) (lf 954868679756546112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 1103500666968145956) (lf 2007269) (lf 2007269))) (node (node (lf 221195) (lf 9060728938) (lf 221195) (lf 221195)) (node (lf 129753983303820) (lf 8412535051706494795828) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332287234073) (lf 1080987063388209224) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162391) (lf 1103509465208782916) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670547) (lf 1035911484024619032) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688373) (lf 8486529193584326639668) (lf 16711688373) (lf 16711688373)) (node (lf 15369789603) (lf 1080989262411546724) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 6124985642184786214924) (lf 3473749) (lf 3473749))) (node (node (lf 981870491076804746) (lf 1026906483658801180) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377247941) (lf 1080963973644107830) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145189) (lf 1130525561656688652) (lf 16175145189) (lf 16175145189)) (node (lf 810731505138958360) (lf 7305766427282834440228) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 1597575) (lf 136347495383051) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1008900880973905964) (lf 125906229436549) (lf 125906229436549)) (node (lf 1745107) (lf 8486457142587358347328) (lf 1745107) (lf 1745107)) (node (lf 1693419988264484952) (lf 1130522264866586662) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 774704907278172292) (lf 8855139800492854706200) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452267) (lf 1116991671687921716) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 9150539935839179931724) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 1103509465611436106) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 9150593950447406153752) (lf 1237015) (lf 1237015)) (node (lf 483373) (lf 100060390441014) (lf 483373) (lf 483373)) (node (lf 9003056068993060733092) (lf 1130484879457419272) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473761) (lf 7231979437793722482700) (lf 3473761) (lf 3473761))) (node (node (lf 1302559) (lf 954848888547246108) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 116553870278714) (lf 15503777987) (lf 15503777987)) (node (lf 62129856929895) (lf 1130512368053829652) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035913683047514123) (lf 8781623047872106397734) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 4630683653) (lf 126453166161992) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 954857684640268332) (lf 1368201) (lf 1368201)) (node (lf 1531270608053633044) (lf 8855464081656258527296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 1130534359763107882) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302663) (lf 7822230218754297856024) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 1008905279020531764) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034767) (lf 8855464092651374805076) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 7231790284410349322248) (lf 3391797) (lf 3391797))) (node (node (lf 48929945329673) (lf 8855211860285916020764) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251522628260181950494) (lf 8412580088802280210486) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805324288199) (lf 1103490769484300296) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244399) (lf 7231979442191768993812) (lf 3244399) (lf 3244399))) (node (node (lf 14966841503) (lf 8855392004271011168284) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 1026937269984591930) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 1130512368188047382) (lf 1974385) (lf 1974385)) (node (lf 1116987274648551468) (lf 7969876249829001691198) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 319495) (lf 123154362876000) (lf 319495) (lf 319495)) (node (lf 95669055742090) (lf 9150593961442522431532) (lf 95669055742090) (lf 95669055742090)) (node (lf 14161600663) (lf 1117004865827602504) (lf 14161600663) (lf 14161600663)) (node (lf 3227913) (lf 1130511271360757822) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 981868287690752024) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 8265096207105371308084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818520) (lf 1035947768177016922) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293511) (lf 8560145008904202862600) (lf 3293511) (lf 3293511))) (node (node (lf 14563877001) (lf 819740897981153308) (lf 14563877001) (lf 14563877001)) (node (lf 14161584323) (lf 954863183674900534) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 1103472078054785036) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424633) (lf 7969741119849947774998) (lf 3424633) (lf 3424633))) (node (node (lf 1335331) (lf 9150620974244193681436) (lf 1335331) (lf 1335331)) (node (lf 182524098199564) (lf 1035953265466703930) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056437) (lf 1103500666297057306) (lf 2056437) (lf 2056437)) (node (lf 1035926877187244043) (lf 8560199086184591867974) (lf 1035926877187244043) (lf 1035926877187244043))))) (node (node (node (node (lf 286739) (lf 116557561364538) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 810742499382820908) (lf 12148056227) (lf 12148056227)) (node (lf 6375989319) (lf 1035933474257174592) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 1130531060825522212) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 136348771008632) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 9150404814656219037748) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 125351439925320) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 1130514570432561222) (lf 3293463) (lf 3293463))) (node (node (lf 99516071190661) (lf 83571340017688) (lf 99516071190661) (lf 99516071190661)) (node (lf 2040001) (lf 1026919679543509044) (lf 2040001) (lf 2040001)) (node (lf 1876069) (lf 1080989263351119972) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 7231790286609372577804) (lf 3440987) (lf 3440987))) (node (node (lf 1946378261) (lf 1116978477548388380) (lf 1946378261) (lf 1946378261)) (node (lf 1026937276964839618) (lf 1116992771602710582) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076604459) (lf 1103464382010146836) (lf 61030076604459) (lf 61030076604459)) (node (lf 954846693215076376) (lf 7969876235535350530084) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 1597587) (lf 9329164346) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1080958476085575724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1794259) (lf 954868682575216704) (lf 1794259) (lf 1794259)) (node (lf 16712016089) (lf 1103512761730449446) (lf 16712016089) (lf 16712016089))) (node (node (lf 7527046286980775231620) (lf 774702702684110872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 7822284277342989189172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224362949183415074970) (lf 8855464088253328293964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 1130525566756962392) (lf 3260711) (lf 3260711))) (node (node (lf 10256632912558071889926) (lf 8855473066865280729112) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 532509) (lf 1008906378532044854) (lf 532509) (lf 532509)) (node (lf 61029942616135) (lf 1103472077786349576) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 7969885229540465754124) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 85769021095964) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 126450682888250) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 1130525562193559572) (lf 69826438324327) (lf 69826438324327)) (node (lf 810742500255236140) (lf 8560262121186212380714) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 11074084997) (lf 1035944469373550603) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 94565114118188) (lf 15637717129) (lf 15637717129)) (node (lf 121510599237781) (lf 8855473088855513284672) (lf 121510599237781) (lf 121510599237781)) (node (lf 3252619) (lf 134703462531120) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 810731502924365848) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1080962874132201524) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451407) (lf 8855473099850629562452) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 8559955857719852957704) (lf 3391803) (lf 3391803))) (node (node (lf 10268893333) (lf 7084360458003596869660) (lf 10268893333) (lf 10268893333)) (node (lf 105565935550622) (lf 9150449851752004452406) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805726941383) (lf 1103500665089097736) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375473) (lf 8560172037099036901396) (lf 3375473) (lf 3375473))) (node (node (lf 12953313433) (lf 8486484144393913319452) (lf 12953313433) (lf 12953313433)) (node (lf 99740291179273090748661770) (lf 116556688949306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723664432) (lf 1130525562327777302) (lf 202317723664432) (lf 202317723664432)) (node (lf 819754097556504628) (lf 8560181067388035842110) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1368199) (lf 1080989264223535204) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 8855473077860397006892) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568621060246) (lf 1035944469373550664) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3178765) (lf 1130522266477199422) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 1116976278525132824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282290327) (lf 8855392017465150701620) (lf 12282290327) (lf 12282290327)) (node (lf 15101321433) (lf 1117012562409242714) (lf 15101321433) (lf 15101321433)) (node (lf 3162443) (lf 8560172030501967134728) (lf 3162443) (lf 3162443))) (node (node (lf 32437673631771) (lf 8412535038512355262492) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235342531) (lf 981884782781349942) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642341) (lf 1130496974353940492) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539321) (lf 7969876227838769135638) (lf 3539321) (lf 3539321))) (node (node (lf 11208532131) (lf 9150666010240467468316) (lf 11208532131) (lf 11208532131)) (node (lf 14832738507) (lf 125352782102586) (lf 14832738507) (lf 14832738507)) (node (lf 2056439) (lf 1130534358689366042) (lf 2056439) (lf 2056439)) (node (lf 1080962874132037643) (lf 8191327257303536304202) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 1106053) (lf 125351036928011) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 8043600165833586163756) (lf 12148121765) (lf 12148121765)) (node (lf 16107962572) (lf 105561572573248) (lf 16107962572) (lf 16107962572)) (node (lf 8523800631) (lf 137999849750566) (lf 8523800631) (lf 8523800631))) (node (node (lf 42334217805837) (lf 702645108646051864) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 918833285130829876) (lf 3154468903) (lf 3154468903)) (node (lf 16711884953) (lf 1080990361923141704) (lf 16711884953) (lf 16711884953)) (node (lf 3195163) (lf 1130525565549002822) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670533) (lf 8412670144302153367576) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341803) (lf 1035926878798266420) (lf 4228341803) (lf 4228341803)) (node (lf 1603338648727339044) (lf 1080990362862747750) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244383) (lf 8191020978444014092300) (lf 3244383) (lf 3244383))) (node (node (lf 10537361549) (lf 7822284264148849655836) (lf 10537361549) (lf 10537361549)) (node (lf 8412670172895966150788) (lf 1008911876090232890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 1103473178103300116) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1035911484024225803) (lf 7969849215037097885734) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 872488965) (lf 1026926277485690944) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 7822284272944942678060) (lf 15503515811) (lf 15503515811)) (node (lf 14698569875) (lf 981890278997311552) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 253963) (lf 8264916047727113371672) (lf 253963) (lf 253963)) (node (lf 62125695672337) (lf 8486367063997741006900) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853149) (lf 1035940072937799756) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 1130534362850115672) (lf 3195179) (lf 3195179))) (node (node (lf 12282175639) (lf 1116976278928293912) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 1080963973643714614) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 1103475376321282056) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506533) (lf 8560262104693537964044) (lf 3506533) (lf 3506533))) (node (node (lf 1302679) (lf 7822338307344378200092) (lf 1302679) (lf 1302679)) (node (lf 57730333745221) (lf 8456306746) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361578709332299202606) (lf 1130488178931875862) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 864785695783780396) (lf 1071961172301299760) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 13221601413) (lf 1035947770391609434) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 8265096202707324796972) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406036) (lf 1116998268758081600) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 138003205521456) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 819738698957897752) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 8043699249423435006004) (lf 3557072917) (lf 3557072917)) (node (lf 12913288357932668928030) (lf 116556689129556) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))) (node (node (lf 10268893321) (lf 8043591149838238384156) (lf 10268893321) (lf 10268893321)) (node (lf 4362592305) (lf 981884780365283382) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266394278) (lf 1103509461182251016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3482023) (lf 8560181044298291658772) (lf 3482023) (lf 3482023))) (node (node (lf 15100780697) (lf 9150593952646429409308) (lf 15100780697) (lf 15100780697)) (node (lf 981896882577490058) (lf 119853881704506) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507124990184) (lf 1130493676758532122) (lf 132507124990184) (lf 132507124990184)) (node (lf 98965106786356) (lf 8781695118660283990078) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 40133852274697) (lf 126450951569419) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 9150666019036560490540) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 116556688949320) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 1130534361105285182) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 8265006119719660945432) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953510069) (lf 8486484157588052852788) (lf 12953510069) (lf 12953510069)) (node (lf 1843421) (lf 1026943868799320160) (lf 1843421) (lf 1843421)) (node (lf 3342667) (lf 7969903241739952013320) (lf 3342667) (lf 3342667))) (node (node (lf 85232590831888008332066826) (lf 9150404801462079504412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1008906380545622070) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044900) (lf 1103489670241091596) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359103) (lf 8560181045397803286550) (lf 3359103) (lf 3359103))) (node (node (lf 11476983971) (lf 810742494819418156) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 126452293746746) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 134701180649508) (lf 2056419) (lf 2056419)) (node (lf 1116991672963498036) (lf 8781695136252470034526) (lf 1116991672963498036) (lf 1116991672963498036)))))) (node (node (node (node (node (lf 155653) (lf 100064618692662) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 8043591158634331406380) (lf 1351717) (lf 1351717)) (node (lf 15906480269) (lf 131949851967546) (lf 15906480269) (lf 15906480269)) (node (lf 1728691) (lf 1103490771363348516) (lf 1728691) (lf 1728691))) (node (node (lf 10268778629) (lf 126452293746699) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 7527091336166825705524) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972287513) (lf 1026943867054456904) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326223) (lf 1130522266879852612) (lf 3326223) (lf 3326223))) (node (node (lf 99516071190675) (lf 954846689523990552) (lf 99516071190675) (lf 99516071190675)) (node (lf 2039991) (lf 8412724202890844700724) (lf 2039991) (lf 2039991)) (node (lf 7181492323) (lf 8855473108646722584676) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 5534689831825006821388) (lf 3490125) (lf 3490125))) (node (node (lf 711654513434574986) (lf 954848888547131420) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 1035927976967716918) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145191) (lf 1130514566540247052) (lf 16175145191) (lf 16175145191)) (node (lf 83571943604235) (lf 7305676355290286866468) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1138823) (lf 7114014731) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 918828887084318764) (lf 15369281669) (lf 15369281669)) (node (lf 1728595) (lf 918839885556187200) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1130512369261789222) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 8412417942723020161048) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 1035926877187293236) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 131949851967560) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 1103500669518282826) (lf 3522845) (lf 3522845))) (node (node (lf 7822230220957885309074) (lf 954846692342661144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834533905444192282) (lf 1080962875072053300) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128108474179749) (lf 1103458883646619656) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375457) (lf 7305658327697637818380) (lf 3375457) (lf 3375457))) (node (node (lf 14832345229) (lf 9150449837458353291292) (lf 14832345229) (lf 14832345229)) (node (lf 12027736542807803314182) (lf 1116998268757737530) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676909) (lf 1130507970007253012) (lf 15906676909) (lf 15906676909)) (node (lf 85771235573788) (lf 7969885243834116915238) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 2483134469) (lf 125353654517832) (lf 2483134469) (lf 2483134469)) (node (lf 1368229) (lf 9150449846254446313516) (lf 1368229) (lf 1368229)) (node (lf 1531272257522516036) (lf 9150593972437638709312) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 1130522265135022122) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 810731499703140376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 918833285130944564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832803997) (lf 8855446078252865290324) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 5460866824533992112136) (lf 3211569) (lf 3211569))) (node (node (lf 13745439023113) (lf 774704902646890524) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 7822284278442500816950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643239) (lf 1130507969201946632) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457387) (lf 7231889370199221420052) (lf 3457387) (lf 3457387))) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1117004865827602490) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 1130507970141470742) (lf 131957436235950) (lf 131957436235950)) (node (lf 94567328989228) (lf 1044943972181000240) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1105927) (lf 1026943869403299936) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 8486484153190006341676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14967054535) (lf 981896874993221704) (lf 14967054535) (lf 14967054535)) (node (lf 3383707) (lf 134706147213360) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 864774695634288664) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8855355988668131672116) (lf 1499191) (lf 1499191)) (node (lf 123160269373598) (lf 1008926170412744794) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211591) (lf 7231979435594699227144) (lf 3211591) (lf 3211591))) (node (node (lf 10268876937) (lf 8855247889082935050268) (lf 10268876937) (lf 10268876937)) (node (lf 5033746499) (lf 1116992771199664182) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 1130484879725854732) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 7969732112650693017622) (lf 3252619) (lf 3252619))) (node (node (lf 123158188507292) (lf 1026906485403975708) (lf 123158188507292) (lf 123158188507292)) (node (lf 1679437) (lf 123152416636986) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1130511268944838682) (lf 679987) (lf 679987)) (node (lf 1008905281637974068) (lf 8560262135479863541828) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 155659) (lf 9060286522) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 810742498040643628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 981890277923422272) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 1103503965503078436) (lf 2007253) (lf 2007253))) (node (node (lf 352267) (lf 9329164394) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 8486322028001467220020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769369) (lf 1117015860944044104) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 1130531062973005892) (lf 3211543) (lf 3211543))) (node (node (lf 117110136283283) (lf 83569997840408) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482905) (lf 1026919678201331764) (lf 1482905) (lf 1482905)) (node (lf 15504007363) (lf 1117018059967381604) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 6272559594774731063308) (lf 3490133) (lf 3490133))) (node (node (lf 981871590588432522) (lf 1035913683047759900) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 1116992771199942710) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 1103509461450686476) (lf 16712016101) (lf 16712016101)) (node (lf 83572212318232) (lf 7969849213937586257956) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1204363) (lf 136348770959418) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1026915279751823404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698586323) (lf 954868681233039424) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 1130525563401519142) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 918820095354028164) (lf 9150287705672744402968) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819226791) (lf 98964502691892) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 981896876067078220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 1130531063375659082) (lf 3162407) (lf 3162407))) (node (node (lf 30238650343447) (lf 8855464059666025971736) (lf 30238650343447) (lf 30238650343447)) (node (lf 483357) (lf 918834384642457654) (lf 483357) (lf 483357)) (node (lf 9003074083391570215076) (lf 1103464381204840456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490145) (lf 7969849200743446724620) (lf 3490145) (lf 3490145))) (node (node (lf 2080595991) (lf 1008892084880998428) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 119852807815226) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826572574827) (lf 1130514567077117972) (lf 69826572574827) (lf 69826572574827)) (node (lf 1116978478555529244) (lf 7969849217236121141290) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 4630814725) (lf 131950724382792) (lf 4630814725) (lf 4630814725)) (node (lf 1908903) (lf 1008900880974020652) (lf 1908903) (lf 1908903)) (node (lf 1531272257522401300) (lf 9150611986836148224064) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 138001460478000) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 8264952076524132401176) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1026919677798449204) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 9150611997831264501844) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 7305577260705321746440) (lf 3522869) (lf 3522869))) (node (node (lf 1261056275853246472) (lf 9150359765465805717532) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691372719) (lf 8486367065097252634678) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608413863) (lf 1130512367248523272) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))) (node (node (lf 10671595673) (lf 9150539909450900865052) (lf 10671595673) (lf 10671595673)) (node (lf 58829979639883) (lf 116555346772026) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 1130514567211335702) (lf 62129856913457) (lf 62129856913457)) (node (lf 1116987274916986924) (lf 8560172060188781084734) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 581639) (lf 1117015861950873696) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 8486529189186280128556) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966907031) (lf 112158642372680) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 1130512370872401982) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 1026904284635545624) (lf 14161207443) (lf 14161207443)) (node (lf 12282388631) (lf 8412670159695316156468) (lf 12282388631) (lf 12282388631)) (node (lf 193520556818520) (lf 8855473103149164445786) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342663) (lf 7305793433487435923464) (lf 3342663) (lf 3342663))) (node (node (lf 1777817) (lf 7084369465202851627036) (lf 1777817) (lf 1777817)) (node (lf 15235326147) (lf 9150539923744552026166) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 1130493675819008012) (lf 66528037642343) (lf 66528037642343)) (node (lf 3449251) (lf 891795194289455126) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 1035913684658733084) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 125351439925306) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 1130522264061280282) (lf 2007267) (lf 2007267)) (node (lf 98965107064884) (lf 8191327255104513048646) (lf 98965107064884) (lf 98965107064884))))) (node (node (node (node (lf 548883) (lf 119855827861562) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 819749694074175532) (lf 15369281699) (lf 15369281699)) (node (lf 7449731143) (lf 105560230395968) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1130534359360454692) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400971) (lf 6346382606463792283672) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 819754096684089396) (lf 3288719399) (lf 3288719399)) (node (lf 14564368537) (lf 1080989262411497544) (lf 14564368537) (lf 14564368537)) (node (lf 3326231) (lf 1103500669249847366) (lf 3326231) (lf 3326231))) (node (node (lf 117108257235077) (lf 7822338305145354944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711688345) (lf 1035926877456089140) (lf 16711688345) (lf 16711688345)) (node (lf 55531981545509) (lf 1080990361923174502) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473755) (lf 7305577262904345001996) (lf 3473755) (lf 3473755))) (node (node (lf 1946329101) (lf 85770363158556) (lf 1946329101) (lf 1946329101)) (node (lf 954875284410613892) (lf 105557948629050) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098570) (lf 1130485979774369812) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1008889888475185176) (lf 8560262117887677497380) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1597603) (lf 105562176553024) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1116987273641410604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 8265123235300205346880) (lf 1728707) (lf 1728707)) (node (lf 1121531563521933528) (lf 1130534359494672422) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 253969) (lf 7084324427007554584600) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 8043645206227906461748) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101305051) (lf 9150611993433217990732) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 1103509466550960216) (lf 3309863) (lf 3309863))) (node (node (lf 10256632915856673923078) (lf 9150620972045170425880) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 434221) (lf 1026920777309962294) (lf 434221) (lf 434221)) (node (lf 61029942616103) (lf 1130493675550572552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 8191246158425383026700) (lf 3391845) (lf 3391845))) (node (node (lf 6375596055) (lf 1080949679992668188) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 7114129466) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833871) (lf 1103509461987557396) (lf 61030076833871) (lf 61030076833871)) (node (lf 94561892663303) (lf 882809985133166640) (lf 94561892663303) (lf 94561892663303)))) (node (node (node (lf 13221568645) (lf 1117009264881107028) (lf 13221568645) (lf 13221568645)) (node (lf 1908873) (lf 1080958476085690412) (lf 1908873) (lf 1908873)) (node (lf 119311307415701) (lf 9150620994035402981440) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 138001997414448) (lf 3285391) (lf 3285391))) (node (node (lf 3288473613) (lf 8855247886883911794712) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1116991671688036404) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451359) (lf 1035944470984310868) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211583) (lf 8781316786604770230280) (lf 3211583) (lf 3211583))) (node (node (lf 10268893321) (lf 810733699665920028) (lf 10268893321) (lf 10268893321)) (node (lf 105565935485086) (lf 864791192469504054) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143297191) (lf 1130522262853320712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 8781532965983954173972) (lf 3408241) (lf 3408241))) (node (node (lf 15100797081) (lf 8855419025868775440412) (lf 15100797081) (lf 15100797081)) (node (lf 99740291233317385855918090) (lf 1008926169741606970) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194349) (lf 1103509462121775126) (lf 16175194349) (lf 16175194349)) (node (lf 98959939239947) (lf 7969903271426765963326) (lf 98959939239947) (lf 98959939239947)))) (node (node (node (lf 1630343) (lf 1117018060974129252) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 1035922480751755308) (lf 3288703019) (lf 3288703019)) (node (lf 1108004269683425430) (lf 116555346772040) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 83571339903000) (lf 1220629) (lf 1220629)) (node (lf 16577388695) (lf 9150539922645040398388) (lf 16577388695) (lf 16577388695)) (node (lf 15101321433) (lf 119855224012890) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 7969885227341442498568) (lf 3195211) (lf 3195211))) (node (node (lf 50031738724379) (lf 8486322014807327686684) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 8412724203990356328502) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 134699570036748) (lf 62129454227529) (lf 62129454227529)) (node (lf 3187075) (lf 8560172038198548529174) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 1080949680932519964) (lf 11476967587) (lf 11476967587)) (node (lf 15906480331) (lf 126450951569466) (lf 15906480331) (lf 15906480331)) (node (lf 2023651) (lf 1130494776941264932) (lf 2023651) (lf 2023651)) (node (lf 1080962875944468532) (lf 8560262138778398425162) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 1138821) (lf 125353654517818) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 819749697295401004) (lf 11611185285) (lf 11611185285)) (node (lf 1835212) (lf 7822338327135587500096) (lf 1835212) (lf 1835212)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 7084252369413516525592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 954862082686664756) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454554264) (lf 1117019159478976584) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244315) (lf 1103509465343000646) (lf 3244315) (lf 3244315))) (node (node (lf 117110136348821) (lf 8486457120597125791768) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341787) (lf 1080962874132480052) (lf 4228341787) (lf 4228341787)) (node (lf 1603336999258325028) (lf 1117019159881777254) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277151) (lf 8559955859918876213260) (lf 3277151) (lf 3277151))) (node (node (lf 14832345243) (lf 8265006121918684200988) (lf 14832345243) (lf 14832345243)) (node (lf 1026937276964839556) (lf 1026926274868150330) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177957) (lf 1130494775867523092) (lf 16175177957) (lf 16175177957)) (node (lf 1116976279532273688) (lf 8781505954281794551846) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1409359877) (lf 1035933474257109003) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 8412580083304722071596) (lf 12282355879) (lf 12282355879)) (node (lf 1744981) (lf 8855419045659984740416) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 1130511270018580522) (lf 2007277) (lf 2007277))) (node (node (lf 253959) (lf 8855211858086892765208) (lf 253959) (lf 253959)) (node (lf 62126769446929) (lf 864790091615698996) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101305045) (lf 1117004865827848268) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 1103509466953613406) (lf 3244331) (lf 3244331))) (node (node (lf 12282159251) (lf 6641602571436743295004) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1116992771199549494) (lf 35738356244535) (lf 35738356244535)) (node (lf 65428391780391) (lf 1130496974085505032) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342697) (lf 7231799298206673846292) (lf 3342697) (lf 3342697))) (node (node (lf 1564831) (lf 8412634117704157593628) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 954875276826345530) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361574202983892762670) (lf 1130493676490096662) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 94562832187403) (lf 891820483057057840) (lf 94562832187403) (lf 94562832187403)))) (node (node (node (lf 11074183301) (lf 119853881704455) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 8855392013067104190508) (lf 58827831861283) (lf 58827831861283)) (node (lf 9002984002601856041108) (lf 105561572851776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 134705073340464) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 7084369463003828371480) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 8265060178308352278580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913288357382577569822) (lf 9150666041026793046100) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3547567) (lf 7305604282303086018568) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 8264952078723155656732) (lf 14563877015) (lf 14563877015)) (node (lf 1581247) (lf 1008906378532159542) (lf 1581247) (lf 1581247)) (node (lf 8781695141208057757862) (lf 1130531058946473992) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506545) (lf 8191327227616722354196) (lf 3506545) (lf 3506545))) (node (node (lf 15101075613) (lf 8486529180390187106332) (lf 15101075613) (lf 15101075613)) (node (lf 112163810721930) (lf 1080983764853276730) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947)) (node (lf 98960878764043) (lf 7969885260326791331908) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 9739988966106397196292) (lf 1080990361923141643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703013) (lf 1080958477025542188) (lf 3288703013) (lf 3288703013)) (node (lf 53332287332425) (lf 1026940568519524424) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 1103490773510832196) (lf 3211535) (lf 3211535))) (node (node (lf 29138736029701) (lf 8412580072309605793816) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499317) (lf 981883681927544884) (lf 1499317) (lf 1499317)) (node (lf 1843417) (lf 1117015860944126048) (lf 1843417) (lf 1843417)) (node (lf 3375437) (lf 8191327221019652587528) (lf 3375437) (lf 3375437))) (node (node (lf 85232590957989897477251082) (lf 819740902544556060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 8486529194683838267446) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960349040712) (lf 1130511268005314572) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3383707) (lf 8560262110191096102934) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 7084360466799689891884) (lf 12013854883) (lf 12013854883)) (node (lf 14832738501) (lf 131948912394298) (lf 14832738501) (lf 14832738501)) (node (lf 2056403) (lf 137999715532836) (lf 2056403) (lf 2056403)) (lf 98964502642699))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 136347898544186) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 1130512369127571492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83572078723204) (lf 131948912394247) (lf 83572078723204) (lf 83572078723204)) (node (lf 95119165653132) (lf 8043600170231632674868) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426865689) (lf 1035951066443415624) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178773) (lf 1103503967650562116) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235091) (lf 1008889885857742872) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581237) (lf 1008905279691817012) (lf 1581237) (lf 1581237)) (node (lf 15504023779) (lf 9150621013826612281444) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 5682263784414951669772) (lf 3391829) (lf 3391829))) (node (node (lf 8043492070650799079562) (lf 981870486714007580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 8855473083357955145782) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016103) (lf 1103500665357533196) (lf 16712016103) (lf 16712016103)) (node (lf 702645114081869848) (lf 891802890870849572) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1204359) (lf 9329000506) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 954857684640153644) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107603027) (lf 8265096213702441074752) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 1130514568285077542) (lf 2023607) (lf 2023607))) (node (node (lf 112711552835717) (lf 8486204919017992585240) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 98963160514612) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 136347898544200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 1130522267282505802) (lf 3178789) (lf 3178789))) (node (node (lf 7822230218758660702340) (lf 981868290106933272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532539) (lf 1116991672091082804) (lf 532539) (lf 532539)) (node (lf 9003074085041039229124) (lf 1130480481410842632) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408225) (lf 8560054939110678544396) (lf 3408225) (lf 3408225))) (node (node (lf 121506572181645) (lf 864776898818342940) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106405347334) (lf 105561572507706) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906480301) (lf 1103489670777962516) (lf 15906480301) (lf 15906480301)) (node (lf 954848892238331932) (lf 8560181054193896308774) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 4630618117) (lf 126452897726536) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 864785694911365164) (lf 11208532105) (lf 11208532105)) (node (lf 1531272257522515988) (lf 8486529200181396406336) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640414) (lf 1130525563669954602) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302667) (lf 7084360455804573614104) (lf 1302667) (lf 1302667)) (node (lf 11216124835161333678096) (lf 954862082686779444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14832738461) (lf 9150593983432754987092) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 7305541231908302716936) (lf 3244337) (lf 3244337))) (node (node (lf 48929945346069) (lf 8043555121041219354652) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 8043645207327418089526) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407277777095) (lf 1103489669972656136) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506539) (lf 882786895388868628) (lf 3506539) (lf 3506539))) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 50033081294923) (lf 112158642372666) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108085422) (lf 1103489670912180246) (lf 16108085422) (lf 16108085422)) (node (lf 1080958476085461003) (lf 1071975465952673840) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 73735) (lf 1035951068658057312) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 981879283881033772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14967054487) (lf 112157300195400) (lf 14967054487) (lf 14967054487)) (node (lf 3178761) (lf 138004682096688) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 83567716024344) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9150503893848021368884) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1026940568922259546) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 7305766411889671651336) (lf 3227975) (lf 3227975))) (node (node (lf 14563877013) (lf 9150395794262824747036) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 100064014434358) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1130485979237498892) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375481) (lf 7231871356900223533078) (lf 3375481) (lf 3375481))) (node (node (lf 123158188507288) (lf 1035913683316555804) (lf 123158188507288) (lf 123158188507288)) (node (lf 182524098199620) (lf 1080987063388209210) (lf 182524098199620) (lf 182524098199620)) (node (lf 1666396739890462770) (lf 1130512368456482842) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1026919677798285323) (lf 8781623064364780814404) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 286731) (lf 9328721978) (lf 286731) (lf 286731)) (node (lf 10773348927599370608644) (lf 8855247897879028072492) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 6375989323) (lf 1008911876090298432) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 1130525563267301412) (lf 2007221) (lf 2007221))) (node (node (lf 614411) (lf 1117024658312331376) (lf 614411) (lf 614411)) (node (lf 129753983254668) (lf 819754095341912116) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526426767385) (lf 123153758814280) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227927) (lf 1103512763743715396) (lf 3227927) (lf 3227927))) (node (node (lf 99516339658901) (lf 1080947480969412632) (lf 99516339658901) (lf 99516339658901)) (node (lf 2039989) (lf 8855464075059188760628) (lf 2039989) (lf 2039989)) (node (lf 15504007331) (lf 125352782151780) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 666609713886167052) (lf 3359067) (lf 3359067))) (node (node (lf 1286173) (lf 85769020981276) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 100064014712886) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081641) (lf 1130531059214909452) (lf 16712081641) (lf 16712081641)) (node (lf 864774700399067160) (lf 8560145024297365651492) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 1597579) (lf 9060728890) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1035922479140782124) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 8855392024062220468288) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 1103509463195516966) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 918828891447050372) (lf 702645113209454616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452263) (lf 864790089333997620) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 9150593979034708475980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 1130534361910591562) (lf 3211559) (lf 3211559))) (node (node (lf 84022336846697872777953286) (lf 9150611964845915668504) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532533) (lf 954863182198292534) (lf 532533) (lf 532533)) (node (lf 9003074085041038983332) (lf 1130485978969063432) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 7969876222341210996748) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1026906483658915868) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 123151745351738) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 1103500665894404116) (lf 69826572574823) (lf 69826572574823)) (node (lf 1116978478823964700) (lf 8781505956480817807402) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9463472261) (lf 1035940071326973963) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 1026915279751938092) (lf 1351817) (lf 1351817)) (node (lf 117112149942421) (lf 1026926276613275712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 134703328297008) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 8412526029114077249560) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 1035926877187407924) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701903) (lf 1026937271729553492) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 7969660047360073564168) (lf 3359031) (lf 3359031))) (node (node (lf 10268893333) (lf 6715425576528734748700) (lf 10268893333) (lf 10268893333)) (node (lf 864796144030826654) (lf 864791191127326774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143526599) (lf 1103492968507588616) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309935) (lf 7453367392674450538516) (lf 3309935) (lf 3309935))) (node (node (lf 12953313437) (lf 954848891365916700) (lf 12953313437) (lf 12953313437)) (node (lf 58829979607107) (lf 1080980466318344250) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317723713640) (lf 1103500666028621846) (lf 202317723713640) (lf 202317723713640)) (node (lf 819754097288069172) (lf 8781532989073698357310) (lf 819754097288069172) (lf 819754097288069172)))) (node (node (node (lf 1122439) (lf 123154363039840) (lf 1122439) (lf 1122439)) (node (lf 95668988559498) (lf 9150611975841031946284) (lf 95668988559498) (lf 95668988559498)) (node (lf 1108007568621060294) (lf 1008922871206674504) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3293449) (lf 1130514569895690302) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 83569997725720) (lf 12013756563) (lf 12013756563)) (node (lf 12819292327) (lf 8486457135990288580660) (lf 12819292327) (lf 12819292327)) (node (lf 23623114840) (lf 1035947769519194202) (lf 23623114840) (lf 23623114840)) (node (lf 3424585) (lf 7969876220142187741192) (lf 3424585) (lf 3424585))) (node (node (lf 14563877001) (lf 819740898920677404) (lf 14563877001) (lf 14563877001)) (node (lf 13624729795) (lf 954863185017077814) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1130494775330652172) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473785) (lf 972859988790083606) (lf 3473785) (lf 3473785))) (node (node (lf 2885984291) (lf 1080949679992946716) (lf 2885984291) (lf 2885984291)) (node (lf 182524098150412) (lf 1080989262411497530) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007251) (lf 1130525562596212762) (lf 2007251) (lf 2007251)) (node (lf 98963160465419) (lf 8560262136579375169606) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 548899) (lf 119856096297018) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 7084369473998944649260) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 1080969471201968192) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1130496976098770982) (lf 8121147447) (lf 8121147447))) (node (node (lf 1663115) (lf 6641530511643681980440) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 864790088797077556) (lf 4228259887) (lf 4228259887)) (node (lf 16711950553) (lf 1117018059967332424) (lf 16711950553) (lf 16711950553)) (node (lf 3424537) (lf 1130522267014070342) (lf 3424537) (lf 3424537))) (node (node (lf 117110136316053) (lf 8412634115505134338072) (lf 117110136316053) (lf 117110136316053)) (node (lf 2039961) (lf 8855473082258443518004) (lf 2039961) (lf 2039961)) (node (lf 57731139018789) (lf 1117019159479009382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 7453151215494289850380) (lf 3490139) (lf 3490139))) (node (node (lf 1279038238836817932) (lf 864776895194464284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026932878448541828) (lf 954868679756480570) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098538) (lf 1130488178797658132) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1026904286984699928) (lf 891803990382477350) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 7158066364012550996100) (lf 105562444988480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 94566456180780) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728659) (lf 8412697187890150195264) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 134701583302698) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 774702703623634968) (lf 385041) (lf 385041)) (node (lf 35737416605713) (lf 8265006135112823734324) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832853205) (lf 1026932873683042380) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 1130531064315183192) (lf 3326247) (lf 3326247))) (node (node (lf 10256632915856606773254) (lf 1116976278525526040) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434205) (lf 1035927976698921014) (lf 434205) (lf 434205)) (node (lf 57731273252903) (lf 1103473177297993736) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 8560181039900245147660) (lf 3424613) (lf 3424613))) (node (node (lf 6375858207) (lf 1116978477548503068) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 131948912115770) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 1130531059751780372) (lf 69826438324303) (lf 69826438324303)) (node (lf 94561892663307) (lf 891817184522125360) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 10000375941) (lf 1117009265149542484) (lf 10000375941) (lf 10000375941)) (node (lf 127554490237064) (lf 1116987273641525292) (lf 127554490237064) (lf 127554490237064)) (node (lf 121510330671253) (lf 1035933475868033088) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 138002265882672) (lf 3293443) (lf 3293443))) (node (node (lf 3288473609) (lf 9150395792063801491480) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 98964502806580) (lf 1482805) (lf 1482805)) (node (lf 12913153249393756454942) (lf 1080980466318524500) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244351) (lf 7231799291609604079624) (lf 3244351) (lf 3244351))) (node (node (lf 1253527) (lf 7527082315773431414812) (lf 1253527) (lf 1253527)) (node (lf 105015575691422) (lf 918834384642572342) (lf 105015575691422) (lf 105015575691422)) (node (lf 135805189808295) (lf 1103503963624030216) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441009) (lf 7969885233938512265236) (lf 3441009) (lf 3441009))) (node (node (lf 15101075615) (lf 8486511165991677591580) (lf 15101075615) (lf 15101075615)) (node (lf 99740291233317385788735498) (lf 1026940568519524410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194345) (lf 1130531059885998102) (lf 16175194345) (lf 16175194345)) (node (lf 98965375107124) (lf 8560262132181328658494) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 1122313) (lf 125352782102539) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1080958476085968940) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568620961942) (lf 1080980466318344264) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3244301) (lf 1103509464806129726) (lf 3244301) (lf 3244301))) (node (node (lf 29138736029715) (lf 864774696171208728) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015642742935) (lf 954862085505450036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843423) (lf 1080983765792981082) (lf 1843423) (lf 1843423)) (node (lf 3244363) (lf 8191246156226359771144) (lf 3244363) (lf 3244363))) (node (node (lf 50031738740763) (lf 819740901202378780) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1008906379203444790) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 137998104920076) (lf 66527500738633) (lf 66527500738633)) (node (lf 3219847) (lf 8781532967083465801750) (lf 3219847) (lf 3219847))) (node (node (lf 12013838499) (lf 1116978477951549468) (lf 12013838499) (lf 12013838499)) (node (lf 13758980237) (lf 1080990361923141690) (lf 13758980237) (lf 13758980237)) (node (lf 2023635) (lf 1103475378200330276) (lf 2023635) (lf 2023635)) (node (lf 1116991672695062580) (lf 8781623067663315697738) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1204357) (lf 126450682773515) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 819749698637578284) (lf 15369347237) (lf 15369347237)) (node (lf 1966284) (lf 8412634137495366893632) (lf 1966284) (lf 1966284)) (node (lf 16712130791) (lf 1103489671985922086) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 702645109585575960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 981883680853540916) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 131948912394312) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 1130531063107223622) (lf 3277083) (lf 3277083))) (node (node (lf 117110136283269) (lf 954846691000483864) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959775259) (lf 1116991671688314932) (lf 3959775259) (lf 3959775259)) (node (lf 1603338648727093284) (lf 1117024657037197418) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293535) (lf 8781316788803793485836) (lf 3293535) (lf 3293535))) (node (node (lf 86322065875085) (lf 8412580074508629049372) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1035933474257109050) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 1130496974890811412) (lf 16175177933) (lf 16175177933)) (node (lf 810733704162213916) (lf 7305793449980110340134) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 2483101701) (lf 105562445267008) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 8486367059599694495788) (lf 15503581351) (lf 15503581351)) (node (lf 48933972369429) (lf 981890280339488832) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007261) (lf 1130512369530224682) (lf 2007261) (lf 2007261))) (node (node (lf 385055) (lf 9150359763266782461976) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 8855301945472603127860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305037) (lf 981901274113589332) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 1130531064717836382) (lf 3260715) (lf 3260715))) (node (node (lf 12282224791) (lf 6715389547731715719196) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 100064014319670) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 134699301601288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 7231817312605183361044) (lf 3359083) (lf 3359083))) (node (node (lf 1826975) (lf 8486421093999130017820) (lf 1826975) (lf 1826975)) (node (lf 57729259970569) (lf 1035940071326974010) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058031) (lf 1130494776001740822) (lf 132507192058031) (lf 132507192058031)) (node (lf 94567328710700) (lf 972885277557686320) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 13221666949) (lf 119856096428122) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 9150539918246993887276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002017000365523092) (lf 9150666030031676768320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 138003608223792) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 819738699897421848) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 8412634130898297126964) (lf 12148170901) (lf 12148170901)) (node (lf 15101321435) (lf 1080980467258097748) (lf 15101321435) (lf 15101321435)) (node (lf 3178821) (lf 7305649318299359805448) (lf 3178821) (lf 3178821))) (node (node (lf 10268876937) (lf 8412526031313100505116) (lf 10268876937) (lf 10268876937)) (node (lf 1597507) (lf 1026920777310076982) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 1103512759717183496) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359091) (lf 8560262109091584475156) (lf 3359091) (lf 3359091))) (node (node (lf 15101075609) (lf 1026906484061798428) (lf 15101075609) (lf 15101075609)) (node (lf 119860459298954) (lf 1117012562409111610) (lf 119860459298954) (lf 119860459298954)) (node (lf 974931) (lf 1130496975293464602) (lf 974931) (lf 974931)) (node (lf 98965375221812) (lf 8191246189211708604484) (lf 98965375221812) (lf 98965375221812)))) (node (node (node (lf 79791760533807327459983364) (lf 1080990363735162982) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 819754092120686644) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769429) (lf 1035947767908483144) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 1130512371275055172) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 864774698452910104) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581239) (lf 8855419039062914973748) (lf 1581239) (lf 1581239)) (node (lf 1859683) (lf 9150666047623862812768) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 8560262102494514708488) (lf 3391821) (lf 3391821))) (node (node (lf 85232590957989897410068490) (lf 864776894657544220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1026920777712959542) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 1103490769752735756) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408255) (lf 8781623039076013375510) (lf 3408255) (lf 3408255))) (node (node (lf 15235080355) (lf 810742495758942252) (lf 15235080355) (lf 15235080355)) (node (lf 15906480325) (lf 136347495776314) (lf 15906480325) (lf 15906480325)) (node (lf 2056371) (lf 1130507971080994852) (lf 2056371) (lf 2056371)) (lf 100064886734902))))) (node (node (node (node (node (lf 548869) (lf 100064014286859) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 8412526040109193527340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886822541) (lf 918839882200711232) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 1130514568150859812) (lf 2040053) (lf 2040053))) (node (node (lf 106507) (lf 136348770959466) (lf 106507) (lf 106507)) (node (lf 129753983303844) (lf 8264961099116549947444) (lf 129753983303844) (lf 129753983303844)) (node (lf 66526963769417) (lf 123152416637000) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 1130525565414785092) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626131) (lf 1026904284635660312) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953493657) (lf 9150593965840568942644) (lf 12953493657) (lf 12953493657)) (node (lf 15369789635) (lf 1035953267077333092) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 6051198665889813790732) (lf 3424597) (lf 3424597))) (node (node (lf 981871590655615114) (lf 1008892084880883740) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377182403) (lf 1035927978309894198) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905372803301) (lf 1103503963892465676) (lf 136905372803301) (lf 136905372803301)) (node (lf 810731504870522904) (lf 7231979450987862016036) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1335431) (lf 131950724382778) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 981879282807029804) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704933395) (lf 8412670166292385923136) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 1103500667102363686) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 702645111867277336) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1080962874132086836) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 954875278302806092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 1130525565817438282) (lf 3195173) (lf 3195173))) (node (node (lf 7822230220957885309060) (lf 8412724187497681911832) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 483381) (lf 864791188308705334) (lf 483381) (lf 483381)) (node (lf 9003074085041039229092) (lf 1103463281693196296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440993) (lf 891789696731316236) (lf 3440993) (lf 3440993))) (node (node (lf 990878240020267148) (lf 918820090991411228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 112155286896698) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1103490770289606676) (lf 1957999) (lf 1957999)) (node (lf 1008892087498440732) (lf 8560262118987189125158) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 2483200005) (lf 126450682888203) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 918828887084433452) (lf 15637733541) (lf 15637733541)) (node (lf 12544182333624451366932) (lf 1026926275271098432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563640382) (lf 1130531061228175402) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433739) (lf 810731500642664472) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 981883680853655604) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1008922873220038740) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 6124985639985762959368) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346057) (lf 8486276978811053899804) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608588390430) (lf 8265006136212335362102) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407277777063) (lf 1130511267736879112) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162479) (lf 891794094777827348) (lf 3162479) (lf 3162479))) (node (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 50032947060803) (lf 1008922871206674490) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902830) (lf 1130511268676403222) (lf 16040902830) (lf 16040902830)) (node (lf 1080958477897957420) (lf 7305793463174249873470) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 188423) (lf 1035951066443415563) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 981879285223211052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564253847) (lf 1080976068271767624) (lf 14564253847) (lf 14564253847)) (node (lf 3211529) (lf 1103489673596534846) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 954846689523875864) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 918833288486420532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556818520) (lf 1026940570264436826) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260743) (lf 7969849198544423469064) (lf 3260743) (lf 3260743))) (node (node (lf 1253513) (lf 810733703289798684) (lf 1253513) (lf 1253513)) (node (lf 13624713411) (lf 918834386655871030) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1130488178260787212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408249) (lf 7305658333195195957270) (lf 3408249) (lf 3408249))) (node (node (lf 123158188490904) (lf 8855473069064303984668) (lf 123158188490904) (lf 123158188490904)) (node (lf 1495237412451287052) (lf 1117015860944044090) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 1130514567479771162) (lf 2023669) (lf 2023669)) (node (lf 1026919680415924276) (lf 7969903275824812474438) (lf 1026919680415924276) (lf 1026919680415924276))))) (node (node (node (node (lf 548875) (lf 112155286781963) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 9150395803058917769260) (lf 11611185315) (lf 11611185315)) (node (lf 7449731147) (lf 1026926274868215872) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1103509463061299236) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 136348502573176) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 8855256909476329340980) (lf 1433647) (lf 1433647)) (node (lf 15101272277) (lf 1035953265466703944) (lf 15101272277) (lf 15101272277)) (node (lf 3277079) (lf 1130534361507938372) (lf 3277079) (lf 3277079))) (node (node (lf 117108525703317) (lf 1116976278525247512) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581209) (lf 9150611980239078457396) (lf 1581209) (lf 1581209)) (node (lf 1035953273856082082) (lf 9150666049822886068324) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 7010429357724455305228) (lf 3391835) (lf 3391835))) (node (node (lf 15944730714125) (lf 1080949679992553500) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 1080963974583681078) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664621465828) (lf 1130534357749841932) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 954846692946640920) (lf 8781505953182282924068) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1335443) (lf 8456192011) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 94565114003500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 1130531060959739942) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 918828892453707914) (lf 6641602569237720039448) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16040583343) (lf 7527136372163099492404) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675162) (lf 8486529206778466173004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 1103503968992739416) (lf 3227943) (lf 3227943))) (node (node (lf 10256524826167014998022) (lf 1026904286380720152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 532525) (lf 981884780365168694) (lf 532525) (lf 532525)) (node (lf 1892455) (lf 1130488177992351752) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 7453376395475658784780) (lf 3539297) (lf 3539297))) (node (node (lf 6375596059) (lf 1035913683047874588) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 125351037042746) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574767) (lf 1130522263658627092) (lf 69826572574767) (lf 69826572574767)) (node (lf 810742494416699403) (lf 8560199070791429079082) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 10000343173) (lf 10000343173)) (node (lf 1908901) (lf 1035922479140896812) (lf 1908901) (lf 1908901)) (node (lf 121510599237829) (lf 1035933474525855808) (lf 121510599237829) (lf 121510599237829)) (node (lf 3219847) (lf 138001863180336) (lf 3219847) (lf 3219847))) (node (node (lf 95668115947654) (lf 8486313005409049673752) (lf 95668115947654) (lf 95668115947654)) (node (lf 12148170899) (lf 98963160629300) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701855) (lf 1035944469642133588) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 8191020976244990836744) (lf 3522871) (lf 3522871))) (node (node (lf 84122774184073) (lf 810733698726395932) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 8855301946572114755638) (lf 105565935550638) (lf 105565935550638)) (node (lf 127008828350631) (lf 1130514566271811592) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342703) (lf 7969876226739257507860) (lf 3342703) (lf 3342703))) (node (node (lf 15100797085) (lf 8412697168098940895260) (lf 15100797085) (lf 15100797085)) (node (lf 99739700883462732043010058) (lf 1117009263874179130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138928) (lf 1103503964563554326) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 819754091852234763) (lf 7969885257028256448574) (lf 819754091852234763) (lf 819754091852234763)))) (node (node (node (lf 1237127) (lf 1035953265466703883) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1035922479409578028) (lf 1417261) (lf 1417261)) (node (lf 999917878626533526) (lf 1026937269984591944) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3326217) (lf 1103500668712976446) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 1080947480969297944) (lf 14161240211) (lf 14161240211)) (node (lf 12819292311) (lf 954862084163272756) (lf 12819292311) (lf 12819292311)) (node (lf 15101321437) (lf 1080983764853407834) (lf 15101321437) (lf 15101321437)) (node (lf 3457353) (lf 8191237149027105013768) (lf 3457353) (lf 3457353))) (node (node (lf 1269787) (lf 7822239228152575868956) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 981884781439172662) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1103475376589717516) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506553) (lf 7305793441184017317910) (lf 3506553) (lf 3506553))) (node (node (lf 2886000675) (lf 85770363551772) (lf 2886000675) (lf 2886000675)) (node (lf 13758980293) (lf 1117018059967332410) (lf 13758980293) (lf 13758980293)) (node (lf 2007219) (lf 1130531060154433562) (lf 2007219) (lf 2007219)) (node (lf 98965375500340) (lf 8560289158177139441734) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229498) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 819749695013699628) (lf 125906229436579) (lf 125906229436579)) (node (lf 16175079629) (lf 1116998268757803072) (lf 16175079629) (lf 16175079629)) (node (lf 8523800679) (lf 134701314867238) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155085) (lf 6715317487938654404632) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 98960878813236) (lf 7449485359) (lf 7449485359)) (node (lf 15101272217) (lf 125352782102600) (lf 15101272217) (lf 15101272217)) (node (lf 3522841) (lf 1103503967784779846) (lf 3522841) (lf 3522841))) (node (node (lf 99516339626117) (lf 8265096191712208519192) (lf 99516339626117) (lf 99516339626117)) (node (lf 1116998272919437464) (lf 9150620987438333214772) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1603338648727339076) (lf 9150666050922397696102) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211615) (lf 7969660049559096819724) (lf 3211615) (lf 3211615))) (node (node (lf 10537361557) (lf 7527136358968959959068) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276495052932) (lf 981890277923356730) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545428901930) (lf 1103472078591655956) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1035911486239457304) (lf 7231979452087373643814) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1089541) (lf 954868683447631936) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 864785691287486508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569923) (lf 8486484164185122619456) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 138000118186026) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 7822194189957278826520) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 8412580087702768582708) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853197) (lf 8855473095452583051340) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 1103512765085892696) (lf 3162411) (lf 3162411))) (node (node (lf 10671562903) (lf 9150666008041444212760) (lf 10671562903) (lf 10671562903)) (node (lf 368669) (lf 100062672142390) (lf 368669) (lf 368669)) (node (lf 61029808365639) (lf 1130494775062216712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457381) (lf 8560199054298754662412) (lf 3457381) (lf 3457381))) (node (node (lf 1302683) (lf 85770363273244) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 136347495497786) (lf 57729259986953) (lf 57729259986953)) (node (lf 110620845065368920025317422) (lf 1130534358286712852) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 94567328596012) (lf 972881979022753840) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 11074117765) (lf 1035947767908483083) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 94566456295468) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406084) (lf 1080969471202246720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 134704670638128) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 810731504266543128) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 7822338320538517733428) (lf 3557187621) (lf 3557187621)) (node (lf 105785658228184424664121374) (lf 1117009263874359380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 7305586267904576503816) (lf 3277119) (lf 3277119))) (node (node (lf 14563877015) (lf 7822230220953321111580) (lf 14563877015) (lf 14563877015)) (node (lf 1581121) (lf 954863182198407222) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 1130525561388253192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457393) (lf 8191246162823429537812) (lf 3457393) (lf 3457393))) (node (node (lf 12953297049) (lf 1008892085552283676) (lf 12953297049) (lf 12953297049)) (node (lf 120410282221763) (lf 1035947767908483130) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177961) (lf 1130534358420930582) (lf 16175177961) (lf 16175177961)) (node (lf 864790088797028363) (lf 8781623061066245931070) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 40133852209157) (lf 126450951569415) (lf 40133852209157) (lf 40133852209157)) (node (lf 3020251173) (lf 94566456573996) (lf 3020251173) (lf 3020251173)) (node (lf 1108007568218308758) (lf 1117009263874179144) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293453) (lf 1130531062570352702) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 7822284261949826400280) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 8412697181293080428596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305049) (lf 9150612004428334268512) (lf 15101305049) (lf 15101305049)) (node (lf 3293515) (lf 8560181037701221892104) (lf 3293515) (lf 3293515))) (node (node (lf 85231410240267290920763402) (lf 8855256896282189807644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 9150593966940080570422) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 1130507969470382092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3416479) (lf 7969885235038023893014) (lf 3416479) (lf 3416479))) (node (node (lf 15235063971) (lf 6715425585324827770924) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871749) (lf 1117019159478976570) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 1130496975964553252) (lf 2023603) (lf 2023603)) (node (lf 1116991671687872523) (lf 8560289168072744091736) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 1335429) (lf 7114014727) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 864785690750566444) (lf 12148056197) (lf 12148056197)) (node (lf 16107962572) (lf 918839884214009920) (lf 16107962572) (lf 16107962572)) (node (lf 2040055) (lf 1130511269750145062) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 7822122132363240767512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 1008905279020417076) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 136347495776328) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 1103512763877933126) (lf 3293467) (lf 3293467))) (node (node (lf 6641530511650192507012) (lf 8855392002071987912728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 98964503085108) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425541) (lf 136347898544234) (lf 128108474425541) (lf 128108474425541)) (node (lf 3318163) (lf 7305586270103599759372) (lf 3318163) (lf 3318163))) (node (node (lf 10537312397) (lf 864776897476165660) (lf 10537312397) (lf 10537312397)) (node (lf 12027628456416746422278) (lf 105560230330426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175177901) (lf 134700106907668) (lf 16175177901) (lf 16175177901)) (node (lf 819740903148535836) (lf 7969876236634862157862) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 4630585349) (lf 1080969473014235200) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 864785693569187884) (lf 15503646887) (lf 15503646887)) (node (lf 46734814781461) (lf 8412724209487914467392) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 1130514568553513002) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 774702707247513624) (lf 647199) (lf 647199)) (node (lf 11216124835161333678124) (lf 9150449850652492824628) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101304989) (lf 981901275455766612) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 1130534363252768862) (lf 3309867) (lf 3309867))) (node (node (lf 6715326495144419672198) (lf 774704901707366428) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 864791188845625398) (lf 69823350956087) (lf 69823350956087)) (node (lf 65427854647335) (lf 137997836484616) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391851) (lf 7305649324896429572116) (lf 3391851) (lf 3391851))) (node (node (lf 10671579287) (lf 8855355975473992138780) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745161) (lf 112157300195386) (lf 57730333745161) (lf 57730333745161)) (node (lf 16108085478) (lf 1130496975025029142) (lf 16108085478) (lf 16108085478)) (node (lf 1026915282369413164) (lf 1044942872669356080) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 13221798021) (lf 119855223881735) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 954857687458938924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834291348) (lf 1080969472141819968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 134705744511024) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 7822239225953552613400) (lf 10134659219) (lf 10134659219)) (node (lf 12148056213) (lf 8486421107193269551156) (lf 12148056213) (lf 12148056213)) (node (lf 15101321375) (lf 1117009264277127252) (lf 15101321375) (lf 15101321375)) (node (lf 3195205) (lf 7231871349203642138632) (lf 3195205) (lf 3195205))) (node (node (lf 1253525) (lf 8486313007608072929308) (lf 1253525) (lf 1253525)) (node (lf 4765294659) (lf 1035927976699035702) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 1130534357481406472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391859) (lf 8560289130689348747284) (lf 3391859) (lf 3391859))) (node (node (lf 105563720745112) (lf 8855464061865049227292) (lf 105563720745112) (lf 105563720745112)) (node (lf 981896882577490058) (lf 119855223881786) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 137999044444186) (lf 811091) (lf 811091)) (node (lf 918833285130780683) (lf 8560181070686570725444) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 9740205138888510980100) (lf 1117019160485757030) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288702989) (lf 7084369478396991160372) (lf 3288702989) (lf 3288702989)) (node (lf 53332287332377) (lf 119853881704520) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260687) (lf 1130514570298343492) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 864774699795087384) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953510041) (lf 9150566944242804670516) (lf 12953510041) (lf 12953510041)) (node (lf 6913040483) (lf 1117015861346893920) (lf 6913040483) (lf 6913040483)) (node (lf 3440973) (lf 8781623031379431981064) (lf 3440973) (lf 3440973))) (node (node (lf 120407194837147) (lf 85766739279900) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926090784102505085681668) (lf 8855464076158700388406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257893) (lf 1130512367516958732) (lf 15638257893) (lf 15638257893)) (node (lf 3473791) (lf 891797393312710682) (lf 3473791) (lf 3473791))) (node (node (lf 12013887651) (lf 7527082324569524437036) (lf 12013887651) (lf 12013887651)) (node (lf 13758931085) (lf 8456585274) (lf 13758931085) (lf 13758931085)) (node (lf 1859795) (lf 1103489671851704356) (lf 1859795) (lf 1859795)) (lf 954863185621057590))))))
set_option maxRecDepth 524288 in
private def p33053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15642b080d120a634fc72a82510b2237ec13c825ea03b386486f909b1c6e07bc150806905c608bc35886530d1e1abc328867d0c6a17ec2f88a7b2042407418082fd03ca448627d8470a23f18d42078413223b39548298e52a03b01bc6ba80870c6a17ec2f890211cba105406180d11a7e44741a580cf003600b481b901d08d9447684a86392076069c0aec04f02b929ee31a8a7b212a377c88dc1af2233408472e50958122425253dc1a905c638640348dc121fa0c0417e81b320fe397406b80e11b42079409884f3028a396253aca7114ea16c453d5117811609d40698008a22b414c74c511381ae03748618ddca22337948298de6a21f01ec001812c85870b0c061510d81360af4885c67322131dd43614c5f812a033a628cc5f18ae16c462851078ec619f2161c6810586441632b86c6a20706ac0d78dd0a203001c1d04009852e18d415e90930d820024033806b0c9636fc6e486b720a6097c2c88dcaa1ff02240458ddca1c70aac0dd90e2a1f343e487d827121fb377c0d58dc0a1f737740d58dbea1f336ec0d58dd8a11b023c0cf908ca1ef1bcc1e850f58ee61a22864c0672191423e03d80c3211e1992700ce011a660ec470250f383f209b2840c52f074d02e684080b90c6e43c614390ef854e4332876c29300d2030c849867d06ae19441a786af05c608ba840c1bb210143a64a2835705c60d3a871c2ed06a9429e85386aaa13318d4849908b212d420684c814121c6439c6f880bb05c609346af8065017239941408e49052243a432586890d56251471982f51bae4204875c1ab025943a684c81411cca09346af80d500ca199403d803b02be36da84cc0bb05c6438c05c8e65049a357c06a806505023924148835b06a6077c155819f1c6636dc4a2803b0d56192c332807b02864262873c19921a143963b986aaa1c7437c05c50e18eea1a6286fc63705120a3404982a721b5437614690db83e609b286cc7730dc1435e06190d58d32434e3ba867aa1a318d40488186817302e486650cf8c96199403d50cd8376432e1ad8352a1930374863c0c30cfa1944862c68d025d430e0e0907e817302e405d50bf81be04fa05cc0c72136392405c8e6504e2384c13a8d8f00ae02a41558e3305c60bbc6eb8199033e42fa860c68f0e961ac285fcdf101ba06ac0348db7049a357c0a1803b01aa42f6096807b21771a24853c7730cc91a1e3ba868681730d6c1a782ef03760d6c05c909b214e392285cc3e3079d429e8538dd6a16f1dec3ae509b8126426a85ac2ef06a942ce02690b182a60212857c3f507b9429e853908181ae037484050ad9d7e42ae31a9020a15302541f050a780ce0d3c1a982e3051e0aac09a8e33214b1a440f7822f2147195c35950a1a0a611da84fc77d0e7f1ddc39f509d8d66030c32b8680a12b18d484a509b854e09a284bd0211d7d02e605c8df10356375c05ec2ef01770d6c1a740b9835202e405986350122061c0cb818d033236dc6c78041013619cc32786c3035202f405980bb06a60d5c15e8e64928b07bc11740bb835202f405d8635018e0aac15390971c6639947248ebf03de138c4a2834f05c608bc35886530d1e426c6f8818b01ae039c0708dd71b6e04c40a284f31d71426e0d5909985de375a4a2c1a9017a02e4059863506ae426415e8df10d82192c35b81db04ba05d40b88944a13318d40ed8186a12f18d40d981af1bae37c484ac0e70315424e15e909181861b04847c7730cf1423602a80a8a11718d4208840d0eaf3a848298eac8cbb19743ab50898c2e1d463a886468cb71da432d87550b99421e3088647200a18a2842c4cb09cd420e2fc85f1047e1562840cdf120ff18d483ec09103154026811847286a31844804434f86a203341a7505b855e171a367c5c70bb11986243857720b507f633086ce83f707ec0fe8604a0f7111432fc70b0c5a197c3b75079a0d2198e3318778a0ef416431650758c2615bc31450738c221922364c7770d91198e33187650c5941c651d832514551c8e3bc86630e46139a2c0c6070b0141be308862ca0db07d401a506b8e0e1112834c6190c911b363bd86cca0cf139c38287770e49419630584290926130c0878458a0c712dc32047078ed61c1a386c77b0e1916062c08632a0c317e42f5901284cb0a9c132505f854a099a82ec6450ea317343bc877b0ea1416e314905989ce415e3b4876b0e4d415600e80310725414e04a836d07c141460a6904f81be047a826c2c120971aac824c7730d81411e039862107550576036815d010941163a5868ea08701cc1d581f78a82152430241f583ea07dc302446f8c4211bc820c073075540fe30f8632a07b18c40b5849aa07706e40a981dea07306e40a981e0a06f01b40b48084a06b12748109028a067058424d50318b4a1902817c4f5084140b606681e287b302541ec447588ea17d4237502b89f21902814cd4f093e355a813c60d044214b2812c47108de18848115019812a0d9c80c502380e60d941d55021837a407e27a84e2a03b01b41d5501b80da021280cc3ef07b1405e30a848b0c5940562fd85ed2027131432050118c561464807c7670e671ddc399500d897a1902805c6110aba15842b185a7201318ac803c647200b1d94801c77b0ef1400630a862c9fff3ffc1928331131d3ffe4d0832b17413ff6216842f00693fee0fc82a50481) (ReplayFast.packedGroup 6 0x21846b8887780ae02a212dc069081e0a5c061867b0c9e1bcc33c864b0d8243b416080150b520f520b8c1c5212a02e4329829721c618d40b8905308d6096c89b8e151c8a377471f8415011a338c034846b1c8a06bc43b80c3212619f41ab8651069e1abc171823499c701bc06a80d31a7642cc6b84877838a11ac722849f035e0234034909504de21dc06180d501a634ec6b8914d22a521de137808d00d219ec33e864f0ca21a6437986af046a08c41718011002a0d540bc83cf018e06341f18099015e35c212dc1c502e211ac84a80b90ca60a5c871825b0b76164461c8ddb10ee38aa61cc08b00d207bc80e8a7384be1ab4531c7750d7121de05c90e30ca605c40e2825b0b76164412b86370c6a17e42f8849f19d229942ac824f050d16ee04581c508d618d4829909500de379c7128ea7035e07bc20a90ed01aa034c6a790b31b05133e026808484b7022c235863520a6425414b826f04e209d412d85cb056e0ae42678de71c4a3a9c0d78069203a105484e44d3a20e1aba267c635081e164443b84cf00d2298c42d44cf881e164443b808b2256133c32886af203a37cc1278e2e899f023c31a867d0e92030c2dd81af099e134c6ec8ce31872015c0ed80a890ef022c6c48e0d1c56023c02b8069015a40741f183ff0d5a3a1c327836121ed096e2359095052e096c20785910b6e1d2432886af10ee38ac442c069203921de31b8635110a17642c1887714e633a2442c635110a33bc539d01d14c7127c6ed425b84ea09c4137808b08d618d482982971b0638947038ea700d2407402b84150d5a1abc32786510d321d242db8259011e18d482990951bce02a4235818d1d4e06bc0bb80db211a36aa0b8c65302e209cc12d434ba236344a12dc34b02e2022c871912d038a425405c8653052e096c6ed81ef203a1ab432786b904be164453d8de68e8f16ac676425b8c6e05c412b825b050e0d2c04590e3225a17c42fc8561038a425405c8653052e29ec8a2874714c638940f7901d0d5a193c35c825f04ba29cc8a7914d128d29ce31a85cb0b563aac676825102ea353c06a90ec94c7164418e8bf28e8f18dc12b8287052e17242ec8251128e16445f985b70e8e192c3608325057d251e7128d4f203a0354826425b869605c404590e30be217e42b081c5212a194c05c863514c628b45378a7304b616442da8a7b1c4a379c0ba817321da251c06a914d20690d2e0e28653017218d489e834b082a104c8108e98a27b425431a85fb0be203540698d252042453481c84fb08d90d2e86f817121c617c42fc85610ca60d2c05c4859a28e29ba1a5c08b225a071484a82970c6a17ec2f89021225609d442c834b08d944ae0458d6d1ace362489e901c90b30a5c31a8a63145a29bc53985ab225505c6871912d0be217e42b081c5212a02e432982970c6a05c489b8e151bba38f469d841301aa450c6b89149076a0ec47218e3b203238fc810834b2282391424f88588697071484a806f0c72055c27d81e503c20d2c85f81a6a2af19e43b98670a287455c0b891371a7638f40479143076238ec1ff80590159455e0b891371a7638f486f9143076a0ec47218e3b07fe44d627d841a82e3071489a90e3225a17c42fc8561038a425405c8653052e18dc87f8e151bba38f4209914d02e2453c2ec8251050e37dc0f582310d56192c36091531ae24556069827d0581454e047804d015105c614b86370c6a172c7238251050e37dc0f582310d5e194433e915102e227944f5c5ab13d505c60b8817301860ae4531515197f216ac5f9514f8c6a33ac5fa817313cd453603790b10c72452e026804f034d452601c865700fe08c433280150c961b841d0514794e616ac5385145881e104c74851018dd6030c32c86828caf1aac359864b0cae19943749100a287438c89b912d0172194c14b8e151c7a34ec20980d514f638fc1b183a10dc21ba432586570cca1acc03f8005046145060e2913f80de033a89ec6af035e44ee32891398cfa030a89bc1c5226b0a9c85a5133818619e433e864b0ca219943729101a20201fa898c7630dc944ae0e2909506a60d541ab82e3058a1b0432586790d56030c11a912aa25f1acc38f86e8a25b01a40358e22a25705d46ed5127846242be0f4826ca03b07bc1184653817a194a680c53d21f929ee0478635215d194e80e80b314f602e48718e19054201a46e081bb225238dc0f78d011a7e439c8918ddf045e037435886530d1e04b40a081431b420d6c892c19f03bd340687180b914f606ec894804d1c3238dc04786370bf217c42f48253049a15647308dfb0a4e0a1c2998d010159446e12c8bf49a030ffc1fa8e4f1caa14542c88d00a1fb0d8c1d3501d837629ec04790e31c3202e489391291c6e432c065901d21fa449280ec1ef223e0a840348635212a377c88d82310a5e14f47299053203a395406185910cf6193c379846b1cba127c1ea835d0755446e84a8ddf223e0a8403486350d5e194433e911b018544a615390caa24f02240458ddf1c6e41fc153802f04d9449688f82a100d2030c33e86510d5e448c034822f128a07a471b82a704d9448e17180baa1fb439c87e501da12a377c0d7846b1cb929ee05d90e31c32437c84d8e3703de35d404380b9223e0a8403486350bf217c4171822f0d5a1abc358864f0ca2194c35c867d0d1e06ec53d901d0186)) (q (ReplayFast.packedGroup 6 0x406469283dd1a8e021c13e80450c9d1946355864b0ce200f432b83b1012a18d453d90191af60f74043827d0c9f0f8c04f453980d20a5c31a8dcb1b7634b46e481eb01aa104c29e82310cae0ec480c8dc68a6f094404c80b90ca60a5c871863506b6194429b8dbd1b9633c4829824f1b9236ec29e8271187114de8718653013209441ad865104ae022c2f8834f05c602e431b86350bf2019c3a4809520a615843278539049e0a1c6f9827107c229bc01885372186376a29cc6370bb214e2327d0e30be217e431a80b90ca609441ad834f05c6026432880670e92414c2b0825701160a5c0f789450d5a193c35c825f04e209d46728253049e06ec6b58e051a66439c20980d521f242ca672c6370bb243dc67282b71d3a14f4689474981160a5c31b85f90be238940f789450d5a193c35c825f04e2381c12785d90ab233947554651a1d23634033834f05c602e414b86350bf217c404a90530ac238bc15383e11c2a38f401884130a7a430c6278879046a43ec35786510cfa1d2406182bb0b6d38be31a90530bf617c47178352a1d318d46e58dbf012a4246153903984da00cc1f04e2f839211da6c6d0ef1c7d35fe31a809520a60f741fa8d7e8a7318d47128e2f20a6172c71185311a2509461ad8d8d04a242440f780b90b2201a4207808d0ca60a5c31b834f05c60c0c4a286ad0d5e193c32886b90e92097c13882b50572316462d8c570b6e18442ec85890a7214cc8088c469b1b02e4848859120720944207808d0ca60a5c87190b3035206ac874827104ea0d6c6c6824f1bb2439c6b54d8d8c6e17e42f885d90ab243dc15b8d130a6636348738deea1ef313c62885ad18b543a60f7806904be1adc35c864b0c9e1b0435690e9057943b61878301069d42ce0f7827321d9424605c86530132023420782512072424487b90b32136444c034829721c618dc2fc85f103760d6c1a782e30602077c88d90e7032e35c46ce827d1bee093c12685d90ab2391c69d85cb0a66050c498511b811a43ec883c0c30cfa19443468134a1ef426c06a80d31a7635c485bc06d02ce133a859d09b216e42cc87d50b780d20a5c876853b03d6172c6fb824f1c8d42ce84d81c120fe03846ce90d1031a01a414b835b21ce0d3c6b882e30082026c33886730c96193c35586c3046a0b042d485ad14ed424612880690172103c04680990ca60a5c31b826f21be43bc143824f049a391c69d85cb01aa14ec0d490e721f540e612880b90132194c871903921de36fa81cc08d052e18dc12b859103de33c4129824f1a5a36ec14380d504e230e412f8a770b5a375635c9109058133c631b85f90be217642ac8dd519cb172c2998d1299c70134533d03708e129961388d6a90b72e345c485ad1705128601d807a84a302e4871865321de38542c8863706b6094412782871be609c45178325147d094631b85f90be217642ac8e2f0b962fec1928c50813344dc04c41719c4a14f4748409982e2071484a80b90ca60a5c871863521fe0264128825b0942389404a85bb0a6e16a453d90191ada0f7470f8275008a0f8c160910b013d1c5e3ba86728a7742441604537a1c6194c2dd80b90c6a414c71185311c5e14dc29d45bb81a629ec6b6453b8172438c31a90531c46104c8968653052e16ec16086c10c9614ec532865994f6437a2ddc271049e37ca29bc5ad14f6437c6b6827514ed128605c90e3038a42540b8825104b6026487f86530c6a14cc25090530b763aac138824f1c0d128605c853d03de01a432982971d2214dc2d9825f0d6e1ae4325864f0d821ab44a282e3069e0d5c15e80d3094116ce05c853d0ca618d42d985b114f6437c6bf8a67146a034c0ba90ec8a6f02e429e865304ea128653d8d7e86430b8c4a2425b8c6a376c6f3853d20a63792128c099038a425487f81710a5e194c87180b9081e164412d8ddb00d214cc29e8def1bca0c84137827104ea37646b3825100ae34bc06a808f00de408c1d580ad1bc60d7423383e3007e37ac1e883bb0df201fc32c866e8643071484a85331bde07bc034829704be1adc35c864b0c9e1b04356894505c60d3c1ab82bd01aa0afe1298d2e84b702e404c81c502e2194c87183390642425487f859104b638ac2358e230a6e14c48968e2f0b22103c14b8637094209cc18e853b145e2ffc3258287043216b43608aa5065a0afa250c6370c6a12841018271050e299212dc40f0a5e0a5c31c86370c6a17ec2f481af093e33cc2d68cef0bb216246728c7f0e2e388c8118e1f08ce0dec12d47178c6a216c1b183d50de6193c33d87170186135406a84e51a6e1cc68a690388a7719e435b825f04c207b40ba8df30186094406a8d36864302e404c81c5212a43fc0b8865304e60c82250c6370c6a33cc2d68cef0bb216342c48cf119ca146483990030e610c8629985390a7607bc0348591052e18dc31a825f0d6e1ae4325864f0d821ab44a282e3069e0d5c15f85ad14ee33cc5ff8287043a128419082031a1a14642f290b70e6132f618e8bd884b7115c65e4099838a425487f81710172194c14b90e30c6a38546ee80690a7a38f4829846b19c638fc722840f035e127c06186790cf619f4325864f0ca21b0434c86f30d5e096c04c822f05c60d3c1ab82c50b5a16a4679409984de18d429e8e3d20a638fc2078011002a07ac0bc83d5079e37dc0c685b10132) (ReplayFast.packedGroup 6 0x2fcc26585671d7908ee3e185fd0be218dc17b823b21e6090c17e8287103d19a63e185fd0be218dc1ab881f0b820bdc11d8e2e878f29946f08803078e17061ab86690b822ffa1e3c2b314ca378440186cf1bbe0a5431b83c71bba43fc41282871bb609340f78d2f04be035435b904905790f1e5328de11006208c18283c7055237c441e882111130c9c58f48218c6a2082401c3c71bbe29946f0829505660b8c11d8ddb05fa200c1548df11bbe18d41ac882118b520f66f8863517fe208632190211bd9207e5178a77067a28fa401c0691bba43fc0f78a7312890f1e5328de10566207c6ed83c710060bf4410481f9bc21f0c8798825103e28bc53b833d05fa28fa40fc637103d20966f08637103e1b3a411c669173d1b3e3678a2e90070acc3e1822d078e0bf4188830f10051f0e31b8093011e0a243e148218c6a06e40de81d51b7237b41728b8d16de132c5ba48039042200c06748219042377c5328de1052a0acc31b834105ca29dc4448d1f1b7204fc017826d1bba0a1c61c824f043a37bc2b38d0c9043377c5328de1052a0acc31b8a2f10422cdc5fe82e51b7204fc017826d1bba0a1c61c824f043a37bc2b38bea878f376c0348ddf14ca378414a82b30c6a18dc85a883d17fe2f64517882510462e7c19f8b37215e1acc35782fb06021c7c3b18aa511da195435d82611bba09b401981e903e60a340ef819f014e36541ef8bbf01f603d46f383c7002d20f685a8a65216601bc6ed8ddf1bc20acc3348301107a03540ef914d1a5d20f633482e3052a20f419e888b019d42be03490ae907b01a441e82bd0d8a1d8c35790af928a08bc8578ddca16b29940dc90b39bb637842fe85f11b720bdc1728669166d42560dd8352a1231abc1174e2fa1e6207e12182868d9f29dc1a08a1a8cd319a419d834118b519a65c6833d1699170619f8b3685670ca45ff85e90bfa17e42f8863714ca170470282b31c9619a45cf833f166e0bdc17d824304962a946fd8527040a2faa334c26f205238dc7028dc11c960bf459b81b71c5e0b941218e1885670acc5cf830506662a92159ce0517fe17f42f88637056e2fec159833f166e0bdc125823f04761b3a159c2b5056609bc8148e051046207c6e18e39212a09c413a8e1b1bfa35dc0f7824d033a098c6a18da30d7638040a187630cd201ea2e0cddf065229946f0882517fe09bc31a85c1019a42446ec827104fa37746b3826b0552007c6f880ad0152190c6f684e3082e2fec15b81db173d42461948a651bc2377c2e0882504de090c1268d2f01aa42446ed8de11bbe0a54411881f17fe377415881ef0d87098c35d86b90ec61dd435786c3128a407419f852f1c230b142e485be8b830a541948823104a207c5ff826f04d237741388e111bb234bc121824f01aa376c6f781ef04c61aec35c87630eea1abc3618945203a0cfc2978533058a37c42e485c0a12b090c6fe82711c9540a60489028a12307cc135507383820d52814c26b04d200bc066907e9d2b0ef401f807e9c5f095c87385391aea09e46fd4e11849a377c1388dd89c0b06fc84a419d812218d40ce4e01812218d401c803b1aee368c0cec0e1033a06226c6c2af00891de63bd877920e535ee6ee85911bcd35ae8148d2e99e317e42f88ce58b8e17142c1855c84a31044206825094eb071485a4a6f81c2430a532c045128f0abc866485980de0714177813e8e931dcc35b45398a7229946b8465989e211ca329c6351c7e414c71e464f80d2251411a853d1c79192e3b186ae8b77050c09645b381aa034c692453984fa09d46fb45378ec619a2250c06909410d2e2c88e2484a338948298e228133019c8834045a1c602e431a8653052e026412880451c4a36f42dd809520a6019c71184130c963854045835b069e0b8c1f080312186376c0d580dd220d0116034853704a2026405c8653052e438c31b85f90be20114127824d0bb2156429c8eab0b9614cc86682a71c7e0d2c4a34539849a093c31a90530b6614e432c88588a7318d482985b30c96193c14b85390b96454412c8e468b6714cc29e8e9c8a7343b40348d1912620d2c2da8d3b1c7a36fc7238143076e36748a481bb06b644946b840458a6e094432990e3017218dc2fc85f1008a17642ac85391c0e384432585cb0a660a1c6fb834b10b114e62fc85e90c6e149c12a90ed0b6614e432582870e92172c2d48e4704e221623a4c09514ea09c413e8e3d1ae2391c29e804d1a0602b428a83f91c75192e04a8635212114e631b81710a7243c442c45b380da18d48298eab0a72172c53a84cf21bd011687680690a6e094404c80b90ca60a5c31a8253008a414c6e58e071a9e07ac06a803d0a7216cc16082bd0b520d5c11886ab0c96199403d81471d4a06ec32845b380d21b0432586ab224608ba29cc26f04e2426c71f404584a6094405c8653052e01147038e050c9e104c29e8d331c0a01a431a8a7b203235ac7009148808b02e4329825121da01a414b90e303d601146a78171228a3a4406a82310cae0ed43a48ea4808b07ac05c86530132094429c90e30a6e18d404a80450a7a35fc1f0808704fa00c42d990c304b50116329864f03d643b403480b9052e08c4355864b0cca01146a5803d00f6051c74a874983760d6c328c4fb03c9193e06a80d314f63492022c0b908261aac3258671012a194c31a865114f6))) (q (q (ReplayFast.packedGroup 6 0x3340328299068e375c2e3852f0cd308c4359871f0d02030c1bfc0d51b810d1e0e58dbd053206f46e890db036e36e431a83471b96127c2c88cbc868f0b0c0db8db9011206a406280650c6a414c1ee83e11b920f8c018802106ba0d9c29e8dc7007e0ec41d086e10dc61b943b987750ec61b74326867d06fe005c061843b01b603446c98d6502be067c09042c3819a03140f481ef04da36fa0e5c5fd0be204a416181cb0cd20ce417b8821068d20960d490ec868f0b941a380dd053e06a403281bd1cba412c0f5914290430b0c0e5866905ca04a42fe85f106720bdc1a3829f00ca03544108877037a3afc044829f0c6a4264722831f165e2cf44128b36a13306a406680c50c6a09b4134803304de0f84849840f1d4d21de032829f05ca03544108347011206dc0d480cd018a21dc84c8643082a43a284cd099216609bc1344821819a171c2e2852f0b92208411a4347853e06dc0d480cd018a132485786ab0d5e1dcc3b186c10daa0d1c3218df10b8a17246ef80d50589412e0668877063e42d243bc63521422cba334c1b7224237841618669025203340de85c10396019486a887721ee39e486980d5209543de0db8de1011219a409481a9082a43dc86951178b2238e287bc2a100ca035406186790cfa1dcc3b186c10d5e0b1411885c90b5214bc87b4877836e37840448669035203340628065039a434c06a8293209639e420a909304de09a471c911704e235dc43b8dfca0970a4c06685c70b8a14bc2e482311043412c16241cb836e03340e581bd104243346f04821819a04a40e585c1058617f42f8912105ee4354410829321a5208633480dd06ae04a4032882104621acc38f86e9229a39b424f9148a29b031431a905307c239ac1ae8411074d208606686390bd217c42fd852f0b8e39e4299853d1cee39ac8118471104213ec31881e7207a0c5c08d845ca29302240d4869f228f0cc40bc475f8eee1d7c2f250d58cd203740d4806521aa450e876822ea243033486650ed8d661c7c34881348b83433473941cb858604a40db81a9019a031403285fd0be218dc19c829f05ca0bdc87685c10396132404481bd1cba035485e81431b62209459e831f02e639144bd826d04d2067c848c1f3051920960d480cd0c6a209411a86b30e3e1a0406183cb0b6a3a9c75f905319e12096066852f0b62171c75f4807904a1aca264c1bd1bd9072e17290ed053e04a42f885fb098e072c264833d0996448459844c9900e131c09481b70352019431a85f10bf611dc8298de7081a132406180990cfa00443b19090899306dc06a8dde839743b40d4808901ba428419e817312f6072c0e788e116f2132404c807916c9428606e808903522cf426884cb01322cc40e988d900f22ca2161c129036e033431a85fd0be217ec6ed90cd037a0bdc70d8e2b058642848a0c63521da0cec19f8bde858706f47158251019a433470d81b71bb602240d480c500ca450471985c50b92450c70a826904de386406a829505852d1631a8b45187a0d045cb5143837a38ac0668129219a386c0db8ddb0c6a17c42fd831f228642845cb5143819a433470d829b228238cc2e285c9037a38ac12881cd1c3206dc6ed80890352031403280d5058637ce137827504e235b66b688771be545060de8e2b019a04a48668e1b0be206dc6ed86350bf6190c8a08e15063e2f7c850c49f214238928a0c1bd1c5603348668e1b054609440db8ddb011206a4062806504d209bc70c80d5212544de032913686870c7c1a1513d8a6e1b12334c0cd018a07a40f78668810301940405137807a01ea896c52f0b8d44ae2e38e64a24b0194847512385360a4472550cf80ca433a88dc5530b8d444e01c803b1ada06746cd407d80ca00fc1de807c84a318d4128510f854639226fbcb8b048637da840c0cd0192031431a8e6d20a60f84735803306ba420412051078486384a87dc3b1074143e606685470b8d42f603290f30e3e1acc1178011000a42f2879c0650cda1a4488750f1882a422a269c4d3046943b631a8b71067a2cba874c0c3068e19fc3a586d6a19f433c33c50db8c6a10342088dcb20a6372286ac2931c95434e72582e51b81430e00b80c321a6193235fc68104ba1c7c35f50b59bf638dc04990daa16737c418f8e48a0f70f8472a504983e60a22375c6d90dd53fe68ab80c29c5f0c7c06190d502ed343671b831f1c952e2e049882296df2e141a08d1894ef14dc33a4a7381160972445c32d11130c94552485b8c6e0a3241ec327065a2e7a368c7770da1209638f8676904707e4152826c8cab1c7c32a48218be217ec0aa816b08e1207e212848520f51f0e308862a8e1f1ddc38747698ed61da2382c68101850f1e6f08e051b850ace3bb8704830f0acc5328187078d1b3e1f08e6c8477094c73b41878f8608ec7028dc300ce392c31a81b70316061c873802f006203840c68d771b46021c0698041013619cc33887750ee619ec35b86cf04da0a3c15483e11cf239b420780c3100740840d98e728d9f35dc0438e4b1c720a4412f81ef03da386c1218dfc8cd309b471c423b9c0a1f0c31a85f90be218dc334823b0d9e208c1888305036e062c0c390e7005e076c144828d04da090c127821d0552156427185d910062224401863506822dbc5c58b7516fa2e0c42d84cb0ace3fe2401c63517fe2f645fe8be317d6) (ReplayFast.packedGroup 6 0x1b9435783a10762407470f4e7f893e06bc04480652256194c71d80d1007210448ac46b785520ab414780651c7e395471280d503de1b542de85d51d56456c74890231cfe00fc1de807f0cca1dcc35b827304b9456e06a84110a6a422a36ac1ef0b7e14bc11886dd0d5e13443b18c030d761b5412e82b7068945661d890fc8e330ec46fb46c7893e06bc044800900ca1c642e285c70b9214bc8a6914f1cda38fc72a835301aa0a441ab82c50d8a1b1c3b1871f0d5e1a0480e80c31c4a104488d8e90a29f18d48a751579772132c5d64719893e008c00486350b8a171c2ea852f229a455c8a78009229a1c64067807100e633c238cce550c6e1c628abc49f035e0224329912b1c6e391c20880d1052a422a8a6c0930b8309b401385c08e33023c6c1828904ea1eda2e0c093019d0c76009839e80470c7401180cb055e453473940238b820c7c8a68e45004e008c136431d82e605d40448065063a1c6414782af0552427471c8cbd1c96034401c82751ff2026a38cc0090c6a1c648a7c09507c200a40674719863a127c8668e6c863b127c31a831f0e32009c0118029019609b418e514d80120c7c8878e44a29302548a2c2af019d1c66004831f0e324444887c0930552033a880c093055209b4019863507c1431629786dc8e330c7c24f817302ea022400480650c6a0e7420881cb1c7e44ac04a83dd01a200e406783e3013a0a3c7fc44db852a38da0e5c5f90be2024c41182a919c900260db800901aa377c00480d101aa072c0668635037606f48808d7f228a451c26d87191ce63a9c75f831f05851c6626d9145001203448808d7f037618d438c8bd917be4314321910ea18b1c640d481b703962e2c87f9145037206ec26d80cd00120354880914722421a6c3b1868d1bae03740328635025e01e45d547198376072c00480d51716343226dc0cd0396002406a9101228e2e2c72481bb1c7206f47228643037236fc06e9145016e06a4032863509b61c64640876300f243128a3d11b1ca54516880800901aa03446bf8e55093e00240de914381aa3972899ca7b1b1142767398d77093e4272895ce451ae2127c53d8e3ea243375c73c80dd063e05f26e1cdc31b960f361e690f68d071a0c0614261863e1644130511f9ba2127c6e547578c6a1d5a88ac6351cd639cc829849f1cd94446329849f1c89443e2c88e6ca20f190c26d5101837206f486a50fd818619e43b9866500fd43ee1f183dca1f3050c0974261866e09826bdc1871af637c287bc59107a943a614d910ea1ab0e74840c5f10bf611da83dc6790ee6199403284c9807e0ec403f431d87c238fa004c009063a06ec725431d83960024066831d223e399488d8e53082206f472e431d83962e2c0048e37053606dc6ef831f21fe06a406680650c6a030c33d87750d321ae418e8e5320a6395488d8e650b22098c1308011066e05da1e6c29b063e004c00a817d079a098a18ec1b703962e2c87f80091c6e0a6c0d48065018619f43b186e5018a18d418e8e61076e13241d0835d06c641ea264c0cd0a5e14c4895431d8496072a004c1b703962e2c87f81a9019a031403286350012171c2e290f90a5e154c2e4831d052a06e40de84c9018619f43b186e52102422c87e8eab074e0d741f0508b876e37da840c1b703962e2c87f829503520194061867b0eea1a646f28e991c7a372418f80dd02fa14ec24f82751afe3a42264c63703962e2c0db86350992379474c8e3d1d3a103418f8e911afe29ec80c8275051239f41de8a20899318dc0e58b8b036e104420584c91c8a3af4753831f076e29ec6c4828904ea28826fbc06522650c760de8009039603342e385530a5e43e40db8b8b21fe06a403281bb213239dc7358e73076e104488083a4801306dc0e58b8b21fe06a403290e3213200240de8de11cf238e473981b91bee370c06180dd0cf642043ba849f0d320c740be4009a1aa072c5c590e32132422c0048df7881e43a2004c1bd0396438c5c5909921aa422c0db90ff0352019406186790ee61b0400486431c8a090c87b8e0c801306dc0e58b8b21fe438c84c81a900ca030c33f874b0dae06e486a8345001236fc18f8db8801306dc0e58b8b21fe438c84c81a900ca030c33f874b0dae43541a286790ee61b0433281b9211618dc0048df7048600f414382bd00f614e40a1908d1b3900260db81cb171643fc0d4831f030e0964004508b836e072c5c590ff0352019472481bd1d7e422c06186790ee61b0488390f784e20af286ac065036e072c8718b8b21320d6486a50e98c6a105420981bd0cd143565c590ff035206f46f08e73037232f46e180c301ba19ec3ba86992102127c8a35081835232f4061867d0ec61b9484090b585c60262857d1451d42102c75650a18cf2030a84eca7b1cd9426689182951c71072e0dc81caa09743fc6ee81ef0db9371e31a840d0822444265ec635081a104473690531cd521de43b82a10546386a43bce33053e39e2410ca7b1b1d19a688a8ea686ff14f480e43478a7a43ea161c59117b1072e0de81cb036e06a406680c500ca36e46de8dd101120b0c86d83471b7e09b4019837f1bae0a8433480c90a5e14f41d58dc886ff072c0db8db9037a37440668dbd21b60b0c04481a900ca171c297837f0dba0a4c6e046dda13a08c21a3c1cb037a374486d8dbd058606dc6dc80890352)) (q (ReplayFast.packedGroup 6 0x36fc06e8463025e051c7214d0180ca388c2358dbd01ba118c09781471c51208603290d31cb237040a381328d03081c19682bc89b713c47144349854602240d68065018619f43b186e51c7e38541a48e3d08d61a021a4c0651a01008e8558022868f13c427142b7835a0224032834917160ab488d8e3d056e0d1c37287630cfa136c0614349801206b435b8349056e11ac23185c11c2a390c6df8719828e1b5e17290bc856f0adc0e58e3c856f0e7420582b68d6f0a5414f8e18869300240d6808900ca030c33e87630dca1abc1a386b71c7a0d24154912c8d6f06b4044846b0b823854340c29d1b7d1706154914c869301947118e3d01260aa489343478c6a0024271806506360d8c1d3839f0a5e0ed42e382a909e2390a18dc39d056f072c71f429d81ba09861728098804718d401182b704c2414c74c831b06920d14739829d017a440a14ecebf068e0a74209808900ca07bc29e86dc868b0d2404481ad06890d260689132868b3afc14e863520a63a64209809500ca030c33c87730ce2397453d83df1b110c6e01182b71d7e18d413090531d32104c04a80891c8a208c71582a10a7a0d2418d8e73035a0d121a4c2b722850d161a2863520a637dc74c43458c6a414c74c83b120323a1a130c2b722860adc7538261068a39ca1a3d0e31c550d16011804486370024032809310460a9c84d8e2b04da0d541a9826f054207a41718357045e1aac3b986c1057a3972130c023056e3afc207808900ca06b415180c30cf61dd434c86b906362e2c7228591063e0984131801102ed0c6e15b8e2b00463afc2078089035a019415180c30cfe1d2c36b8e5d068a172420e83e3063639f420780c30cf61dd437985ab0b5a0f4400a86dc868b0a8c06186790ee61b041ac82c4856f008c35b8349068e0adc1a280d121c642721a2c34900461adc1a382b701720a7404a90f1035e02240328635018619e43b9867121c6392c1ef909c856f06bc044831f0b82025431a83e106ce0d7414d825720a643c4032863701861c6433e867f0d02190c3b1874b0e3e1b9436b874d068a29ec1448a351cf216e441082b71ca539e631b8bff0b52300c12585d8904301942dc83a1056e0ec47274719a1e20a6c03280c30cf21dcc3388e65012a18d441083df84ea43ec53a43478d6e170401186b706920f7c38c80950c6a0f841b3835d051e43c40d7808900ca030c33e87630dca011401180b900ca445470d83471cd11c6612b833905611b0e1d8839e87bf1adc004914e869318d435b9053001217c42fd834907be2e2c71c82ab06aa0bd423b43df80460d2405c86b7012a43c40d780890c6a0f7c361828f054e0f8488a8e1b1c960d9c29e80d50e3239a2361c3df0d6e18d404a9038817302e473c43df8046392470a82a10d6e025431a83e106ce39fa1a4c6b707be0a3c06583490b8329ec8ac4349804617c431a86b720a602541f08367006243c40d78089001201942fd80c30cf219fc3b9874b0cca1b5c264864306360d24171847708da055c09f44c980ca3a842648e8e87bf1adc01190f1035e022403286350b820f7c5c5911121d2030c80c907b1c75170604a800901a2170489543df80460ce443b86350d6e025487881af0112019406186790ee619c41ef90390d8529d601c809e8d87190c01185f10c6a1adc82985f90ac2444470a853d06362fe21efc095011218d4724826904da09bc01981f307be384c1f183f5007a027c6c746b7893e1adc53a849f0d8638fc35b828f00463ab487881af0112019418f86431caa0354061867f0e961b5c73ec359068920b627284d88d871adc14780cb018e008c24f8ead21e206bc044800900ca0a9c4118e6d1c4a395432180d5018619ec33f87750e961a6436b86c306920d1417182e506ae447c0aa81df027e063406b81768d871adc24f82a7063639b235bc023093e3ab487881af0112002403286c31c7e0a744168e6d1cfa030c33d867d0cfe1dd43b1874b0d721abc36b90e30d6d20b671f831f0c8620c441680ce8d87008c24f8ead21e206bc04486c31cfb035472a4a759b1a39b235bc29d0012389453a8e6d06aa0b8c35b4a759c4a07bc14e81af01120c7c321825d065e0d12361c0650126208c1368e25004e00cc0f482a10dba14bc1d581708d6f01944a2402381120024032863500461adc361809520a644041f08e991c8a0d9c743803f076229ec6c480d1229e0a3c1568e5d1c5609d40f7825d00fe14dc35d46c38d6e008c04480651d4e29d414782ad055e0aa472e8e2b1ce6391406a81ef035a39f474c8e8b07961b0c5ff4e8b80ca030c36e86790a5e1dcc2df90230cca17547438e951d7939f620586dd0a5e14d42df85d51d7929d635b8ea70046022400485c50baa39748a68ebd1c8a39f40d6910314ea39ca73ec29101aa171c29780651c3e3a6488d8e2b03de407436e86af07961d8c35d82629c3f0354205908a8d8f16fc2e482730a751ade0448635035e127c36380c7051e0ab415782a90d6e38e488a8e6d1c96386c1ee83ef07c203548ad835d1c3e39dc36ac52f0baa16fa35bc6c705520ab414780c7093e06bc01180890c6a1adc82983dd14f60fbc1f0835d1cfe456436a85d5082e455c7458e7d077a3a72745c3b707623a2a36ac0650b7e14bc70f8e230daa394a70fc065082244ec70f515981aa03446ba4e1f80ca) (q (ReplayFast.packedGroup 6 0x171c73f852f0a8e39ac8458e76868f0ab403881cb8046002431a831f102a033a0b8c2ad1716171c73f852f0a8e38f48458e4681630c6c18e80230112019431a81cb10ee030c33c867b0cfa1dcc3ba87630cca1b0434c86b90de61abc0b880b1068e39ac70d80b920a639b480e90f70a5e0d848118e68868f008c43b831b011218d418f8bd902fa004412e82751afe0d1c1a58e32868f0c6c0448023063e05f400180d70c6a204c5ef800900ca251480e807b05c6193c0a0813f224102c60b8831b011201940e58877018619fc3a5871b0cf61dd437986790ee6199418e80230c6a02c47358e1b1c72414c7368347204639a401f836100fe0f3c1dd83e31ce2106c23184e509aa39ca1a3c093018619ec3ba86f30a5e1b740f4801504d60f3c13783e30a76172420e40b182e20c6c0448065039621dc061867f0e961c6c33e87630d1a008c0588e331a020f32058c1710636022403281cb10ee030c33c87730d820c7401186350692024c1a3837f019614bc05884c90c9e33cc2d4853b04de0eac019826a8c9f18d42d885ad22562f62264c67f0e961c6c33c87730d82002431a85fd0be242ac74c864319e6135c2d484e5058a0d5c8a082f702aa0792058c31d0112019406186790ee619943ab8ea10162408c03f8e8f07763ae21a4c1710396008c0048635056239243298e3d078601cc1a482c30c862184067437f8126030c33c87730d82134c36e82e303d24504135826f05790d1e0498347063905c618d808900ca072c43b80c30cfa1d8c357867b0eea1ae434c86790ee6199418e839d02e2132418f8e1b06fe02e2264c5f10bf2158401180890c6a2f645ef881502fa05ec5eb801101b606342d8825d1b6e1324137827500ba02a46c741718be2072c2fc839d0ac221dc18d831d00460224032863502e2386c71c80b9012614f467486dd19da07a42d583a584d609bc29d41718046072c18d808900ca21dc061867f0e961c6c33e87630dca0e947198171079b441c71543a58046072c2f885f9073a158418d808900ca21dc061867d0ec61abc33c87730d820c741d28093079a172429d82c504de450413582e303d208ba1e6c5f10bf20e742b080230c6a0f3429e874719dd0f36011839d01120194061867b0eea1bcc33c87730cca18d426490191d5a0d8c1e643a5873a18d4724864f0a7a2f5c1a08cec868f09b41a3826883970c6c044806503960e9489180c30cf21dcc33288211cd6386c0f78e7d0b7e408c2ea8e691d2a39da410c08900ca030c33d87750d721a6418e80230c6a0c7c5ef881502fa05ec008818d04ba09bc13a82711ada0194061867d0ec61abc33c87730d82251473e833f1c210e9600483a50b8238e21d2c31b03960c740118089001201942fe85f1052a030c33c87730d82446c3298e1522220e942e485d5058a391c1ab9141077e0bdc0aa86511c850e960448065018619ec3ba86f3004616fc73e841d002a42e218dd0ab2189072e0e59123063a008c04480650c6a030c33d87750d321ae418d8e1b063e20540be817b002206346f9825c863719f43b186af0cf21dcc3608065128a4074171852f0a6a16fc2e485d5058a450473b41cb873a0c74011808900ca18d40e583a51c7206b406191110cf60edc1d887751c8e38ec34c86f30baa4064678831b079b0f3c1f1841c868f07a41379126863b0c740228ce5063b008c04480651c9606b46868e650546030c33d867d0cfe1dd43b1874b0d321ae4379868d0e360c74729911d068e2e2c1e68e36868f392c73281ad0046386441091071cb90c7672581ad011201946868e650546030c33e87630dca19ec3ba86f30046002431a909b171638dc18e9103076a0d141a38e58a13739940b891169a1b392c0d68d0d17160ab48a38e370b8a0c742ea83b71cc1343672581ad0046022400480650d6e3864061867b0eea1a6435c85c11c6e343484d512d863e0b94597511d8c6a4472895c33d05893ae675c8467053a375a058c08900ca030c33d87750de61a640118037000e000c0028039079e05e48938d8f07c6063413780b0a24f022403280c30cfa1d8c3578023212608bc1719140904311ac2318820a23700242e047478e8e33a288bc39d0be217e42b086351c9638647328e5d222b190c29e8cec863b02240329123018619f43b186e50cf61dd434c82570046343418e511181120194061867d0ec61abc33d87750d3219e43b986c10cca008c70a8e391cf201fc2978003000a16fc0be822f0b920cec1624cef8c6a33d467785b119d5440e72590fb1cc91b8603f86650ee61b841cf50fb8c6a0c7c3218bde9bef01946fb42c38c6a3a647228ebf20a60c7c1618ea6868b008c0448ebf1c8a0d1475390e386c643da862c1ad035e39ca269c4d30185427614c894490bb18d4049911710b9426e0f78e299c5205ea83dc6e320731dd437943dd812a0f7218ec31d02f939e603280c30cf21dcc332807f000a1b72678c1ad00460224009836302fa0c7c18d4ce5855e002486544db873a33c21d2c5f90be20a3c672417188260e7431a800909c6019426d835d06c63a940b88e7907493a9631a90a889b7104c31a800909c601941cf83a7076a14f426d4e9da2a22fd2745c2ad229d3a0e1da83b11d0539fe156911a9cfb0194862429d835a022414e4e79876a13c47524e29866e09726fbce3d08d6) (ReplayFast.packedGroup 6 0x1ec6ec8037007e07cc01a83651bc50f7e009800908d637b40398065028204fc1718467045e13646f58005091201fa0b8c2510026061c0b88b8b06923814327831b21d20d2431a80910012062c07080d71c0a0e748578013030e01941ef808d018619f43b1868d039613342c890f91b6d133603290f91b39072e0e58dd687bf019471f8dcb1b56022c0a190c682e3094443b83df0c6a00242f88e05073a17ec329825110ee05c41efc39d215e004c31a8df11bce376c2dd853d011a004c6ef80d500ca1b7484581eb1bde093c6ec4251802600241ef825100e20ab473f8de50122033a128c0130c6a16ec85583df099a024470280090c9e18d40c5802501c21b8c15486b700ca1a7c70a91131b7a366c715808b02860944847469f87be13340488e050012193c31a818b004a038437182a900621adc363868f07561a7c0f7808b00ca14bc73e901d081a1acc6e88db10e3e0b940a190f28dc70024067468f9b921a3c6d446c79b3a1a3c6df44cd8d6e004c6ef8de71bca376c06a84cd08d6118c6dc8deb03621c62266c013001217046ee81ef011a377c06a8065004637b46e38e7d0d8d0f7e0048635099a02440c5802507be136e15680ce87bf0e742668e050cd2193c31a80910012062c07086b709b60aa41ef86d59c4a1a7e6e58dab0d1f0b940a190bc8cd3004c00486350be217ec01186538cb2138a327c00921ce45621efc3630816023435b8635012200240c580e101ae381403280c30cf219ec33e87730eea1d8c332864d0d1a1abc1ef864f1b7a43e46cd464f8c6a0244004818b01c2035c702806503de005c01d8d9305ca25121efc635012200240c580e11c0a36746df83df1c29133600986351bbe379c14a808d099a0ab42e3852f0a8e37bc70f85bba042008a266c0131bbe42ac0098ddb09b60aa46ee81ef0816023414a80d500ca008c6f6915b0dba1b546f744c9a246426471b43df828612821e6c3e11bca00c40c5437f80ca375c7248e3303620b948528344869718d404880090316038406b8e050026061c032808d081e164470a8d9d1b7e050c172812d0d1e1d2c33f80c301a2439c6b84349802635ea1a3c08b01310d160328dd71b6e05ec719431b8362375c6e581cb8b2236fa0bdc2e50b7505c670290d4816b392429e8e14816300ec057c14300f501e686c8664804706c40da8dd11c0a37b2009ca650026035401180af00f242ac8818e5c80f3008c00980d5015e18d48ac90ab1c96399471b808f1cba208c3218e19222e33cc72980b1204633b472785330b52398467a85891902339c03c83bb06f6249472c8493197d02c631a801301aa392c0578e6521563974321802322b2023c71b88230bf217c42ac85830842107464084fb07fe39641dd8e4e815f004c06a8023001218d405791591c96023c18f8813019e0ab470c80b51ca602c415b8b2f21a60c3c474813f08ce037c72c81491b4102d600980d5001245640478635004602bc725831f1026033c1568e1914f6395405b80b3011201941b180b1056e2cbc869830f11d204fc03c80d7073e05f487086e28163002400980d5015e392c18f80230c6a45640478813019e0ab470c80b3016a02241a240138026011467280138026008c31a80b102e243c40bd831f17b22f7c2da909682f7004c0b890f1063905c60588013001205c40388e7f055a453c0e58e6b081639b20b8c01302e232f418e41718c6a40840b88635004602c418f88130636004c0048e2b1d3205ec59782b705ca374418788e9027e119c06f8eb1029236c20bdc31f004638ac05f80c10112002403282e3128a0bf4180817a82e3008c058817106360c7c1a382570c6a18dc6bf8a7b04ea0a24513434781620c7c011863517be004c2668bd3081a09444098009068e2cbc15b82e503b6077418290db130a23a454e813f01ee037c6d54347804602fc060808900120d1603285fd0be20b8c17b894502720bf40bdc6b30e3e077c34f818d02f50c6e0b880b10026104418d831da15639ca18dc0130822102c011831f2156095c31a86371d4e29ec1448d89058709d45134171802618d40b8911d081a446215bd141168905c6009841121563972058c0130c6a02c487890ad0826103c81086350cd102c600980090b8238e405886530786103415b8e44816310448558e44815f170471b4013802601146728013863a008c04480650c6a0c6c0588b8b2132030c33d87750d321ae43798171068a0d2416180b91cd6414c736885d0b2243dc1e98013002a0f8c0bc825f031a09bc13a80af1aed0b0e84c831b011218d418f8bd9102a05f40bd801101b603740c6825d04de09d41388d7f068e370c87d8591058611ac7484349868a05c418d808900ca0c740588b8b2132030c33d87750de619e43b98671004618d41a480b921c639b404a8a7b07be35da1a4c34502e20c6c0448065063a02c45c59099018619f43b186e50cf61dd435c8699004618d418f8bd917be20540be817b0026004406d818d04ba09bc13a8271068e16c41d343479b6e363c709805b01510d160b8831b0112019418e80b117164264061867f0e961c6c33e87630d1a38e41a28e49004637dc88382c2868b02c45c58e3902e2392418d808900ca0c7484c80c30cfe1d2c38d867b0eea1bcc01186352042441c1a241718636022418e80b1171642641568171068e))))) (q (q (q (ReplayFast.packedGroup 6 0x942058c093001234fc0b3824d0162007c026885b04d502c6004901b1a7d02be009800904b609a40b880b11a6e385471582c3015e43ea0b8c0130bfa17c431b81b9039a0bdc0b8817b049a0a1c8a940b18026096c134840f056217f42f880b1011e0ad417b817b00da033a15ac40f0162023c00982b1227d02c6034825b00261adc0d6808902e20b0c6b880d30162030a134c0090c6a18dc6af8e4921663afc126849f050e384c12ec271144d096e1e38e3684a338cc0349092846301a41184177812618dc86e8268816b0ca44be40138026024c154826d004e033c0098093055209b40f4801f0d6e17c42fd81b9037a171c2978a670372002469b8d2d00d208c406e82e51049004e0d68013019a171c29780b51c4a38fc0dc825b1b9502d600980cd0b8e17c42fd81b9037a05c40bb8ce3016905de0dc852f0d6e38546df806901ba0b94412823482e305c416183c682e318dc14485fd0be20bdc00486351a7638dc70a8e451b7e127c17283451431004e35b81ad0112004c7128e3f00d207bc18f8171001242dc6a741719c7e395431a86370512360c13a80d3144e097451a86b90eea19ec06184d102e1004e31a9021074a0f1c16190b7002502be02683c7063e18d481086b7035a022431b849f1c5601a405787750cf61ab436981770186094415a837f128909460368635204206b41a190b104a105de02690370c6a408475886390bd217ec1e583c5177e0ffc0ae8e8708ba36c42208bca815f022434c86b902ee02ba009c63520421adc0d68089001234dc05a8d6b1aae01a40f7801302aa1dd435686d306920c8415b434980de023c18f81ad011200242f485f90c6e0d5c1a182e3027e00bc00e80d702fa1a743a586bd04ba09bc13880ad1a660ffc12783050a4a08aa161c31f0d6e06b404486350c6e0a24161834904ea034c51387b3145e127c1e58e2b018607bc35f42c3801218d46b582c31a490f1e18f86352042002431b8d3f1cba01b424f8167049a0a1c6fd8a2704f2133c6ba43a58c6a408435b81ad001234ec71b8e151c8a01b4034840d093e059c26780091a76059c31a90211c8a02246b880d3018619e433d867f0ee61dd43a586710d321c6c1d281e109ca13521d2c0d3011206340bc824d000614e404d437f867e28d41268286869719fc061417784de454c846818d1b62036c0bb43498c6e0a2431a8d751b12127c5138345849a14e20bdc0090c6a34dc6968d5f1ad6355c172817a84b70b9406e829f00d207bc12d431d8be217e42b080090c6a34dc6af8d4b1ad644546ab431b9ff2027a12dd0ed046d094624f911f05ca38aa0e5c969067e25f20bdc64316e102d62fe85f105ee002431a8d371a5a350c6b5912c80271ae434c849f0012350c18f80131c5102c671f8e49081e3854034867d0cfe1d8c3a586e50e3602d40588e44816b002469d8e3f1c92103c6ee8e390c86127c26b84e50e6102c62358e3d06c602d41d340af84ba004e00881ef02fa389424f8e2a801300240228ce50013004c0048635015e3784048818b00621b3c00980af078e378431a80910012062c0708da30286193c7008187011a02c470d8b8b1c7213242c880b902f6200c892417b881639fc73540b1802602bc1e380b103660c72058c0af00260f1c6f08635012200240c580e11b46050c32784a10cca1dcc34480d700ca04ba057c013001218d405780b117161324745817b203e008a0bdc63520a602540098009079a18d404a800902f6004c0328ddf21fe37c406a8413018619f43b186e51d4a0d741b386c31bc502c631a80af20a6004c03280b1016602fc0118ea50cd20d741b38e0508ca378c6f28e83007e1b82058c6b70c6a02bc82980950786004c00480b1223a379471180d51c0a062c070868e816302bc31a8095001202c40bdc18b00620f82058c6b701620f0c00980651be2377c6ed825b0826035475283671bc60ec473c8657001a08c2058c63520a6004c004806522023a94018836720fe378c6ef8de51bb6377401f83b101aa01fc33287730d56407429785350b7e17546f740af8026061c12880af17160d24702831b04a202bc5c583490c6a0244004818b01c2193c70290e900ca02c46e58dab1c7e00ec0a1808b219e030c8788171a0423a9a058c251015e2e2c1a48635012200240c580e10c9e38148748065011a02c4061840d081e425a058c013030e2e2c0e580650cf21dcc33281710b2202c46ce41718cf21dcc3328065016236da057c0130c6a16ec128817110ee0e9431a80910012062c070864f1c0a1b54128887702e20e9470285fd0be20bdc1a580af081a103c85640afa052023431a80910012062c07080d70c9e381403280c30cf219f43b987630cca1a341a2817b06fe444c6de80af1b350dfe0468065018619f43b186af0cf21dcc360867104de004c0c382c1212616a48a086dd046a0f2400281eb05ca027c6dd82811ac905ee0328dc11b4205ec70c434b8c6a0244004818b01c2035c702834b06fd0e960098df10692377c6f38de51bb6023420783a50362008c2358db8874b03540498013030e019406186790cfa19fc3b987630e96199436086af0e360f7c6dc82e509a608bc2d481e907490f7e06a8093002600242358ded0c860f7c01780df04d6365413784a1057a05040a483570ca237aa1efc0730126004c03283df226e) (ReplayFast.packedGroup 6 0x1b4e1ff80ac8d9f148c365c365072d1b1e25e81e2880f0dac1b486048507015c14184070159134603d90bb09a11b0e069804304fa1aca35fc0d30526010c0f5827d045e1ab487287170d82026c15e818d06ae40ea35ec6b1208a04d212dc42104b6107235cc235225e0e8235bc0dd02691ace043910c8637021c18d46af80d21b72269c06909a51aae027901a8d53023470f46a78526456a32bc06b0cad11be23784708d470db4821429d853e0a72350c607207d1a7e0438a748d3b0a6461c407f80ca01fa03dc06500f508be034822e813f021c04f425f8116097a0bec08902f90e8e03583a2874301ac1d0409b810e026a1e8c08d07a10e7e035839e874f01ac1d3423380d208ca11bc069046d08d60348234826b019c09a412f80ce04ba098c067026104ce0338132825b019c09643cf811a0f3a1e9c08d07a50276043809c84c7022c13143d5811a0f5234cc76b0dd91a563b586948d2f1dac39a468f8eee1bf2346c7630d511a263b990a08cff1dcc378467d8db61b2a33dc6db0d4519e636d86968cef1cb439546738e5a1c52334c72d0e15195639687028ca71d643a1464f8eb21c02326c7590ddd18ce3ac87368a4f1dec29345e98ef61cf22f2c6d90e9d16ee36c873a8b671b6439045818e3e1d3229cc74b0e35005e3ba80168a5b1dd436f452b8eea1a9a294c7610bc9149e3ae85e4802f193400b4525854e09b226bc0692139134606e806721d5133e6c690ca899b024c82f426581260992056c08f01591326304852685c3183417043db812a0f6a120c071048109b6049826c84cf024c133426b812609aa258c6070c6511663058458895f18d425744ad8c6a12c2250c635095904fe037813e8157023c05540a9811e02a222fc6090a491176304852c88b7182429444578c1214aa201c60b08bd0f86305845a87bf182c22b43cd8c1611720c2c0910309060e0488182831302440c443cb8c3a16021e3c053206d0f160388ffa875700246af43a58012355a1bfc0091aa50d260048d4a868b00246a34343801234fa190c0091a750c760048d368587002469942bf801234b215dc0091a510ae60048d2e856f00246a142b58012356a140c06f0372055409f4269837201bc0a690be84bb0354250425b880640aa128c06f0372054c09f42458b4a0a1a11dd1090d71062e026901a82f7009401883aa82f317540b8c4fb0841030e0de84f303c1021636c86f88027004c7028009010a353c7368e551b96092412686b700ce389470382e503d608bc359871f0cee06dc87390d11b06063404380d304fa010c04d4085812218d4061806d036e059c0c5801d0109036e00b86550d65030e0048d43011a06dc8688197031a439c70280090c6a34fc69685b31a4a34a414a80670362010406d809b0ce61dd433d80c3081a40846ab40db801209bc13a90291a7502be018801d072d004e0048013015e092469740af8026002405780130492036c18f8013171605c412180091a7e18d431b8d33050e09720b8c0092069036e0098b8b0012092469d40b98372033a057c2491a85008e1228286802718d481080131bce02346f08ded004637c43218df11bbe002469785e90bf218dc0b3824d017202c46ec85d91bde149c6f185cb0a2a3442011cde102f2376c6ef8ded1b8e008c0048d2f00da1adc2f485f90c6e059c12680b9016237646f785271bc6145405780db01a605c206dc1eb00d21b7429d852f04e2036c2e340af9bbe18dc2e480af0b8a0aec15c82a9050e28ea0bccddb1bbe37b46e38de100460024697806900da1adc1ab8167049a376415a8171899e359a06dc2a91bb902e600482be815f01a42e285bf055214bc82540138c6a004c7369021015e42ac739849f0012350c03685e90bf218dc0b3824d016239a429580b901260aa4136801f010902e66fe8e4b0012350c31a86371c720a1c1388a610a2a08ea058c053203502be0048d431ce6127c12980b91c9617e42f886370bb2156473b85cb19dd004e31a9021002600240578d4f1d5a3a9c32182531d5a395471285f90be218dc0b840af815e004c004817b0162036c6ab82531c5617e42f886370bb2156475e85cb0a66314474e833d1a31036e20786b7035a17f42fc85f10c6e127c32182b705ee06e40aa82510112002412d81df03ca06340cf84e51a52135c06d872102f21b64350425b8c6a217c2d980c303ca19fc272874b0e36135a058c0b104b505ee35b81ad001217f42f88d5f1c663afc03490f1093e0adc0b3824d05c60bdc70981b903d6079411784e50d661c7c38e84d4815f004c00485f90be218dc0578d4f1c4a39547568ea70c86094c0b8c5d90ab23aac2e585331a3102be00980090bf217c431b80af02e205ec69b8e2b04a3094c2ec855904d105ee0b880b106ae17e42f8863700d209440bd825305fa17642ac82691d7a172c2998b6f1d3905ee004831d1ad6355c32182fd02f605540dc8635124a01cc04980090c7217a42fe85fb027e00bc06f846704d634a422c8281197e0b8407e8b0084a3103c05886b7035a02242fc85f10c6e094412682530bb215641348e0d1b120ad613e80d3212509a631a849f0c8633bc67985a919d909460048d6b1aae16cc061867f0e961c6c883417181620d5c35b81ad011200246af8ebf02ce093487881711b1e0134004901b1abd05c670980d304fa)) (q (ReplayFast.packedGroup 6 0x23404586fb0bd233c21cdc36d20810c26423888301120234043830910ce0e6c5ef8851098212d44268b4510ad0e6e388819511020e6c4288707062220ea1cdc309124a1f0442381951102181c2c388570c6a19042d2859f08310c260ca888107361f04197833310760c243f4439b908e1ea41cd81951102181c386886f0b46190437f85fb07be2142386c8470f5206544408607011a021c38686410b4a213443c83e786f20f9a386c39b108e17ec38683df06f621423d4c4bb17be2142386c1950f5222021cdc39b0e1a21441c4886f0e22115449287c10b4a0dd40ca88810c0e19043d4c5f110f212c42808a610ac6145c397c6970e811c361cd89250f82169442386ff97be065444086070b0e215c31a86408b0f0224046858710b50e6e42686ff06ea023404383eb0df617a41cd838714ce21ba1cdc375010e023442687110dfe0fac37d85e908aa01741ca839b032a22043038883011a022c32085f110f212c42cb8cbc8e0f0cc419687a902361fa237fc84d0e2201741ba80f3108e0234043885107260d9c1f58089011a1bfc37d87070e1a112c42d847b10ae1d74433439b811a021c699872f07d50e461c8802107350f9e1f3872f14c11e6602c83f906ce0e4a388c8471a5e21445ef81951102181c044808d0e22216c42b86350c82211c6978851011a021c50c884d06ee0fac37d85e910ee1072388cd2f10a22f7c2c388570c6a1c4c32987110f3221ea388c1951102181c43b86408b0f1c4c329819511021c441ba837b10de34cc2c387998e26194c441808d011633c2388c4250e221c1c0ca88810886120c18a879897bf2f7c4338c39097a12cc25f8711109a215c3d4870706ee109469f844897bf0224046808708f634ec42d8bdf10ae1ea425b884d06ee0f9c37f8707089634fe19880ff01f220ec3f483070f3134ee04680870e26193c69d8857096e21341bb83e69a771c3c392847b210a220a2c3c87b0b0e117c2f984b09a5f220c044808d010e2dbc42b8a75098212ec4268867168b2d142534cbd8b0e21ea5b7c4b5085611620cac1950ece2dba0cac19510de1cfc5334bd385661ccc28b85df088506560ca8b6f0ece1c3c65e8867187234bc4268bd30e7e34cc5ebc6090c812f4e044808d0c6a2f5c42b838917a534de21583cc9a5f2dbc3b3873f1a5e34ce441808d0116166c678887a9a5f2dbc3b3870f197a219c61c868f0c120654046808707d60dd45eb86409a5b08941704bd7811202342fd8635079a2f5a65ecb6f0ece1c3c0ca868f197a2144694c47d1a4b1dbc33b84ec997b220c044808d010e32f42538857096a0f341ba838907ce213268cc38907992dbe42388830c222dbc43384870c593436312847699eb10a41f04cf385920cfc1744b6f91061844423862d032a11e42408851097629d62148458903b0e2422b419596e22dbc0ca885701e6046c08688510f3212146794195811a021c0ca8a7510f6166c43b859d0b3e21bc3a2884d0f82195467a4195832a219c40e84b30c6a0c9c3f48d018c1a190253ac883011a022c43c85ab0b2e1cfc3a985cd0ae229d267ac3eb066e0ccc1be87a90fd2046c4284cf190f2165e2d58596832b03cc0ca885108fa02340458cf50ece0acc39f84450bbe33c267ac883032a214423e906e8e5f17a437d467b8e4a139a0cac0f31106184404480870cf606543d4810f0f32122c27690570c5919ee33d872f09da121c42344a78996129a65ec089011a108c2158cbc99e70224046885b084a41ac3884cf18b3221e2677c7670c59339e08c83cc99cb1424283803499c711f42764cbf8856128265ec4a910ad25164a286409903046c1704c51821e116261cc089011a12cc25d8bd697bf022404684c309722f5e42b8bd390b621425b8c7a9065620725b7c7e9064e20725a2c7130c9e0fa24a2c59f128907ce15481f304cd2c06046808707d129d643785a31289299e43c8a61811a022c4304a198b4a25163e0892586522072474c7690e8121de046808b0b3621bc43c88618a02166242fc11b08b1217616583410645216e21284a8904b0a9c839482380d21ba489890a3227200341184821811a103c3444813896e12b2401c05901551ece1d0807900fd1dee0de80ce8eef00fc06a83bd00fd1dd63ba8fc107763eea3bac3b1076a3ef2026c04d01551dce07382508ed706fc07381828ec71694204476182a204fa096c1b105ca04b23aec4310966137425046db84e207b436d455189ee19022a6c54d0aa218123acc50f0c091d5e260874f8c1619021b8c4c30c810dbe1b8836f0c090a6e045829b1c5d1d368538230834710040d180aa89b314e426c474b880e0e4a3a3c1a30c811d0e21483de829b067c0a6473d83d644dc853822e8e7713d40f24737838e04fa39ac15503bd05360a681de8e6301bc05c472d87c60272395c0d1007201ea390c4f503c51c7e20086408e3b1674320471b82d613ec318849a8e3307248a247158a5e4102385c407072d1c0e14985330b9616da380c6f308411bf67fa84151fe11be6260845884b7096c379c5d70c811bc601983948ddf0efc04046ed8c0e190236ec2930a66172c82682308d0b1b7434246e583de439411782e306991b8e26086408dc307d411546df8cca1b7687a812e80a3014480d41c5838a037c09f46db8522375412f46d98a6e01ea36ac3650729) (ReplayFast.packedGroup 6 0x1fd419a87aa9c8710044098e01019201cc749842102be07840d086f29c7f160c2104e3d8c4237ca70dc3b1076a3f8c7fb841b07c60fbc7088ff29bdf1e1c0b2849b08a21e1c24d8deb8c1638046f54de380e63fac3108dee9027100470080731c36204c1df83bd1bc63a4c7ed8dd78836377c6eb4de39c021e1c0398e1502ca39ec6f1849a90271e1c0648073004a3fbc20d8e3d090e11ec24483bb10a61e6c7ef844d021e0fbc2718183102538f60398ddf1d3638043c38fed02ca378424d4e1b880238043c383b1076e0ed470d8fe31d1238ee0b2841b1bbe38ce371849a9c370ed43c384011c2a0edc20d83fb1bbe3acc70d455f9c7221fa200c4010abe0ec41db8ded1ea2106c6ef83fb1c3538461b1840b019214bc271849d1c220e9a2afc4011c0201cc6d38f590836377c1de8dd71e95156e2af85f30ab5100670087871c76108420d8ddf080211e4243847b10a61f262608a74880301cc7a385631c66080c71c8e3d08023c4c146827d0f9138f60398da70de538ce0398e329c7738041d88ded07e1384e0648e129c7341643174ded805200643058609072e36921f8c41b0842205c71c8f531e8a03546f683f11e9937b60388f410a7a0a84209806f1e76106c1f184210b92377c06580c900c60094013808d06c61bdc2c88f4304ce09bc29d86411bda06ac26281851e790fc61f886f29c730fec3794e37801e0e9a719c24f1e7d38be01c86d9013938ae2c483949a3310a42608d189c5315f43108dd09c4b18443224e2386b6079270fc1eb1b8d386e70086409c3300a400c859d0b360e5270ac16508a6126a709c16b03c9384683d83ce9c1b0d8c1e74e0783564322702c4b50c813806064806d0c6a138c1d247b3802a00143d94dfd89fe145a6fdc4b71a011f663ec8327101537de07e844a9b9301cc0368eff0a7a3bca3c3c61f0f0e37242584def819201cc0378def09c537ce039806f085211ca6f7c43108e51af635e82369bdb18d420d8ddf20c537ae6ef86409bc7377c6f0c4510c81377e210878d8b3a106a3c3c7870282032418881e48f0f12643c346498e4619223c3c30d06221e3419687869bb316743714dd787f619026eac4b90c81374603980711b9714142ae4dc98b1a10826c7cd8f0cf5371e14986ae8caf195c1184dc383d6370615082308def0f442db85810ded127e24f817c8d6f06ac35b4dbf80ce06cc3824dbd88660dcc3024dbb80ba0e526dcc1b1026936de6db8db9114603f44e24db981ee03fc48c4db7919a257407c8aea9b63105c1ca4dab8ece36a639985169b47184c3144da18852189430245e18bc20b6a6cec37b1b37140428b4d9586f215d428b4673837621e2251c4cb0946177c2ee8593213e1912251c4cb0ce6128a6c9c6110c51363e23d85731b130dec5e94d838c4a11b26bfc2cf02160b82251c4cb094535ee2d485030b2535c62d280a705111d5634b87549adb023c04985a3044a0a2a6b5c08f0126356e10c82848e9b1d3403f47ad8ff203fc3d648178baa1082294c5290ffb19a422147d18b36190233ec3111ab635ec33e87d1060a0c9c3d847d19aae023c0498289050a168c3e88305064e1fca3e8c203060a1f443fe87670e660c9c3f78d6b0fcd1f4630a87d08ffb18ac2b8857710851e8e10e82848cfb35ec3db83111ab61ff433e88170f45355e04780931ad9205e1828d568cfb076c6b88817040635fc07982df0faa0b2416d867d0ee2405c187878a9aff023c0498091034e18fc1444d7b86520c1419987d49aef12ec2478a748fc3103c2dc85810e091e961a083508f3b140428c4791818e031404a835500251e2621284448f0b1e143ce878901fe1e423cec0f901ee1f823c2c7850f3a03f43d24d5b9ab620aa6bac3290f95356e1828d5a9ae3023c04982849adb167c1444d6b8a0215c428c4d6784320a2a0fec2e903fa1dc2252c4cb0949359604a80911abf10c425647d1864e1f426adc3270ff1355e19a87d4840304e4214900907bd07fe0ff82010c090f562058363074e41ec1ea4d53881e0d8c29e83a69a9f0f6c85484b7024d352e046840d0d11351e14f81b52271350e0f582069a7f07040c14d3b8c2e191a1fbc4bd07ee190264cc5750ae23262699c56b0ade159c64947798ef21d92697c5710a3a33c6807862a997b0cbc617492580de249261cc4bf091e217e214885e97bf140428d4b7191d216525a2c5cf14e719743b64a67951a0cb45a648c1865a230250ccf17028e3c0a4a2c14302923db2492c07308e9220e02d81249103154c120487b8b220f4236cc6d90ce91cb606880390e4213d420d818d0e5921e604982a7019d21de06c80dd1e0921be076907c90cf0d6c1a6485b80ce431a15ec50b0c46181211dc291057a08ec5394857852207b4138825e8e270704153834c8ce719cc3c087130ca616ac2c985db0c8921462478392909b09642d58fac908f0d0483c483ba00619123f4c32d15551f06555833314691ea64c1833117291c4627f85188e1b19dc3c04707897619022c3c4bb07bd129e308881e824f10c425740e181c2060a091c127003a048a184c5ab0c8d06565b883090b0e215c0ca88671106132c23c808d0112129c387867a832b065424a88808dff10ac1ef4587897218d40ca88810c0e161c4a2887a8b0f12e431a81951102181c32085871602286442645879106))) (q (q (ReplayFast.packedGroup 6 0x111e20d80c902d6078481e8447202a13141e646898abe38422d9c27d013d157e27d8dde89ab01cc15d83f11c223d2c00484270836377c03981651cf6113e6f0870087e30fc4213c4fb1c210fc62138141076e0ec400482bb07e21e546ef81a183421902223c4470841109e70882bb07620edc2138165092e0fc2213c4011c220aec1d883b70d12157c0d98411084e105c1f88783001201c40318447089e3e82223c7950c621fd424d43f1801237b41f88f50884f100470882bb07620edc344855f082210840d9847909ca1254247879b0f1e18bc3b382b3088e109c212812f09aa16cc349455f801211e4263806f1b8a3cec7b9863102ca1e6c3cb84210c5e1d9c159855f091e059423c8025003204943c782dd1c56188422384230c09157e2c7848f0abd1e5e0b2806f00e23d9420b85d51eea14f471f87968d1344d4708444f8d123efa15dce110f4e01b401480190726114c15d844f1c291e9e20084c700e601bc8408e110f4e01b415d8e189c6707ac1174e2b80e601bc2ff85f308ed38a62d6833f1a7538661fd8e148f4f05943d34e159076218c32041a1819206840af81e09c231004700c4c712491a2606a82930d12216c332800300f537ce6a8837f0c81378e1a48640911f0ecc1dc8eea8197032c0148ea50fc7433400947ab94e61f0a3c9c7931fb60efc7ef479387760ef47f644ef9d260eec73d44eb87620edc1da8fe2880313ac20087930fc61eac1d883b51bc6223c2778fe09bc71f8c3d584010f26378a6f7c1ef0d5d378e1d883b51bc637ae4318e809bc70ed41d880090c8220ec27a8fe0910b0a644424dd79c56107241dc3fd1c321072100c62504011eae3f1840109d61e4c27a87aa8db3035403980711f023c8c01e827d0db21a7a3d5c00900e63fac74b83bb077e3f747f7883b0f5537460d886d69b931de43e1488f8052006422a8873897a0e4a436cef7075a3bc2434c59f0c811f8e20084eb0f2613d43f14863805200643058609072d1f8e039806d1df63bd41d68eef0fc620ee014801907f611541c947e380da01cc77a8efb075a3bbc1d98f01074a35543d5c6f30c820ff420e47a788a61c0422987688f2b009400c860d0f291d3e680802500321d3c09247958c1604923c9c4fb08011da60148019072e16841c9455f8b421c02200c4011bde13aa200c55f08021da43c983b7076a1e54038853f1f4e205c4368fa90b6221a23c9c76908021e1c435806d0f4e38f4432856f0f263bf23d3c7690abe1004038806d0ac61e4c770853f0f2b38f4432453f8f0e21ac29f853d0c521d9441d886c8ed3157c200878710d601c4036884f09021da477087951dda0ebc1bd8efd10c61e9c210479588021e1c435884f090201b43b48efb0abe00a400c839707260f8c038806d1dc210841f78ef90f2a1e9e40b857d1b9221923cac07100da3b8477e8e110a6a21923b4c4010f0e21ac42784810abe0ec41db884f0ed218ba371c3b7076201c47f18f9f1c8a1b8c210455f88021e1c43584eb00e601b43ca855f109e12043d38ef31fb60ef41bd8fed0f56218a3d3c7872065157e275855f0f4d1eae2c484208f4f1e5420d874389821d0a3cac4010f0e21ac275802900321e544278397090238543c3842110d601cc2c48fed1bc615bc4324795880213ac3c3886b08360fec2108e0100e6182c229838910c615d43c986f31fd91e4e200878710d613ac2468793021e04543d383350fc51da63b3860f8566112a275c07309d63d5c27a840109d6183c2b1806d00e63b2c3c3886b0842106c2c4858310c621943b48479077612047a5884f07f629d23b4c78710d6184c314876d0c9a0f041ba837b109e1a5626084290799183e03680731d963d5c7ac83bf1eaa13c43c3886b084215bc2ba860e89d701b415d84eb07620edc1da8ded0d2a3d747a88f5f09e2375a34ac4eb07621a546f6806d05760fc2371c53d0b06219234ac4eb076a13d427d8f5a89d701b476784eb09ea1e1a275c06d00e23b1c767840109ea21ac2758ed10a6a15d4210860f90ca38a443144eb880201b476784eb09ea01b40388ec700e601bc40b8ed30a7a05ac43286210ac217fc23944eb89d613d43c9848d10d513ae0368ecd09e201b476682bb0d29100603684e508021e1c700860f09d63b340b586958836377c0368d271c6513ae30784e51c021e1c200807300da13ac6ef88731de5183e2728787019201cc0378479090e11ec429847509c61eac5b7455f88a237aa275c4010f0e1eac27587270ed21a540a5855f0ac60ebc447815f0a6a1e6c3cb85750c5a1e543078dd08abf10043c387ab09d61c9c34a814b0ed237cc2af862f02ca1e6a2afc4010f0e1eac700806d1aa2108420d8ddf102e1b8c2af4df39c021e1c0368d591c763bf26d4c5050991223e038806d1dc2385476f487382ca126c3058de0902717fc2f984728feb11443794701804a006409281210c1a404a2afc55f090e11ec429455f8ac601c40368eff1dc214f42c1855e880310043fa878702ca126c22888130c16380438047f59026158c3fa83b51c7221ca43fc29f0dad21ce21087f5076a0ec440985630f0e00a400c858310fe390c722858910e60e5c27f8df3111e183c3228da90ef9391640b8fe49c870ed41d88e0100e214f47138dd71f3d1fd620087871c861eae243847b0912214c3cd8115021e) (ReplayFast.packedGroup 6 0x1c7619487d28e3715cc3ed471786f21f6a380cb010caa1d6c2e846f381be007401883970dc71f241ca46d991d218b2363c6010ab91a1e1af83a28d0b0aa42e146578f66195a336c1c909c5199e19383251189198e3d483250656266229fc0ff118e120446a44cd913e227424088aa889f12ec22c44478ae615b42bb8d048887243c2b58908884f2b2c63780ff13590d262b285730ae2326a141cc951a66323a099d0c1026509960f5829f045d097621584ae84b7070c07041f18c0a101c0f1c50d0069068e587832717dd06862a29040831f07e4266414d837205320c2c0e710b1059625f88688203037c175876080c707c41204047811203740d590c2804f184c27f8dab0c55006629e8dc0801301c4037806d02ca009c00482bf020200641da803b07620edc7b48f711ef6018c7908f6d01a2011c20d881707c63df429e824f1ec616cc4038dc2808f0404004802702ca00641da806f07623dc441d8dcd00da0afc815401980de01b415f80f31a563b641d68ed51076011c00c410180de01b400482bf004e040469584f682030ec4080806f00da0afc27b410180de218c6e240c989f6182c303849a813f13041e640098202027c004816509f603243c3849a819303cc0648429079a130c0f0412d884a110a080c0090196218c27b40d98be21902054c6630c89027e0b5800880c7218c03140098506009c054809f02ca050c3c3879b0f0e0ed41d88deb0012106c6ef864100e206141fd835b05fe3e7c7e482e5100902a6013809f076a0ec46f580090836108405486e307f61bcc01380a91c02027c1da83b700e23e9c70d853f10c902a6013809f076a0edc014cd250c5d0066064807300de00a400c847501520e4c5b784e2813f059404f80f30506106c054c7c90f0e111c23d848110d5027e0368d5100e23b841bf81650506106c6ef80a906b63b9c04f864105ca0bfc18381d709821ffc3cf80ff0f9902a60368283083606146ef8df2813f032420d8ddf20260782031c83b07fe106c023c4270c8101060d9812e804f01040b2807300de00a400c80a90d0a009c4a28fc1077e3f0c6eb807300da0d240d18f2701a200ec1f180470cce01ea023c0d100e601bc7b580711f2a00ec0128717013a093c0c6818f1f0a3dfc023873d1a7e0b947da40278d0a02a44318165008201cc0368349004e068c039806d069204040d0902b0835009e12d80d90286035407980c900e601c40318027013e078c13283bf1f4a3fa4149825d0cca199c87a8717025a3f441ad872d0cda3fba132c14301aa0324039807100c63e8c2278fe7052609741ad86650cce1c5c396866d1fd5078e014801907de40645b78392813f3cd41df8f30804f096c01480191bae0fec1f783e302860354431803b00e601b41a4807b0cca199c87a8717049e1b6414980270d0e1bcc817402780e6009c04f85b304de09d40f182651f051a1e03980631e663cbc336c1b31a95096e06a803b00e601b41a4806f1eee05241df807b1ef2199c3368717220a068c78f825b07c6027c13e824f1ec1096e037807300e23d9c1498029003210741ca85c90a460b0413e8f608347218c00c81a304b51a16054886300e601b41a484f6813709f40f582930d86026c1ab86750d1a192c6a1822f05aa157e1718316813709f404d41e380e601bc7b08f8901b204b2054c04100e601b41a481e3015213dc3c941e383c6010226ac317049e0b820f1c07300da0d2426a84f703c60a0e27a892483c701cc26a8ddf03c60d6c14144f7819205ac277c55f09f60784809841a89ab182c38d84ee850701cc0368349019201c403786412056106c26284c103c240f40a0877501aa113c1dd8f6f1f3a0a0c7e3444f81aa01cc038806f1eee3e8c7e78283852637420f1c07300da0d240f184ef0506106c0c28640850701cc03683492055078e27d8e12834301cc41d8792830b032426286c682030ffc3c940a980e6218c74d8049877a39ea023c073004a0a4c14f8d3f1f6901060b2807300da01047798d490692011c024841b1bbe404a024c07300da010427d8ef2808f05ac06484fb03c101060368073019200a400c8041087611ec22084811dd60e4c0248047097a078c0f0831310d5011e3b480468093010421d8029003201cc03684411dd60e4c3b484c5008f01b403981a0808301b4039806f1dae051407980c9004a113c0208ec5008e3b6c0cc8184808f01b4039806f1dae0514079844f00823b146a483490032011c05580a90b4a1c7a023c06d00e601bc76b814501b206ac097868b0d0e0104762818d020201240238eeb1dba0a0c03680731a920d243a3404180da01cc0378ed701b2135476d81ab0d0a010226ac0c9004a41f2227c47900e601bc5b7847509ba1e1c223c84f090e214a020c041031e0402213c029003212ec4394401897a1c721f8c45f057717fc1e641a19a92378a0b2c07300da100470882bb07e2109c20d8ddf09aa0684765807300da05941a4844e834313546ef806d09ee111c0d08ec8888f111c27b84d50836377c03683af1da20594227444789ee377c22346958d2a126a344c07300e218842ae44f7898e01cc037908089ab01b401280190c1a182c693816502490fc61f88e110d12135427b800900e61c046d386408e0300240b2874e89ab1a2426a83bd07e2002415d8e1100e6111c74d81a11eb1)) (q (ReplayFast.packedGroup 6 0x15d460642778ae209da338c67f0ce109ee10f82e084ef09ec3a987330e7e1e7413b8e5c9e673ccc3174cef8c2a33ba79ac6291e67403c3ce4a1b865e286a6c7c47b1b1d3cc62488a748ddb1314376472f866629c22e7c20305c109ee28085cf04e609ec3978e5c8a370dd428d4f2f865a2c423bfc77f1cbb14042ca4a3b94760cb472e4a3b94762ada793c0f308953c8e02a81249e43401c3164f1f891231da6bdc3c31af53c062418ac888b7088422d4e918b563a4277fc32f14953bee08b822905c13be61bb847b1def419c0964edd9dba3bd602c81a69de316ac6f34eef879235ea11cc2390ab93bae282845a9c87166c7214ee18b36117276fc37702593b7605681a69db716ac2e64ed9803e00cc1c94ed780a60952252c42509493b561c284569d9f3b3c7644ed388fa1204242890496e32dc43154ed18a0616c42ca4ecf88fe120c6454cc7998e121c63c4b7796ee11ec5b14ecd84d24092765cecb18491dd63ba8ad3160e11ec57947759d9a1dd42438ac49d9b2b242408ae89d97121c6044ec992523b1e487847b12413b1630886150c262e1a75fc487118d3af628185a90b293ae62bb856d162d3a3e2618e8e9d6315dc5664ead818a0792755c091011e069a753d0a908111f4630487d09d430d9c1ed44a38792128a391c7230c893a7632d8d929d33188c11f85050afe156274ac42307bd3a465a287c29d1f10a424883de895305bc2544e8b86ce0f6264ecc9d0ae215dc6484c9d9a1215d464e4e87827e11da3b8c77120011bb62ce86ec9d07169c2ec4e7f8c46143430246a18d42282273ed00f0c5139de2848213099115f62cd85050afa117a739c6210c0907c631181f09ce312d42158e5580be016c1e64e458b363912346c5b10d1a427c69d4e53a0b2364a678ccf11b351ff63fe873892a3254419683351ca92546729895098cb0df41bd8c64900f201c1ec4cef85921d7c6774e6d86fa2f4a735c41707b939a607c88d69ccb03f4723ce470e711a8619b895e893312643504d838862360a730c32d12b928ee1998a3a9cbb0cbc5034e598aea367272ac3331281254649d832f12a11a3628185b10b25081e34682069ca70cc419b89fa9c9f015c0554e4b865a256a55ac335156939262ba8aac9c8f19a42254e4586e60d9c2c4845e9c8714142be84c8955f25541988aae9ba3374458f4e3f86da0f6a403c373100d38f610e8286900f0d9c4034e3b907a222271cc255061e406a715c32b12a537062b8857515a136ae6e08daa924f38ac641848d124d38ae243848b120d386e2b88573193d1d6e70d875a99cf13041c58ce69c370cb41938b929c330c9c5d94833801220ca1d5c03121510e961d283ab0c860ada4bec32712f938560188021024938461928a9c9c0311f4694862e9be70c945514925953e0c9455a488191020c9c4924df1865a2e5e1938b969bdb10cc01a4deb81fa207a6f3c619067e191a4acc32b12b13796310846c8db3184c36c8d7a9bc711f42408c869b4715ac6d14ddf88fa12046444ddd8bfe17cc2364ddb8aee18a26ebc5ad0ad6421a6e8c33f1519178e58284cb0cc22b3a222c5e30889370619a832d134536ae4b28331157d368619a89c89a8f1d9c3154d438ece18ba699cdbd21510e36699838c9a7f1cfc66ac7530b99185e30b85ad0c89333e66a85ad199d34ce19a832d134934162d585b119a122b607f80fd1159334e2d585b11629326e21a813b1a1932665e9876694c3017c1cb4999866a25aa32fc65f089525f61968ba2928b11f4225488991122aea476c0fd11d924961968b9491032a6c1928ab090e703340f2486b8b52334a432c7790c591da63c9876890c715fc26448538b56421a427c96306622af23bfc6530efe191a1c6c96706622b02113c38d044e115a423c61105b2404241dc5ad1a75205e2c484c8900f087422b472f8e5e1462402c47b08fa32523ffc32d182d1fd63b386288f1f087414647618f1e1d823f6cab7066225723efc7df066a0cb44cc47df92ae0cc455847cd8b1211723e2c2a90bb11eee553832b12c51ece19388988f53086c146479b8f360cd43d3c327130d1e7e2d587a48f372a7c195895a8f2f0c9c19a89828f2b255c1958a9a8f270cd4193898c8f1f0cb419a832712f91e1e308861515251d863b0878386620c944a7477588f611f45694769954a0cac4b0476192a20cac54a475b955a0c9454b474f92a60cac54b46f7881e1bda359c619108d0a6e0d6829a89ef034c35940278ace009a065c0cb09ed1d160348d468403124c10045b3808616ca275c4eb0f25128e2d584a2893f06bc24f47418c16368239ec03d1a851cb62b38c988e430ab4440471f837a1c8234fc0d10d3d1bee0448635011a379c8298de5011637745c58ddb220237c42fc85f10df51c6e2c190408e2f0f741ed842b06ce0f32380c53d0cad1bee29e856103291a5e19683271011195619383330f6917a619987ba8b2f0ccc3e243e78e0219543f887db07ce1ebc2cb87df0b421f943f685730d2d165e046808707d21bec2f485970fd90f9e3ed808d010e168c2d287e50fda0f9c3ef469794c214043a0827b0d2e14622cbc6550fe2023404585970ff5195604680870ca91c0604680870e021fc432ac59d0b361fb43ef87e514c21d1432a871707d51c0638d87010fbe169438f471b8e361f942d1871f8f5e) (q (ReplayFast.packedGroup 6 0x109c86285750aee3322213d0c30c12182c306848108fa322464181d9084d32263068dc10ae203fc4d981d91911430e30490c321961204242890d0ae2241a865c6090c164314864c48d0aea2462862c6090c1631bc2b88c74a1871824303860b21864314863cccb19b615cc63b50c581fa42fa861c6090c0e24b449b8573121d42fe303860d11aa120c56950bd8bce17b40de81b908e142ee303860b0c1a2bcc49080f7139521564e580fd12c91e16079863d0c1618347558784826f179c2f68137037a11c23d6c0f30c7a181c305860d1d561eb442a50b98bce17b4037807308e542de2de80cea16716f42ec50b1a08211da5b8c5030b5215ac5b850af8b5217321b8c60b06e142b6071803484b7096c25050ab97a61fd2378c01f0de1429e06a9136a14b168c14650a1843a168c264509f89820e241ef4e258852189409c84729c0b182c31a8e04815b132c712405780ae02b284ecf8306ce004a84dce59090239f284ccd770976123c84bc05d07bd424e2d58594a11b09f40698015000e1a06356864b0a561b1434050818b42117283fc4c3079908d614f82348d7314d414f86b88473188411c903b006941ee62a8b9d06822d2a380c4130e0141e6154826ca0e70de428b4a7394e61742835c2af0b8941a63058706a0c700b41ca505f803a417a830c327146108ee0f682710475417e0188394a0bb071c271505b83720792827c04f209d15ee2998dc30d6a16ec2bd505790460e84826c00f002a1aba431c50510c5412e2cf828693ff0cd44ff503f81f2112a81dc50b0752157245cc6130b62191245bd03b117211f445b4a6994ba29a423f88bca077122c2428a58a06b16b42b587a49fef0de43aac5cd0eaa145a4adcbe106822dca3d3c99b060a1e9c4ad45c79c8616242ec845d0b8e0ab412a830f016137ee21a84728ca7140431986531fee146269fc6351bf5164e69f8592a0670cb43ba44498e660acc28e82d90891409603290fca03f152c811501d81260a94067501188160d8c1cf500f836604d2804c4f10835097625a825ca00f035403f4ffb9ff60bda628c4c318a13fee19c821e9ff311f483b4a7394e618aa388c7330e7e1c447fbce5d0406095c1434ff58b3e17627f9c0ab05193fc62d182bb08ad3fa60ff826c81b707ac06d82649f4f187c7f44f67814e3d9a113c5a5044d20762d0881c8f070cb43c145b381a616ca7b0c4b31f4d1f8625c8f60842b168c10a46ff896a1bfa04dc0d101351b9604687e085330a64372453f81f214fa7f7c53d1aa644bc11a4fed8d6219ac03d80050461381e0448e069fd7105c1ed4fe9892a12c27f3c58509612a3659b832715193f8602e839292eb0cc44ba48178b36205a6f1c4dd1983378c639848719811de63bc8d929fbf132c8344fdd819a171277ec08f012a1022779c4eb1dda3bcc77e4f8582763e127edc24305ed17d62fa85f701e13f0e3f184c50b12166c30485d920c2190422f83ef1f83251c0094f9d8a0e0e1c22f4e4588ba132428383928fc7166c2c486091c8a106c2ec85bd1f3a1f8a420c32d10811f8e3f18f5a9e43166c2c485d89c8b162420d859b0c123c847ad8e451d493efe0ed831691b30cf446c4fbb865a310a663c38f198d3ed62618eab021e3ab210ac509042a13227d6c1b720f9049602e812497232e446304fa9864a27e27d3c4dd024d3e961ee80129f470cfc19e8a1294cb29940094fa186762a4a7b0c1811ec13e7672283da837f06fc073813e9ef33de45d68481178d3de623e8f789f2b0f64283836708ad28a6199832714513e26194832714213e1682084729f073a940094b91980a0cec5c84f8188f211d2779c3af1de53dfe25c843903023df61ed84ac82ff05fc2574b6396ae2d6c23e8b6283fb18440fe906e9d9f188c7b7860496772cec7674f7b867a2ca25d2c3651ee109665d2825918b53de62438ba89eef30bc19e8bce9eeb132430085070a120b8408380349ee7292c23e8a489ee30b341678034998f0e1c6634f6f85a23dba369c0590da5295652a8a6908f629727b2c4311ec93dbe16980349e433d6c2ec8c6da0b6004a482c9051206122c6364905890a11f44824f1f8c223c82054c6110151331e08d8cc69d9f2e8c1a08b509d933b3c7648f1f19893db65d283271581331e6bf82e1059a00d2652c53d1c3d3236312843505a618125bbcca5191a331a5b5cb7716d53dae23e8b2c98873b2c60b8c2f08f6310a765cecb090211f46064ca5994a337c23d8cfe991b120423e8c8c91e70cec4794f69972a0d045a14b3b867e0cf459d4d0d827a3432071c0e301ca18127b3c4c50ec53d9625c84a09ec70cf441d4ef989963be27b0c439095d3d7e26f813d08ed3d7653f834115293d6e25f86409eb316ac82e4f57919224762468ac4916b2474240848511692476524848d116d242e48e8481090a242a48ecc73091a24727aac6210ab11cde239873708d936562808d94971f184430a8b8e9ea7095c1e185989e7f3cfc5904f518a02164a7a6c5691a2d3d2e76286289e8f18546784c6986fa31a266ac73319a931a61bd8c6898c70df41bd8c629e8b130c22c4f438916231a7a0c5ab0ae6417279fc57315a53cf6310860503c7142c0f142398a1a08e274ac3751d2921961c183cc84ef16ac13b421f8c222192108c211043e00d21f5c09707d53cee1968a888cff) (ReplayFast.packedGroup 6 0x2a52479d07b17f20cec5c348e19702313419d8bf091b323645a483411735236619f833d166522de83d833f067a2cd2456c8a5142a287c1a08a44914b3e8c50e833b146921f63f388f311fd21c6462833511351f9e3f388e090972cec5c84849864a2892421c8b714d121063ee8922827b04f441fc62508e105fe25c817e90730cb41998327143d199e33388e3065a230a41ace091063036c6cb48279d823a6c29e8e2c85430a8473c481b9d26036c6d34815902a14cc29a8e9e902b38c42988e2090230164365480d89f2106a3f9c8a5138e03f44af47e791b2236a3eec8ad1cd2259a3e3c33f1ef51efe5b68bd1067630c23dec61f19891ee6198832512fd1ede197833112851e8e6088325176107960198396818b031418587b70f8e3f0c0f287a312a1079633e87c71aae0be40f247b790821ee42ba87bf0f7a0ccc3db88410f7215d441a8d470fb91ede3df8325065e1eda3eac11b0fe51efe6ab87c68f731ee43f387c71aae0ccc3df47b990361f1c3dc83290f7d1f1e3ea880d0f46209c3e3480d8f4621042bb881106522032408c8410aee1ef23f9c4c31d551f563ea88410aea15dc43847d59082212c2b88842894f168425347b9811e024c2cf8d668f63023c0498d668f1f088472144a789820e2477e40c59082158c06284a70f1e1ec43dc884b0ade21f428290a106661f1a3dcc4a70f622104438857510951ec606284a70f1e21042b185710aee15ac42188490a0a428419987bc8f1f21043f985770fb91e2e2d1878e83cb07943c544a7818a355c253878b8f620ca43ea44a79aae079619383330f6d031667980c51a8e077c0f284bf1d56046c40880f3094e1e2c1948d570f7120466798d47018a07940ef84bf1d5603cc08d84a710220c9442088390ae220fa408ccf3018a351c0ef81e5097e3aac08d8d6d01e6129c5eb878b99e6351c06281e503be12fc75580f302360c94253c841106220443c584a71029351e17c867c904f0ca44134cf3818a33cc0488f6103c133ce25c8d64998b124425849338b4a404a420c841061a24ca644c5f70c02155a499c8411ad635d44154841926621043fc4bd786521ee23d1c08f01261e8a363c5f70d8d2dae00d901a94ef09c47864a499e0e145478849f18852123c23948419082278617e867c92670c4406283150ac63e9c0f2451b8846177c28d907e9253168422f491d847e167c2c18255060224260c5828c857713041c482bb1039211e73e8d9a8ea715d484d43a5814e16946b8901302ee437c06682a909c63fd412983a48abf029c2d28181006a42446b8453f8b462f5a21ec219050d09962b98ff682a70df46cd414594ee1a7a09bc7330a39036e09b860902a6036c220843d028a03f41328481120e036c09b8153088210f40a280fd04ca120448880db026e054c220843d028a03f413286110892351a132c6070c163b1c303892904ca14fc304860b082e0e4474485d51d1914fe30389390b4e181c31d85d90b0624cc2d8893484cb181c49c8609125a051449b84490ea617342d58934830b0fd420e4145a17e183407dc481090a231a06dc1530c0e182c30680db1192247457940db81b6054c303860b01f62484243890281f7181c06d860b0912122c63b40db81b6182c0a98607198a245c246890481b714fc0a980db0c16076c07ac32d11ed036e29f8153026e03cc303860b028a052407a80fb030a337c06d818b1a56242417e82ef1eee350206dc6070c1a076c2af80da830b03ec07a8149028a14fc0a9813701e6182c2468c790c221f0c3b286cd030a076c06d8cf318110616305860918de0ccc524818b014e35641c8824f1a8a34c4289884681b718f40d389e11ab234ac691824b049e06140438d351a6234f46a08069053e036c846826493c3093412982491ba61afe72f8e0f1b161afc71649098c0e18347df453f82a6182c303890913c214fc07f84cc8a7f278430686070a7e22524f0c6070c1a121407e80f912c924260a9860b0c1a42ec48483351ead242685d860b113e12344d4480585420a4c731480383d61ffe14982308f0b11e43c284ea8f5b0ffc40143b3865a30920a9c4790bce17b41d984f502a51e163c28e7b076a094c6a24785875a0eec1298d48884f42f485c80ce840b1834303860b0eea182452a82051996201467b41538c1a181c3058775061e3eea09bc153026e1834303860b0eea0c9c7bc415382a611e42f385ed09ea0ece0aa847082a704dc1d98785084e158c23c86090c161eb42428c6f0ace054c63847ad826e182421383b30f0a11e42b189070ace24240a9d0b90c76054a1d9c6090c16056624090c8826f109c23c90b90ac61824303860b0c761eb43ff83b3077e0ee409b8ec9082e0e4473d8d45203600848208153a17a278209bc47902a61eb423c90b90bce181c305863b0bda04dc04189f10d9605642388dc5060209245b58e1d0bb20b9438c8e668d97182430586ca93e311e42f385ed02b211ca09bd0b90c7604dc6a28d492046278685980ce82a718242f3860b0bda105c1c88d4502a613d423847ff8c0e182c3068c7715a603f4487830f0ffd109e303860d2186109c64489e115a603fc4da81d9084127862138c8921861824303860d08f627c45878cf701fe07644f049f19912181c3068573164233f407f81d913e1322630486070c16431a213c6090c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c5424f840d21ad00660b480151e3a0ab4784801905523c2c0f7807d1e1a08c429a8f1b055e3c3c26b82e301ce3c1418f8233049e3c1c1428271114a08ea00cc169002a3c741568f0900d2039c78282af1e1e0aa4785831f1e1a08cc0d7808900fa035c01886ad0c9643840be9138802b3c3400c8f13002a3c240b48031047a410200cc0151e120144761806501ce3c140b482ab1e1e0a94785831f046606bc044807d01ae00442098705053644140c6801906ae1cd200cc233047602c40994015846606bc0738f05011200c40f48f19082a005476180eb1e261c54119801881d708cc29e80199c3e331200ac1af00d2039c782808900fa44e48988705214603ac789853d002a0062075c1af01ce3c14044807d01d603a40188d631ac20a748218f1b08ce0d7e1df8f16853b39e4812852f007e1af20f4c29d082607a214ec233041606bc03480e71e0a022403e913908d63c4c14e8b90835f05a40738f0500fa009401580b3035e06b478c8f0f0e3201441558f1d1d863c242358f130e020a761da8464802b00541d3417d82fa102c24e90a91e2907a62358f128377153c2aa860482d300940158011019d04ce78d80c1848e3c1a03ec28f005e09b478582911e19018e0ab865080830b9409982348023082c03e806300223c6c020829d06be05e478e404180823c240d4816910fd00460b480c100823c240d480111e2614d41db9057053e01f60dd8f0e8023010478481bd1e3203040d481e91e2a023403e835f03763c3c3a2864b0022119c7814011853e0b941178011013101f60f48f15011a010478481bd1e3203040d484d100fa01ec7888005204614bc6e38f0c89a301047848069035219945fc8d4a83d30db40208f09019a358c6b0839b208e14bc0f48f11007e0ef403f866521ca2214785905308623fa20f4c3ef1c7d03060de8f19082210347898f1506da03041de8f1107de0f6a060c0b7037a3c642088f13018219942068f1506da020403f835f006e00fc78883ef10a2106a060d0e50182010478484d10a5e22141188f0b03d2033413644d189a206f478c44d1881a08de1cd8f14808306a40208051036e06f40dd8ec31e0a3c64787829d01123c7412582431e363c3478380d5052a00f411b9025082210347898f150aa60e6a11bc3bd076e3c447898553204508ce06a820b80a23b0a020c04100c706e47814041837a3c6403190f5036e21dc02040638cca018c11b40b1852e02c2031c0631e36091c78690a71e0d018e7868233019a03540409137077e0edc7838f171e26018c2a98f1d08ce082c7814233848608ca1e3cf1120463c4a119cf071e1a0924761803d05c603541788f0309a208ca1d0c6871e210d7e0dc8a18853b0d7c0dc81b703763c0c7828f0f04163c240b4829c86bf10541518f19038e2862151c413082a3c4c2318f18841706ec105423784923b0a105c24904160224119c1b71e09082e7618f0f054606a41258243037a3c3478d8f071e3203542e5803d082a190c6df90250b020edc1de85b91e263c44297902282d3035478640b984963c6a058c5cb0589003603980c5019e21e414782ab1e163c2478681ef001a08c406a86b50bca1c0c2c886dd1e29014612482531e363c242bc80b11e2e05a41e380b91e261a4481b80511e16008401b8f07149207bc10540b981623c5c2798f19078e3c442bc8f0904a63c6c062806d0a6a0ebc1af841107421ba485188851e160aa411980b91e0508ce78482531e3614d40588f17078e3c441d7835f09e63c6420883a10dd2428c4428f0b0dce41142bc823305ca3c3c0dd8236846708cc008900e816315e478482531e36031403680b11e220ee42958f1306be15ec785867305523c3c3bd87311e323c0c20882e50d7115ee78482531e3614ac789853501623c441dc88850d6a1bac343452b9e1215e43488f0b03de094c78d80b102ce014480d8f071492008401b820ba08214bc44286ad0a5629dc10545798af202c60b380b08af3094c78d8f091e3a3c445bb85791e2e0ee4126857a8af33c745bb82531e363c242998169193e3c1c5248dc30d6a16ec27d85790836189c34a4c9f82d201425bbc2531e36172c786457b9e0e29242bd46bda0820d94788469180da024c33982a91e1e033c398829f036e3c0c78282e50d6e1a448518e33198908de036910e801b031429991451e39002e0d8806705ca002c89c80990c96004411b400b8016003435e47c9811607bc6e345b5846e430435b43cb9e3a104c20a840f1e263c6478a84631e2e118c71f90530f92137421083cb16ee16d46f18c9f19f611ec66b42f59e060bd47874cf3827e3c0a662c24d1e0d30461da84f11e2d2fe61498f0c89e70f1c0b484f31ac6030c80484210dda1a52232c4651e2d0b0613882c097af022c6f74b918a7a104c898864b0742005400c469d87de3a82150c2710d390006299800105411b76039853310f23c2c0f788850dba439413886651e0e38fc1f78f110eee09347614b879e0611ac78c4001800200343a646d79e06286436b4b6d8502039c78281ad01763c3a59dc53d06be104c1d3482d88d61c6c78c8421082a190c0da882c8cb3196423b49179d9224164828ed3091a121c48b489f913e228423e88aa8fd33db419287e894d30c9c5ca4a43885242c24e3ca43064a28ca4afc59f0879250e41c8329065e) (ReplayFast.packedGroup 6 0xa4c0288ec304663c0c03f852f01823c7403c8563018a0edc07584111e3213d40018f0f0e320d6c70988130d11000e17282350d62439482286651b72000c80340c19e1a009478482930466030203fcf0d004a3c24149823300fe3c74060c41301d901fe78680251e120a4c0288ec3002201e429a83b7032a1aa43538f151e3213d403f8f0b110a4394332877701333c441f7841a80ff2114887407183623c0c1718b6c804b00941528f0b055a3c74786823300a23b0c1258f1b0b96090c78386db01e216443628f150a6e1a743bb8f10804b01c40088c5f1e2a01fc0128f1280ff01c400880cf005a031478d854b208100960388f0d0022009478c901d019e3c2c06280791e3a164404c80c500f23c7478d8f0d00a23b0c2108c1100fe030204cc0c51e363c2c11985c90db60302012cf0d00a23b0c0078011004a0edc1da8f1b00f23c5c78e8099018606cc097cf0302ae04fa04cc29706c6102c046823300a23b0c032913922620e9c14b8233011a014476180650d06021441086c10cca00441238f07226e02060a0829709f619441ab82c50b9216a420c83e307a10096205808d00e23c3411980511d86026478d80791e3a0a5c0129025007a0302012c0511d86003c00880c3036a06cc7878f03004a04fc332814101010266008809881e30a4416040b3883a02cc81840ef828204fa075c3b70cad032e2318f12818706cc0da82f481733c0c0d886d6816f0ed41dd83c680ff00f414b82330e0201fc784866500e21d24008829710ae1c04785901d1e1101e678d8f0d02f23c5c11985d500f202dc785866501863c2415680b8816f014476185d5001e358c6b08479016e020403f8a19006e00fc01e82811e223c1c17982eb0a461c2c6bb8420816f0eec1da8f11016e3c4a061c00f0022439426b82e305023c0c1728f0f055e0d6c14c407980a23b0c2ea80111ac2024c154910f0e6201cc0048f1301962864040807920223c54342852f0d3a0e8205cc5470b8502de1b281a08167107425e84208133031406740258e9202640128f0a813307e4155826c804b16440128f0c80fb41f4782402590ae030200ac02d012a031478a8f1b08160684789400f806202cc78980b71e0a003c208840b1e323c5425590a8801f00940158011019e026478480b31e260054781807d001e02e40618f1d0a7a002c78782a71e16221435a86eb1aa62cec78a90191e21030e04c8f09002a3c0c03e80d7055e0aa47878f0b03620b941a3400f81323c240078f19016e3c1400a8f0300fa035c2558f15011a02e40618f1d055e3c3c0d88260818702e405b8f05001e3c642558f15093a026478480b31e260054781807d0a7a002c1ea8f0f0b220a9c785409980a23b0c04c8f0d0466005478182ab1e1e06c41528f0b0116003c78c80b71e0a01f406b885b028228640618181204102660078f19004a00ac3bd400f81e202cc78980d7002a3c0c80786930dd603ac78481b300fa03bc786839f0466003c04c40f181d63c2400a8f03036602cc789807d05c63c341198249048603bc7618f07007a01fc3378131204a1bac2978e3681df092c1248f1b076e3b0a075cf0d01d6082a076c53d01cd03ae11980151e0606cc0598f1300fa00bc073853d0a6a3c7478d80eb011641e478540eb802a3c0c03e81b3016e3c1407680d710b602640a08a1905c60b943188f0f06b61352073c823209a0e9a05bcf0d02d208cc0778f1d016e3c2400a8f03035602cc789807d01ae00c415782a91e1e3c2c172831f01ce05f407540ef816e3c2400a8f03035602cc789807d0a7a104c0b48f0d046603bc172812f1e1d03be0598f130826005478181ab00fa022405b8f090a7a134a05bc0b7017308cc78640b782de02dc05c80151e0606ac04480b31e2601f40778f1d0496092478d8ec30a62422a077c089002a3c0c0d5807d02de02dc05c80d7005e0ab485a8240817302cc7898015005e104c78e82ad04820b4c09a40b7816e02e2075c0151e0602240d580d700fa026205bc16f01660054012802b0022158c26d85f51912155c2ff80f0816705ec0598f09047a05a2059c0511d8605ec29780eb05c6005478180311ac6358417280b71e1e02cc0d981ab02563c64782835b01da03bc3898f0b110a439433280812086118c1af8f1a826b10d407840b7802a3c0c07582e51e1e0d6c0bd807d016e14bc00a8f0301d60b94787812f05c600441a6412f854e3c34785823317ad02de05b8ec301d60054781812f1e1e0b941248f08825f05ec012802b0022033c15783ca816f03ac17180151e0600bc00880b714320a8c78e87211e120b9478782af10cd02de09a80b7017e05ec29780151e0601f406b8081025e41147f68f090aa6152c78e8f1b05460d7a09ac0d7017e005436f8f0282673c3c43c8f0a826301f41e28f0b01164092075c20b1e1a00c421a9041002a3c0c06b80111ac6358407584631e3206cc09a9045026205042774131846614bc00a8f0300fa358c6b08fed1e1206ec2a980ed1e3a3c1420a8e0681d73c341198031208214bc21a9047002a01f478b8471143203ac822866b1fda3c242a586ef1e3503ae00a8f0301ae118c50c813081cf1a6c32581ef00330b94117401580fa035c01880e71e0a02240b481af002a3c7415782a9055a3c347878f0b1e1208cc18f806900323c4c2358f191a9e)) (q (ReplayFast.packedGroup 6 0xa6411d81730ece41d4131417385320acc387819102e62b820c8c2b30d1e0f8c1bb83ed0896064c3f1896082e72c7c3048187160a3f0c4b08173096e2bec25281910f110a760c3823b0c1613040998173074a2c7a14cc187160a121c244829916390a462638b1f0c22061c58282a30522234424c8b1d053a061c58282a5163d0abe7fa85a70e450a461518291030e2c1458f823b0b3e3fd42d390210c8a38143c08aef0cee11fc27342a5a0b241ba151c2910546163458e42a3959e158c0c38b05163e121c729429d890e2b3a14dc5051b96155c15685c485330c4c46842919636061c5828acf0cc22c741888abb030e2c1458f8303062a374446884890c910a0e5a2862a84c7004458942618b5a422212dc4811dbd05ce0b98961066e19042d28a0a848f3b342c34187954a0c940c38aba84830c4458e418783b61da20b9c9610c6a061c552817315f508ee5058329154908de2d18e3c83cb017c0f2822a846b08d468b85b11a3908d62d585ad1a2908ce68d8d210b52347a117c1eb04fa034c021868082ff13840bf420b8b5633546cd40998b5a02620fcc4c107bd07c6215848f09ba3d843ae83670ed611ba0f7c5051ce507a619389fc838f11cc06f87368387166c2644101885229d41ef805d072a00c41b5836706ca11b423981c702a2216409f810100261d020ddc327146506ce165875e835f31bc242890683572c841938c00816b02d44a08325127d02d619780b483430cdc1958a3280e701cc5d24189830606240e184a0800f103c003417d959605ee561837d158905e608b810703c505d602e870a82d31fcc0b480f901fe233a0b4c91b01ee2bb20abc5ab1cb904d619d8341183103960728dec8267167c702413184b6357a097cce5044a01c2095c0550155000e0018447025615d42b78d028257111c6878511088e3d32078c03304d503be39986c90bc21462076c59f0f5103ae7b882e081cf0df428b40d98716027a065c50b0752155a061c5a5051903065d58325181502fe0188021023d02e605c80f901fa258a05cc9c901ee2bc205bc3f507b902c614b86c28133159427f8754810b10a484f4081892629d203fc2cf020e34b203ec5a90ada173203ccd8d06a501c62d1845680df00f43a6405186ea0f0c7b340258bce036200ac329153d00462d1821d10c5003e1fc8e8a801b1f9c43e833f0682238a003c36110f5000e141872d06923282000c00700063c4c0398f0d004a3c2414980511d8608cc0328011000201e406280cf05523c2c045800d22722f5c29b852f0eee1af2006c00100063c4c039801100f2031406782af002900060018f1300e601447618f0d004a3c24119801100de005443c8f0b001e14bc8118f11007e000437a85370c9601ec03f84d68003000c789800f0a5e41041ae80011e2a3c74008807300de005443c8f0b0b22003478d80071ac635841e883e3083a106c2eb902a801f000478a8f1d00063c4c008807300de005443c8f0b0b22009478481ef000e3c34149800f110a1ab435a8a632072179413185b70b9210741f183d3093a05d403e406f80023c5404680031e26001c0398f0d004a3c241498233002201c45eb806f026501c678680251e120a4c11980011e2a02340288ec300ca001c34180851e3a208436080031e260a74008852f2046410405b8f1106ba3c5c01f8081211d01be0038f0d004a3c2414980511d8608cc032800f00221abc269800505c60b9484780ef1e0500360008f15011a3c740018f13000e3c340128f0905260144761823300ca00442e58533001a3c3c00a86e51042134c19f86c10161005678781b1036a2e1a000c0031e260e6c297802500063c4c7868f1d002a3c3c0038f0905260144761823300163c0c233846b1e2e3c640da806f1e360efc000406f802a3c3c0018f13000e3c3411980251e120a4c0058f0308d20db40288ec31ac63584821806f1fda14e4416406f801e00440a082eb027d00560018f13000e01cc0288ec31e1a00947848233002221e4785839b0a5e1a7444287c91e22439401f8665200e0eec78b846708c63c0c0d98f18800f000c7898007002a3c742078236802b0f2c003c0711e323c340128f09052608cc0288ec3000e01bc05c8f0f00063c4c03980150e3101c678680251e120a4c11980511d86001c03780b91e1e000c7898073002210542068f1d22923c52037c0031e2601cc00882a31e3a01bc78c840d1e2a317c1cd85bd02e101be00180ca800f000c789807300a23b0c78680251e12003c0088d631ac2055409f82e308d2119c2358f171e3210542068f1d1e2a01e400a836d18be0efc1548f0b09ae439433290070eee00dc7888f6f03e2408a001c007017e000a003c0251e12001c786829300a23b0c119800f0022195c1da8f1700de0b8c097800300de01c478780511d863c340128f090526001c1198657076a3c5c00881b31e3230440b58e2280ff0b8c0078011028204ac679406f80a23b0c7868233004a3c24149800701d601e478e865707623c447f7869d1e29001e29e807e8007000c03780990816104478a80071e31026678680251e120a4c11980e701da01fe29a80791e39001e0288ec30022317c00383b118220262003cf0d004a3c2414980511d8608cc3808f1d00f20aa429a8f0b110a1ad487286eb0cca0e8c003900680070e7478680251e12) (ReplayFast.packedGroup 6 0xcac4db42e98fe62ca2163cb57090a2372037c30500dd039e26284a880df1ba419d806f0616030634180c1090a1b9a060c7eb11e901be3428135069e01bc7ea830b093612fc10c8f8d0d021a0c373862f01821d9c079873317a60b84289843f058e0b3c3af87c9014e039a037c135069e0ba403740c18c5e1d9c159878901810ba62c7830b049e126c09a86850d02172c27086830dce18bc3b387650d9a1a9c30a82e901e6207c6318bd285d3185425f862105c23aac30182c7059e0ba43e48129014203ac1d486588d4f2d5c5b0869116a90cee35886a70d0104d619d8135167d01be2c7824b04a6093c2978fb71f323b9c7c5829303d603540374135867604d45c944e1920624343fe89068677138419d87c716c91ff6487869112011fd60ff826a8d9f1b3c5db47f3865625b20f4c1e90d791fbe34281870dd11fae19288e48d6b1ae435a47e786ea34ba3f1c4290f511ba63dc86e917251f7615687d9a0360952217c4c316de116421787c88f9b0c9c46347c99f5a069a201c4c316de1164201842f085a3eb42dd83948d7b1af451046e78dce2eda358c6b1176d1eee3628bb68f6f2b2c226c33513590026004844c8873002421c4437801210da040c0090101016e004805a8423002410844a580121292082c00902090a66004829881d70024075412f801204ba072c00901c9078e00481e28f53002479e4179801205e23c0c00918bd1dee0048ece8eef00246724239801208e23b5c009216d1d560048f748e9b00247b847498012331a39dc0091edd1c660048718819f00240674035801200d239ac0091ff91cb63ce87238406172a390c37d12011c5619889b08e271edc4ca8337146d1c163818995066a2ab2381c32d0662254a380cc17066226d2377c37d134d1bae2e186888dd30c9419589948dcf0c9460b46e584ae35c2073c5db0c2a039c5aa46df860a2b4a348c5710d21177e2ef80e68bbb0df413185db0bba1ff428b46dd9cda1fd236dc4850d211ad635a897e8daf3de45db46cf865626d2362c32715a512a60538f67034e0f0c25446c3865a2b2a360c32b136507a619481e88d7b0ccc54b46b9864e38aa35ac335152d1ac65d7857117691abe50b893312d90c1e18388e48d531694053828a8d4f0c9460a8571182d0e762cf839c8d370c3c48b4693879216a428185928d2339b46a14689864e2b2a343cbb50652294a342c68506520c9451b468594420cbc5c946838d062ea2340c681175d1a0e1928c088d030c946074673864e2b1a337cc7718d232521c1c37d181107e61c181f88cd7376c2bb865a8b8f089414640098b8e002418287d88cc3046c640860320fd192608d8c810c061162322c619068219222fac2e10c06113a2f2c11b20fd178e25a8d36850715ac14145e18b460dc22e7c21919010a0e30985a90505172e05380c28b8f20cc00483251015170e2cf8d008acb13fc2b285168b77017477a45b992920cd450645b784663f621f8c5a1071213041f845958986100a226c60b01c6113402d458197160a1a2bdcc9d1a16386c68e417d82fa2bac1bb8adc8af30c9c512456d99fa377c661455f8b4236a22abc32717e910e67fe83cc886f18d43028439086e00d22aac62b0ece1cfc14182710b29154e3098b7087f32abc19683f88a9f0cac19389648a8f0cd458644658bfe377471f84a08397072c23289928a7340048028de68a6b368c4748ebc80db120423e8a4a809f01b402790ac846b10c423840ff817222a407f88d2834306844c88329129508ce11a82328423180c216842f04223202299c37d1c8e039a298c5f70c021562295c0a70b4a3a9a291c21d00e114662b484ff20e5142e28c850b1e022ba228cc8c7119611ec464450b891211fc56244f38b0a1ef2277c5b322164552040c4290102124c1a3810506ca0f7a270c7c71771136e00d906289af087477084d58f5a0a32269c4df027903de3ee8841139a03dc57a44d1981615d461a44afa082204a255c05f0d9d072e23281ca894b083c10d803488cb11944d2834112d5127e21485868933126442a80f901ee2bca24cc921115603fc46a433d867e0cf453e41b19f422aaa020c1b1008111a66e08f3e88cb0cf419d897a888f31241928bec87f30cd44cb4019852607ac117801887af08743e643d398920cb458643cb91b223821e3cb9b066226221d3c5f70bde17f43018fe8874b1eec1938335131d0e8e2b88577175e0cac4d643a1890e2a020c4c18909590e7e1938afe8227182c6ec4105820a044c01a439d8b1a176200cc29f003106f60de873a86d7166c2e3435f881638321a6c5a51a7d032e31080ca837309bc4a140638372018a1a4c4c110c9053e0a7904e868f124c712431f8c4240ea189c4b5197d0bd6214909885e717c42fc85bf0aba18d4829906b00250b962cf828c808f019c02342c18c4a3d7a152c2d11cfd016e02d906c8547019c0d88704853b01641b383f907290a6608c810903c50a462e7851c84c70df423e90aa847718d46ea4193993218ba0b9c173111106462488100830f167c1b8417384760c4458e8291032225840b98b1b03262c7c0c38afb08623d941eb84c5095e1fac3f785a5014e1ea42af41878c22061c2f142418682375a0c9c18702e610620c8c18d0ed105ce0c38acf02e62bbc14e841a82e7090414c8173161615d46c48d4282e7))) (q (q (ReplayFast.packedGroup 6 0x13c0c146bd886216f4062813d019d016e247805a8d770bd424786b9872a127a0a7c4c708d63fea02dc23f0ac63d542f585ff21060c7c31180c508e204ec0f182d119ea046402d814f04a9153602d83cc830710a43058563047e0c7c062863504ba0c4c2a683db1936343411c8ce703050b4602f8ed6809f031439d8563047e1b1c16886010bfa182c31183131ce238fc06c804f04a91ace7248ab68d632a5c2ba8aa08d5f2b542ba8b108cff19fc61f46a798f215d4666469b925e15d44884691983215d4626451385fa144a2b8c3351341144e28985710aea189c60a83250d611a36193898e8d130cd44f3468380f23e0a340c681065a0c94553468197420c9c55e467395960c9c5d7464989ba360a2e1c10b006910fe21f895d064e26222d7cb110b2b0c9c5f8454788de267228dc32d0fd9144e17d8513085e2c32289c2fb0aee189c34486b089c30cb41928aa08873042421c44a995420ca4503444f889e2e6a23ace61133911be1988335156d11a662383091899113e1938ab6887f0cac19a8aa0885f0c9c5f644239612100e19a89da8747151c4ef434d967e0cb454042e985d22cfa19dc4330f510c8e4d7833515990c1e1be8cf085d30cc44b642af806e2edc09383050d89049e3738037855e00dc1958126855f008c01b897f060a1ae2148c375048f123c24f41fd885235dc2478246824f0cd41828a96821f137411a40378dd2008e01180370522049c0fe8479055e122c1748307021e314420185fb02250c1e261848b08f229d408d87cc85d3419447242af975a0c8c12fc4c310bd07f612f906f0eca400c17482af068207f419d8fdf060e19cc09981e8860f0d04837876520063f7c16586cd0c220b9c11686b31e3e131c3b3868f0986046c1838635085604cc194831302260f3452383c306ea0f92183c5a70e66184463f85010b6206cc1838c7c86770b2c83787650d9a18441a082e7045a3c7c2d387670e66321c28085b1036632141838323864e2b22183c4230986046c28d83cd04060dd464088470ac614c2157c25f20de1d948018bad17660c1430886bd02662eac26588b9055e160c5d842e996520ba40998329142d0ba65ad861116b207762659076824f0a44011869b00460a440ee825f05d20c3c09341fd868241bc3b2900319063f7c63d863509720ca43758a4c824f1acc263906f0eca400c093849b06823c7c16581fd02521acc263906f0ede19dc3b384ed0c2a321c28085b103663214211862108e1049e1a08c831fbe049c63d42e980460a440ee825f0c2a2eb45d4906f0ede19dc0eb8ff9210a131c0938baa83bb0a440118b6503ae2d8c837876f0cee18445ad8b571ff242142638b59024f12e4093843103ba3d92148c1db0045097e5dc8305064e2b52060c7d50421008e01b80c1004505be08d87d50422113a060c6850eb61fbc2fe85ce804703040b7802304be0c943ad8c43181a1acc26384cb181612e409384311eca0c2c0ee425f806e0d3c25f86850eb6170c31a82079cd6004a011c037069e04d40b780230dae2eb410f84c709962eac25c8431024e3d940ee830b0eb5077624d81bf08ea11bc1d4839a80471d6c25f86851766167c68085f10bf218d400982b70786414c3468bb120162e2c011416f97720c9460c40c1967e0c945944037806e01be5db8325064e1b7c60b4037806e1ad401b83050dd100de060806f006e1d6c0f4816f064e2b545658ad108d2077423c81db040e2b240878f4283bb0d04174416f806e07a43ad80c100de2ed45dc86b102de077423c8207021e239424581db1759081e20180a7085d07763e1876f0cee1db432e8bb503b62eb427386430b9905be3e18765200618541848bb2806f01bc26180c10c2a046c0ee830706760c94194803708f219242ca8403085e080c1ba80a71a5e294a01bc037060a305201bc34105961f5408d82d50ae2364c843877910a61d9c3b285af098e1ccc3689003069a0e8c215825d062641fc0b7836706ea0c8c28e829103da097c3a686bb006e081a1d1c30518150d367ef8c39060a303219dc06f018207741838615176a1ac419d847909520c1409a433b8236130c324859504061f9a183c11b0986324c5d7834114ea11e478f85ab192107765dc8325060a3062060cb29064a0c9c59f8305150101be03787bb00de1d6c06086b9064e2b545658ad1150211a41a081dd05d3214c0b941dd83b61dd2060c06f03d21d6c5d78ba9176a2ca454b8bb90d62186419a87c312fe1d9c06081db1ef1030639f86dd17a62e9c1ba8f6707862ecc2d58f5080df030436780c10746030421f82e90dd201bc183832b135226cc19d847d090a26ac0ee84cc86770d0442989b0860f1ba45d78ba9176a25fc1838691066e2e9c1a68a2084ef16ac32940c181822edc1928305182d03060608305067503060378277064a138406081db0616245a060cc4303b20302270c32909c2144c3408b5718ea0d044298c728d03184419486350c1a1b74340868314a624cc63346838682364c3b38bd3065218d4306885318ca24cc5284681831a18d435786a68a27324c5ae834110a63242270cc97194631e452b8691069a31aa13bcbaf175209dc2428f7903b2239213bcb290c2a2ee45da8d930dba1d9c5d38733176609dc3968a208953214c5d943a38d620e8c360430797521214183443f9772) (ReplayFast.packedGroup 6 0x8d40ea4217842e1cd2223c0c50ac61d247754235860a07f600481e883ab0024389418380121bca0b1c5a50ead020e28284e08013020c0088163001216ba0b1c3050aee0024111413d951e0c9c59c4083801215dc2ba8447001215dc2ba8bed001215dc2ba813c801302a400480830b3e013c06285630bb216f406784df03f9020e00480110012020c10c816282db182c3f141638012020c2cf856312be0c2c0ea4083801208d42cf85630c4e013c05480830436083c18b80c50ac6124c121831f020a060a041c28717160c7c12a831702da020c0b18182846b00242b18ff5015208d41218133063e42a42be8fc1030d15f600485631fea16f4054859f041e086c136828901563f040894235a0960b9420d80a5171638e2004c5b9046a02a4027800886ab0ccc50e40098b3615f42b18f9d1c86031428286211aee07f4790800909be16f41aa909c8b7308d405485630a0a138420d40e19aee03841d481c6846b08d43d143d396920c945994235860a1ac2054c0a9002208d41e98684846b0f4c11a85af8aee12ca2afc5bb1dba0b743a544b389660c941978a30896729041948ba087a70c141e9445f8442157a22cc33f06110f4e0f482350aee088a16cc2d90cbd0bce2dc845f05e508d6054801104690b9e2598188846b02a47218fc3044208b6116832906560c9c49d422d845a27e419a893e845b0cdc199894e82f329f41998a12827b0c141938b0c815302a409e804f0c4e1e04157830b0dcd04f6054875f0ac604f40bc82190f02325c2bb8d110b3e08d20bcc04f0c4e0abc3c080a90ebe1884027857707a62dfc10c90010eca1b340278b7f0c2203142b18bed05960d0478f82e70b4e08b4298855905c20c140bc8ffe87a704f4054875f0ac6167c10c823592be0756146818b02b32e2c12a413d861602a61e980a90d4e1abc34d85af009e15d45b2861501fa121431682db0ece14541598df681530f4c0ac861107a61d7c02786270f0241bc3b382b301520abc2bb892b161a332407e833505b6277c10185cb1bee0ddc65840a981522bac19a89c50d220cb409e40a98f9a167c2b180a903aa1f1c55b41d5865a1162054d06f0ece1dbc33b82b30c42189c06285631fea1a442d385bd1b6e02a43c484c7019e1cc40ea84ed093608d467047cd809e1b7e544832716651a4606285631fea07343b543d387a61abc187832d0d210f4e1e98781061e1acc3618481065a2baa359cc270902303a1e9c04f0c4e1e0418786b3055e15dc1e946b38f021d7c18786df0ac6167c3e38781061e116435946df809e1b7a3e3ce830a7105660ac86f287eb0fd4838475f8ebe0c140278627006e1e8e2ba9071009e189c01b857507eb0cbc1fa41af8dce06ba3c0c04f0ef3189c2ba82ae8ebf013c31386b1055d1bce02786eb8c4e00da373c48d09022462358c5750dc6281c19486b08dc70c9c1998a2a8dbf3cec5a446d7864a2ada367c1e30ab11b265fa856f1769110e221890c8d8f02847224385870a24a2071c0e302411b06180849a8d7310d434a42f185e20952270c3891251084e17e8838809f138435c804f05f6084c2abc6c10ad63ac2270c5570aee15ac35c804f0426138222fc2d5066616e21f8c4c30ac616841f890810212117a2abc5570ade1ae41938bb48aaf1ae42ab86b90426013a362c33314b51b0658a856f15a119263ae8e3f0c911af65048329154517ce19983271459088e1118445941a0ca455342f3866e258a111c33320c1084e30480c50ac6141411f8e99063e0bcc6468301042611142e242138446084c01a44459dd60b443ee42db8c5a1d9c15986c9088a0b6a2e3c5a30b8d15b6283850903811536243856c88bf158c7ce8609018a117c2ff85f90be61532269c429091e134a35cc04f1f86166c2b184d7009e3f0c17d82fd12a11a563128f848cff393c1444647818a158c22e84c9071e1dda042c4930109188e28384ae89c30c9c5d8444f89c2113a2e1cab9064e2e722adca3d06522e72289c33111451346195899c88cb0cd44c44459864e2e6a1fac32917350f861928bf0809f013c1f0832d064a0bec55043e185fa2e6c19382fb156d0c4e192832f1459013e02785750ace0bf43d142ef8966190212ec42908ed05fe218817e826310ac25a8130843f182c302863908b102d605a8331066e0cac50f41c1823a170a0c1c429029f1b8c1f040e185ea1ae202dd09708b1013e17e82fb009e1acc19286b0809f144c1808563047e0c7c0278479065a060c24584850cfe04f417a8db1093d013e289830105aa158c11f831f0c460cb434886110306013c07085310ab6053c7f5875d09a237ac02d813c81c30cb402785130602060c348906f0eca400c3088563047e0c7c31180c50b4e191c0548339098e3e0c07084d11bd604f4305842905ea123c24f873b0f521bcc238413d981215d461340e19fd61d72027c6910602158c311823f0c4e031433f804f1eaa14c42ad814f027a126c23382f70672087c26584d104ba0c4c0e08e3f07de1a5414c80e0827b188c11f85130ac6013c298855b029e3d5428685ff0cfe0314238813d0276078c0ee84d105de0fd20eec61103b90fd635e85ff08ca12841fa8781056203b413546bd8c7e17620c1c8fb0aea23d2027c67f0a260c0483787652006158c11f831f0c4e169c05480ad098e134421886bd0936)) (q (ReplayFast.packedGroup 6 0xfd2135c023016a30e40c1800905f6070c30a86290ece0f841fa857f0a0a09ac22d43e185f614443484183830603661978848806f15fc77540238c4e008c06c891700460bec0088469006e30fc0088b4911f6349480b403788d203641f082fb0022002431380371a8600243998d890cbe36543968c1a88d3008c0088009064a18bc3b7867708d2002417d83250c5e1dbc33b87670e6603641f080230d4e00246cd80110c4e00dc396833e81b30f8401182191f6a173c06c860f0831156e19286a71b3611a62768be087c3127c01182fb00121ba408e86890d36405c3b7867703831234276411d893e123419883250052261a011c2fb04320044313860f023a07041f0846900460c94004865f0c8e2d0c3cf8c3088d3189c23480238902008a234c62711ce123401143e18382047410c860f05f600441f0855b1692312430a90010eca400c234455b80120bec35080110ab51a863b386291b2618545a943e18382047410c860f05f6004400483250c5e1d9c3b290030d422fac5998bed0c2a0f82350c2fb002200242adc55b0d23189c357455b8012197c2ad86468383047433181c1090a127e3488331064a22620e0c66300220f1c17d80090c4e18bc3508766823b0bec10c80110c4235dc2148d7f023a123c0e3834f093e0ea41ca909d0b4a1ec40e046bd91360cdc45946b192d60cdc50a46af9b12008a353c32509da2f8a350cd89006d1a6e593832b12d51a4644d832b11c51a264cd832b17311a1e3ea87488cff19fc51f8329173d19fe1978325145d117e2bf845e8cc31684264465f97960c9461545f38be62e7c195899e8b7b16f432386dd17820c946104647979a0c9461645bd8ab61b742de8325165608a45e2455b8c8e30c42ad8b428c8f0c945e88229165918b631487670e66211c6c48d95067e0c9460d43e1879611a418483e08c1f160c2af45f386620c944c645bd9846156c5a045b98b3e41a22d7cfd11dd20ec47e545678c4218042b3874c87b7029414640d98c060b7406c417f8eba38fc0bf413187b604c22c0c37b06f2244a2afc59f05372424201426b9b52168431f86371c861834310855f037e09ac1b2829a84d73b64135905500123f841c982e100b2180c3e485810cb238fc3ae4581869e189c482849b1f263f547d88f3904f222b22bec481091a248a2bcc43308ed0cfe1bd83791775042e30684291aee0bd408587a884f71efc7b4833f064a2cb20bac60d02ea09ec385454d8c4e15322b7c481091a247a2b3c3a90ac1070630680730f5103661a482cd038203643a6455b8c2a155e31485398eda197476d4469879611a2270caf1064e2f32268c4d114020ca454d44d1866615e2073c37501cd0f1e26883c6847b08f42e244d1864a1342114c5ab0a71045608a8d76842f046c330907f0452085a26bcd091a06344423ac5b10a7105fe26e817e88df2c0c23e8aea88bb37cc55c444d8dae2a82223c327065a2e72221c6150c262dea076c0a101d9108e23784748807160412a401f803e083c7f943f1916e23ca189c3130ab50fae19a8b1884b32d2c1988972846b3e243e0417982f20ca419389f683fb0964522417f82fe10c43f08e8683ab0c2c0ea82e1022e03940e341d58c060b3c39b41c383860cbc1928a1283872c9c1948a14837320e40dc8fa913f5060e51c83291729031624289c281530df461140098c4e03142b180090152060c00181c303fa185411a85a3042a4284813830b0c02141c1ba84431a5a03cc0e081d5090a197a11ac0090306070c11a856b0d0d08d652783290469070e00481830c4e000c054804f018a158c2bb856f170a070c2d182152142409c18586010a0e0dd44988d2d091a400407981c10ece183c66841c3830600242bb856f14e20ca436441838386060c26b41c38152060c00483eb060a1c4a0c1c00901520fac062856303060fc42cd82210eaa070c3008efa87e315d4004856f01520fac535832917d10fae027856307af167c4af8219078a0a3412a830b0315060e0548305016902a602786270ac602a40c182af088e42842fc85e1030600241eb8423066a155a1ebc1830012158c1eb8acd0ace2b2c22385b909bd0f5e0c1804f0c4e15f42b1844709be060c00483230ace11320c1c0090aea15bc0c1855716123f0c2ba856f1612158c26f856f0d41060e2b785770aea02a4004804f0ac6060c6818b851a2618541eb83f1196e138420185a3043a3e7422e864706ea3dfc67583c90c5a1d9c34783eb0f15138624690651261100e2bb856f00121cba1f8c38907e10f5e004856f0aee1a240c1c009030615bc2ba8fc309c1060e0c1800907ad02a6004804f0c4e158c22380a908060abc2ab821d066a108c2d185ae880702a426b84028b732b342b38fc3159515f67e1803689af3f0c37944d58cfe0a1a201c4470b3e02a400485630646159c26b87b6815300242bb856f01522c5419386c887af167c20183d7043a1352201c56f0aea100a054c4470b3e15bc2ba80090ac602a42be8b09043a16be2e586c7051915f67e1856f0aea0024270c32717d102a600480a9088e158c26fc59f09ad111e0c181e8884726bc2b589b2846b1b242b58bb083fb013c5af856b16c10756638856b18e9060e004856f0be61af2054c56f0aea108a004c0090022060a004c0090152013c31382af03aa07f4110844683ab) (q (ReplayFast.packedGroup 6 0x18ac30a87652006305409a8309183106ce011848d0dd5069616482ca823b0a4467840ff823204243bb407f8a0606ca011c07f01fe0694004862f0eca400c08e802317062e245a68b8d1ec62cda0d2c07f01fe2d3431381a5143600441eb8316834b01fc07f8b4d16fa286c03f80ff169a25d403f80ff00120474011821902ca2e0c2e58b750c262d9c13180270bba2da208ec07f14ce03fe03f811d01fe070a08ec07f023a069401180ff001207045a58b4f1b461db432e90ae8387183c35841c18c5e1db432e833104b242bc4bb411d834a008c03f80ff00120f5c34d862f023a1d9c399833112de0cfc4b8411d80fe03fc0d2869b00460f5c0048331023a25c20d2c07f01fe17944cc8a7e81ff01fc0e181a50d5e03fc011807f00123b147a587670eda1cfc32e81c103aa168c3538325166a2ce42d4866a83ab00247a5876d0cba07043b3873f1d8a30e41928b330d0e16f20e0cb4f1db62d4a0d2c07f0d5e03fc0e181658c1a08640b286350b960d3c7d240ff80fe070c0ea80ff00fe1abc01180090c4e08640d281c1064a2ccc5968b31166a2ce41a4856d165507065a78b4b0c2614d40e082570d51075603f81c301fe01fc3578023001208641eb859f0b963b147a5876707a618b434841c1968e2d0c5a48263168103fe03f86af001203041ba82170c5e1d9c3b787330cee366c2768b7281b329fc1938b2680ff070403f80d9001218543148765200603fc011832517fe2fec7148bf28383036403f8c5701fe008c6278c5b04822e7a07fc07f02e601fc41e40d980fe19fc06c807f0be5036606c80090c2a01fc313844d01fe008c10c85cb064a07045e58beb0dba2efa0e0c0c106ea2fac0138bf281ff036403f888a81b301fc2f9807f01b2008c71d40d980fe189c2268c470012185431487670e66313c27f86af0432172c60f8e6d0a2e1774615407f81b201fc05a40d981b21abc07f832500fe0cc401186e50452264a07fc1c10d5e002430a80d90c521d9c39f807f0b46008c0048fff0d423af41f840d980fe1abc0e0802307ae02d205cc0ff0172247a03fc1c1001203640ea86af004601fc011843a80ff185431487670e7e0acc3478627064a069403f82210b4607f411485c70b9610f404b80a104ae04bc75e837507da32e20fec07f042e07f42e380a1025e0dd43cc812d0eba2f6a0feccdd08ea33420eac00901b20704357802303aa12cc1898535050607f41399035143d075610b86150c521db432e87670e7e0acc31381a509ae01fc2d182170b8e10f40508257025e0dd43cc812d0eba30ec75e8c36834b085c24d82210992094c2e381d506fe17dc29f81a51a59075603f85a30f62085c11085c70b9602840978ed907260d940ea44d7985a42bc61443f198aa0fc442940d9838216242cd80d920021d9c15984d70442409c40b83750c023c9c17040d98382189c226855b09ae085c06c455b8382166c2c484d70442085c40b88370cbd135e31381c1037211362c4821d09920c5a0e0c1c10d9a0fd2165c2cb152910ee192832f062611d451a41c180121c44800876d0cba1b3422680230382135c11490af1a0d0706226821900461b3438881c108760cc44ed847513c510ee397859f051a062c30690010ede19dc3b38733087600242e583910e5a0ddc1a28f5b0ab51cbe64b8475191d1cb665a8475195d11363668711065a1132388c6cd089e008c62280090c2a18a43b29003189a16c41e58d3a8e1718543a986ea8de71b74373c753180d1b360e08615001218a43b38733067f396437541c18382060c0e086630d5e070401180090d9a1b9c19f832517910cfe80087670e7e18544238687064a0cfa373cc7108ea31e2366c2190c2a309c28086290ece1ccc39f8d9b06ea1b320e0c6af038202d40048615038218a43b3873301820dd46cd83f483831b9c1e381c100121854314876f0cee1d9c39980c118720dd42ad46e78012070430a8629023b1d9c3998d9b06ea091c060811d0dd51b964f9847513cd070600486150c521db432e802303823114372845f215e3122372c6150c521dbc33b868989da30fa0e0c0090c521d9c3998d9b06ea091c060876f0cee1a2437481c1093d1b5e02280128d9b0844364cc1b1b2a3022363cd9507f103863108429091e0382357c627062d15c62b88abc8d4f2d7c5b08ebd0d43095c21e43d78b120f5a348cb5f16ba1c442d88b64899335b42d184c90cbf180432f46879e6a1404423868584060dd4108465f9df61d52323c60d1eb5188e2c48ee08c1f0cc4197893c8bcb0cb4198894c8bbb0dd4060c0c10bc9173e198832f1125085e11082168adb1b942a944df903a129c2b682ba88bf167c10c828d20d20d3c53d801287c3162426f43858a0a188a1a4c47d0bb9085e34387d5042d0a7e283838484d710b41a4422f852608ba04dc0390135064630f819080170a7c005406d80da2952097cd6d025d08463548f531ecd01b67b9806d090e2962011c30b0c4e008c135821108f202d412f884303060cbc194847d1731084617d802303861854011826b07c2002433f821103061a1484d83f50442117c721841884230bec7da811b0422070c83f861506ea211c1fa82210d0d09ae011826b07c230e4234c8b5065e116e22d8485090223d222dc8f7091a30221f0c023016909ae01180090cfe09ac10182211e66) (ReplayFast.packedGroup 6 0x89e52e84831179089626184c50721078e6e1823105263f120f0c22f1b8506ce49b85731259060e02e839682df0fec1c8415381aa0b1489e807a824300c40108120819b03340f0403b807600e4000412f89d621b208ec1eb045e1ffa08ac5a10ead04462d489ea821b391c2b241039bbe153463a40f38eee1cec3a040d9885604741b384ac810b0af40f1877a80530c9c0b9402382de008c06c8325065a29f2011c0290be6008c18580850052222a042c02303b20212075c5df08910216014802320ca30ac30a8009188211f469486288053008c18581b900460c2c01481030c2a0454004862b0eca400c0a94029822200a40118085021a03aa042c115005200240118111010a076419683251536380454f40e78f1204b407980e68207040c05a8fc3025d040e0118029022a1854004862b0ece0acc09781831f861e0c07587b90902040a0c1c0851f86198a047c093011e0a2a097c111016a0444097870b07e904be01190650306044601481150012008c088830b0f05044630a81b30616113a075c2250b4a0b8407586011da9040e0798111020604bc22540eb844a35b417080eb0c02089a08ac023061604520d9c62b0ece1cfc3998134822b04540048615036618aa0f8c4930e8506ce34085390fd104d62808cf10d0a1e7208ac1b9034a04d40048029022a18542a387df0ea61c1209ac009004600a408a8493085213041ef8375082e185409a85470e0a121c42341158b96080c30a862b0ece1ccc3ce844e8053008c014811503b202d208ac023061604520a9c32d109e3bc41c64115822a054c30a80090c561d9480187e91de21a020a9c153034b3f0c1f0415380460c2c00480230052045430a862b0ece06cc0d2827f065a185431587652006054c5738ef115c5054e30a862b0eca400c3b3873302a607c47788b0c83671ccc83281b2834b04540048029004606940ec87df07f2185431587670e66054c28d41f18c2a18ac3b3873302a63cba0d2c59f022a0024014802320ca091c0d28e8b048104560b781f1022a185400487df07f20a0c2a38705090218a43b6865d07c215c476d838c85071f7c30a8009060d07c6011830b0052045430a8023001207c47e1862b092e00243b382b30e7e0a0c1638539184630c461e825b18310b1e6168c151842096c61d42838eba137421882831c7e3792141c75d0d0235ec2e141f1822a18540f88c1d0dce306a0f8c0290046045424b861500120e440f88c27156e1acc60783771fc60b641278f9083e333c41bc8382822b00a412383750046419408a80091e8e151c2d1838703e20f64120d06902cb0d3c009402982de0904014828302ca121c3814283848200a409a84870e090906011830b0052008c83282410c4e40ca13fc325065a2a6a120c0290046419476541a58926185437f8375065a33c43f6402980460c2c0d2832d001200a20d2c023061606920e0c27f14e506960dc81a504820f8420c41a584821854011800920ca0694112810d05c2180431480710ece1dbc1ba867705060acc0e0812d09da30ca141c225021a0b842fe85a30c1237520e0c4ed1849069630a80090c521d941208023038206941318273084a149c28180110b8509ce5cb8ab284c7168c304823a84b31ddc29141c1a0ca0702120c16f0012096430a86290ede19dc3b3873304821bcc34442598046419430a800904b100a61928029153d097e28085171d2a149a097c375025d096631487670e661c14363842284831b2461342298afe24a20e1c34110a505be1858022823b10ac7be4023823a008c485811d038623f4011847902de0cc445341c38452008c246811d0e2a070a114c11d00461214114848d18e508a6011848d023a11e412f8173065a070e08e8c1282df097c445411d82de047401181c311be120446e41c3823a05bc46d81c30662225a0e1c16f023a008c46d847904be23020b7c16f0046123408e82e882df008c246811d058e008c23c811d091a097c1a6411d823a05bc234802282df05bc08e80230386173c23c825f03ab0cbc19688ae838704740b788b3004611e419988c504be1af20b7c11d004611e4246848b03860c9477f832d0e2605bc54b41c38046123408e8a3706522e4a08ec0230c4e047411481c303aa0cc426641fd8ade24320eac02308b6070e0fe811d004611e40e181d5044a137c2fa812b0b8d07560e18229023a185400481d50c561d9c399824706ea366c28941d5838608a430a800903a9070e114811d0046070c19888a1090e2272114c023091a047437441fd83fa04744388331065a22520fec023091a047438241b3848e0dd46cd851a82cb0cc47254135956a266a08ec615004611e4004811d04be04d43158765200606cc0b28fc3045212044868459122105960fe81b3026a1854004862b0eca400c0118479023a097c0b286eb090208a64918459123d07f6011847903fa04720d9c1350c2a002431587652006008c23c811d04be123424281b31f8631d422c8c7883fb097c4824135804611e408e825f08b50476011813503fa047411480fb119108a61968134842f232423e88ca823b1854004862b0eca400c10b832d023a23347e188d308b2235a08ec0090239085e1968ebf119507f6011848d0eb504d609a866683ab047447d41c391f2121c47a41c194d22ac209ac023091a185400481b31f86))))) (q (q (q (ReplayFast.packedGroup 6 0x168c18781cf0c120bbc004862f0ece0acc0ef81730aa605a4576878915f1077e19383350f26154c4c541cf837e168c008828d009a08dc1e282550b1210640e5c0110b46182438382ef1f2a16fc36b417f82fe25520dfc005045906ce19b83351409068676d817282ff0cdc4ff4175866a27020a2c1450e5504fe29e8168824f00143b0411b82b611da08bc1fd0ade121463a410f8afa31e42428910821712040964107880e07d43ac40a3965e2cac0518107166d031644f848b0189041e1e486d881f304b4655400585f60012076c4c50a55039602c828c81c71c5c82f82e681970c1c33740c1806a039406f8470816b01e4009402d805a0e5c77e40a39ed62cc204dc5190dd5024e30a86dc80e715dc3754005860a0c34011832f00e600143c783d680e70c341828313000a01cc182834f06160c34306809b0432167c146845f0126062c3318127078e127c15b837b090610041c885511f91026e182830d0181024e30686470476081a039c005061a0c14011832f0432167c1468073064a0cc44c880a7083501ce0028305061a008c197895f1716095c6ab8219016a212c6258b5118c22e8c30c832b0efe268c2d385b101da314c2b385830c420b8408386ce801b12ec2c3805b0da90016186830500460fd4182830d01360c141a7800d04420c34011884b012608cc2df8f8f00e6144416a80c104de1324002856304961a947dc8f9b21ca0a4c71986190ea1024e0068305061a008c008832e80e70c14186802301260034182830d0046212c07180c10b4601cc065883b0efa1cfc21e82571d7a028a039c02300e5038e006830d060a00440d040cb80460cc44f440c180460cba039c073174502d662c80a3864a2ff204dc023012730141928c6080c3018419280738656268a030c99106622e8a006c30d060a03e4210830b0c1a00340c5824d00c212fc35581a705c2073c3b986030bfa17dc167907d02fe038c0874061860a0c2c0068253049a092403082e10a623f740ef406182ba0036210830b001a018403982190b9603841c840738842003461c8061061a0c14011884b069e0adc039862102e901ce3068421001a01840498305061a008c425834f056e0e4425f8eab00e60b3c04d874d01960c7a04dc4bf00b21f241fb875c812701cc030800d0236045c0838239030501ce0308421001a0c2c182824f0496024c17085f70bfa180c1a7860d0fea0b3c30085f70c0612fc755809b00e615847ee813f0cb1026e25f8eab0b7606fc0e780cf0562151432c40938c1a0b7408d8117020e060c016836714ca0cea030c00d00c208642e5841c80c30034060842106160c34182802300c20d3c093884b048a089c1c14061801a108425f80931d560c1401180c106160c34306824f04960b841a781271096180c2fe85f70fea091411380610e9a13ec29781cb1f163edc7cc8fab0a8a0db41a482a081270034182802301820c2c186860d05ba045c0838093069e049c106884b056e091416c8227067e11843d44093801a0c14011830d01821084185824b055e09141a7884b044e13ec16f818d1f163edc7cc8ee70136067c795406180c2028c20e400d812602d43d6800d1ab608640ac400d884200340f08d77061a0c1416e834f1096083415b810a816b1084123800d860a00341c887ad07fa02d410c828c801b0c141a7830d06160784380800d012610840d982cd070713ec19f4227844e120c65e41b383660e0c7e542cd890630bc1928bce848b06cc1ec41e1860a008a049c1710125038e2a884f107e61282049c24b049e1084182830d0616038c2fa8127069e003404983910396151401183071e923f247718fcd02920482049c2e1059a024c05a82450b4a0a3483c80a50acd038e125824f08420c2c186830505ba038c070834f0046212c15b810b0127024c122820c824324d449b85ab1271038e16e852f0c1a04841a78127001a0adc0e585410a8a1524071805500460fe41838f871f9a3e5c7d981e11e510fe61a78127001a0adc09081cb0a82152407180550c0a12f42188d330ec602d21ecc935126e24b449c820b070724b41bd8920865f0cbc4e342d985b216ba1a6c9a90dde26b216cc2d91dc60edc7e342d9877a0ebc772427b92061c8448341218242060a0e5c27b03960b6207cc5bf00460d3c07c427b9f8e3b8c1da8fc8841b008c063820c83970eec1d68ee4801b072c13d800d06990dbe1b7851c81f3212c1c1400d81f20032197c329065e2e8a106c5c5041908e601683a904710836049834f110e1f2c4158891111a212c426420987b2341466740058412001410643f598ba0c9460043f18a8a163a04ac0210066025421b83dc87b333744358cd887a7336c2d58cde871b101414643838b1e000c2db434d8796212c13d83830aea0dec22587090cd218cc3b786290bb6145a183c307069a332a1c1c84b090209ea1b7cbdf0af50d361bb837b19650c1e1bc837b195106ce18381b28343008c0d043499fa63eac2c88fd6867f3f2477383bd1fa90c4e011884a85df18d417743078aee15d449542e997ce0cac4ec42d99dce0ec47e7423d838a19b423b42398472032e11e80ca85971e244e942c79d8a18aa162cfe905090a2e1b78472850729b42b98a7882ff0b842fb817f10dd09fe82983ab0e6d04be77984eb111e04ba120c4cd090612344e5422f916a) (ReplayFast.packedGroup 6 0x1baa070c093004e122c0fe80e0804f03840138357066a1e9a070c093000a0384243874e81c30014013879a8127002404980e301260014062c96706562aaa049c02706ae024c19a87a7014734946c94093800a047c0498d930eda19743b380050395024e0498005004e03140bf80a315b503166c9876f0cee1db432687670d1e1ccc0028027016a0bf43cd80eb0dd5028e09981d881270c3c17e80090126009c1ab83350f4e189c0628005016a18bc3b382b3014636dc4e289bb128a0ddc1a640a38c4e009c19a80c50c5e1d9c1ab87a7014605d406389cc814702d419a862f0ede19dc3b6864d0ece1a3c39980a3137203ac4d440a38c5e1d9c0c98d890699024e00480050f0e001401380b50c561dbc33b8093160611bc2764093800a024a04dc0fb1ead01f648a891906ee241a039c58104f5009e17e800500fa04ac05a802703be01cc586407d804e02d43bc4027861e01f401380b501c101f6187807c812704fc3ca86dd023d01f600280b5087e01f41938335026205a43cb8093130101f6002811f024a1b6c3ca402780fa0c3c00280b5013608640518ec50c561d9c39f813d066a009c4ee89db13763bbc4e74027866a3b1431587670e661d9425d8479004e04243ce402793ca0a44013413d800a05cc04d812b1d8a18ac3b6865d0279086603e830f000a04fc0b4c797090a07f209fc125090a1e5204dc005025602d45c7862b0ece026c1d1407d800a04ac05a807d088618a43b6865d074604fc19a89db215e277209fc6290eda197458490af02e501f609580b5000a18bc3b3809b0c5e1db432e87670e66001409f833500fa1baa084c2d704bd01f6084807d1b2a26f2084c9ef0212279209fc62f0eda19743b3873302e63b6c10c413d827a05a204dc733027e0cd44f3809b137d04fe58a809b15c504ae0958583037e167c172830f0316100a095c1bf20960b9418783c5031609542ea812a803f007c83c412b861e062c2cf8005025602ac00e8021208213ec09f84f505023e0209fc3c506fe41a48158eb71b5a389c09f881a802b28a400a40d9896a0362120c0310d7107e621681f884670014370421995ce2c6428c8ad4836706cc3d3420187623a02071c335064e264a05cc327178d028e25d842b0172038c05140c78e66031a0fec3350f65077e193846483b3077456c41cb8e6605cc6ca8edb15a104f676d83a4824b225419588c2823f25541958a9881d7146407541098b5a1732075c48709ce0de46ca84cb07ca0f541e040c786fa03aa036c6270eea0ccc03640b5809a004409e40378afe08fc01b8301071e1f62026c07f023e013400281b90b4617841318f950026363484a404d80fe189c05a811f1f8601340028009018e245c24d862f0ece1db4159865d0372168c1318ead0d021fa4084837508ae072c2ff85070d2904262e682090b5a16ac0968ce8818f0c0402640b5809a047c092906500fe189412384d31aee0bd42478649070e3a2c08480b5018e41041a9901b13e2004c17587410a3e0bc205ac387016a03ca0e5c5a303950496026811f097e01fc00281b9024a01c42fc853e824b168c1318f95097e41540ec81250f9202841c9836906ca0b0405a853e839701c43bb80a1051905a68578b18827b01fc11c40ad897608040564127866a260208fc07f024d03fe2ff80ff20fd04661c7838701e5040e261801d02321f2207cc23302e5028e05c85e280b710a453a805b014502b66bb82f50852123c051c0bf0d2a047a03fc2fd009b0134002800900fe028c7e180ad02062a3409e80f9064e2cf408bc7ab1db503e607c816882073f0c0e540f987422a1a051c07f009a0014004821903fa02b4131813d0022045c19380a3166902b603f8097800a05e203fc04d000a002430a821903be168c011824100fe3f0c31587670d1e004411b828d13c2095c04b81f506ea02b407c855307da2b7c1938bbc81f305cc1f68327177d02b630a862b0eca400c07c80ad064e2c8c66987a4815b2fd45ed8be5180616c405640f982e60c9c5fd407f8482008c0ef85a3043218540028009002208dc1b5828d04ae025c31587670e7e01fc07c807109fa040c2a990930b320adc1e48cec820705cc660832719de2f2c2128bd881f3004400483750ece0acc34782cb01f101fe00486150c561d9c008800502060a84193807f02e50b2e2a983ed056f1db432e8edb197103e666083ed01f2329a150cc0317b607745f242459f8610620efc2190482008c30a8005001218ac3b6865d06d609141118327066628a40ef8a271446128c11a424580460dac0028009088a068411a42418432013431a84b90fa2106211cc005037108ce19981de844f0ca454e4221800a088a10cc04d041b076c0114207846a3b6c51741fd9f8601320fac4c300e203fc7f841e1864e289a0efc327145d01fe5788afd154e2c54212807e839f0d047ef4015802a28120b4c7870aae2a4a098c335064e25a208bca8f15062a2c0b98693150902e605f8130809b06fc2d1828d046e004402683c504aa162420c81cf024e06fc2d1828d009a004411b83c504aa162418780050012182417781690172045c5c786290ece0acc0ef8335059627220efcaf10f122bf20b4c005024e06fc11b8011039e0c3c12b862702d2242c2a981df066a090419141df81f62bb20b4c005037e0044093823704ae)) (q (ReplayFast.packedGroup 6 0x10d401780c105a6072434181ef0466058c82f403786020014091845308aa016c17e803720be087c0c580c312a1087e16980050246182c02d813b0c4a37ec21a803105fa00ac00e802f018208fc17b81c90d0607de0fb825481d3408c07440bf817e087a074c4290e6e03a4239414f87220e5c02c80c281d303a421a8031003a053c67a40bf817e410210fc3130245053e10f851f029d05660ac8284862710a40e3430d82e600243ce42b7800a0adc0fe42c1800a0c5a0fec8f1000a07f416088ea8617013c31541fd91e20014092833303fa05d44584307864e23aa17fc125064e23ba17dc02516410bc61b68ea50d45046e08d849a85df14441b741e383d6078a173c03d22490a2e219828a80c3087403080b485c30b8460783050ce50b8600286c2842b162410a839d20f208da03fc925002a0b9c58382ef00da2c0c170821d00fd0b861738925160e0bbc03682e116050bbe17e892485cf0c4449240e785661c3c07342e180c2005216fc2e117ce0b7c0028a9f066a261c0ba801485bf001454f82df05c22f9c0028be105fa0b9a175c0fd0a650b9e54f806d05bd0b861888b99000a0cb454f42df865a2e6216ecd591d360ec474442d9917a283c07e8a5c85af0fa465d42cf903a02d2166c327000a049215dc58b0f790a861158172824b0adc46a88c7024a0a8446941258576049446a8fc30582233208bc1730012045a165c2fd00d90b06160806d0ccd0b0617e86668577230c192831111890ade188866685430adc3b6865d05410ade2bb87c311ad0a862bb81731db6235a07ac0f511910a460028fc30459089e2c4859b044e251c2ec42278c12166c177841709f2089a0f7c60903dd099e3e2826680a316ac02840258522009405a821d08890a461d2802504ba1112140c173001233c2012cb0d004a0bf43404025804a1a02115c5ab1d39039e21280e6806700cc010822a8173001405c8ae884f70504002850b122e0c442448483076509de199822e84db13d420d42658ce20f3a12fc27d0289003627c84f5048e10a41fe846d083a1f44006414d80aa067c0a6830520a1072e002812282ff36d46d9864080a314040284071800a2baa030c6090b46003c10e806104be4202030c25d001e01c403081cb04c9018612e817f0b1601820bfc0710b160874008800f04ba168c0e58115011e05fc13280230d820902132c509046e09b418780cc80e3087400785a30c12097c03842638286051212fc38d0c81085e0e5800f84ba168c2fd85f10bf217f431a801107c208742df8217008a004c007828c84bb08742e542279f4a1902111c61909963d6210dcbf7064e001458b4219898e103437e42178c12115c31b8604813b19c404e420f8c4e013c0368316840300241a841df839244a20bac21d02e905de0bb8d7083b314142bf86610169075e0048e9080f72b541938bb8807700ec03d41cb8c12072a0e7c0090c5505260a4872a83971684806404d809a070e1c4908083770aec02641938866138c23b417f8b461ddc29083da82f3132c833878882eb172c05a411f823e25f455441698b7e011209fc4e70e1a185a07fc51f01fd04f628085ab04c9014610580510b25049e7328dfc823f0c941938abe82270a4c27b410b817e09aa084c37b15ad040e2a78aa9066a2642077c0ef141e0ca455440ef866606ea016c0a10205006e00d802c81c7111c22e40e1841e086c21c84a4813f008c036c005004b038403680c5024e1314071859d022638140129015013e0d6c84e409f8b3a131404f819f04d21024810905304b9038e06281db084101b60628127021201b40eb85a5014e0a3410180e301de1d9a071c7c30c5e18ac30a80e281df1ccc3ce817301de0c9c4768bca81f3093c2e08ff480db042406281d701f204f403682350446042c08f81c302f101b608480c503ae04f41ad81270b3a042406281d701f2073433e84c50c4e144403686eb09363b1431487670e661cfc6cd81690b4e3d441e185d5002604fa0b4c59d0bb2033c125825305620dfc0788641208235441d88e9280db16742628627061e160c036849b1d6a04fe7598640827b189c4218333042e12142458ae88263089c501412b84023a4a093c41b0213076c06240e396f2121c5b240c5818a03862ba85110dd5031600280c501c2038a062c0c501c3001409381bf0f861db407085a504ee0e9408487c30ece1ccc093879d040606fc07085a50e7e1db4288904b0ca6095c2d3886107861bac6ce812b0dae044a095c3350f29042609381bf0f861db407085a504ee1d94801812b0262042434689628213169409986530b4e16c47fa8583021104c63e181270ece1ccc28886eb1b3a1e5c4ab412b824e06fc3e1876d01c2169413b84170749049e00287688147121c051411f8f861db432e8edb1461042e3e187670e660ccc0b985010f3a111430885ab0aa9038628880e0821327544b989d1039e262a070c00501c103ee1bd810a81c3042407d80e08213047c07dc00901f60cd408480fb0656009c10181270c561d9c399851d06f22b52093c61514f903ee00480270406049c098861501f5049e004894d0c2a009c10180fb81f618aa084c02704061f0c07dc7670e6614741bc86ea81d708fc2874027800a009c3b040e1864e049a049c005087d009e0138005016a10fa013c093004e121c05a80e105fe) (ReplayFast.packedGroup 6 0x51c6c8405b859a07f202cc0e70cf5015e10e822c806b015c002805b0069015e196803580ae00d402c808100da200430a8079039d015e002808500ae1fc401a80610b2d015e01a8009006a01840448f210b12021c045806700ae07cc79240678b36162473b803500c2019c046808b053e42a41338fae8113162401a808d010e002405a862307de1b4c79b4085806a01e4042830b0c5615dc375803500f2021431585770ad6065400287db002217a2042c0350c22021400287fa810b0c9c01a8611105d019e01a8059010201b400280670fca0f9c3048061047608b2033c03500b202040368067006a018432a407980b202043b3803500da1b4403c880110ea2064044808b10b901e604287670da201e4002808901161f3c3fd885d0fa501e63b3868f064e01e419a87a0810b021400287af064e1ed2042c333000a1c72040c2fd00b101e612e8b01101d019e1938818806b00d400286970fae016e19287d280b3202419380050fad00d6188882906220c9c00287f6805f0014440402d839a001417e867d0622050401685d50ed6174c0678fc3055a0abc12a803320823e0c1b8849b14c204ba016c141005a1e342ec402d85fa0c4433e8583049e092c016841b0bae073426280cf056203c48208f8306e2190481e89171cae354475b8de91cde38247498e2701aa02240d68413194900b62eb81cd0cfa17240cc81970336106c1f180cf051e0ac481483710c8240f448b8e571b0a13bc41a402b86ca36ea007c02b098600b40d380a7085241fc6bb800d01b23a2c05d8013001d00b6017802d0c1602ca017c187005b00b4832800d085200bc2478453058218d42f88035047a004c1ee80ed039a09a40c940358c6a414c02c402f8f2218d42f8827f002607142388719008900b683284c3001a10a430584910c3e3cc418881c7005a17f41a787bd05e2004a016c4c300b500ae0cb802b006200b40998fac805b00ac1358066805710a483f8d77005600b41228394805b003403c802b060a0d5c214907f06ea3d1423c84c31e6235dc0c680a11caa0e3c029802d05ca12740ac8ea10ac6163c250852f098e00bc04f862f0ede19dc0408dc909d2256a015c42919ce029c2d28091001a35c40158825006a06040b183ab002502062768cf880f300342618f3120ca0b0202dc1630a7e0642015d04905190086036843e801b0bf4010824f0019003e0c38418801b00ac010800f0606003431284290c16016c0838637006e000c2ec869d18d9016e02a84c30602008400686250852182c123907f1f6a21cc0cf80e100b236f41b98177012901667b3841a80ab0bf4180802b000a02b40f34037849a0ad2015c02b02c610a4006860b00560af400786bb083500ae010802b0bf21894121824f0ab900ae31a905314c900860158021092604e400686250852182c67a83df0c7e18e40478287051607fc082402b805600841a3800f0de2417c26d8365010200d431f80e4805700842498139085216940f886f9071600aa010c0550042003c00680370852182c02c86370c7e169415e83cd072a08fc1684059853601560108037001e10a402a86370c720f341468059053a004c03c8045123a3f7202cc637051a0a741ad801280ab015431f85a505fa00dc21483cd001a008430582bd001e0e5402c8d770c4a21cc1624055850e023c010800d0e82150c214860b054a01540b680371aee0a34052841a80ab189409d852505ed00860068037001e0c0c21480550b1e167c143828d004218e41e6829d002631b402240218c4a10a4305874103fe143c010840704d641fc055405580b6058c007830300a9016e01b8d770835015602d805480cf35dc20c40558c6e242415a4037801e00dc31285a50b3e18fc080848f083100de01b800f001a1894214860b00ce1d04042805503f603aa02ac08500ce24240588055001a1d04007850f0852182c0fb405580aa00340338741010a182c2868de1095d02c602a862500ce10a43058de108e50216006806700aa18943058de10515019e02a89090056091c17182c3068a0afc0258067010a0d74146819d0df60ae435b80dd0d16005c0f581ed063a2e2c19040858c6a10a404280b12152004c0e484ce816318945214085857e18d431282e30a5e021423b905300260bb4537831d057207ac1a182930b69021631a90a90cda004a015c08f001a1894214845308e620fc1b2904100563e0c14382a70392033a015c4290c161d0404282990055016e2af800280ab0534146403780aa0a32007c00d0b46003c3a08507043a023c01b813b01e6016c02a90a480b700340078741043a168c04780370276046428380f305ea34643118418806f00342d1800f0e8200dc10e805b1212147c201405b801a10a400781ef043a016c0dd8d2d0b46023c18181f505fa36aa02dc00d001e1d041c284510a7d00de09c84930709003e00885f9001e004c10e881702d1003e00786350b46201a017c02f09da1c9439387290e661a3c34c865d034606ac17787bb0ae60f046cd85d10b9a0f5405882d6805f33ec67f8cad19fa322c09e8cf6801b17f4312860b005e123c25d800d0c8100be017859f0bfa058c20f402f85fa17f40b18371205a0e9c26a402b860200ac22981ca80570bf401b802b02760b4c3128fda80570c0401b813b0c4a37ec120801d0d960014091802b0062))) (q (q (ReplayFast.packedGroup 6 0x105c1c88043005a0eec2f3860b0c1a17b423880db02aa369470a871a805b01bc304860b0722010c2ea80d500ca179c2f68eb7052e105423880bd1cde06d432184d90151006e0208007006601bc064801b008617540348eb7052e00f403c836d043200c42f380d500ca1724305860d0bda11c41278e0902aa216470a8e6f1b5a06d432180a5006a03dc137802d20b501a603785e70c0e182c2f683bb122e036c034847080f301bc38d804280d305446d2404381ce025200dc0410192001c2e4863d0c12182c31d839107fe0d941f1801b03062984070883501a23614277828f084d0106064806f0066001c304860b1cae0ed41df80411ca2397c1c88365095637e420b80e101a100f60378033000e18242f386070c1617b401e8dcf00d23abc233811b00863a5a034ce5b00de00cc00386090c160eec1da83bf1d0a3a5c75d839107fe12ac1f184171b0e01a4705403d8bce17b4094803c80d7160c1cd406984f6097a02ec27d04c5010e1d8841707223a12019c5e70bda00cc01ec0c908e100ce303860b006600f40788d50807b34f4303860b0c76183406d8d2701be3c8c4418d23051a34c413e822f00dd00ce0ad81511aa2036c693400782e2001c2b1803300de095420e805d00860ffc01e405d87720ef46a840439a8a0efc740403d8c760a3430486070012063c141801780f235cc6b482711add001e00b80330c12181c0378171007a163c29780431a7a3544698805d1a8a0eb46a485450a96357469a8803023a1ab46919039030a10746a683e3000e43bc69c405d9a62354469e806f0c7a1824303860b0c760e441ff83e300360a3469180d104fa16cc117867503a6192c0678803055634d2021c6090c0e00cc0b8803d0b1e14bc037804300d238241dd8dff0d96017441840698c12181c0198171007a163c29780430a96151400b806900d61b2c408805d01b601246cf406b80de005c0b886090c0e00cc01e858f0a5e010c2a2854b00d20eec0208e1d1006439433280b080d3019472b8eb71c4e035414b81e3023a1ab43258d8520720614408841d1d463a041f18007081e390405381a92251010e01e806f0c12182c03480ab00d500f66ac8e0f1d6601ec055401782e2005c01e852f00661824305806f00d2010c7598d5100d7395c74983b11d020e441ff8d85023a092c713404380de00cc304860b015634f46a08d49052a01ac1d68d4507220fbc1ff83e31a9a348c205804301a609f418d81b5205e3552055c06f0c12181c305863b07760ed473d8e5107220ffc1f1828d1afa09f40a28141045d01a66988e03076a382200bc0330c12182c03780171a6238241dd8dff06ca060c4184017807a02b42a585450156005c20e40419a7a0eec726401780de00f429786090c16005c69e8e631c2e0eec6e18e4d21ca0ffc1b281830cca35cc0a48d9e802f0f8c01e806f0a5e182430580170752036c024818300820eec69a811d1a4501266cc811d0001010670e811d1af1005e019806f030a204402480171c3a0eec69a40178a5e182c306806903d61ffc35690e5207214b433280b11a8a35046ae8d4d06c2103c00b83d101ae0104240838101b6027c69383011e450106303860b07a611042418d27024201040a88d2a8163181c30583bb214e3a34246848307a6335a055c03d015a15142a5852f1aa2395c7378eb71c4e035414a8dc3023a192c8518d85030a3a8c20780ab01623abc2358dcc81a301bc30580c1040902b66ac8eb300f718f431d806f01ce1b2c02e804b81b605fa01ec033205e10840258d591cbe383c73a8ebb01aa0a5401e81b500de13ec759807b01ce408c74d407b876a1044056405f81aa03446b9404b8c12181c2c7404980f635140258d308067012412185e7049e17ac02f86cb0aba181c019821b0b7e205441340338092090c2f3824f0bd6017c365855d01da0dd4304860b0c1a00242df8e9b1d52356472f8e2d1d822014205836301aa14f410486570902030c1c88a610ece0f8c1ff80330566362c137812d04ca1a7a024c06f049e0124127806f01d6356407380c9012903ae075806f077a0ee4079cd51019305ac06440f189f6126a075c24f1a8a3a2407586090bd6179c30385630006090c2ac40eb80de03ac07381711d0103b6304860b06ce0fbc1cc40eb8c12181c1f840e7877e0eec74440959d020ef4759407b807e00f46ff404985ba01ec0248d4880f70ebc1db8d4480b3132c02c406f80f60c44037407b800a1d6a037c00500f601bc35a407b800a01ea037c09501ce01bc04f80b30ece1ccc00480eb1b36184439f800503d204d4007808e812b039c037809f01661d9c399800901d6184439f8005064e07a409a800f012903ae0028e1902e5039e00286b500de00140f4817505c10396002844e8183120406040e194c2053a049c06d0125037608a80b481b30c4410a8238818702cc163401f803e1352059c0b3009e1f0c002800d0469030624380b88167013c31787c30602043a01ac03505cd02c601a82a2815b00d481240ab806a1d1200bc035002d02a601a834a814f00d489c40a5806a14ea04acba7018e2ea2048cc4d015230c2047c17b06f20422046c0051c21022e5ee8005073d0206040813081132bdc1938bd4810f0014139408581fa0b6a040c33303c101e603c827904fa38d203ccdf504ea37e2033cdad1a4e) (ReplayFast.packedGroup 6 0x1402780b30ece1ccc01382030f3a0bf471d402785fa02cc3b382b300de009c00380fb005d009e023804b006e009a025c06f0096027c0598767009e011c0268051064e003c3918bcb06f604da028c04d0f26012a026c04b066a027c05987670e7e1404023804f0e661e741018d9b06ea08440378e59009a00344c1404d864e012e1658005013e02cc3b38733061a080c39f8173008e14040278d9b06ea08443b040498942001a023c2cb0471010e1bb806e808301042e5863506b63e92020c63506b6004c05b81cd0c6e076c14480f9084100fe5f78327007d00de2cf8036807f0014587403d9df201ba01dcd8f00dd005e00b8050807311fc07e8178800300044344037800208ea01ac0011265008e0008746804300047ad401b8002190200ac02d0046001400d862700de005404d821d04ed0056016802304060084002801b0c4e01bc00a8577006a0bea00ac02d0046080c002801b002a087426880370c2218541aa4037864e189c04281fc806b2e3c10e86c5010a0ccc45d401580460084002801b0c4e01bc17d862f0ece1a3c10e8015006a00dc5088ae715260ddc1f68615038100de00280210c4e0a8417d40358c4e008400282fb0c5e1db432e802d0067068457a401580360014011802d043a134400d8023043a000400d85a10c4e008400282fb0c5e1d9c159802d024a008c0378173006616ac2d48b190a0a15fc114803706ea40fc4b38f5b002900ce31382fb0cb618ba016c01b005a008c0028056805b006c0ba906500de0014004802d006205cc092848d045608d2018c02d000a002404b8615064e18ac199876d0cba081a016c0210441008e00d80b5004600b416781c3094e03fa016c01b016a008c12e8009000a01bc1068015818218bc268876f0cee338c00a40238036008c16785f901b9008e00d800903b2008401180c30eda197410480050b9a189c6d082fa8047006c0378021000a07647628009090218a43b3873f0c4e008c17d82f3066a08dc4f689e713e6095c768402383b23b1400484810c521db432e80b5045a085c11b8257004605cc19a89ef0146275a011c4810a6a17342d583eb0221008600d8227004201bc06080090c5e1dbc33b802306ae00140d28fc309da06ca010c01b0b120084008821d00990086148801b813e006a00ec00f1475006e072801b004201b41878927003a0c9c16f8d2520dd00860ed8092803b01b42ca401b80da0c140378a891622185400d8b0d0aee00b46ed876d0cba068200dc30500da12a4037830500da007403f802d1622006c21f401d80de0c140368a890042007420b8adc805b12341878124803b00042cf830f04760494003848d20021d9c159800f04b62baa00dc0010b3e077411d8007800e006c04340078622001a00dc32d01190066244806e800f006400380051c222aca00ccdf1000f001400380890596022a003c08b000e05d40028080802f15cc037400b86f601ba003c005000e0c9c4ac4007930a0cd454e4003800a2c42000c0190002001c30485eb0bce181c0058003000e057400b863d0c76012a00bc001000e18ec00b800704a605c400080070c1217ac2f386071d66000e00182490ab1006600080070c76005e12985d88017094c00340018016001c31e86070c1618ec3068167049a057480d8b6b0316014c129828d00020b6424c801722960aa40db80ce800318ec146863d0c12181c0bf8d971b3e3694000851504fa29b2005c0070c7a182c31d860d02ce093400c801b02ba062c129828d1b16397c707817f04fa002a00dc60b000e01d4304860d009e083c00d8ccd125e2c445c080fd029619e43b840198b4e00b478f8339000e09340b3901b031600741298249006209440048d8b1cbe383c71680191ba500c600385e70bde0b8c02786bf05ed00b600381670c7a18ec00d815d04a6012a00dc6090c16183410781ae801722fc52f80fd1421001e00384f50035001e20d800700de00b41df85e708f2182c2f6801b076a00c4239807b01b60eec0058da51b3e0ffc81184ab203e14bc02488348017002c003403181b6182c303891708d605446d3402d803613d400380db1a4e002e303860b02be245a003c0f300361824305802d000e002c72b8e81072220441b2846b07c636140c18a611b9a36b402e8e088017118c00d4007805a006c00384631cad001e016806f077a006c00384631d6601ac00d802d00de001c0188463077a3acc2358dcd0baa3adc14b83e301aa00fc2e4860b0c1a3a8c1b0803306ae002c82081530282050c70a80668017103c00d80070b9214bc2a586f71c4e16440058e4103be39ba019c01b005a01bc003803108c60ef475985d51d6e3a8c207836106ea18f431d840901aa11ac6e68297007e093c1258e091c4e07ac023871f033237a2016c02d006309b400d402d80de00c4064802c80630f8c00d86090c0e182c30680311d26394427883ff093635f40a0814504de09f40f28e028063001c20b860b0c1202bc018801b20420ffc02f83ef0c0e182c24d81410c1202bc31e83e30bda12740c4818d006638bc6c0403380be05041af86f50a6e058401d403187c6006c003863d0bce17b472b841707de0ffc06a8ea31b0a00e4239905d093a06241af818d0139006e2f385ed0192006c236402d8f0a04aa00dc041019200f40378033000e1824305801b09ca)) (q (ReplayFast.packedGroup 6 0x3e01280210006010401b8009007a010401b8011004200a4183400980420bfa001c003001200fc006800f00c2000c2b18021003e0094092802b006e0984578400f80ce018400f802b0006092c01980bb1f32093c7c581eb1f6e0a4c1298ee700120094137873d0d4a439411880230b7e3f5a001c06100ce003402080450042016c285803b00fe000c00080590996003c77b40458042016c02240118006004401d4001805a0002020c00d002d00fe6f9803e801f0034007403b80b61082018c7b30249008e00280230b6205ca011c32d0b6216b42d3803b05aa0194033401b801201240b5801b00a6011200dc04900a6007c018800d00460e44112869d07fa01b400d4023809205ac02e8023098a2032011c04902d6007c02680550842106c02f81b70b3a008c6a783a90af1008e0368023081100c600181710091001e09281d5066600c2000c007000100e61968038807b0cb4020402b805606c401e4049809a0142021c0170016010c024400381b2000a00ac01501c501b600a816480d7005407a4069802a113a033c015037101961ce800280c700541e54061802a1fa202fc01500c5017600a81bc80b73e9c00140578dda000a02ac0150ca1014e24a800280a312c4001404f8c3e000a026c61d0005012e00a8c208093005460e4047802a2682022c01503cd010600a88fe807f005455c403d802a2b0201dc01518ad00e600a88da806718c40014031802a22ca017c015148100ae00a833d1eb900a6005809880430c540014019806e006405c401f8606000a00bc02f002b0c44001401380160432008c58b0005003e047817c80131614001c00d000a01a400782d500ce004c00f802103b60c9c16f8047009e012c001825d00221e2c026806d014200cc01e813f000e00c42638049002a00a2001c01f00060c3c02d400380060c9c0258009009a0df400f81db009e0b7c01c847f1bee001c38482b30c9e1c941f284e70786131c01d400980060084193804f0026005c004402185aa01a2007c00500410036002800d00d2003c033800d862a00343de8585007d003615d861f0922003418a8313008a01040154045862a001430f8491001a3a3c27980be808312440fc800d0c3e0c541898fe7208100fe2488cf50f7a187c074800d800a0c0c0068068807b132c0218ef6804f009c03e403b80620122009c005002500de241806e806711ec03740078972001a018c431000d00b631a80068027004c03840278a2201ca010c02100260bea010c0330042001c033806b03b601fc01680088043008402e8635096e169400d40218042000c013806e804300cc010801300ce01ac17d81db002201b4007877503b601fc007805f027e131c7b287e10f160284014c79904b1008600385a3006600a403f806700d6010401040298052097402e803d001e0142016c4a300ba00b412e802980520cac02b402d805a0144265803b000500b6251805d099601bc00680530c32088c7a085631d72020c00140278ae600cc1bc820b001100962c68005002701ac0098068803f00140354013804a105c00f8025002606942cf8065072213e400d82530689007e2cf802503b6007c7fa4025802606942cf830f00b6126c48b8025031a010401a80650722008c7de806f06ae09bc1728f2d049a090c7768f9f00ee044a012c305061e004c48b849b034a167c03081231b5e006c012816f1e9d0096182806f00060dec02883350049004e01b8055006e04cc182859f004e16e41878013008a007e20b801e8027004c1ee810b1f05009e01b8d57004e0c3c06680ce804f074402d80370266001c037803100ea00b41958026805b122401f832b005900fe265864480630c1402b83350061000e001803e80eb000c1744071800606aa036c003043501ae001811e80d3000c07740678006040a032c00301950186001849880bf000c3fc405d80062b9202bc0031551014e0018a9080a3000c579404f80063012026c0031785012e0018bce808f000c415403380062c92018c003132100b600189f48053000c4b24027800625e2012c003139500260018008803b15a4037400997fa001401440038006002200ac7e1000d000e0018175008e08e2001c047004e000c002801c801306fc001802d001a000e0048061009a0054004806100060cb41938027061e2e6a004c00905c600c400140098006084c04b4003800600240028027087d002603081bf00070014004800302ea08d2004c033000a045c0124003800a00cc012802700e2000c025807f08fa41bc3b6865d000a00240d0404d804e0392025c033004e000c0028025004e05cc2d581d70402076c1ac8ab6806700cc023c30f002b0bf400a4033800a009c0198fc3154100ce0028027064a2adc0ba832913f5009e0138047001e00ca01bc041030d00ce0628027001a011a013c09f009e00cc01b80270db60c0415b4027806e009c02580b30eda19740278bbf17823b6c5e240378066009c059876520061d9c39f804b006e0134308805100a60c9461083090632055a029c325183d01460598767009e0df406380050501013601b804d064a316a026c0370096013c05987670e6614446cd8325012100de01b82f9005100de01980b30ece1ccc72c806e8067001401380b30eda197402784e1006602cc3b6865d009e009c00284e1064e2f4476d8bca804f) (q (ReplayFast.packedGroup 3 0x44011801f0efa018c69d400f803e004436f800d002e003c004801388f2013c028400f8006003c00f80210071003e005801d024d0026009803304a6003c1bf8025000600241968333066a00bc01a80468013000c0098025002210bc00680090026003c0128563000613fc01e801705d6012a004c013004a0022009c00f004a00cc297802b0046004c014800d002200841c880270b7e3f92014c041005600cc129800f06fe0044014803e80830034009802100d5004e0208011001e000c07e801300d100fe00186e3006a10fa015c00f000600ac0088068807b0cb4001402b801a005c00585650e7219a46fb80210079) (ReplayFast.packedGroup 2 0x1400d8015001a005c008801d0006002c0008037024d0006008800f001613fc30d800900760084009800700060b2419a8529084a00040184011801a0024008801f00b60062008c00300220084183401f801a005c00180110b2a003400180fd001200ec008832d003e0acc6fb8789087e010c0168056803f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33053 : (runProg 6 (evenMask 217) (s33053,get4 s33053 0) p33053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h80 h84 h88 h92 h93 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s33053 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4347,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5198,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1965 104),(R Z5584 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2962 121),Z6372,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z166 u20 20),Z4703,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1108,(R Z5315 u100 100),Z1108,Z1108⟩,⟨Z2256,(R (R Z5686 u100 100) u127 127),Z2256,Z2256⟩,⟨Z3388,Z6614,Z3388,Z3388⟩⟩,⟨⟨Z462,(R Z4838 u100 100),Z462,Z462⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5396 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u57 Z2512 57),(R Z5853 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,Z6881,Z3675,Z3675⟩⟩,⟨⟨Z632,(R Z4968 u93 93),Z632,Z632⟩,⟨Z1737,(R Z5498 u127 127),Z1737,Z1737⟩,⟨Z2697,Z6078,Z2697,Z2697⟩,⟨Z3885,Z7494,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4406 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R (R Z5223 u93 93) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z5605,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6422,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z290,Z4744,Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5334 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,(R Z5705 u100 100),Z2313,Z2313⟩,⟨Z3449,Z6652,Z3449,Z3449⟩⟩,⟨⟨Z488,Z4866,Z488,Z488⟩,⟨Z1464,Z5415,Z1464,Z1464⟩,⟨Z2590,(R Z5872 u127 127),Z2590,Z2590⟩,⟨Z3757,Z6913,Z3757,Z3757⟩⟩,⟨⟨(R u80 Z691 80),Z4988,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1788,(R Z5518 u93 93),Z1788,Z1788⟩,⟨(R u126 Z2815 126),(R Z6128 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4067 u93 93),Z7610,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5244,Z969,Z969⟩,⟨Z2151,(R Z5634 u117 117),Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6478,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z5351 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2391 126),(R Z5770 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,Z6710,Z3545,Z3545⟩⟩,⟨⟨Z546,Z4924,Z546,Z546⟩,⟨Z1566,Z5432,Z1566,Z1566⟩,⟨Z2642,Z5994,Z2642,Z2642⟩,⟨Z3805,Z7099,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z745 71),(R Z5011 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1839 u40 40),(R Z5539 u93 93),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6192 u88 88),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4235,(R Z7714 u88 88),Z4235,Z4235⟩⟩⟩,⟨⟨⟨Z87,(R Z4648 u127 127),Z87,Z87⟩,⟨Z1047,Z5286,Z1047,Z1047⟩,⟨(R u107 Z2217 107),(R Z5652 u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3339,(R Z6528 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),(R Z4812 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R Z5369 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2440 107),Z5817,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3642,Z6814,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z585 80),(R Z4948 u117 117),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u1 Z1666 1),(R Z5451 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6030,Z2665,Z2665⟩,⟨Z3840,Z7208,Z3840,Z3840⟩⟩,⟨⟨(R u80 (R Z806 u72 72) 80),Z5045,(R u80 (R Z806 u72 72) 80),(R u80 (R Z806 u72 72) 80)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5566 u93 93),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z2946 57),Z6260,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4276,Z7812,Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4371 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z886 u20 20),Z5203,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1975,(R Z5588 u100 100),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6386,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4718 u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5321,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2260,(R Z5690 u100 100),Z2260,Z2260⟩,⟨Z3422,Z6622,Z3422,Z3422⟩⟩,⟨⟨Z473,(R Z4844 u100 100),Z473,Z473⟩,⟨(R u92 Z1433 92),Z5403,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u121 Z2542 121),(R Z5857 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z6888,Z3712,Z3712⟩⟩,⟨⟨(R Z650 u93 93),(R Z4973 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1755,(R Z5503 u117 117),Z1755,Z1755⟩,⟨(R u84 Z2705 84),Z6092,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3988,Z7532,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4415 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z5228 u93 93),Z910,Z910⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5612,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6436,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4748,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1171 71),(R Z5338 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5715,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z6666,Z3491,Z3491⟩⟩,⟨⟨Z493,Z4887,Z493,Z493⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5419 u93 93) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2610,Z5960,Z2610,Z2610⟩,⟨Z3761,Z7001,Z3761,Z3761⟩⟩,⟨⟨Z705,(R Z4992 u100 100),Z705,Z705⟩,⟨(R u107 Z1805 107),(R (R Z5522 u93 93) u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2826,Z6144,Z2826,Z2826⟩,⟨Z4103,Z7629,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4496 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5248 u100 100),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5640,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6492,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4789,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5356 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2403,Z5776,Z2403,Z2403⟩,⟨Z3564,Z6740,Z3564,Z3564⟩⟩,⟨⟨Z561,Z4934,Z561,Z561⟩,⟨Z1579,Z5437,Z1579,Z1579⟩,⟨Z2647,Z6002,Z2647,Z2647⟩,⟨Z3821,Z7137,Z3821,Z3821⟩⟩,⟨⟨(R u71 Z751 71),Z5018,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R Z5545 u93 93),Z1879,Z1879⟩,⟨Z2878,Z6208,Z2878,Z2878⟩,⟨Z4246,Z7772,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4658 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5296,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 Z2230 107),(R Z5661 u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3353,Z6572,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R Z4818 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z5375,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5828 u117 117),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3649,Z6854,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z590 80),(R Z4952 u93 93),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1694 65),(R Z5469 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6046,Z2669,Z2669⟩,⟨Z3860,Z7223,Z3860,Z3860⟩⟩,⟨⟨Z811,Z5049,Z811,Z811⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5572 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6278,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4295,Z7821,Z4295,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4384 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z5207 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1995 7),(R Z5593 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6396,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5325,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2271 107),(R (R Z5694 u100 100) u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3428,Z6632,Z3428,Z3428⟩⟩,⟨⟨Z480,(R (R Z4848 u100 100) u127 127),Z480,Z480⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5407 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2560,(R Z5861 u127 127),Z2560,Z2560⟩,⟨Z3737,Z6893,Z3737,Z3737⟩⟩,⟨⟨(R u30 Z658 30),(R Z4977 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1759 u100 100),(R Z5508 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2735,Z6102,Z2735,Z2735⟩,⟨Z4012,Z7542,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4420 u93 93) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5232 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5616 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u92 Z3117 92),Z6446,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z298,(R Z4770 u93 93),Z298,Z298⟩,⟨(R Z1177 u88 88),Z5342,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2346,Z5740,Z2346,Z2346⟩,⟨Z3503,Z6692,Z3503,Z3503⟩⟩,⟨⟨(R Z517 u43 43),Z4895,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2619,Z5974,Z2619,Z2619⟩,⟨Z3775,Z7018,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4998 u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R (R Z5527 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2836,Z6160,Z2836,Z2836⟩,⟨Z4192,Z7683,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4571,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1012 84),(R (R Z5254 u100 100) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2175,Z5644,Z2175,Z2175⟩,⟨Z3322,(R Z6506 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R Z4795 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5360 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2415,Z5780,Z2415,Z2415⟩,⟨Z3591,Z6746,Z3591,Z3591⟩⟩,⟨⟨(R u92 Z575 92),Z4939,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5441,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2656,Z6014,Z2656,Z2656⟩,⟨Z3826,Z7150,Z3826,Z3826⟩⟩,⟨⟨(R u80 Z790 80),Z5031,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1894,(R (R Z5550 u93 93) u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6224,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨Z4256,Z7780,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4684,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5304,Z1077,Z1077⟩,⟨(R u107 Z2238 107),(R Z5667 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3372,Z6588,Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4824 u93 93),Z436,Z436⟩,⟨(R u92 Z1375 92),Z5379,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u104 Z2485 104),(R Z5833 u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3661,Z6861,Z3661,Z3661⟩⟩,⟨⟨Z602,Z4960,Z602,Z602⟩,⟨(R u65 Z1701 65),(R Z5487 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2677,Z6056,Z2677,Z2677⟩,⟨Z3864,Z7268,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z840 65),Z5054,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1952 104),(R (R Z5576 u93 93) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2954 121),Z6292,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4303,Z7837,Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4399 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z5214,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5597 u100 100) u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3031 57),(R Z6408 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z267,(R Z4737 u93 93),Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5329 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2278 107),(R Z5699 u100 100),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3443,Z6644,Z3443,Z3443⟩⟩,⟨⟨Z484,Z4862,Z484,Z484⟩,⟨(R u30 Z1449 30),(R Z5411 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5867 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3753,Z6898,Z3753,Z3753⟩⟩,⟨⟨(R u80 Z680 80),Z4981,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1763,(R Z5514 u93 93),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z6118,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4031,Z7601,Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z5237,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2128 121),(R Z5628 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4777,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1198,Z5347,Z1198,Z1198⟩,⟨(R u126 Z2384 126),(R Z5746 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z6700,Z3519,Z3519⟩⟩,⟨⟨(R u107 Z529 107),(R Z4903 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1553,(R Z5428 u93 93),Z1553,Z1553⟩,⟨Z2626,Z5982,Z2626,Z2626⟩,⟨Z3782,Z7032,Z3782,Z3782⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5002,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1832,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1832,Z1832⟩,⟨Z2850,Z6172,Z2850,Z2850⟩,⟨Z4204,(R Z7704 u88 88),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,Z5270,Z1032,Z1032⟩,⟨Z2185,(R Z5648 u117 117),Z2185,Z2185⟩,⟨Z3328,(R Z6520 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R Z4799 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1305 30),Z5365,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2426 u43 43),(R (R Z5785 u117 117) u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3613,Z6760,Z3613,Z3613⟩⟩,⟨⟨(R u92 Z580 92),Z4944,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u30 Z1608 30),(R Z5446 u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2661,Z6022,Z2661,Z2661⟩,⟨Z3830,Z7156,Z3830,Z3830⟩⟩,⟨⟨(R u80 Z797 80),Z5040,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1919 u103 103),(R (R Z5562 u93 93) u117 117),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2926 u88 88) u128 128),Z6240,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,⟨(R Z4266 u100 100),Z7796,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨Z159,(R Z4695 u117 117),Z159,Z159⟩,⟨Z1082,Z5310,Z1082,Z1082⟩,⟨Z2242,(R (R Z5671 u100 100) u127 127),Z2242,Z2242⟩,⟨Z3382,Z6600,Z3382,Z3382⟩⟩,⟨⟨Z453,Z4831,Z453,Z453⟩,⟨(R u92 Z1421 92),Z5392,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z5842 u127 127),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3670,Z6870,Z3670,Z3670⟩⟩,⟨⟨Z621,Z4964,Z621,Z621⟩,⟨Z1724,(R Z5493 u127 127),Z1724,Z1724⟩,⟨(R Z2688 u20 20),Z6070,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3880,Z7276,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z849 65),(R Z5194 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R (R Z5580 u93 93) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z6358 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4308,Z7852,Z4308,Z4308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4354 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z5200,Z864,Z864⟩,⟨(R u104 Z1966 104),(R (R Z5585 u93 93) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2963 121),Z6374,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4707 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1121,Z5316,Z1121,Z1121⟩,⟨Z2257,(R Z5687 u100 100),Z2257,Z2257⟩,⟨Z3390,Z6616,Z3390,Z3390⟩⟩,⟨⟨Z469,(R Z4839 u100 100),Z469,Z469⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5397,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2518 57),Z5854,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,Z6884,Z3677,Z3677⟩⟩,⟨⟨(R Z646 u93 93),(R Z4969 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,(R Z5499 u117 117),Z1743,Z1743⟩,⟨(R u84 Z2699 84),Z6080,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3895,Z7505,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4407 u93 93) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R Z5224 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2083,(R Z5607 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6424,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z291,Z4745,Z291,Z291⟩,⟨(R u7 Z1149 7),(R Z5335 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5706 u100 100) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,Z6658,Z3458,Z3458⟩⟩,⟨⟨Z489,(R Z4867 u127 127),Z489,Z489⟩,⟨(R Z1473 u61 61),(R Z5416 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2602,Z5954,Z2602,Z2602⟩,⟨Z3758,Z6964,Z3758,Z3758⟩⟩,⟨⟨(R u80 Z693 80),Z4989,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1789 u43 43),(R Z5519 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2816 126),Z6136,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4068 u93 93),Z7614,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4492 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5245,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5636,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z6480,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),(R Z4785 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R Z5352 u100 100),Z1206,Z1206⟩,⟨(R u126 Z2393 126),Z5771,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,Z6713,Z3546,Z3546⟩⟩,⟨⟨Z548,(R Z4925 u100 100),Z548,Z548⟩,⟨Z1574,Z5433,Z1574,Z1574⟩,⟨Z2643,Z5996,Z2643,Z2643⟩,⟨Z3806,Z7110,Z3806,Z3806⟩⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5540 u93 93),Z1871,Z1871⟩,⟨(R (R Z2874 u103 103) u117 117),Z6200,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨(R Z4240 u117 117),(R Z7716 u88 88),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨Z88,Z4650,Z88,Z88⟩,⟨Z1049,Z5287,Z1049,Z1049⟩,⟨(R u107 Z2220 107),(R Z5655 u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3341,(R Z6530 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R Z4813 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5370,Z1341,Z1341⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5819 u117 117),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3644,Z6848,Z3644,Z3644⟩⟩,⟨⟨(R u92 Z586 92),Z4949,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u1 Z1672 1),(R Z5452 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z6032,Z2666,Z2666⟩,⟨Z3854,Z7211,Z3854,Z3854⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z5046 u127 127),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1924,(R (R Z5568 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6264,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4286,Z7813,Z4286,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4374 u93 93) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z5204 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5590 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6390,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4720 u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),Z5322,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2261,(R Z5691 u100 100),Z2261,Z2261⟩,⟨Z3424,Z6624,Z3424,Z3424⟩⟩,⟨⟨Z476,(R (R Z4845 u100 100) u117 117),Z476,Z476⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5404 u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2547 121),(R Z5858 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z6889,Z3713,Z3713⟩⟩,⟨⟨(R Z651 u93 93),(R Z4974 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,(R Z5504 u117 117),Z1756,Z1756⟩,⟨(R u84 Z2707 84),Z6094,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z3996 u93 93),Z7535,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4416 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R Z5229 u93 93),Z915,Z915⟩,⟨(R u121 Z2115 121),(R Z5613 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6440,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z4749,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u71 Z1172 71),(R (R Z5339 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R Z5728 u117 117),Z2336,Z2336⟩,⟨Z3498,Z6668,Z3498,Z3498⟩⟩,⟨⟨Z499,Z4891,Z499,Z499⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2611,Z5962,Z2611,Z2611⟩,⟨Z3762,Z7005,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z716 7),(R Z4995 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5524 u93 93) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2827,Z6148,Z2827,Z2827⟩,⟨Z4114,Z7656,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4504 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5251 u100 100),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5641,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,(R Z6500 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z4792,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5357 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,Z5777,Z2404,Z2404⟩,⟨Z3570,Z6741,Z3570,Z3570⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4935,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1584,Z5438,Z1584,Z1584⟩,⟨Z2649,Z6004,Z2649,Z2649⟩,⟨Z3823,Z7145,Z3823,Z3823⟩⟩,⟨⟨(R u80 Z785 80),Z5019,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1885,(R (R Z5547 u93 93) u117 117),Z1885,Z1885⟩,⟨Z2885,Z6212,Z2885,Z2885⟩,⟨Z4248,Z7774,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5298,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2233 107),(R (R Z5662 u100 100) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,Z6576,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R Z4820 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1370 92),Z5376,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z5829,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3651,Z6856,Z3651,Z3651⟩⟩,⟨⟨(R u92 (R u80 Z591 80) 92),Z4953,(R u92 (R u80 Z591 80) 92),(R u92 (R u80 Z591 80) 92)⟩,⟨(R u65 Z1695 65),Z5471,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,Z6048,Z2671,Z2671⟩,⟨Z3861,(R Z7241 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z814 1),(R Z5050 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5573 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6280,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4298 u117 117),Z7827,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4390 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z5208 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1996 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4734,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5326 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2272 107),(R Z5695 u100 100),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3430,Z6638,Z3430,Z3430⟩⟩,⟨⟨Z481,Z4849,Z481,Z481⟩,⟨(R u92 Z1439 92),(R Z5408 u117 117),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2570,(R Z5863 u117 117),Z2570,Z2570⟩,⟨Z3738,Z6894,Z3738,Z3738⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4978 u93 93) u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1760 u100 100),(R (R Z5509 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6104,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4022,Z7562,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4422 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R Z5233 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5625,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3118 u128 128),Z6448,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4771,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,Z5344,Z1184,Z1184⟩,⟨(R u126 Z2377 126),Z5741,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z6694,Z3505,Z3505⟩⟩,⟨⟨(R Z518 u43 43),Z4896,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5425 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2620,Z5976,Z2620,Z2620⟩,⟨Z3776,Z7019,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z723 7),(R Z4999 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1826,Z1826⟩,⟨Z2837,Z6162,Z2837,Z2837⟩,⟨(R Z4197 u93 93),(R Z7697 u88 88),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5255 u100 100),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2177,Z5645,Z2177,Z2177⟩,⟨Z3324,(R Z6508 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z337 7),Z4796,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5361 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2417,(R Z5782 u127 127),Z2417,Z2417⟩,⟨Z3608,Z6747,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z577 80),(R Z4940 u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5442 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2658,Z6016,Z2658,Z2658⟩,⟨Z3827,Z7151,Z3827,Z3827⟩⟩,⟨⟨(R u80 Z791 80),Z5033,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1895,(R Z5559 u93 93),Z1895,Z1895⟩,⟨(R u104 Z2907 104),Z6226,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4259 u93 93),Z7783,(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4686,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5306 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2239 107),(R (R Z5668 u100 100) u117 117),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨Z440,(R (R Z4825 u93 93) u127 127),Z440,Z440⟩,⟨(R u92 Z1377 92),Z5380,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u80 Z2487 80),(R (R Z5834 u117 117) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3663,Z6865,Z3663,Z3663⟩⟩,⟨⟨Z609,Z4961,Z609,Z609⟩,⟨(R u65 Z1704 65),Z5488,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,(R Z6058 u88 88),Z2678,Z2678⟩,⟨Z3866,Z7270,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z843 65),(R Z5055 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1953 104),(R (R Z5577 u93 93) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2955 121),Z6352,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4304,Z7838,Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4400 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z5218 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z5598,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,Z4738,Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5330 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2294 u100 100),(R Z5700 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3445,Z6646,Z3445,Z3445⟩⟩,⟨⟨Z485,Z4863,Z485,Z485⟩,⟨(R u30 Z1450 30),(R Z5412 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5868 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3754,Z6899,Z3754,Z3754⟩⟩,⟨⟨(R u80 Z682 80),Z4984,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1764 u100 100),(R Z5515 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2809 126),Z6120,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4042,Z7604,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4451,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z5241,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2136,Z5629,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z6464,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4781,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1202,(R Z5348 u117 117),Z1202,Z1202⟩,⟨(R u126 Z2386 126),(R Z5748 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z6702,Z3521,Z3521⟩⟩,⟨⟨(R u107 Z535 107),Z4921,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R Z5429 u93 93),Z1554,Z1554⟩,⟨Z2631,Z5984,Z2631,Z2631⟩,⟨Z3800,Z7045,Z3800,Z3800⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5006,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,(R Z5532 u93 93),Z1833,Z1833⟩,⟨Z2851,Z6180,Z2851,Z2851⟩,⟨(R Z4207 u100 100),(R Z7705 u88 88),(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4633 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z5274,Z1041,Z1041⟩,⟨Z2186,(R (R Z5649 u117 117) u127 127),Z2186,Z2186⟩,⟨Z3333,(R Z6522 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),Z4800,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5366,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2427 u43 43),Z5786,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3620,Z6772,Z3620,Z3620⟩⟩,⟨⟨(R u92 Z582 92),Z4945,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5447 u100 100),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨Z2662,Z6024,Z2662,Z2662⟩,⟨Z3831,Z7167,Z3831,Z3831⟩⟩,⟨⟨(R u80 Z800 80),Z5042,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5563 u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4267 u100 100),Z7799,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4699,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1087 30),(R Z5311 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2253,(R Z5681 u100 100),Z2253,Z2253⟩,⟨Z3384,Z6602,Z3384,Z3384⟩⟩,⟨⟨Z454,Z4832,Z454,Z454⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5393 u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z5848 u117 117),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3671,Z6878,Z3671,Z3671⟩⟩,⟨⟨Z623,(R Z4965 u127 127),Z623,Z623⟩,⟨Z1726,Z5494,Z1726,Z1726⟩,⟨(R Z2689 u20 20),Z6072,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3881,Z7288,Z3881,Z3881⟩⟩,⟨⟨(R u65 Z851 65),Z5195,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1961 104),(R (R Z5581 u93 93) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2959 121),(R Z6360 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z5201,Z882,Z882⟩,⟨Z1968,(R (R Z5586 u93 93) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2964 121),Z6376,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4709 u117 117),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5319,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2258,(R Z5688 u100 100),Z2258,Z2258⟩,⟨Z3412,Z6618,Z3412,Z3412⟩⟩,⟨⟨Z470,(R Z4842 u100 100),Z470,Z470⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5399 u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u121 Z2535 121),Z5855,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z6885,Z3708,Z3708⟩⟩,⟨⟨Z647,(R Z4971 u93 93),Z647,Z647⟩,⟨Z1744,Z5500,Z1744,Z1744⟩,⟨(R u84 Z2701 84),Z6086,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3976,(R Z7515 u88 88),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4408 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z5225 u93 93),Z908,Z908⟩,⟨(R u57 Z2089 57),Z5610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6428,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z292,Z4746,Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R Z5336 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5707 u100 100) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,Z6660,Z3488,Z3488⟩⟩,⟨⟨Z490,(R Z4882 u127 127),Z490,Z490⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5417 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2607,Z5956,Z2607,Z2607⟩,⟨Z3759,Z6980,Z3759,Z3759⟩⟩,⟨⟨Z696,(R Z4990 u127 127),Z696,Z696⟩,⟨(R Z1790 u43 43),(R (R Z5520 u93 93) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2818 126),Z6138,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4084,Z7616,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4494 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z5246 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5638,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6484,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4786,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u20 20),(R Z5353 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2394 126),Z5772,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,Z6724,Z3547,Z3547⟩⟩,⟨⟨Z550,Z4929,Z550,Z550⟩,⟨Z1577,Z5435,Z1577,Z1577⟩,⟨Z2645,Z5998,Z2645,Z2645⟩,⟨Z3808,(R Z7120 u88 88),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1873,(R (R Z5541 u93 93) u127 127),Z1873,Z1873⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6202,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4243,(R Z7729 u88 88),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5288 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u107 Z2222 107),(R (R Z5659 u100 100) u117 117),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3351,(R Z6532 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4814 u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5371,Z1358,Z1358⟩,⟨Z2454,(R Z5824 u117 117),Z2454,Z2454⟩,⟨Z3645,Z6849,Z3645,Z3645⟩⟩,⟨⟨(R u92 Z588 92),Z4950,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u65 Z1689 65),(R (R Z5453 u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6036,Z2667,Z2667⟩,⟨Z3858,Z7219,Z3858,Z3858⟩⟩,⟨⟨(R u80 (R Z809 u72 72) 80),(R Z5047 u117 117),(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5569 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6268,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4291,Z7814,Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4376 u93 93) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z890 u20 20),Z5205,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5591 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6392,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4724,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5323 u117 117),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2262,(R (R Z5692 u100 100) u127 127),Z2262,Z2262⟩,⟨Z3425,Z6626,Z3425,Z3425⟩⟩,⟨⟨Z478,(R Z4846 u100 100),Z478,Z478⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5405,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2548 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,(R Z6890 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z652,(R (R Z4975 u93 93) u117 117),Z652,Z652⟩,⟨Z1757,(R (R Z5505 u117 117) u127 127),Z1757,Z1757⟩,⟨(R u84 Z2710 84),Z6096,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3998,Z7537,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4418 u93 93) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5230 u93 93),Z917,Z917⟩,⟨(R u121 Z2117 121),Z5614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6442,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4750 u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1174 71),(R Z5340 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2342,Z5736,Z2342,Z2342⟩,⟨Z3500,Z6672,Z3500,Z3500⟩⟩,⟨⟨Z514,Z4892,Z514,Z514⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5421 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2612,Z5964,Z2612,Z2612⟩,⟨Z3763,Z7012,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z719 7),(R Z4996 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R (R Z5525 u93 93) u100 100),Z1820,Z1820⟩,⟨Z2830,Z6154,Z2830,Z2830⟩,⟨Z4116,Z7659,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4535,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5252 u100 100),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2171,(R Z5642 u127 127),Z2171,Z2171⟩,⟨Z3319,(R Z6502 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),Z4793,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),(R Z5358 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2409,(R Z5778 u127 127),Z2409,Z2409⟩,⟨Z3572,Z6744,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z573 80),Z4937,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1600 u93 93),(R Z5439 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2651,Z6006,Z2651,Z2651⟩,⟨Z3824,Z7146,Z3824,Z3824⟩⟩,⟨⟨(R u80 Z787 80),(R Z5020 u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1888,(R Z5548 u93 93),Z1888,Z1888⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6218,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z4254,Z7775,Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5301,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2236 107),(R Z5665 u100 100),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4822 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1372 92),Z5377,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R Z5831 u127 127),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3654,Z6859,Z3654,Z3654⟩⟩,⟨⟨(R u92 Z592 92),(R Z4954 u100 100),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u65 Z1698 65),(R Z5472 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6052,Z2672,Z2672⟩,⟨Z3862,(R Z7244 u88 88),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z817 1),(R Z5051 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5574 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6284,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4299 u117 117),Z7828,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4392 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z5209,Z897,Z897⟩,⟨(R u7 Z1997 7),(R Z5595 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6404,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4735,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5327 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2274 107),(R Z5696 u100 100),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3434,Z6640,Z3434,Z3434⟩⟩,⟨⟨Z482,Z4853,Z482,Z482⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5409,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2576,(R Z5864 u117 117),Z2576,Z2576⟩,⟨Z3739,Z6895,Z3739,Z3739⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4979 u100 100),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R Z1761 u100 100),(R Z5511 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6108,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4026,(R Z7581 u88 88),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4424 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z5234 u93 93) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5626,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6450 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4772 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1196,Z5345,Z1196,Z1196⟩,⟨(R u126 Z2380 126),(R Z5742 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z6696,Z3506,Z3506⟩⟩,⟨⟨(R Z519 u43 43),(R Z4899 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5426 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2623,Z5978,Z2623,Z2623⟩,⟨Z3778,Z7020,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z725 7),(R Z5000 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R (R Z5529 u93 93) u100 100),Z1827,Z1827⟩,⟨Z2839,Z6164,Z2839,Z2839⟩,⟨(R Z4199 u93 93),(R Z7698 u88 88),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4584,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5256 u100 100),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2180,(R Z5646 u127 127),Z2180,Z2180⟩,⟨Z3325,(R Z6512 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z340 7),Z4797,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R (R Z5362 u100 100) u127 127),Z1288,Z1288⟩,⟨(R Z2423 u43 43),(R Z5783 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3609,Z6756,Z3609,Z3609⟩⟩,⟨⟨(R u92 (R u80 Z578 80) 92),Z4941,(R u92 (R u80 Z578 80) 92),(R u92 (R u80 Z578 80) 92)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5443 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2659,Z6018,Z2659,Z2659⟩,⟨Z3828,Z7154,Z3828,Z3828⟩⟩,⟨⟨(R u80 Z794 80),Z5037,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1897,(R Z5560 u93 93),Z1897,Z1897⟩,⟨(R u104 Z2910 104),Z6228,(R u104 Z2910 104),(R u104 Z2910 104)⟩,⟨(R Z4260 u93 93),Z7792,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R Z4691 u127 127),Z141,Z141⟩,⟨Z1079,(R Z5307 u117 117),Z1079,Z1079⟩,⟨(R u107 Z2240 107),(R Z5669 u100 100),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3375,Z6594,Z3375,Z3375⟩⟩,⟨⟨Z443,(R Z4826 u100 100),Z443,Z443⟩,⟨Z1384,(R Z5381 u127 127),Z1384,Z1384⟩,⟨(R u104 (R u80 Z2489 80) 104),(R Z5836 u127 127),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3665,Z6866,Z3665,Z3665⟩⟩,⟨⟨Z615,(R Z4962 u117 117),Z615,Z615⟩,⟨Z1712,(R Z5490 u117 117),Z1712,Z1712⟩,⟨Z2680,(R Z6060 u88 88),Z2680,Z2680⟩,⟨Z3868,Z7271,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z845 65),(R Z5056 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1954 104),(R Z5578 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2956 121),Z6354,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4306,Z7839,Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4403 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z5221 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z5602,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z3046 121),Z6418,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z269,(R Z4739 u100 100),Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z5332 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R (R Z5702 u100 100) u117 117),Z2295,Z2295⟩,⟨Z3446,Z6648,Z3446,Z3446⟩⟩,⟨⟨Z486,(R Z4864 u117 117),Z486,Z486⟩,⟨(R u30 Z1455 30),(R Z5413 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5869 u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3755,Z6900,Z3755,Z3755⟩⟩,⟨⟨Z683,Z4985,Z683,Z683⟩,⟨Z1765,(R Z5516 u93 93),Z1765,Z1765⟩,⟨(R u126 Z2812 126),Z6124,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4060,Z7605,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4456 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),Z5242,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2140,(R Z5631 u127 127),Z2140,Z2140⟩,⟨(R u126 Z3205 126),Z6468,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z5349,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2388 126),(R Z5764 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z6704,Z3522,Z3522⟩⟩,⟨⟨(R u107 Z538 107),Z4922,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1557,(R (R Z5430 u93 93) u127 127),Z1557,Z1557⟩,⟨Z2632,(R Z5986 u88 88),Z2632,Z2632⟩,⟨Z3801,Z7060,Z3801,Z3801⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5007,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1834,(R Z5537 u93 93),Z1834,Z1834⟩,⟨Z2858,Z6184,Z2858,Z2858⟩,⟨(R Z4208 u100 100),(R Z7708 u88 88),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4636 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5275,Z1044,Z1044⟩,⟨Z2187,Z5650,Z2187,Z2187⟩,⟨Z3335,(R Z6524 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R Z4801 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1317 92),Z5367,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u107 Z2428 107),(R Z5787 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3632,Z6799,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z583 80),Z4946,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1659,(R Z5448 u100 100),Z1659,Z1659⟩,⟨Z2663,Z6026,Z2663,Z2663⟩,⟨Z3833,Z7168,Z3833,Z3833⟩⟩,⟨⟨(R u80 Z803 80),(R Z5043 u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5564 u93 93),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u57 Z2940 57),Z6248,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4268 u100 100),Z7800,(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨Z163,Z4700,Z163,Z163⟩,⟨Z1088,(R Z5313 u93 93),Z1088,Z1088⟩,⟨Z2254,(R Z5682 u100 100),Z2254,Z2254⟩,⟨Z3385,Z6604,Z3385,Z3385⟩⟩,⟨⟨Z456,(R Z4834 u117 117),Z456,Z456⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5394,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2507,Z5850,Z2507,Z2507⟩,⟨Z3672,Z6879,Z3672,Z3672⟩⟩,⟨⟨Z625,(R Z4966 u93 93),Z625,Z625⟩,⟨Z1729,(R Z5495 u117 117),Z1729,Z1729⟩,⟨Z2693,Z6074,Z2693,Z2693⟩,⟨Z3882,Z7289,Z3882,Z3882⟩⟩,⟨⟨(R u65 Z853 65),(R Z5196 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1962 104),(R (R Z5582 u93 93) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2960 121),Z6368,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4367 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z5202,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1969,(R Z5587 u100 100),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6380,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5320,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2259,(R (R Z5689 u100 100) u117 117),Z2259,Z2259⟩,⟨Z3413,Z6620,Z3413,Z3413⟩⟩,⟨⟨Z472,(R Z4843 u100 100),Z472,Z472⟩,⟨(R u92 Z1432 92),Z5401,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u121 Z2541 121),(R Z5856 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z6887,Z3710,Z3710⟩⟩,⟨⟨(R Z649 u93 93),(R Z4972 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1746,(R Z5502 u127 127),Z1746,Z1746⟩,⟨Z2703,Z6090,Z2703,Z2703⟩,⟨Z3986,Z7531,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4412 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5227 u93 93),Z909,Z909⟩,⟨(R u57 Z2093 57),Z5611,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,Z6434,Z3071,Z3071⟩⟩,⟨⟨Z293,(R Z4747 u117 117),Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5337 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5713 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,Z6664,Z3489,Z3489⟩⟩,⟨⟨Z492,Z4883,Z492,Z492⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5418 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2608,Z5958,Z2608,Z2608⟩,⟨Z3760,(R Z6985 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R Z703 u94 94),(R Z4991 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1791 u43 43),(R (R Z5521 u93 93) u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2825,Z6142,Z2825,Z2825⟩,⟨Z4094,Z7628,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4495 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1000 84),(R Z5247 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2160 u58 58),(R Z5639 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6488,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4787 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R Z5355 u100 100),Z1235,Z1235⟩,⟨Z2401,(R Z5773 u127 127),Z2401,Z2401⟩,⟨Z3550,Z6735,Z3550,Z3550⟩⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨Z1578,Z5436,Z1578,Z1578⟩,⟨Z2646,Z6000,Z2646,Z2646⟩,⟨Z3818,(R Z7121 u88 88),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1876,(R Z5544 u93 93),Z1876,Z1876⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6204,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4244,Z7769,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4655,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5291 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 Z2224 107),(R Z5660 u100 100),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3352,Z6570,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R Z4816 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5372 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5827 u127 127),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3647,Z6852,Z3647,Z3647⟩⟩,⟨⟨(R u92 (R u80 Z589 80) 92),(R Z4951 u127 127),(R u92 (R u80 Z589 80) 92),(R u92 (R u80 Z589 80) 92)⟩,⟨(R u65 Z1692 65),(R Z5460 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6040,Z2668,Z2668⟩,⟨Z3859,Z7220,Z3859,Z3859⟩⟩,⟨⟨(R u80 (R Z810 u72 72) 80),Z5048,(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5570 u93 93),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2949 121),Z6272,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4292,Z7819,Z4292,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4379 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z5206,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1993 7),(R Z5592 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6394,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5324,Z1129,Z1129⟩,⟨(R u107 Z2269 107),(R Z5693 u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3427,Z6628,Z3427,Z3427⟩⟩,⟨⟨Z479,(R Z4847 u100 100),Z479,Z479⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5406,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2556 u117 117),Z5860,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,Z6892,Z3735,Z3735⟩⟩,⟨⟨Z657,(R Z4976 u93 93),Z657,Z657⟩,⟨Z1758,(R Z5507 u127 127),Z1758,Z1758⟩,⟨(R Z2713 u100 100),Z6100,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z4010,Z7538,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4419 u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z5231 u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6444,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4768,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u71 Z1175 71),Z5341,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2344,Z5738,Z2344,Z2344⟩,⟨Z3501,Z6690,Z3501,Z3501⟩⟩,⟨⟨(R Z515 u43 43),(R Z4893 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5423 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2613,Z5968,Z2613,Z2613⟩,⟨Z3764,Z7016,Z3764,Z3764⟩⟩,⟨⟨(R u7 Z720 7),(R Z4997 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R (R Z5526 u93 93) u100 100),Z1821,Z1821⟩,⟨Z2834,Z6156,Z2834,Z2834⟩,⟨Z4191,Z7676,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5253 u100 100),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2173,(R Z5643 u117 117),Z2173,Z2173⟩,⟨Z3320,(R Z6504 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4794,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u121 Z1271 121),(R (R Z5359 u100 100) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2411,(R Z5779 u117 117),Z2411,Z2411⟩,⟨Z3579,Z6745,Z3579,Z3579⟩⟩,⟨⟨Z574,(R Z4938 u93 93),Z574,Z574⟩,⟨(R (R Z1601 u93 93) u127 127),Z5440,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2655,Z6008,Z2655,Z2655⟩,⟨Z3825,Z7148,Z3825,Z3825⟩⟩,⟨⟨(R u80 Z788 80),Z5030,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1893,(R Z5549 u93 93),Z1893,Z1893⟩,⟨(R (R Z2900 u54 54) u64 64),Z6222,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4255,Z7778,Z4255,Z4255⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5303 u117 117),Z1076,Z1076⟩,⟨(R u107 Z2237 107),(R Z5666 u100 100),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3359,Z6586,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R Z4823 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1373 92),(R Z5378 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u104 Z2482 104),(R Z5832 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3656,Z6860,Z3656,Z3656⟩⟩,⟨⟨Z599,Z4956,Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5484 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z6054,Z2674,Z2674⟩,⟨Z3863,Z7265,Z3863,Z3863⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5053 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1951 104),(R Z5575 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2953 121),Z6288,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4300 u117 117),Z7830,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4396 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R Z5210 u100 100),Z899,Z899⟩,⟨(R u104 Z2070 104),(R Z5596 u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3029 57),(R Z6406 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z247,Z4736,Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5328 u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2275 107),(R (R Z5697 u100 100) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3439,Z6642,Z3439,Z3439⟩⟩,⟨⟨Z483,Z4861,Z483,Z483⟩,⟨(R u92 Z1443 92),Z5410,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5866,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3752,Z6897,Z3752,Z3752⟩⟩,⟨⟨(R u80 Z679 80),Z4980,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1762 u100 100),(R Z5513 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6114,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4030,Z7597,Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z35,Z4432,Z35,Z35⟩,⟨Z943,(R Z5235 u100 100),Z943,Z943⟩,⟨(R u121 Z2126 121),Z5627,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),(R Z6452 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4774,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,Z5346,Z1197,Z1197⟩,⟨(R u126 Z2382 126),Z5744,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z6698,Z3517,Z3517⟩⟩,⟨⟨(R u107 Z526 107),Z4901,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5427 u93 93) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2625,Z5980,Z2625,Z2625⟩,⟨Z3780,Z7025,Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5001 u100 100) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1828,(R (R Z5530 u93 93) u100 100),Z1828,Z1828⟩,⟨Z2848,Z6168,Z2848,Z2848⟩,⟨(R Z4200 u93 93),(R Z7701 u88 88),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4631,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5257 u100 100) u127 127),Z1023,Z1023⟩,⟨Z2183,(R Z5647 u117 117),Z2183,Z2183⟩,⟨Z3326,(R Z6518 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z387,(R Z4798 u127 127),Z387,Z387⟩,⟨(R u30 Z1293 30),Z5363,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2425,(R Z5784 u117 117),Z2425,Z2425⟩,⟨Z3610,Z6757,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z579 80),Z4942,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1606,(R Z5444 u100 100),Z1606,Z1606⟩,⟨Z2660,Z6020,Z2660,Z2660⟩,⟨Z3829,Z7155,Z3829,Z3829⟩⟩,⟨⟨(R u80 Z796 80),(R Z5038 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1902,(R Z5561 u93 93),Z1902,Z1902⟩,⟨(R u104 Z2916 104),Z6232,(R u104 Z2916 104),(R u104 Z2916 104)⟩,⟨Z4263,Z7793,Z4263,Z4263⟩⟩⟩,⟨⟨⟨Z156,(R Z4693 u117 117),Z156,Z156⟩,⟨(R u30 Z1081 30),(R (R Z5309 u117 117) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2241 107),(R Z5670 u100 100),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,Z6596,Z3378,Z3378⟩⟩,⟨⟨Z452,Z4828,Z452,Z452⟩,⟨Z1393,Z5391,Z1393,Z1393⟩,⟨(R u104 Z2491 104),Z5841,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3668,Z6867,Z3668,Z3668⟩⟩,⟨⟨Z620,Z4963,Z620,Z620⟩,⟨Z1723,Z5492,Z1723,Z1723⟩,⟨Z2683,Z6068,Z2683,Z2683⟩,⟨Z3875,Z7274,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z847 65),Z5193,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1956,(R Z5579 u93 93),Z1956,Z1956⟩,⟨(R u121 Z2957 121),Z6356,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4307,Z7849,Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4405 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z5222 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5604 u117 117),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6420,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z270,Z4741,Z270,Z270⟩,⟨(R u7 Z1146 7),(R Z5333 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R (R Z5703 u100 100) u117 117),Z2310,Z2310⟩,⟨Z3447,Z6650,Z3447,Z3447⟩⟩,⟨⟨Z487,Z4865,Z487,Z487⟩,⟨Z1461,(R (R Z5414 u117 117) u127 127),Z1461,Z1461⟩,⟨Z2589,(R (R Z5871 u117 117) u127 127),Z2589,Z2589⟩,⟨Z3756,Z6910,Z3756,Z3756⟩⟩,⟨⟨(R u80 Z689 80),(R Z4987 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1787 u43 43),(R (R Z5517 u93 93) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2813 126),(R Z6126 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4062,Z7608,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z5243 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2145,Z5632,Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6472,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4783 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1204 u20 20),Z5350,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u126 Z2390 126),(R Z5767 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z6708,Z3524,Z3524⟩⟩,⟨⟨Z540,(R Z4923 u93 93),Z540,Z540⟩,⟨Z1560,(R Z5431 u100 100),Z1560,Z1560⟩,⟨Z2633,(R Z5988 u88 88),Z2633,Z2633⟩,⟨Z3803,Z7088,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z742 71),Z5009,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1838,(R (R Z5538 u93 93) u117 117),Z1838,Z1838⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6188,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4232,(R Z7710 u88 88),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4645 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5276 u127 127),Z1046,Z1046⟩,⟨Z2188,(R Z5651 u127 127),Z2188,Z2188⟩,⟨Z3337,(R Z6526 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),Z4803,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1328 92),Z5368,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u107 Z2434 107),(R Z5788 u127 127),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3633,Z6810,Z3633,Z3633⟩⟩,⟨⟨(R u92 (R u80 Z584 80) 92),Z4947,(R u92 (R u80 Z584 80) 92),(R u92 (R u80 Z584 80) 92)⟩,⟨(R u1 Z1663 1),(R Z5449 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,Z6028,Z2664,Z2664⟩,⟨Z3835,Z7170,Z3835,Z3835⟩⟩,⟨⟨(R u80 (R Z805 u72 72) 80),Z5044,(R u80 (R Z805 u72 72) 80),(R u80 (R Z805 u72 72) 80)⟩,⟨(R Z1922 u117 117),(R (R Z5565 u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6252 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4271,Z7801,Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4702,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1090 30),Z5314,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2255,(R (R Z5683 u100 100) u117 117),Z2255,Z2255⟩,⟨Z3386,Z6608,Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z4837 u127 127),Z459,Z459⟩,⟨(R u92 Z1426 92),Z5395,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u57 Z2509 57),(R Z5852 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3674,Z6880,Z3674,Z3674⟩⟩,⟨⟨Z629,(R (R Z4967 u93 93) u100 100),Z629,Z629⟩,⟨Z1734,Z5496,Z1734,Z1734⟩,⟨(R u84 Z2696 84),Z6076,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3884,(R Z7346 u88 88),Z3884,Z3884⟩⟩,⟨⟨(R u65 Z854 65),Z5197,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1963 104),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2961 121),Z6370,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33053 ok33053)
