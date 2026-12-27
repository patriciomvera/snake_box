import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s35579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 1080947480969510936) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1026930672914825288) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974503) (lf 1130522267282505802) (lf 1974503) (lf 1974503))) (node (node (lf 9740205143287027277830) (lf 3416479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 783720904639398026) (lf 8412679162496524402732) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843434569) (lf 8634085152666482901082) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723467824) (lf 96766418878476) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940553) (lf 15704612970) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 131953610063926) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 1130525561656688652) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284696) (lf 7453277323980437848090) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10268876937) (lf 6641602569237720039448) (lf 10268876937) (lf 10268876937)) (node (lf 864796144030826654) (lf 14630469716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099679) (lf 1130514568285077542) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211543) (lf 12751257662) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 8486529178191163850776) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 8855473093253559795784) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630361895557480490) (lf 7453160220494521352200) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1206973497100812292) (lf 1008889888475185176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915460059277) (lf 117659824472116) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206673) (lf 8855473108646722584676) (lf 15101206673) (lf 15101206673)) (node (lf 811091) (lf 999876089399001100) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 1026930675532202056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 963870381587464246) (lf 12282388627) (lf 12282388627)) (node (lf 103972048137830297584173128) (lf 1130494776001740822) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 210014640521278) (lf 11006427172) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1548443) (lf 8264952076524132401176) (lf 1548443) (lf 1548443)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441489) (lf 16443113520) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 15972810822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 100067101294636) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027415693) (lf 1035951066443415636) (lf 14027415693) (lf 14027415693)) (node (lf 16175177901) (lf 118756383326216) (lf 16175177901) (lf 16175177901))) (node (node (lf 253959) (lf 98965106884660) (lf 253959) (lf 253959)) (node (lf 4228243495) (lf 8265042163909842763828) (lf 4228243495) (lf 4228243495)) (node (lf 5704933445) (lf 1103478674856214536) (lf 5704933445) (lf 5704933445)) (node (lf 1859795) (lf 130851816718356) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 136348502523988) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 8634058111277509328950) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454455960) (lf 1130500273828397082) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293443) (lf 130853024677926) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 10201235480) (lf 1302683) (lf 1302683)) (node (lf 55531042021443) (lf 900825484228100160) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 16443326538) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 936853181466984510) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 128654404042796) (lf 1368201) (lf 1368201)) (node (lf 6376005711) (lf 8634058128869695373398) (lf 6376005711) (lf 6376005711)) (node (lf 7449927759) (lf 7969930263337716285448) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433759) (lf 12885426183) (lf 1433759) (lf 1433759)) (node (lf 62125695688749) (lf 8855419039062914973748) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 1130525561388253192) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 107762206408726) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551489900678) (lf 1117012563415990362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1581245) (lf 123158187999296) (lf 1581245) (lf 1581245)) (node (lf 191321466421332) (lf 1130507971080994852) (lf 191321466421332) (lf 191321466421332)) (node (lf 3244301) (lf 7674701312056231444522) (lf 3244301) (lf 3244301))) (node (node (lf 1253521) (lf 8633941001194523066392) (lf 1253521) (lf 1253521)) (node (lf 56630687948871) (lf 8486466149786613104704) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1130534361105285182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473729) (lf 8781623064364780814404) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 8412679151501408124952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 8043744296414825070664) (lf 14027399365) (lf 14027399365)) (node (lf 1974501) (lf 1130522267685158992) (lf 1974501) (lf 1974501))) (node (node (lf 13490135177) (lf 3441023) (lf 13490135177) (lf 13490135177)) (node (lf 1053937981793255562) (lf 9150593961442522431532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396644407632502259728) (lf 8634112174264247173210) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507191877809) (lf 104463000387596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 7896071254737473241142) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 1130496974890811412) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056429) (lf 114359544709146) (lf 2056429) (lf 2056429))) (node (node (lf 972861642219094152) (lf 774702704428941336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028272) (lf 15704342612) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1130534359494672422) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 122058542137406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 8855473066865280729112) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1026938369496236116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 7969687068957837836296) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11611021453) (lf 1053925885017407512) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 126455917625396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609906933904) (lf 9150666050922397696102) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023669) (lf 90169885884436) (lf 2023669) (lf 2023669))) (node (node (lf 46730922074117) (lf 1080973870792310856) (lf 46730922074117) (lf 46730922074117)) (node (lf 169328347856932) (lf 1035927976699134006) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930391) (lf 16845553686) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248952545) (lf 8781505953182282924068) (lf 17248952545) (lf 17248952545))) (node (node (lf 1220749) (lf 7379517368183718068248) (lf 1220749) (lf 1220749)) (node (lf 5570617411) (lf 131956428636256) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564909264) (lf 138000521019440) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309863) (lf 130855440597066) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 8412535047308448284716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906513093) (lf 1035953265466703956) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 855758700689211400) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1008905281637974068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 963869282075836468) (lf 11879702695) (lf 11879702695)) (node (lf 5973385237) (lf 1103486371437723656) (lf 5973385237) (lf 5973385237)) (node (lf 2040053) (lf 8191327227616722354196) (lf 2040053) (lf 2040053))) (node (node (lf 47832447000599) (lf 1008923973335646294) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 8634085132875273601078) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 1130511268944838682) (lf 6107586635) (lf 6107586635)) (node (lf 3482023) (lf 1071947978161831974) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 9150485886046581620800) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442819) (lf 16443441240) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 7969903271426765963326) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 900814489111822380) (lf 1450121) (lf 1450121)) (node (lf 7449731147) (lf 8486511197877514797142) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 82472767504396) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187857) (lf 688139) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 8855473082258443518004) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415255) (lf 1130493675819008012) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130743) (lf 118757322850326) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 1035951068658057312) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1130517866685792292) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 104465416306736) (lf 3162383) (lf 3162383))) (node (node (lf 1843345) (lf 8265042148516679974936) (lf 1843345) (lf 1843345)) (node (lf 98531217821735768226848774) (lf 8265123235300205346880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 1130517868833275972) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 1071971067906097222) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 9150548914451132366872) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495625) (lf 9150548940839411433544) (lf 13490495625) (lf 13490495625)) (node (lf 1974473) (lf 1130534362850115672) (lf 1974473) (lf 1974473))) (node (node (lf 352267) (lf 100064618266635) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 8855491092258906521644) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 9150612004428334268512) (lf 14027448521) (lf 14027448521)) (node (lf 17248952529) (lf 118756651761676) (lf 17248952529) (lf 17248952529))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 8633941017687197483062) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130507970007253012) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105533) (lf 91270471270436) (lf 2105533) (lf 2105533))) (node (node (lf 1270064574955216906) (lf 8633850929201975492632) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 12953575613) (lf 126458199326806) (lf 12953575613) (lf 12953575613)) (node (lf 6510338137) (lf 1130507971483648042) (lf 6510338137) (lf 6510338137)) (node (lf 3195163) (lf 114362363281476) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 6715425585324827770924) (lf 15369347237) (lf 15369347237)) (node (lf 14698504387) (lf 1117010363385823316) (lf 14698504387) (lf 14698504387)) (node (lf 9224435015574619766954) (lf 93467615510536) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1417357) (lf 11543085063) (lf 1417357) (lf 1417357)) (node (lf 1433647) (lf 7379562419573154644020) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 1130484879457419272) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 96766955749396) (lf 2007219) (lf 2007219))) (node (node (lf 10182981044251920580612) (lf 125353654517844) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 8043744286519220420662) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930377) (lf 1130514567211335702) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 7453277330577507614758) (lf 3162371) (lf 3162371))) (node (node (lf 103364428988556) (lf 8264961083723387158552) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161584323) (lf 131956697071716) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130522265537675312) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 122060286967896) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 105564659515436) (lf 12282355879) (lf 12282355879)) (node (lf 129756332376260) (lf 1053968763756265556) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584211047) (lf 882780298453483528) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433745) (lf 100061195714567) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1035926877187506228) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 137997836664840) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 91269531746326) (lf 991351) (lf 991351))) (node (node (lf 84023517546408279781031942) (lf 1035945571368353878) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 8855464076158700388406) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 1130522264061280282) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7453277332776530870314) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (node (lf 15369576645) (lf 1026926274868314176) (lf 15369576645) (lf 15369576645)) (node (lf 55531981545509) (lf 16443621486) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424567) (lf 8781623061066245931070) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 981879282807242796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 8634103164865969160278) (lf 14027448523) (lf 14027448523)) (node (lf 8855513644349823500462) (lf 7453223273088327909388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473609) (lf 14630469643) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 109963377180726) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108004270019068054) (lf 16442818572) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1117028512710705334) (lf 8191210135125922136086) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1261056275853262856) (lf 1117015861950873696) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228309023) (lf 119860189937736) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 1130496976098770982) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 114361021104176) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880251703440) (lf 8855337958876459368472) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 48933166964805) (lf 8634085138372831739968) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 8781650089261079969866) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 8412724187497681911832) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564270217) (lf 8634085142770878251080) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 819738704125280280) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 8855256909476329340980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101206729) (lf 8855491120846208843872) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107209818288) (lf 8781505939988143390732) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161191059) (lf 1116998269764829248) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 8265042165009354391606) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 1130525562193559572) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058959936815292) (lf 7969759141945038684196) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 120407194820755) (lf 98966247473176) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559217) (lf 125358956118106) (lf 12953559217) (lf 12953559217)) (node (lf 15101321433) (lf 1130517867088445482) (lf 15101321433) (lf 15101321433)) (node (lf 3326235) (lf 13556596806) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 7896017206044386557996) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 1053962166686400596) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 107761266884616) (lf 1941739) (lf 1941739))) (node (node (lf 385041) (lf 1053936880133685292) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 8265006135112823734324) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1130493675550572552) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 111060607123476) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 131950455947348) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 8855401025763917086774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008925627905540248) (lf 1130534358420930582) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227907) (lf 111061815083046) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 8855256894083166552088) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064244931) (lf 136354877866086) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7181459523) (lf 16845881406) (lf 7181459523) (lf 7181459523)) (node (lf 3391789) (lf 7674728344649111994430) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 119858310889516) (lf 11879637157) (lf 11879637157)) (node (lf 129756332327052) (lf 1117021358502264916) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449960551) (lf 909801896486158344) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8265105214304626065460) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 1130517864806744072) (lf 47834326425623) (lf 47834326425623)) (node (lf 974951) (lf 93468555034646) (lf 974951) (lf 974951))) (node (node (lf 118209782210711) (lf 1008926172627337306) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220062870) (lf 109964048269376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1126020317460381850) (lf 1130496975964553252) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293449) (lf 111062083518506) (lf 3293449) (lf 3293449))) (node (node (lf 1843359) (lf 8043645190834743672856) (lf 1843359) (lf 1843359)) (node (lf 56629748359235) (lf 1116998268757901376) (lf 56629748359235) (lf 56629748359235)) (node (lf 195719848296484) (lf 1130514569895690302) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309887) (lf 1071964470836248644) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218878664867) (lf 1053936877918912556) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 8855491115348650704982) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 93467883945996) (lf 1974385) (lf 1974385))) (node (node (lf 1187981) (lf 15436144742) (lf 1187981) (lf 1187981)) (node (lf 106114751783085) (lf 123157516910646) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 137998105100300) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161176) (lf 8781587010278994346006) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280507029) (lf 1117018061242564708) (lf 119307280507029) (lf 119307280507029)) (node (lf 864796144030826654) (lf 128656283091016) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195735) (lf 1130507971215212582) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 7674701315354766327856) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 1008889885857841176) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 8634112159970596012096) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023753) (lf 134705073340486) (lf 15504023753) (lf 15504023753)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1116976278525345816) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 1053952271081701448) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16711999689) (lf 1130525565817438282) (lf 16711999689) (lf 16711999689))) (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 9150548925446248644652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 8855446081551400173658) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952559) (lf 7010555458514021908492) (lf 17248952559) (lf 17248952559))) (node (node (lf 1450129) (lf 16107044875) (lf 1450129) (lf 1450129)) (node (lf 16174686381) (lf 136351656640566) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 1130534357749841932) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056427) (lf 104463939911706) (lf 2056427) (lf 2056427))) (node (node (lf 14563877013) (lf 6715389545532692463640) (lf 14563877013) (lf 14563877013)) (node (lf 105015575691422) (lf 15033172052) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708973774) (lf 1130517866820010022) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227927) (lf 111063425695806) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 8634103130781108699160) (lf 12148056227) (lf 12148056227)) (node (lf 12175256455500754599946) (lf 8855491107652069310536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407546245347) (lf 7969669054559328321544) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 9887652990688889487364) (lf 1026904287253135384) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 119858847760436) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948497) (lf 8855491123045232099428) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 8191327223218675843084) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 981884780365381686) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103971162662587912732344344) (lf 1130496975025029142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249018097) (lf 111061680865316) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403094669) (lf 8486313005409049673752) (lf 10403094669) (lf 10403094669)) (node (lf 5033730115) (lf 125359358771296) (lf 5033730115) (lf 5033730115)) (node (lf 15101272273) (lf 16845766704) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 114362765934666) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 7379517379178834346028) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463941) (lf 1053965465221333076) (lf 15906463941) (lf 15906463941)) (node (lf 1941733) (lf 122054918258696) (lf 1941733) (lf 1941733))) (node (node (lf 385055) (lf 98961684070411) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 8486403092794760036404) (lf 7449468967) (lf 7449468967)) (node (lf 5704933397) (lf 1130500272620437512) (lf 5704933397) (lf 5704933397)) (node (lf 1859763) (lf 7453340371076686266388) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 136347495596043) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 9150566945342316298294) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 16442933274) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7453367402570055188518) (lf 3318163) (lf 3318163))) (node (node (lf 1302679) (lf 117657945423896) (lf 1302679) (lf 1302679)) (node (lf 55531042054213) (lf 7896107289032050409536) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 16845979722) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 972881979022819390) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 131952938975276) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 8855419057754612645974) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 8191327221019652587528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 8486511179185817124916) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215052822) (lf 1130534357481406472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 10066903062) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 1117012563684425818) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 125357211287616) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 134701180829732) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 7969849217236121141290) (lf 3260685) (lf 3260685))) (node (node (lf 1581209) (lf 9150449835259330035736) (lf 1581209) (lf 1581209)) (node (lf 98530627489893313900199942) (lf 8634040102376557953088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 134703328313412) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 972888576092618822) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 8486466127796380549144) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8265105225299742343240) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 1130525566220091472) (lf 2040037) (lf 2040037))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 8855473103149164445786) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177937) (lf 9395814412) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 900825487650652224) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 8265006136212335362102) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 1130500273425743892) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056381) (lf 118757591285786) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 7895981166252251250712) (lf 1269787) (lf 1269787)) (node (lf 21475369022) (lf 16107044948) (lf 21475369022) (lf 21475369022)) (node (lf 1008928926440472734) (lf 1130500274902138922) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408153) (lf 130854635290686) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3342681) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 9150620972045170425880) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 1035945568885194836) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023324234498250) (lf 90169080578056) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 11610988677) (lf 1080947482781679640) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 128654940913716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 9150666053121420951658) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 91269397528596) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 117656804573268) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 1053942375477051446) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709622509721) (lf 1130507970141470742) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248952513) (lf 93469628776486) (lf 17248952513) (lf 17248952513))) (node (node (lf 1548437) (lf 819738700702728216) (lf 1548437) (lf 1548437)) (node (lf 5570650179) (lf 136354475212896) (lf 5570650179) (lf 5570650179)) (node (lf 1859683) (lf 1130514568956166192) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 118761215164496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 8486322023603420708908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027366541) (lf 1053967664244621396) (lf 14027366541) (lf 14027366541)) (node (lf 62129856929895) (lf 7674701293364533772296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 1116991672695062580) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 981883680853753908) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1130507969201946632) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 84672461881366) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 1026938372113596502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107521051) (lf 137999044624410) (lf 6107521051) (lf 6107521051)) (node (lf 3514795) (lf 7969930279830390702118) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 963875879145603136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442787) (lf 16846094424) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 7969930293024530235454) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 8265042159511796252716) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 8855446079352376918102) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 693631313126834188) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1140957193) (lf 1138772) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 9150620987438333214772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568621101266) (lf 1130494775330652172) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577781975) (lf 130851950936086) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346057) (lf 1035951068926492768) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211743) (lf 136352327729216) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690001951) (lf 1103500666968145956) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 107763951239216) (lf 3211535) (lf 3211535))) (node (node (lf 1843393) (lf 8412616101106624823320) (lf 1843393) (lf 1843393)) (node (lf 98531217821735768159698950) (lf 8412697187890150195264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 1103500669115629636) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227973) (lf 999917870841004102) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3195219) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 8265123213309972791320) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564335817) (lf 8265123239698251857992) (lf 14564335817) (lf 14564335817)) (node (lf 2040009) (lf 1130534363252768862) (lf 2040009) (lf 2040009))) (node (node (lf 614411) (lf 105562176487435) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 819754093865517108) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206735) (lf 8634112177562782056544) (lf 15101206735) (lf 15101206735)) (node (lf 17248952497) (lf 130851279847436) (lf 17248952497) (lf 17248952497))) (node (node (lf 10134659219) (lf 1008911878707740736) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8855301946572114755638) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 137998641971220) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 7453232293481722200100) (lf 2007277) (lf 2007277))) (node (node (lf 10404368998033136959498) (lf 8855211858086892765208) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575601) (lf 128657222615126) (lf 12953575601) (lf 12953575601)) (node (lf 53332690018385) (lf 1130511270018580522) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 118760409858116) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 98967589650476) (lf 12148056197) (lf 12148056197)) (node (lf 15772246211) (lf 1008926169741606996) (lf 15772246211) (lf 15772246211)) (node (lf 9224444022773874507946) (lf 96766150443016) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 139275) (lf 11543085067) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 864790090139303988) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1130485978969063432) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 104463537258516) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645083369476) (lf 126452897726548) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996881045) (lf 8265105215404137693238) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622395033) (lf 1130517865746268182) (lf 123709622395033) (lf 123709622395033)) (node (lf 3187075) (lf 104464745218086) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 8412535036313332006936) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1130525564072607792) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 130856380121176) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 109962706092076) (lf 15503646887) (lf 15503646887)) (node (lf 114362766885004) (lf 1080990361923141716) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856897103) (lf 7674728314962298044424) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695889) (lf 100064618512438) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1080962874132299828) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 1103492968507588616) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 747680006213517334) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 1080981567373705302) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161190) (lf 8634112154473037873206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021967331868874) (lf 1130525562596212762) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211529) (lf 7969786166841337839658) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 7379562404179991855128) (lf 14966841503) (lf 14966841503)) (node (lf 13490495621) (lf 1035933474257272896) (lf 13490495621) (lf 13490495621)) (node (lf 195719848542276) (lf 16846274670) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522871) (lf 936856480001867844) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1008900880974118956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 8855464093750886432854) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317913600174) (lf 7969732107153134878732) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5435957257) (lf 14630871130) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 12214501430) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568621101206) (lf 16845471756) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2039929) (lf 8781532967083465801750) (lf 2039929) (lf 2039929))) (node (node (lf 1261056275853246472) (lf 1080989262411497479) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11732417495893667069982) (lf 123158724870216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6376054863) (lf 1130500274633703462) (lf 6376054863) (lf 6376054863)) (node (lf 3326223) (lf 118759067680816) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 9150485864056349065240) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 8855446067257749012544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846502) (lf 138002265882694) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227975) (lf 8191327260602071187536) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 8486511163792654336024) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 972891882211803272) (lf 9150593976835685220424) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1630363545429098570) (lf 81372987424776) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1663115) (lf 10200743943) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 105565196386356) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 9150639026026098540640) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 7453367388276404027404) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 109960223162440) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 8486403093894271664182) (lf 12148170915) (lf 12148170915)) (node (lf 53332287234073) (lf 1130534358286712852) (lf 53332287234073) (lf 53332287234073)) (node (lf 7449862207) (lf 96768029491236) (lf 7449862207) (lf 7449862207))) (node (node (lf 981871590588432522) (lf 7379508360984463310872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 17248559281) (lf 126458467762266) (lf 17248559281) (lf 17248559281)) (node (lf 141302345490641) (lf 1130522265135022122) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 13959299142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 8412526040109193527340) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478159274122) (lf 1080983764853276756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 9127378952) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 1080958477897957420) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 8412580087702768582708) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1103473177297993736) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 114359142055956) (lf 2056419) (lf 2056419))) (node (node (lf 10268876933) (lf 131948912214027) (lf 10268876933) (lf 10268876933)) (node (lf 9002857884217955877012) (lf 9150548930943806783542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454570648) (lf 1130493676758532122) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3252619) (lf 114360350015526) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 9150404799263056248856) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 131957099724906) (lf 1613893) (lf 1613893)) (node (lf 7181459491) (lf 16443277380) (lf 7181459491) (lf 7181459491)) (node (lf 3440941) (lf 7969876249829001691198) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 123156845821996) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 1117024657037197396) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 936823494653034504) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302663) (lf 1080963975187660854) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 8855401024664405458996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 1103500665089097736) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 96767089967126) (lf 974935) (lf 974935))) (node (node (lf 6715326495144419672198) (lf 1035947770123173978) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 12885590080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 1130500274499485732) (lf 794715) (lf 794715)) (node (lf 3326217) (lf 114360618450986) (lf 3326217) (lf 3326217))) (node (node (lf 12953313433) (lf 8265006119719660945432) (lf 12953313433) (lf 12953313433)) (node (lf 56630151028807) (lf 8043744292016778559552) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789637) (lf 1130517868430622782) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 1080958476085788716) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 9150666042126304673878) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 7010528436916257636364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 125356540198966) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 1130514566540247052) (lf 48934106603593) (lf 48934106603593)) (node (lf 25233924184) (lf 8781623039076013375510) (lf 25233924184) (lf 25233924184))) (node (node (lf 10268893321) (lf 1117019160485757030) (lf 10268893321) (lf 10268893321)) (node (lf 105565935550638) (lf 131954818023496) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195727) (lf 1130511269750145062) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 7969930285327948841008) (lf 3277077) (lf 3277077))) (node (node (lf 3422871587) (lf 1026904284635758616) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 963880277192114248) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 138003608223814) (lf 1892581) (lf 1892581)) (lf 3457353))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 8043744270026546003992) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 1080973869248577608) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040039) (lf 1130534361910591562) (lf 2040039) (lf 2040039))) (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 1053937981860438154) (lf 8265123224305089069100) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53331750363153) (lf 9150593986731289870426) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194321) (lf 7674638245168773726220) (lf 16175194321) (lf 16175194321))) (node (node (lf 1712273) (lf 16107266160) (lf 1712273) (lf 1712273)) (node (lf 106114751766673) (lf 7379562420672666271798) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 1130485979774369812) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056411) (lf 10335338522) (lf 2056411) (lf 2056411))) (node (node (lf 119307280490633) (lf 94568200896536) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 15301640276) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1130522264866586662) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277079) (lf 114361960628286) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 8855464059666025971736) (lf 15369281699) (lf 15369281699)) (node (lf 12175328513094792527882) (lf 981902372551442516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407546245291) (lf 8781325793804024987656) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1206988890263601156) (lf 1035911486239457304) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6936768500368374268044) (lf 123157382692916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353737) (lf 9150666049822886068324) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 82473304375316) (lf 679987) (lf 679987))) (node (node (lf 29138736029715) (lf 1053952273028038728) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 1008906378532257846) (lf 1482805) (lf 1482805)) (node (lf 103972048106303450790821912) (lf 1130500273559961622) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17249018081) (lf 114360215797796) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684845205) (lf 8855247886883911794712) (lf 12684845205) (lf 12684845205)) (node (lf 5570601027) (lf 126458870415456) (lf 5570601027) (lf 5570601027)) (node (lf 17248821465) (lf 1130507971886301232) (lf 17248821465) (lf 17248821465)) (node (lf 3227943) (lf 118760812511306) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 819749695819005996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713357) (lf 1080987063388209236) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 130851011411976) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 963869285364187188) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8855337974269622157364) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 16442785800) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 7969930269934786052116) (lf 1728691) (lf 1728691))) (node (node (lf 47830433718291) (lf 136348770959444) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633159703) (lf 8412724203990356328502) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087627) (lf 16845586458) (lf 6376087627) (lf 6376087627)) (node (lf 3350935) (lf 7969876236634862157862) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 119856968712216) (lf 1564831) (lf 1564831)) (node (lf 55531042021381) (lf 8265042170506912530496) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 16443375696) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 999903577189695550) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 1450149) (lf 136350985551916) (lf 1450149) (lf 1450149)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 8781623031379431981064) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 9150593965840568942644) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 1130485979237498892) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 111060741341206) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1026943869403299936) (lf 1253401) (lf 1253401)) (node (lf 1548469) (lf 126456722931776) (lf 1548469) (lf 1548469)) (node (lf 53332690034775) (lf 137999715713060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 8781505956480817807402) (lf 3293453) (lf 3293453))) (node (node (lf 1843353) (lf 900803493995544600) (lf 1843353) (lf 1843353)) (node (lf 98531217785703672605851654) (lf 8855401031261475225664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 138001863196740) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 972891874627551302) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 29140078338083) (lf 8634040080386325397528) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 8486466154184659615816) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 1130534362313244752) (lf 1876169) (lf 1876169))) (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 8634112148975479734316) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 8855491117547673960538) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177905) (lf 111060070252556) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 105558753935367) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 8412580088802280210486) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 16442884116) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105589) (lf 8191210137324945391642) (lf 2105589) (lf 2105589))) (node (node (lf 1270031589404983306) (lf 8264916047727113371672) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 175926223028272) (lf 16643981396) (lf 175926223028272) (lf 175926223028272)) (node (lf 1004422578034032798) (lf 16443064362) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490073) (lf 13153910852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3195229) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 8855491081263790243864) (lf 12148121765) (lf 12148121765)) (node (lf 14698537163) (lf 1053959967663112276) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234498218) (lf 91268592222216) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1155205) (lf 1116976279532273688) (lf 1155205) (lf 1155205)) (node (lf 8707709974640019669132) (lf 131953475846196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 1103458883646619656) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 7453232284685629177876) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122309) (lf 119855827861588) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 1080963973643927606) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762043081) (lf 1130511268676403222) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248821441) (lf 7453250308979743342630) (lf 17248821441) (lf 17248821441))) (node (node (lf 1548429) (lf 7896026202248525037592) (lf 1548429) (lf 1548429)) (node (lf 6644392003) (lf 126459138850916) (lf 6644392003) (lf 6644392003)) (node (lf 6913040483) (lf 1103496269726875696) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 122059750096976) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8633895976193365557292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906513037) (lf 1080989262411497556) (lf 15906513037) (lf 15906513037)) (node (lf 7584211051) (lf 7969849198544423469064) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187975) (lf 12214919222) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1008905279020630068) (lf 16040468655) (lf 16040468655)) (node (lf 5704818709) (lf 1103489669972656136) (lf 5704818709) (lf 5704818709)) (node (lf 2007221) (lf 7010456384819777716246) (lf 2007221) (lf 2007221))) (node (node (lf 84023517438318590189256710) (lf 1035945571099918422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1130514567479771162) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 96768432144426) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (node (lf 13490495683) (lf 981890277923520576) (lf 13490495683) (lf 13490495683)) (node (lf 8634112179769926238370) (lf 16443490398) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522869) (lf 8781587032269226901566) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796814) (lf 90169349013516) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678124) (lf 9150666023434607001652) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 999917878962176150) (lf 1130496974353940492) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577781943) (lf 855766397270605846) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 1080987064931844192) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 13422461000) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 1130525563267301412) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 11811733552) (lf 3244303) (lf 3244303))) (node (node (lf 15101075609) (lf 8486403077401597247512) (lf 15101075609) (lf 15101075609)) (node (lf 1646665) (lf 8486484164185122619456) (lf 1646665) (lf 1646665)) (node (lf 16040911075) (lf 1130522266879852612) (lf 16040911075) (lf 16040911075)) (node (lf 3342661) (lf 1071975465952673862) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3277139) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8412697165899917639704) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013001) (lf 8412697192288196706376) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664420122824) (lf 76974940848136) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1155211) (lf 9060384779) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 8043600170231632674868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948559) (lf 8855473106447699329120) (lf 16174948559) (lf 16174948559)) (node (lf 16174948529) (lf 7453340366678639755276) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 900819986669961270) (lf 3557187619) (lf 3557187619)) (node (lf 48933972287513) (lf 1130514567077117972) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007229) (lf 93469494558756) (lf 2007229) (lf 2007229))) (node (node (lf 14698143899) (lf 9150359763266782461976) (lf 14698143899) (lf 14698143899)) (node (lf 141300197744817) (lf 131955757547606) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510288977) (lf 138000118366250) (lf 6510288977) (lf 6510288977)) (node (lf 3277083) (lf 122058944790596) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 7379508371979579588652) (lf 15369412773) (lf 15369412773)) (node (lf 15772377291) (lf 1026940568519524436) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 7969786148149640167432) (lf 16175177963) (lf 16175177963))) (node (node (lf 139271) (lf 94563637493767) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 7896071253637961613364) (lf 3288719399) (lf 3288719399)) (node (lf 102157552558725185994768402) (lf 1130488177992351752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 107762072190996) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645284720644) (lf 126453166162004) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098981675319574692) (lf 8412679167994082541622) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136904298930329) (lf 1130522263792844822) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 8486322012608304431128) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 128658296356966) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 1130534360165761072) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 130856782774366) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 11543412780) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756332376204) (lf 1117019159478976596) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856897071) (lf 7969876220142187741192) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302667) (lf 100061195714571) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1116991671688134708) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 7969741119849947774998) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 1117010364392734806) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 8855473083357955145782) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967331868826) (lf 1130534358689366042) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227913) (lf 107763548586026) (lf 3227913) (lf 3227913))) (node (node (lf 1302681) (lf 864774696976515096) (lf 1302681) (lf 1302681)) (node (lf 15369543813) (lf 1053947873035190336) (lf 15369543813) (lf 15369543813)) (node (lf 195719848542244) (lf 1130511271360757822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211583) (lf 972885277557702724) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616842) (lf 1026915279752036396) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16040730831) (lf 8634112172065223917654) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317645164718) (lf 91268860657676) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 15033524320) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333661712) (lf 117659958689846) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108007568553951382) (lf 1130507969470382092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307161176) (lf 7969903249436533407766) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268893333) (lf 1080989262411497483) (lf 10268893333) (lf 10268893333)) (node (lf 106115691372719) (lf 125357748158536) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376054815) (lf 16443031590) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 130853695766576) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 963853888913047576) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 9150593972437638709312) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175128805) (lf 138002668585030) (lf 16175128805) (lf 16175128805)) (node (lf 3260743) (lf 8781650096957661364312) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608674) (lf 8855446045267516456984) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 7453151213295266594824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155085) (lf 10200743947) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 109963242962996) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 9150666047623862812768) (lf 14027399313) (lf 14027399313)) (node (lf 974931) (lf 8781532961585907662860) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1008916276754251848) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8855337975369133785142) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 1130488178931875862) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014640652382) (lf 7010555471708161441828) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269909) (lf 810731501447970840) (lf 1269909) (lf 1269909)) (node (lf 1153027620231151792) (lf 128657491050586) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321425) (lf 1130525563669954602) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 14496235590) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8855247897879028072492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415749) (lf 1117012562409111636) (lf 14027415749) (lf 14027415749)) (node (lf 16175177957) (lf 111059801817096) (lf 16175177957) (lf 16175177957))) (node (node (lf 253963) (lf 819754097288069172) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 8486367063997741006900) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1130494775062216712) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 118757188632596) (lf 2056403) (lf 2056403))) (node (node (lf 12147957909) (lf 131950724382804) (lf 12147957909) (lf 12147957909)) (node (lf 1098981675319459988) (lf 8265123229802647207990) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1117012018962432152) (lf 1130494776270176282) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260675) (lf 118758396592166) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 105563317338136) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 136355146301546) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772459235) (lf 2007110) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 8781532989073698357310) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 1368229) (lf 125355869110316) (lf 1368229) (lf 1368229)) (node (lf 5436465227) (lf 8412697199984778100822) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 972852292208869384) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 1080963973643681803) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 9150548929844295155764) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1130522262853320712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 7453277321781414592534) (lf 974903) (lf 974903))) (node (node (lf 7895918115861830975622) (lf 1035947770391609434) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 117660629778496) (lf 12953559221) (lf 12953559221)) (node (lf 745557) (lf 16443015204) (lf 745557) (lf 745557)) (node (lf 3178765) (lf 118758665027626) (lf 3178765) (lf 3178765))) (node (node (lf 15100797081) (lf 8412580072309605793816) (lf 15100797081) (lf 15100797081)) (node (lf 56630687899719) (lf 8265105220901695832128) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 1130525565012131902) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 8191291225207982391364) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 1116987273641623596) (lf 129204227498147) (lf 129204227498147)) (node (lf 1071978771065200842) (lf 8412724223781565628506) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 202317723713616) (lf 7231889365801174908940) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940557) (lf 15704580202) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 126456051843126) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 1130517865075179532) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130777) (lf 91269800181786) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563877015) (lf 1117021359777448042) (lf 14563877015) (lf 14563877015)) (node (lf 105565935550622) (lf 136352864600136) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025162959) (lf 137999849930790) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326229) (lf 8191327243009885143088) (lf 3326229) (lf 3326229))) (node (node (lf 11476967587) (lf 1035911484024717336) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 981894675970031688) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081639) (lf 138004682096710) (lf 16712081639) (lf 16712081639)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8265105198911463276568) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 1117002666804412488) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892553) (lf 1103500669920936016) (lf 1892553) (lf 1892553))) (node (node (lf 13490069641) (lf 3408255) (lf 13490069641) (lf 13490069641)) (node (lf 1053936882281627786) (lf 8855419034664868462636) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843385361) (lf 8634103167064992415834) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194289) (lf 7969786150348663422988) (lf 16175194289) (lf 16175194289))) (node (node (lf 14027202705) (lf 16643981323) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 864791189650931766) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 1130494775867523092) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 111061009776666) (lf 2105595) (lf 2105595))) (node (node (lf 14563877001) (lf 7379472332187444281368) (lf 14563877001) (lf 14563877001)) (node (lf 175926223028272) (lf 15435874388) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973726) (lf 1130525563401519142) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293463) (lf 118760007204926) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 8634112137980363456536) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175328519692063694858) (lf 1008923970718318676) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411962027) (lf 84671522357256) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187981) (lf 1035911486507892760) (lf 1187981) (lf 1187981)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 9150639029324633423974) (lf 123709085524113) (lf 123709085524113)) (node (lf 1666396739890462770) (lf 84672327663636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29138736029701) (lf 1053952273296474184) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 1026920777310175286) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 16442900502) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249018049) (lf 118758262374436) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684845197) (lf 100065759117336) (lf 12684845197) (lf 12684845197)) (node (lf 5033746499) (lf 128657893703776) (lf 5033746499) (lf 5033746499)) (node (lf 17248821457) (lf 134701986136112) (lf 17248821457) (lf 17248821457)) (node (lf 3260711) (lf 122059347443786) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 7896026213243641315372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906463885) (lf 1117015860944044116) (lf 15906463885) (lf 15906463885)) (node (lf 1941677) (lf 7231979435594699227144) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 981883680853491723) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 9150485879449511854132) (lf 11879702699) (lf 11879702699)) (node (lf 5973385285) (lf 16845438984) (lf 5973385285) (lf 5973385285)) (node (lf 9224480056518695862450) (lf 8191291198819703324692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47830836387863) (lf 981902375571374166) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 8486511180285328752694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087579) (lf 1130507970409906202) (lf 6376087579) (lf 6376087579)) (node (lf 3449251) (lf 972868784883286054) (lf 3449251) (lf 3449251))) (node (node (lf 1826975) (lf 123155503644696) (lf 1826975) (lf 1826975)) (node (lf 11953868501719538221060) (lf 8633977051981774651456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007331) (lf 16846028880) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 1071961172301365310) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (node (lf 1351817) (lf 864785692092792876) (lf 1351817) (lf 1351817)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 81373255860236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574581133446) (lf 1106004) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672337) (lf 8855464075059188760628) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 1130488178260787212) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 114359276273686) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1026943869671735392) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548461) (lf 128655746220096) (lf 1548461) (lf 1548461)) (node (lf 6510338139) (lf 1130514568150859812) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 8191327239711350259754) (lf 3326221) (lf 3326221))) (node (node (lf 1581201) (lf 7896107267041817853976) (lf 1581201) (lf 1581201)) (node (lf 98531217821732469624815622) (lf 9150548936441364922432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219142) (lf 1130514570298343492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178821) (lf 999913472794427462) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 286731) (lf 286731)) (node (lf 55528357404707) (lf 8855401009271242670104) (lf 55528357404707) (lf 55528357404707)) (node (lf 119310502109321) (lf 8634040106774604464200) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040049) (lf 1130525566756962392) (lf 2040049) (lf 2040049))) (node (node (lf 221195) (lf 83571943604235) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 8855473077860397006892) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 8486529217773582450784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 114358605185036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570207763) (lf 105562176651328) (lf 5570207763) (lf 5570207763)) (node (lf 8855301943827497320592) (lf 8486367065097252634678) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 16845537300) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 7969930273233320935450) (lf 2105581) (lf 2105581))) (node (node (lf 10404368998033136959498) (lf 8412490000317058220056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 21475369008) (lf 119861129461846) (lf 21475369008) (lf 21475369008)) (node (lf 1843297) (lf 16845717546) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 111063828348996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 9150666008041444212760) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 1080981565829988436) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 7969741112153366380552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988677) (lf 819749699241558060) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933443) (lf 1130480481410842632) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 93468420816916) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 123154362794068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347742228) (lf 1116992771199762486) (lf 169328347742228) (lf 169328347742228)) (node (lf 119311441666201) (lf 137998776188950) (lf 119311441666201) (lf 119311441666201)) (node (lf 1157561459784024256) (lf 96768163708966) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12684796045) (lf 8043600154838469885976) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 128658162139236) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130517867491098672) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 130855843250256) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 8855256905078282829868) (lf 12282290339) (lf 12282290339)) (node (lf 15906414733) (lf 1117018059967332436) (lf 15906414733) (lf 15906414733)) (node (lf 62129856929871) (lf 8781505937789120135176) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 900819990092513334) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1026919677798547508) (lf 11745452199) (lf 11745452199)) (node (lf 12544182333624451366932) (lf 134699301781512) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023543) (lf 8191048005539336503318) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 1035945568885194763) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 8634103147273783115830) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1130517866014703642) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7010555475006696325162) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 1008911876090396736) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 16846143582) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8191327250706466537534) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 963864884029325356) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 8486529212276024311894) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796782) (lf 7010501415318493364236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957261) (lf 14630838362) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 105565330604086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 1130500272888872972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 7969849206241004863510) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261056275853262868) (lf 1080987065200279648) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362592287) (lf 117661166649416) (lf 4362592287) (lf 4362592287)) (node (lf 6376087639) (lf 1130534359360454692) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 111062486171696) (lf 3260687) (lf 3260687))) (node (node (lf 15101075601) (lf 8633977029991542095896) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453701) (lf 8855419045659984740416) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1130525565414785092) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 8191327257303536304202) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 8486484142194890063896) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027399305) (lf 9150566955237920948296) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 117656804573195) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458380) (lf 8412535051706494795828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085573321) (lf 9150621011627589025888) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419117745) (lf 7674701295563557027852) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013707411) (lf 1080969472745799744) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 7896107283534492270646) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 1130517865612050452) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941693) (lf 7010528450110397169700) (lf 1941693) (lf 1941693))) (node (node (lf 14698111123) (lf 6715425574329711493144) (lf 14698111123) (lf 14698111123)) (node (lf 17248559295) (lf 123159932829786) (lf 17248559295) (lf 17248559295)) (node (lf 123710025179345) (lf 1130514568553513002) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293467) (lf 130855037943876) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 810742496564248620) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 1035947767908483156) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 104462731952136) (lf 15906726117) (lf 15906726117))) (node (node (lf 253969) (lf 1035922481624170540) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 8043645206227906461748) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1103472077786349576) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 9932685332) (lf 2023635) (lf 2023635))) (node (node (lf 10268876947) (lf 131948912214023) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675319574676) (lf 8486466144289054965814) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867454570696) (lf 1130525562327777302) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3219847) (lf 11140644902) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 8633895965198249279512) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 131956831289446) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 16443228222) (lf 6913024035) (lf 6913024035)) (node (lf 3375405) (lf 882809985267433534) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129755929673868) (lf 1080992560946430036) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211023) (lf 8781532959386884407304) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433739) (lf 963870384875814966) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8043744285419708792884) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1103496267042521096) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 8781397859094644441110) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 1008926172358901850) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 8855491097756464660534) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126021967331803290) (lf 1130494776941264932) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260681) (lf 11409080362) (lf 3260681) (lf 3260681))) (node (node (lf 1581215) (lf 7896071238244798824472) (lf 1581215) (lf 1581215)) (node (lf 1026930679425286276) (lf 1080969471202066496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1603336999258325028) (lf 138001460543550) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 999906875724578884) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 1035922479140995116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972619) (lf 9150621006130030886998) (lf 14966972619) (lf 14966972619)) (node (lf 1076488969238724782) (lf 7453232280287582666764) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 15301640203) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 119858981978166) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 134699570216972) (lf 1777753) (lf 1777753)) (node (lf 25233924214) (lf 7969930271034297679894) (lf 25233924214) (lf 25233924214))) (node (node (lf 84122774184073) (lf 1080989264223535204) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 126457259802696) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 16845684774) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 7453340386469849055280) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 981868287690965016) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 8855464081656258527296) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999717) (lf 138003205521478) (lf 16711999717) (lf 16711999717)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 9150593950447406153752) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 8634112164368642523208) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545428901930) (lf 82472499068936) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9887652990688889487364) (lf 963853892201398296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 12080283700) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 8634112179761805312100) (lf 16175079633) (lf 16175079633)) (node (lf 974899) (lf 909804095509413900) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1026930675263766600) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 9150485880549023481910) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 1130493676490096662) (lf 66526426767385) (lf 66526426767385)) (node (lf 210014640652350) (lf 7969786163542802956324) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269901) (lf 7896017195049270280216) (lf 1269901) (lf 1269901)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 1130534359763107882) (lf 17248821471) (lf 17248821471)) (node (lf 3227941) (lf 14898937926) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 15906513099) (lf 1026943867054456916) (lf 15906513099) (lf 15906513099)) (node (lf 1974509) (lf 114358336749576) (lf 1974509) (lf 1974509))) (node (node (lf 385035) (lf 12080021515) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 900818887158333492) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130496974085505032) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 122055723565076) (lf 2056371) (lf 2056371))) (node (node (lf 12147925125) (lf 136347495596039) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 8486484158687564480566) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843141784) (lf 1130496975293464602) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3285391) (lf 122056931524646) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 109961363914776) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715075) (lf 136355548954736) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 2056262) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 909831583300108350) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 1450151) (lf 126455380754476) (lf 1450151) (lf 1450151)) (node (lf 5436465223) (lf 8486484176279750525014) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 1071931485487415304) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 8265123228703135580212) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 1103503963624030216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 104463671476246) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 1053962168901124186) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 119859653066816) (lf 12953559213) (lf 12953559213)) (node (lf 794709) (lf 16845668388) (lf 794709) (lf 794709)) (node (lf 3195149) (lf 122057199960106) (lf 3195149) (lf 3195149))) (node (node (lf 15101075615) (lf 8486367048604578218008) (lf 15101075615) (lf 15101075615)) (node (lf 56630151012419) (lf 8412679173491640680512) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369543845) (lf 1103512763341062206) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 8191327254005001420868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129204361715875) (lf 8265105209906579554348) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 8486511200076538052698) (lf 1712209) (lf 1712209)) (node (lf 202317723713584) (lf 7969759128750899150860) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187977) (lf 15704342539) (lf 1187977) (lf 1187977)) (node (lf 12953460909) (lf 128655075131446) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603545) (lf 1103500665357533196) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018073) (lf 7453232287984164061210) (lf 17249018073) (lf 17249018073))) (node (node (lf 119307280507017) (lf 1117024658043895920) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565935485086) (lf 14362001492) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245099727) (lf 1103492970520854566) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162391) (lf 107764890763326) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 1053925882802634776) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1008916274136907848) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175128777) (lf 1130517869235929162) (lf 16175128777) (lf 16175128777)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p35579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a648835111812a1c0c1688285053e09aa883d1071b31440606487690eda1ccc39d87510fe6435e86b807c816b025445b86b30d7617cc0e788b91ba6368c384870701ee022405a910f082e1a648809110a22b21b43f95113853e0a12888c089145210643098ca918a6145c6e5510187da442c0e7807105721c0c35e86b30cf637d46cc846d05a21064880828909d600c40ae510f87da105c87d510d8f5220cc3fb50fb8122442c35986bb0be60ae438487070d3243ec88690fd0f4a1cec3b68bb70cf637d46a78e0b08da06e4064510da20e360a885c06b00da35f287dc2b921f6441e33d8bb6a1f71c146c18df521fa11b488540b581ee02541f688b7039e374c6d182b90e0a02d405d80f521f6441c20b8d831bea43f4885c7a90e861fdc1f283e9074e13446ff910988ee1632883c705202a44060e780711b32360c6fa82d10706039c19f8477049637fc3d483a70e861fdc1f250fb81ea02d4027809505721c0c87f910121f6105c6cc8d8305a24416123910383e60a22880c4171c1543fe6e780b5057243ec6bb90fd83f2091a87dc0f5017602d43d487430fee36fc1f683e507d20e8426990fb081610546f650fb9bd2103c70450f9874e0f9287bc417011543c630c854d084d43261d384db07d5420e01882889ad301ac3818245210e07cc6c582d1051122e604b9082916f374c16a90c9216a43dc45c81b306fe0e0c1a682531b460e140d980b7057e0244039870519e60a3c45b82eb0f7e1f0439987370f5a1d7c6b49015020a436c073819d08e2027c003804304e6186468a4d698e121c1c34c8a910cf609748788d6895231c0c5478659152122e66e990f7219242d416a8073038a0dfc1c1834d04a6368c67983850e0a0a3c86a845b08c611bc45b80e7020a07bc2c48e0a916f1c0c45c8659116d4356048828f01da435287bd0c9216a42646c750f5821204448538d3ea1e701e4002814a85e30bc406450f181da0114877c09f05d643b63af90eb90fe1f02874c09b08e2039a870d0e10191439e4368782a1cb1e0c871c86d0ed943863b790dfa066052a864c25d21910bc63b882f121bb1d0c3e250dba1b2354c0de8d1ca1b306d40dc8d36a1af00241f250d585724204034806d1a5d434e04780911a7d434607a80f119b1432616a8095218e01cc6e986bf0d7a43240e2837f07060e141a680f901ce067c0d4812121a2363c6948da31a8a0afc0da808f08b61af435d8069210203d40788dc7198e013c238903108960ee2868cda31abe0a346c7477f90fa1dfa867c079019241ee83d8750a19b136c0a850cb90b21e52864c2d5049e41e2863c70304060a22862c5e307d5430e19f83852179430615a806b019242043b683850e760dec3d2833f048942fe8438385067e0dea84fd09f0f4142f6175903b048942ee43e87a0a17342b485a50b790fe1e4285ac70b0e121c0c859c2ab055e026416890b183fa0a22857c87d0fdd200e0c780c90f221cfe43f876a8017063c3c887950e6e1cfc3b588030192002c21150ad838a42ae165839306fd41d635f86b300e201cc1ab9074a1531ccc3a88078a14f072c83550a58226056a851c14b00f242863bf909f90fa1d4284ec87f0eed426e4428868a1331c0c845c0992115425e70684411a05425680a8e0ca05f026c8175093833e340a848c78703f20914847c7430f51213e440884ea11b1ea406487430ee1420e3829082a1170b441425089a02a384a060c0c30182421e0fc8244a10b07ac2c450838236066a840c2eb20ff032483ec7bf20f721f43b45079838a0e0a83bc46b1bf941d606d80dd070541ce067907181a20e0a431c88b0cfe1d263a48862a0df1b443a7871ea0db08d481e506b8e0a400e04b819a86fb1b44801437b86fa03841bd50698e060b6433b87d381c60dfa3a6c74d0fa51d3e3a78882a0cf05541ab5065814e1162831c3bb08b1418636986f4a0bf1b44390505d8df20cac82dc8710f8f22043e350558d9a41523a7c74f10de1be282cc3650e31415e36f83dd09b9415618c8336a09b1ba482650538da21be23e7c6dd0e411f2644287ce8e8f1f241c587470fbd4146189832aa09f05241a3504d8e4e412e36487008f1b05cc3a5c74b0f191f463a387d1068d20864428820a09321d43e45047806200cc2e6504585a20a02821c2e9071d41061e380190fce21f4398503f8c7210d4228503d8d9a0d7419a503b8f4240e643e87bea06f01bc07f8181011540d63fa903390b21e12818c0d901be00da100c1ff04021b1a817c477087500061fa8000a05b01bc0828187082a022a815c47b01cd40a62399027838e1612207c0ff00de061c207808aa04b150c80a8586a047060c2a050218b3a407e23984a8a03b040c187400188be002400084d30b260f8c244901b8fde406643e880889e70b3433a44ed89e61adc27650178b4e1c622c3ccd50a9a33822c1c58701c6160a80ac1c70b3a11cc2c4501380de0404205808a845708ec1158036a023191c35e86af201f0d9c38c500d8d7a1abc805c3610e3140261698284a00f080c14050058dee175441cc871094f220441c4497892e129c07350038dee1c7c4379001910a220a7ffc6d50a161be27fecffd188a13f46354ffd8a06143c6174ffb8dae1be27fcc2e50d013fde10182cf04ad2c5e7fb8b170a322cca7fbc5030a0e2c6214ac2e50529) (ReplayFast.packedGroup 6 0x1c0c89f4d5999da366404a88bb88ea039a407c2b3056a35c23e2d10b11720bac3e1886d0f4a1f1440790871aed203e8858d71048a07d41338d588f8b0bac3e1886d0f4a1d5488590d30e061f141259087048a178c65f8d95000e19bc03e868507ee36623e2c2eb0f8a20cc407910b0e0634f46be8cbd117619e4339845b08f642040dc8d86917743446c181050d0a11d445d80e6a1a31c1422f83f720fe123c0dc858f1b0e0bc623d858885db0b7405a82d90e0645141c281c507060cfc129834d0cde19dc33c868508f6097413090d105da0bd43e1886d0e721e0c86682b305e143360348d9d1b2a43d40de90cc85e301a416c87030cee11ec23c809105e2436c0de90a71bf633846b68e03021207dc01f83a700310bb68688d2305660bb46998d2f0f86347c65983f700da21b401f875500f945161bd825320d1450e2358d7ca2830454853513f8cee180433942f18e0619bc33b867908b60bc286fd0df00d61dbc3d380c90cc2093289ec2732277032439f87aea0e721f43d64ce9a0e633a467650c181320b44381828505120a2c0f990c0a26f446c01d80a0a267215c843513190da1e92892cd231a1232fc86ac1670295421607880ed195d41ce149828f1ab134d643687549a5b01ac89947438c32360239dc069019243940a847338e0a1d0a05ac8b71ba6368c05a90850e761ccc6c0474389a2136c2c68d868e6735f42368d2100d2449415c86bf0d660d5c1bd81c5225e0e1407282d1226235c486a809119d6032422087691b061ccc33d87bf05e51cee05a8dd31b460ae445b87050e061afc359806b20ea0d5c1bd9073225e035c07282d1226e10ec0118033073e0ebc853873b1a5e34b4691846d0bca43f43d487430fee0f941f683f307e232cc69a818701151cee869838500d60ae46c78dbf1a8a07e423685e5036a091c86a87a519e61cec220876d1b8e44e607a80c8a26f42146e15135820a168c0f8511d875e116285fc0e307051cde0fc806b04e61eb43d787330e6e1efc3d190bf05d5441e82d86f6a10b02d469488b7016a44bc07281c50d661afc1ab837b220e06f438290851b9d441e45b80b5225e0b4435986bf06ae0dec1c2911d1ba611a40498da305721c1438186bd1b1e186486a8cf3033e35140889107202a373c2a6913501e2331c027902d1b9613bc26a8c60a26b01ac40151079ba622dc05a912f05a2363c30c8da30e121c1c34c8dc70cf6441a674c28d19d140de0289036a26700f403c51318e0a06f48428d86a25f1afc35981c506ae0e0a05ac8b71ba602d46df912d8bca35da895cd810bca37ca894d0ed0145449e43f875ea0ff41fc177512581ea03b46c1844119d5447645b8d76a23737d42208cf8a22319646e951078e062eea87dc33f210d438e69e85e51a95426e80088369bcf1754548c6a7213620da546c09100d607e487e82730f46257643f87ae90af438c3d241ef80d643f205ac1cf1172374c6d182b9116e1c2438386bb0d6617cc05a895d03de2a34146910f176e1a6422088570c3237cc6b38b7704ce335422583f31bcd215e891910b0e0a1c0c644866310ae1cec3d290fd1a7a152c6c04a8d951a02c40f74a8d916e1acc35d85f314bd07be05a81cf1b46374c3828a8d03de118c237846d1bea2a3e80a8dfa951b22e407480f101da2a420f7d0b512ba22dc88586b30d7617cc0e788b91ba6368c15c8705151a0344069837f14be07bc1478589151d2a3685a895d016a22dc35986bb0be6073c45c8da31ba61c2438391070d3243ec546828f19f233f41fb8a91a1fe32ba546c703151a19345485107a216073c45c82b90e0a4054547828f14bd2a3e0488ceb19ce340488d90fc92bb22dc88586b30d7617cc0e788b91ba6368c15c8705151e441c6b88d3f1b2a32fc23680f1222233b481283f707f20fcc6cc8d9b1b2610f46cb8105202a449488e8d9d0a9a2572892c1cf117201c4385817d0b4607c41ba90a50361447e06480a1222f1da443e875ca2232a3c45b9107197e365488f83f707e636642258d92a20f1c0c04c82d1050a444485a4a8f816a01c43818a8f01320b441428289216a008407b9106951f02d40e788b9151e040487f510f8e0619345da50ff80e243fc883c17b011543fe38590f9809e01440d84a8f9ba622dc35986bb0be6445c6d140b5916e442c35986bb0be6374c6d182b90e121c1c1f680b5216a42645478ced1ae23654076846d204a32fc20b9106a04b00ec86b807d048e1d4400b87330fde0f92547c1cf117202d485a83ed116e1acc35d85f31ba6368c15c8703204a43e4887849b21fe0a3c546864d151d43fe8858ceb19f232bc87e846d21ad43e638280f101da32bc80a808521fd409687d80f501da33f205ac3ed116e1acc35d85f3039e22e46d18dd3016a447c81290d121f5409622082b90e0a1c0c89190f901e232d466a90250c323222891c46908da37ca87cd10b0e0643e48918df2a1f3449487e87a921ae1d0c66a87f721f144963818d81224718645da51218ff21d1606487450ee5435e3d087a90e661d0c3a887f721ad447e45b911122161acc35d85f31ba6368c15c8d711b2a32fc23680f1222e11046cb83a707ca1fbc3fb87330e861d443d4807d000e091a88ec1cf117234fc86980710706039c19f84730496367488dc7a503721cec88cc76d0191445e3848707220f)) (q (ReplayFast.packedGroup 6 0x136c39d5123a24637f42328e04a39b1da406451cb888237628e4d1ad056e36428e0d0f300ed41f683e80c880ef070c03b51bd83f2423283ed07d05e546962358dd6a347468c16182c51af1468e6c482c11bc1464e2a68daaa2bf1a5425443458c322e7203bc1c700ee07040d980e100ce34746908d37011e0d148d1915f1a46464c69c82c3237a423407880eb234a34928dec5e51a5d464e03b81c11a3a071c69b80d501c61c0c070915f1a46348414291a3068a023c0d980670cee19cc2f19193211a0ad41818d24a11b4234123515f80ee071c69b91a31a420d140e08d1d011e06cc07180e100ce1c0c15d915f1a7219dc33985e3048e1ea441987710192464e07880f31a4a1a24699515f80ee071c69b80e10e3644bc6954737802a063a1d6c70323250d1607080d50e0607cc0fc82891a4501de35f86b3028647041a283ad06d20d0c1ad8737038e373c1a182c100ed1e1e38d8d9e870f0e1c12547378582070407180e101aa1c0c8e587370f4221f43df871b1aaa19cc33c83ab1a8203c417940778e0a01dc57b43ada3a236e21d5c0e30e0603848c94387a0760bca1a2c143038203848e481c7068a44bc6a3434581c2050c8e491cd2382038c06a870323a21e1c1a282b505760b0c8e791a0868b457c04781b301c603840338703068a376c079846101921db443687a50756091a1a2c787068a0d048af811100ce0eb412387a910661fdc8de8dd908ce0e1a8dec0e301aa1c14381843b1bae0e7c26d846b07d50eb607180e10e060eae2f186771bc217946eb4387811e06cc03387710e82032407891bd070e00643ee83ab075a21ae440886b0d4d1e1e8af81110366019c8e982450f5220cc3c3815109b6375a8e9c0e301c2035438182b505760b0c6d291cf9b2237848e78284a3a3050c070912ea39f0c0c33951cda25e37728e4d1c102861afc359836906b647240e38dcea397071c6a951c98686469c0a186b30d7a158c2b784f515e901de088808f0ac6050c0d986b30d7a15c42b3856f0e762be457a81dd09de149c4d3807715e147060a180e10d7e1acc35e912f038e0d6c6bc8d87238235f427a84db238f0db457a51c586da469a8e1c70516bd47060e38d8702861c1435986bd03ae2d7c2b784f516b946de03391b6a37f34d43e151bd807601048de8cf4a2bf038406a870303e607e48af51bd889637528ddc067010146e6268858f0b0546de01f8078a36b00ec04f51b38bc619da8d8cd9f231635ba8d7c067219d46b615e82b31b4942a603390a8a35718647014ceb807600f467581a31a0d46a61628d9ea18b038c07080db01aa1c143818dd90876375c01a839f09b6431412b50f381c6038438190a38be219da83bc06720ee20cc3d482450026001c851507780ce1d643c390f288df11bc83b485790ae092a8d3c70515ed42a68548768a34b465c67251a388d634ba8d0cda5068634928cfc2cb22a5467687387928e7f0064064873f0e6942c641987b49ab71c0c6ad8d8b013242c28c5c1fd2315466e03881d109ce05728ccc86d0fd51fe63ed87f8a32f0254381829d0509465616691938d0e19ca88bd117019146463b580c8a31f02648b9518d8fbe0e3a8c5c70301320a6c143518780ce03ac8c3518982ce343a8c3c09f00f6461669a8760a3070b2c1bf4271812209c28c0c2c7051145ce3819172a2ff21643d9517d90221f6c3b3517b84e645e604f91778f6a20cc3b25175a15a35023efc8730fbd1d163a28810a2e7080c1678288a2e31ed400c916f90661d028b6cd370e3634e28b5c3f720f7032483d807aa2d31a24339487390ea21ca8b3c7710191458e6a388b91a55458669491599172351240cc88110310bb68ac82ed22c5457e1448d90a0731c0c8af47ad8f5a40e41755155a02a353a881c70316cd431e6aa90a78e36354a47ec0b1055d1cde0358703210e09148818d3e85db45148a3915911fa429c6a082ed1a7a0ad403580bb216a025405a91450e060e1483a80f9038a0e0c073833f08f211d46a68d4f012603d439b82eb1a7e1f0c144886d03e61e9412242ed817642d404a9145218e0bb2853d1450d7e1acc381809711724554853803106ae0a241768da2a2b323f48ac4b419682157459551598d7e1acc3818a6105fe2d9c8568d4511720d548b048fd91fa42b48ac48fda2b223f46a2515f86da2bfa480c25906a523f635f86b30e0622e41aa8aff11fa457c5b348fd8e0623f44808705173a1c2417d83090382067c07381eb174e159c6e7847308ee11528acd15922c7458c6a25165a0b60ca28b1c8b90e161afc35987070e060e741aa8b6722c32bfc8afc36d1b71457624f8698a2b719e433751599a8a0a2c84c90f51b45455e36d85690e41454604b870322a145568a2915383960e0a8a8c287050a00c4070906aa29f1b4437b514d8a2e2caa8a5c5ad200922e60e488b8a29300ec01e8cf5034634428a3c1c506fd451616c82cb016943d60e588b90d7e1acc16e80b505b20e0c1ab819f04ba33a26acc70305b211d465ac6850ce5220e442888320bd1dde3bb887f0ea51f1669f86191a99161e2c38cb481770b7405a82d920f2426417682dd016a0b6483a86bf0d660cfc1ab81cf06fe0e1445c90d3101e442c3e280e9017603b407a8d5921a211e423a847b1b06353c7058dff1bea421c1d3854d0f5220cc4028422a1a3) (q (ReplayFast.packedGroup 6 0x3243b4876d10fa21b440487f32226463c6cb8d952423463c0338705074e366c239825f1b32362c33d83f7091e46e41f14d9b80ee019c382858d0b1213441f183f907ee366a889cd030a8e444c90892238a9637ca6b2c0990eda21b43d2876910fa1efc3a882c500ee019c3818da924420a2c143803103e607f41228d65067e0d0c8db8d2f02ca056a910c2c50e0a0bbc33d921fa02a37d2908c099058a023c0db806701921db443687a50fe61da443e875100ee1c0c90f8d812256091c12581f3002e001c19f834305120fac03c8d3101ba1344908521f811e019c064876d10da1fcc03b8705074e487c91080e50b1a162426883e307f20fdc6c2cd850b2e360a910c0990ed621fc39a876910fa1e6c3a8808f00ce1c0c14282890516008401881f303fa355c01f801900f2086c0868165064a0504683521f874e026403380c90eda21b43f980770e0a1c0c2f283eb09a21634072828903e6423290ec10301cd37be0338deea2270b1404781b700ce03243b6886d0fe6365c6b88d9500ee019c38283a70bca0fac8fc84d11b3211cc2c64d038a8e46cc3828e051a06117484a4d039b3e02648b98369234606dc047806701921da43b6887d10da1d443f98dfd00ee1c141d38d0307f20fdc7088e0d1adf11cc2cb85889a07026403b80670e0a1c0c1f1807d09a200ec01f858d1a0635bc0729112a3631db443687a50ed221f43a88d9f013245cc6c48369234601dc033870323620b1c0fa91b7051209140b2802700620cfc1a1815b1a7146ce381847b2366428e16b90a2a367485490b92192365486e1a19076a43348646f98d9508ba359c6fa521988ca117c6cb8d671bfd485e15b82c11ae546ce23d81b7011e019c38180c90eda21b43f987a5242e3654882d10505a646ca882c0670e0635f46ca809905a6441290bc70500ee11ec2c684d10b12019c3818c61074e0fac1f185e307f20fdc33b82d31b3736642cb8d9a98c3365c6b38c60a42b11ec905c703232947c608890f186861cea2a3c5471b9d37be2f2908c91f337bc04781b711f137be07580f323e123e670982bf1bde37ec236806701921da443e875d11f236cc87892131c1611049058d00a4271c1c384870308fe19ec34c8659177523e66f78e131bf611b415f806701921da443e87510eda21b43f987a504be384c15f8dfb08da01dc03386bb0d66361c2f981f90bca093447c83e507d20cfc1a1800909a234dc03d921182ca05826f7cdfb07e60fdc6f7843d1c15483e2f9920d8bca2ed28cbc2c7232d482e14791b4a4130fdc903864b0915481e1fb806707d2159424451c181361c1438191c0a40b0ebc901c0fb08b147062388107238210ea8e9c0671bfa474c6f852018e3638128ffc067210d47f669a87b0a3db026c23c87050e0610ec01491ed0ce540ee179903b210d47e622e8067074e47e28fdc06723f30fdc1f251f7a10e1e8486b91d990fa178c3df91d90cdd35b6033870322e60a246c381fd05820d146b651f381e203ac67740fd8e060264144802701f947b604d919281fb1c2c384870301320a1414480e703fa03f28f3c3e300f64786268816502b9476633c82f2a22f445c04f51c18052039a8c9c4a301cd431607c80e681fb03f41574de181321c0c1698289006a1c1423c843a98c3019c3818d971bfe02648b982d301e631826b3c4750e060b4c65a4c6185120fdc6c081fd0582359c1a2c0c9007e478203bc70301c2038c0e090c501e203ac07980771a82339c6a7844122d2476203bd0c501e603ac07880e301c21c1438181c718c2446c6f0917100ee464c70183451c25464e03b8de1218a03ac0798c61223607143828703173a464c38d91e6a327038407190c501e203cc63091711bf901de07080e300ee431407880f318c245c40e381c5231e47d28b8c7030ce636a43448df49bc3431407580f301c6318488d81c7038a03c40708dd71bc237f48f68c61038e15346fd515f8b46457a6f0c7030ce6464c6fa4c61838e07140e190c501e603ac03b918f0e0a1acc38186bd09ea47048b891f518c22e745c78d2b0c3247cc8f74d2b9c26136c69c4c618d7a1acc27a87050e0637746958de11bb633d426d844123ce31828facd9123971e1c6ce5171a382071c0e290c501e603ac07891cb23e647bc2a691711b6547ce84b871b23e334042208e0aa3df38148f6c71b1c0545c603b918f218a03ac07981c723da070c8f78111238202e40e090d3074e1534709861922e209646b651cb9bba376c67a854d239547be8f58ce5088234ca8f6cd9d19da36642a684411b2d464e3448cef1b6611048c9517180ce00fc0fb917104ed46ae38d91aa8ee71dcc06451eb9a6e153469851e990da1ce28f2d1a923c9479e30c8dd8a3cb364415f8de0a2db434c0c9811122d9478e06491e18ed221f43a8807ca3bf0fdc0b3807aa3bb059c0a650c580ee097c86251d580ce47528edc4db1a61476603b918f0382475e17687c51aa910a630c8428a3530af48d451d581921da443e875100ce474e02083f300f94746404848aa20334d440650f3857a005400b8193084209da862cda300ee43cc86250f180ce4402862c1c100ee463c86981b300ce22dc8e490c5038e374c38d8dcea18b071c6a38de11b2237740e191a51a560324088876b10fe1ffc87881b3234a03243b6886d0fe6431419f8dd7239f) (ReplayFast.packedGroup 6 0x37c35f86b319fa44b61a9816299fb06dc0478109031d151e0db8387011e1cda1c3c54719fa0e1c07880f3242642b4912511b8e0a40521c3d11b070e47c491588b7225948ae856912c870f0e1c89690ad016944b68968cfd1bad48a606490e502990e1e896911b24160e1c6d482b51af90e1e67e911b241644b46eb807700ce1c0c16c837f070619cc33b8385067e19e42f18da9070e35f2896d12d245633f42a39229016a484e3829212a4671c0c15886730d0a360c15a8daea45344b488d8cfd0a8e1c1486882d9242740546ed512da4561c142a38077223616242c7858d09a233f4033845f07ee44b49148dd3116e369433d848f101a21b43f9921307d148a616b9232a25b0fdc91587050a8e01dc88d85890b1e16342688cfd00ce48e46e986b30d7617cc914912ca4730fdc22f806724660ac416c82d31b2235e40fc923707c60e7c1d3922f1bb148de38187ef0fee21f441988090f52123c12386790bc619b2915c25f245548d61a68382a467117c38186730cee19e480dc5e3203548ae67e8547245648c63829015215a376a6c2c46d0e0a01dc2c684d10b12019c6c2839f074e48bc8958e0107d148be3828703245b026c21d5075a0ea039a6c2c46d0e0a01dc2c684d10b12019c1f183eb07f217946c2522b99fa446c9058dd3245617948568d78a457019c88d85470e0a01dc2c684d10b12163c9058dd307ee1acc35d85f3225b11b4887901b87d2406c247511b9b7e151c2398dc719fa151c23d8477225a446c45b854b1bb146e63b6886d0fe61da443e880907ee019c38283a723f20f8c2f284d11ae6160c33d91b8a25b097c88dc547223611dc6e1854708f61acc35d85f31ba61c0c30c912d1769446e2a3847b19fa446c915918f116e3642915c54708f611cc383870922361a646e986bb0d6617cc90f92298bca484c6b9521fa21e2eda907c2b9058635ca88dccfd0a8e11dc239911b241e465c8568d90a41f33f48568cf4a2371c2404e84549a0700ec1d380a10ec21d7c436887f0fe6202c6b24cfd8a8e1c1468180f319fa487a84bc3430c322bfa704c4731be933f62a38d0301d603cc67e809501e2489490780e900ee01d438286bb0d66446c2c492272416382484b85f30882360c22285990bca37a420d8b76a44f01cc16480e6a237151c23b911a99fb1c1480a8cfc9c131c1490590151bfe383430c8e08a44b1c1480a8daea41f1c1480a913799fa465c6cc511b9a0603cc2a384730a9637fa704c6bb0d661c0c9078d829a073824681911aa1471c0c23190a31bf9446e04d87050e06151c23b843b075e37941cf921f0082019c1fe807d0ea621fc3f4855d078d340e681854708be37b638290151b8d37a61fc83f31bd9340e382854700ee382423b85890b1e1634268809b0e0610ec1d7839f1a060af40db808f00ce03243b4876d10fa21b43ae88090fe637a46f28041226e35f49018da92442446c14780a2a4430ff4244520381361c14381843b075e00a438482c92382480c07351379c12026c38287030a8e11dc21d83af00ee16241cf858d09a2340c15e808f036e019c064876910fa20243b6886d0fe637a43ae858f23da34bc27391371bef37dc20084889bd3019c6b283e307f20fcc6f685971bd138262a38e09244237cc2a38e0924421174911c705243d4886382846508be4892704ce09244547c638190a2a3db06dc04791f0a32b11ec6fe4e099a060af404781b700ce03243b6886d0fe61dac43f854700ee1c142a58e090b1a16242688e01232a0f8a700c3f907ee38042cb8dfea32b1e4404780150319382668182bd011e06dc03380c91c12152c8ca876910fa20242a384731bfe0fdc12f8dab23a719ec24551bd80ce002403e51b98b1e123a8cace091a060af404781b700ce152c6c09113a25646f2704c5470e0638248898e0508f6428a889cd03057a023c0db806701921db443687f30ed621fc3d787910a8e01dc38290f32372039416b858d0b1213441f183f907ee444a704d1951b86340c15e808f036e019c064876d10da1fcc3b5887f0f5e1e443b4887d101209b41b4854700ee1c1438190f31aca366c894858d0b120b6c26883e307d60fe42f1866d0d0a166470451b99a060af404781b700ce03243b6886d0fe61dac43f87af0f221da443e88090a8e43cc6b29128a32b151c38191b91c0a11ec8ca51b99a060af404781b700ce03243b6886d0fe61dac43f87af0f221da443e88090a8e01dc38290f31aca366c894858d0b120b342688e0d07c6165c708c3f91c2144a603b80670e0a1c0c6cd858d0b1213441f183eb07f2178c33b91139c1a165c7084d9b88e611ec7064d6580ce1c141fb83e323721222681c1b70a8e023c38287031a06026c23b843b006a0ebc6b28d7b1bc20a2414382c70516366c6fe8da91bca118c020911b225248826cdc46d08be37c484b91d3008246140514d7b8e0a365422f90151b313596382807708ee1634268809b0e0610ec1d7839f005200d41b480671b3645cc6f0828923460b1c06487690eda21f443687510fe6474c6bd8d651af935ee03383e307d60fcc2f28d7a9b371c1403b84770b12163c04d870308760ebc1cf80671b2a364c6cd83f30fde1fcc43e886d10121db424480c91b320ac48f691a89a07151c3828d032226118c2349225a02a37fa889cd03058a06dc2a3808f00ce)))) (q (q (ReplayFast.packedGroup 6 0x23c0338df12402479406492111bb611cc6ee52118ed621fc3ff91fb240233e48c78387011e484447c847308ee366c2148dfea40311ec23a8e0a9be347ec67c82c9231e0e1c047807700ce49848f280c90ed621fc3ff8df123ab36446ed8dd3238210a46ec4df1811e019c064876b10fe1ffc3c891fb070e47540c9871b1be20054706843d08464802930c08f08f211d46ff8ddb1b320e9c15e923b819248ec3b5525fa31e0e1c03b87050e0637f49018d95173a497630c8df28e6f1db443687f30ed621fc3ff879119f2463c1c3808f00ee019c38288f90b1a134439b48f9870e023c7098d9d11f210a470151fba3f633e41648073070e01dc382810311e6039a92dc095013611528fdd0ad23f510a61d38428a4b30f8c00a83a702a234c292ac705172e15a45c751fba4aa375c67c918f23f649541c387050e0637f438d8d95173a18646fd84771be5495692a81b71b71495e1d38422a4ab33e48c791fb24a74794928c08f00ce03243b5887f0f221da443e875107ee493e1c38193000a01f2908d18f1b3a11dc8d8c76d10da1fcc3b4887d1012463c8d892111b2d49360478067249303243b5887f0f220e1c0c851fb99f2463c1c3808f00ce11ec23c924323f6375c6ca8df3057a03243b5887f0f221ebc3ff90f2a48706dc0dc8ddca3f7023c03391fb0192490c15e8db8a48733e48c78d8ea3f70fdc23c847b19f20b24381876922da21f42f188090cde19e42478dcf07ee36e42b4923ca2db1db443687f30ed621fc3c891f923f6151c6ec4cf9a15a33e242bc8570191384615d90869bef484c6ee4cf999f237dc6ed83871c2245a46eb8dd31af21c1435d86b3249145a638182cd22d1384667c8df71bb635e41c387050d761acc38184751bae17cc6e985e51912193434a8c8a9bef33e46fb845b1c22482c911870508b601dc2c4838708da448c706843d0b2e12646f48b709c2338442378e1308da45b2708c45b241537de6fb8cf9249a06dc04780672416468c064876d10da1fcc7088d852445384638280770b1a13442c480671c1a37f42cb8e11248549361c387050d761acc239847b1b3638246c192498be649226fbc1b7011e019c6fb920b234603243b5887f0f22492e0db83872483023c0c84df799f237dc8d1924122d94916705871b1c19490635d86b30be649141c38705248249262f28b9aa48306dc047806701921dac43f87ff0f5e1e441c38e131c1a46c4238920121e743cc2114df781ca06dc67c8387011e01dc033847908ea37fc7058d831bea0e9c16080c90ed61db443f886d0f221fcc6b690c907d634cc2688cfc9adb1c0c9154cf99bee33e46bc8d6d070e01dc38292410b1a162490584d10b1e374c6eb87050d761acc38183f71aca17942f987ef191221f43268809091d49061c3808f08f611dc6eb8dd31bb217941d3924123f147b63f891bd90fe1ffa67cccf91bef116c22f8463241637f267ccd6d19f2482c8d18df6a25b026416380e69bef1c1403b858d09a2482c04781b700ce03243b6886d0fe635943b4887d101216242c78d7d23da34bc2738df69acb019c1fb924299f306dc6b6808f00ce11ec23b91a301921da43b6887d10da20243f98cf91afa36041d38d6499f3023c0db806701921dac43f87ff0ed221f43ae847701ca03641c38703225a0fdc8ca8df3084e108c30c800919f144b604781b700ce03243b5887f0ffe1da443e87510d6611ec35d85f308ee037c1c3912d1be646f4211512d811e06dc03380c90eda21b43f9876b10fe1e443b4887d0ea20e1c03b870503262e6c0848015000a04442f283e300f6478469c4d6d9ada375c8968d6d241645b2923c06701921da443e875100fa001c846512d9ada375c6b6838700ce44b48b652459b0e47be38d8d88a2db37ec38d8dfca25b06dc22d80e501b2023c38184791be635f416080c90ed21dac43e887f0eba1e443d787ff084600248798cf99b2a465c1428cf90516028a6b6c387011e019c38286bb0d661c0c22f83f71ada482c8d185f3225a37746bc8dd3037217940648c890ed21db4326887d10da20243f9848f0ad2490a896cd6d2416468c1fb845f070e023c0c5807700ce1c1435f86b30e0606dc064876b0eda21fc43687910fe6490c268810323de026c21d80290066039c163912d22d947be3b6886d0fe61dac43f87ff08be0e1c04791ef23f64914211912aa48b117c1c391ef0ed621fc3ff808f084638128f7c3a723dd490e1f183e9073e0e9c917912b1c0935b61fb845f070e023c03387050d761acc3818d6d1bba35e40dc92431ba6468c2f985e5019232243b4876d0c9a21f443688090fe6123c2b483e8a487039422f8387011e1c0c23c8dd9074e490491591f8a4831fc491dc87f0ffe108a6b6c3f708be023c03b8067036e48ec8d180c90ed21db443e886d0ea21fcc92184d11ada49040b2817500f6002401e91fb1a3617946834d6d811e06dc03380c90ed621fc3c880e501b20e1c0c5870322da34ac6b6828909b607cc6f78d20a4871db443687f30ed621fc3c881b707ee117c1c3808f00ce1cde39b83e2a483037c91fc6bf0d660d4c0b0523d80ce1dac3b6887f10da1e443f9854707c548ee23c81b708be11fc04780670e1248ec06482bd058235c48cb8454a477039422f87030ed61db443f886d0f221fcc2a391fb2457178c343866e99fb) (ReplayFast.packedGroup 6 0x3184047806705ea468c92442f5810231841d68b71010231842a38dd7010231842a3842911f2023c03382b701921db443687a505e931860db92132485151e2a383ad16e346b492645fd8d0a19b22a3c081075a0e1c04780670bfa11d46b392331b2206dc06490cd0ed60fcc43f8d930f221ffc21e8547084631822fec8f901021c0c6c18d991bb60b0404c82d305120a140db81f3051617f247cc3ad11f202d447c8081075a35646d748f9875a36a41d68da5036e023c0338b711b6a0b14064876d10da1fcc3b5887f0ffe02046d780770e0a32d48c78d8b21b235841fc88f91ade36c265acdb51b5e305c2398d8496e30eb40408daf0e0611d45b882d719692dc61d68da5036e023c033921701921dac43f8791075a492c6d2408181022dc422f845d08b60e1c38287031be6026c21d83af1bca0ff467c4cfd86862bda5b8c45f08c637f4381845b0cda0e1c3828b9f0902181c5b845fd811e019c064876d10da1e941c39081048a0cfc8e24081810236fa17acd950e064412040c47f075a0e1c38286bb0d661c1c38487030bfa1a6404088b71ba617cc6ad91331ae617943268c88810311fc1d687070e1217f434c82f507ee0e1c03b80670e0a33f404092431ba616342c4867b1ab613442c7901a810317f4040918f24a5020623f83ad0e0e1c242fe869905ea0e1c04780670d761acc8d185f3010203240db8dd31ab63692040c6b30d7617cc8d1847f0e0e1c2434c83f700ee1c143b4876d10fa21b43a887f30f4a3594268858d182e356c69580710101356e33d91328103134403b80671b1234ac03e8081000e0594122833f02c1305e6d2880f9b6a1c6c6d945fd85ea0fdc1c387050e061924407836905b219cc33b85ff0bfa0df460b480f85ea47c403b8705101e06dc921858d0b1213442c79238901f0fdc1d6808f00ce203c8d68d5aa1b3023c03383ad235a03243b6886d0fe61dac43f87910ed221f43a8838700ee1c14477819302120054002811107c601ec8f08d24901f0eb44079251242e0ad46bc50cd811e019c6adc0c90ed621fc3c8876910fa1d44927480f875a36946c58de105a646cc8b68db285eb11fc1d683870e0a1c1c384870305ea463c40788b70d3233f46ad81b72486374c6c884770cf6376430c8c8c9ab70e1c1d682f5231e203c45b847f0e0e1c2434c8cfd23ca0fdc047806701921da443e880923a6374a67ec7050e0636d45ce864d173d203e17a80e500ee11ec4079243246a4362407c47908f60bd48c780e507ee0eb41c3807700ce1c1435986bd101e0e0c19f834d09ea33f46ad82b31ad22e3a6adc3f7011e019c064876d10da1fcc3c192591b9e356c8ed4d699b66136c6924cfd9b3a365c69183a7219a136c3c487f907c5203e23c80e507ee0eb404780670e0633f423c82f5231e0eb41c3808f00ce36446c58d97056e0e9c91d42f587ee11fc1d683870d761acc383870905ea1a642f9880f225206dc6e991330cf635a46d251338e0a1c0c6468659191535a60338d731ad2179486b5129875a0bd405a83ad05ea203c047806701921acc35d85f308fe1c1c384869907ee44cc8948d871b1211dc8dc912b243d44ce1d6880f225247bc6bc5129811e491c2f28dd29ac3369438d8db4901f483c6e942f581ca0fdc1d6807700ce1c0c23d82f5018606e49218d871b660dfc1c18385067e0d148fb8d9c868b039406c870305120a140f9828b21790bd623d80e5075a023c03b8067068a0e0c19f82f51b0e36cc15a80c9226644a217ac3ad05ea09b46b0880f057635ca6b0c2f500ee03941a28383067e11e4047806701921db443687a51ab647fc6c04d5b811e019c064876d10da1fcc3b4887d10120fdc1c38703074e47e41f185e309a219bc33c848f1aaf163c92a42f581ca01dc1a2837f070a11e406c83f7075a023c03387031ac20a24142803103e607f414591291ab60ad46c08d57007e01f43a8875510fa21b43f787c323f20bd42f1915a9ab7039406f83ad011e01dc0338dab1ab60e9c01f807d0ea221f43f7873107c6006426884db09a604346928db11a1605e40ae51298e06039406c83f700ee0dfc1c28d61050a0a2c03380c90eda21b43d290811ad301dc0728383067e03646b48d729ac3019c3818d8b1ae20ad4064924723b21da21a2c47b01ca0fdc1c3808f0e0a1c0c1a28d871bba0b0492385e30cde33e63088b70868b11e407280d907ee0eb404780670e0644a467c828903fa45b46bc8da51ac20ad41a2516d87ee0eb404780670e06485c064876922da48f443e85e3101219bc33c8569091d44a623c80e507ee0eb404780670e0633f68d680c90ed245b443e85e3101219bc33c848a99f30eb41c3808f00ee019c6c58d91056e03243b5923d10fe134426d879119fa348a1d6c07705ba33e416483ad08b63824894917108de488c6fd51299c12116c1648465225247048b49122a253480c6ff4e0988b6117c22e92031be50eb68fd83ad036e42b49189242875b42b41d691fb19f20b2416e8e0922e2497a704ce090e6e375c6f8c71b1bf51cde6fe842988ea37d21d6d0ad23f633e4164918f070e023c03b80670e0a37c41d691e501921dac3b6887f10da1ffc3f991d524221cdc47c8589240646c470083a7085244a2908ccf9059247ec6f883ad00e60e1c03b870511e61c6c07381071c1937c68fd8cf9231e)) (q (ReplayFast.packedGroup 6 0x34646c44d6788b6039406c806700ea19dc6b88d2301260d0c06490e52249305e0408d4a8ee3108460b825f0a8f039438180d90e0a01dc0cd80310512045408488b901020bb43b884770a8e355e0dd8d391a62340630c8d228a8f46a4079845b01020bb40338d010f0e0244064876d10da1e0c2a380670bca34e468d8d1986864352680c0f308b6039406c806701fa38146c086771a62340468a477191721acc072870301b21c1403b819b00620a248d4811502120fdc079845b0102019c35e856d09ea34643b891f5012203243b4887d1012355c2444d19810215b48d480671c2636746c38d371a32340604881f90686059c86f4771a3520fdc079808105da019c3b88787012203243b4876d10fa21b440487f3091248242b28d3921e236223c3cd9f0bca35c23b8d1a901e6019c3c380910ee1305e04082ed1aaa305c8c78d00982f02046aa82c507ee03cc22d82ed1a7a179460b8d018f8a11dc8534c178102019c8cb902519cd23ce04090c68ee303243b4876d10fa21b440487f3240d108604080770e0a0b3447782f50842351c6ed80970336009490e808122c6351c382809700ee066c08a8d1102ce4524033845b08f211ec6ec8ddd1bae0e9c60b4421a416108447780810e0a1acc35e847b1a021dc46a79201117223cc6994d01810211ec2b6845b01b223bc17a82cd00ce219c04882bd01921da443e87511a011dc6040847b08f2108438286b30d7a1dc46a68e03117234c4479c4f509b62e3a3b8c771231e020423d856d08b6037c06c88ef05ea0b3403b80670e0a23cc45c819b0062042408a8d5b0bc647e407e87f5057a21646ce8d231a121e146b2c4db23b9356e35f86b306aa095a479c771231e020423d856d08b623bc17a82cd1a7e0af416b4771810211ec2b6847908b6036447782f5059a01dc38287711b0219dc6a68e03058202444794771810211ec2b6845b01b20b3403b87050e06356c0cd803105121dc415e8d61858235c23b8c8ef05ea0b3438187709ab7020423d856d08b623bc17a82cd0e0634f41608771a45603f2210c8ef05ea0b3404080770e0a1dc46a38ddb012e066c012921d0102458c6a38705012e01dc0cd81151a22059c8a482ed00ce116c23c847b1bb237742108dd698c3025c0cd802524391dc647782f52416020423d856d08f2116c06c8771057a024447782cd00ee019c38280c90ed21db443e886d0ea21e0c6808c611a9e480445c819b1a66042408a8d5989b6477468b4d01810201dc03387051a9622e40cd8d2f022a344c67cc03d196b059c03c4c61810201dc033870505ae353470188b9033634c4084811509b6477468a48f39172066c69881090686473a3b8c8ef059a020403b88f30ee2463c6cc8d3f1c12025c6308103244d31860408d3f1172348c382809700ee066c08a8d0902ce00f4176806708f211ec33b8d9d10ce10862108c1787ee136c03d8b7187c62a3e857875091df11d48b4465f810201dc38287031a8e364404b865e8ee3482c47982cd0102036423c847b0ee2219c33b856d058223ba479c0eb01e644da477c09308b60b34040806701921db443687f305ae353c9008d6d117243246994867810201dc38287031a96197c6ca4771810201dc38287031a7a197c6b84677810201dc38287031a9a365c32fd083033515b60dd81bf1a6e22e46a942d781260fdc033870301fa03242f187690cde21f433c91d081fb019c049912123f1020603b808101d203c407980fd05ae47cc6d78095016a0e1e16c847520e90b5e85680fd810203cc07880fd05ae097c1c343ad90ce1f943f1838e870f0e1c07e87050e062e7435d86b30be644445cd42d7a44a305a07ec3ad08ea45a404080f1070e3694385870701fa06461ce88f881fb01dc1d6847522d2020407980f101fa0e1c38280e923e6025447780e705ae35cc05b80b903210eb604082f581e6371a040c3ad01020bd405a442980ce40ea17ac2f501021c0c22d82d9227d020617a83870e0a1c0c040846f0cee2e7432f908881030bd4547808100e60b5c381845b0ce601dc1c3870511e6464a040c2f5010210a48d28df688532a3c382901508521dc46fd442988520e1c38282f50ada2e5c8a18b7103d623e25b8c387018a031c0c8c08f00ce0cfc84387a910661e5c0c84771951e1dc421482f508d6119404083ad070e37b4136870b0e0a1c247018441055634041478a58951f02046fa82f5010211ac6f68e0a8ee30eb43b88da891f347148e1477185ea02041d6846b1bda36ca214c2f50e0a10a423786770e8611b454747438e0a422233bc2f508de02047068e0b08da488a214c2f5085236542358d7b1b3910a66f0921881fb36bc6c582d301f90bd61d682f5085202d21a2c067068910a617a88f9010201dc38182d907061d0c1598771085211d433b82530e060bd416c808100ee0e0c47c874305661dc421484750ce619e41bf8385011e019c88d8d87037241f2214c33f011e360c1a691f11a6610a49008111036a473a3b8c8f90e860acc03b82f505b20e0c19f837f070a020404780670e06421c3d487a1106621f43b887bf01920bcc0dc8679240219ca3a1c2f505b223e40408d5900ee0e0c19f837f070a019c3818d99013245cc84c82891b060a2c0f982b521790bd60408c61011e019c47c83ad05ea463c8e492488a8f1d0c6c442f58102) (q (ReplayFast.packedGroup 6 0x1da43b6887d10da1d443c18d6d0ee2028c6758d21196a341a051c09300ce03243b6886d0f4a1da443e87bf0eba0a2c04082ed05de192c846824b000e07d41a180a31a3e0a7c672477180ce34946858d191ae51cce382809700ee066c08a81091172366c6c4442185ae0b2404082ed0842463c3e288b90e6e355c3e28705012e01dc0cd8115117246a489180670e661dc46cb8d311a2a024401e816701921da443e875100f60fdc7008ce70b111dc6382807711721acc35e8d052352019c04980c90ed221f43a8808105da22e4382809700ee066c08a847319ce1dc4681861921251cce3e28705012e01dc0cd8115021222e4891808105da019c399809301921db44368783129e318430c8d2b23ba346a630c0671a1235946ce494f9a0234e2399c0671b2e34c468a8e030122059c26d922888430b5c04082f5117210842b68d170a8e339a210c2c905ae468c17a8705012e01dc0cd8115021200c435988b90e6e1af46978d0505ae468c16482f5012e22e439b870500ee066c0188109022a34bc8918067129e03243b6886d0f061ccc16b82c923460bd445c894f0e0a025c03b819b02121cdc891842118c245441458d3a929f1af435984f50d7617cc0498e051a62380c89584db129d34ee35986bb0be6019c6bd907f0bca443a630cdab234234946b480930e75108617a809711721cdc3828077033600c408481151a5e448c03384212396318404891129a5f1c0c07282891add0bd60408d4485af0b5c8f882c905ae0bd460b8097117201dc39b87050336045490b8d7d1a2e344e6978d3b1a250bd616b91f105ae0bd445c8d1705921cdc382809700ee066c08a921721a20b4c2108d519b0234c468a8d3b8686059c83b4d17810201dc38286b30d7a15b4682c58d1b26162239bc19f23e510861d384650126485c382809700ee066c08a81091172019c06487690ed61db443e887f10da1d4439a87830f4a108439b87339a42341c39991dc8e6f1c1404b80770336045408488b900ce07e400c803d1a0a0d0c84344218e0a025c03b819b022a22e46848d230e6e35c217ac2d7010235348f883a708ca0b240408d41056e03c403b87051a7a43441698d3f03f20bd42c484210b323542210c70500ee16242c7858d09a2020403383f907c648dc8aa42f5810234f486882d31a7e07e42328093056e03c403387030ada032484687690bc621f433688090cf21a146a783f709150b5e164808100ee019c382870301b2039422d847508f60bd42b684211172066c01881150512219c16b8df31a5e344c049803d02ce433a16bc2c901ca036438280770842066c01888b901be0b5c2f88d5a90cf46b48e48d8a8ee30bd40338d091a46366401e91de85af039438180d90e0a01dc1648421033600c41448115021222e4040847b0ada11d417a845b00ce485c6b3809101921da443e87510ee20b5c6c08d310e6e34523b8c2f51b0634cc68b873782ce34b216bc45b0592485c040847b0ada11d417a80e505ad1086040847b0ada11d417a845b01ca35046a68d4f1a960adc16b42c981020bb403b80670e0a1c0c21082c91a8e458c6e980970336452401981151a22059c39b8091057e18646ec843b1bae116c238847705ea376c6ee83f7037a41ea39bc2c90cbe0b1c6c842c9884201dc38287090e061cdc69d918f0592219c3b887c508fe026c21d9205244d34ee39b808100ee1c143818d3b1b6a026c21d8d4b0066066a6dacd3b0842468c39b808105da01dc3828c17012e22e40cd8867021204541638d8924ba22e46cb8d230376366a6c4c0671a72367c6c481bb068642446b64d9b8e0a025c03b819b022a042445c808105da019c04984690c3235c46848d2302ce0d0c0a5878510b21dbc06480eb1b0b067c6764c61810215b4382809700ee066c08a81091172019c6cf8e131ada0244237878510b21dbc63080c89a7710848d18737010201dc03387050e0636142c684d11a76026c21d803500660e7c8358d551a7a438c23683eb0fee20cc3d491810102019c87e8d3e9a771cdc38280771b0a163426885890842468c35986bd1a7622e46c9c59909e134ee891808100ce355469e8d4d0f8a17941d3918b07d634ec3fb81f510661ea41234d8588421cdc04080770e0a1c0c6c2809b087600cc83590c69b0b10848d1873701020bb403b912311e6219c16391cb012246ac6bdc705012e01dc0cd8109117202042b68d391a5636241a1873b18c303ac84948678e0a31823e2c08123ad1cde12f87368ee3020417680771a9e35548e087c48e6f02043b88ce701ca036417680770e0a1c0c43387371a96066c01882891b2a18646f991c11be9339e07280d901020bb403b87050e0611cc6cd84771a9e37fc0cd861900620a246cc486788421dc4072807710ce47049224867810215b421091a301ca036417680770e0a1c0c43388b9033600c40848115051235bc07591cb212618640cf8cfa90cf116c07280d901020bb43818d551a7a35343e28093232e0a2467381f301d637ba3b8c25f01021dc4433856d0842468c6bd486781ca036404082ed232a11dc92e88669af703cc22d80e501b201dc03387050e06305c45c819b0062042408a82891b2a35f46978d1301220d0c0b390e09adf116c04082ed00ce359c04880c90eda21b43c18d6d0c3236046988d191a2935b60338d391a36) (ReplayFast.packedGroup 6 0xb248f582f51b0237cc701834309b62bd2164c70511f22bdc5c782c903da27140a48d2885eb1af435984f50e1247ac2a68d871bf60d0c57a84d71c1e1154228804f081d0b263828af724aa361c1a18d36817f1afc359835b00ee1c1465e8cb31996161c67e40a39b1e028c05f426f85f6039a060c2fd01cd02fe13480770d761acc3818cbd19aa338c30c85f3241a3342051d20b1a8a11ec6e18dcf221611ec22d81031b1e028c86986b30d7a02fc43f876b0fe21e8c41780c9018209bc275841921fd09be0bd8071247d03062a6910b08f6116c477807100ee1c143838cbd19b233441d380c1172e15dc2d484d102fa43ec0b040c18ad2030205fc54d08b61ffc05f92571bad02fe22d80be818312141f140bf8ffe1ebc3c8854d21e5028e05182bd057635e2051cd611b2102061348cca80ef028c856807701020bd40514077814602048c780c10e86067c85a826f0102028c3a188b700ee030404b82d500e60dfc1c181e701ce11ec1a680bf1a4a06f46d940c18146020403b82d507060d348c780bf21b617f43e24081814601dc38287030182026c04088b9033600cc21d80e5225d0206060809b059202fc05b80c30146020403b87050e0634f46a083871a7e0b441bf838305120e1419f8035068a10ea1c3c2c90102350469e80c1014602d405f80b70186028c03b870305b211e41bf83830ce60e1419f86790851030606082c90146197c05a42d790b21dea060c2c9017e02dc06180a3010201dc03387031a7a3504060809921320b44144828b06fe0e0c0f990c2818302046a680bf016e030c05180770e061f1469f82d906fe0e0c1c2833f0852030433c87a90ce619bc41984750bc61fdc6a791f91a9502fe05180bf05ae1d0c17ac547116d0b5e05f809b00ee1c1438182d7033600cc21d80e508dd0b5e05f82c90146020469e8d41056a0b5c05a40bf814602fc39990ad0e6d02fe051842100ee0b541c1834d06fe463c17a8677012e45043a188b7033e079c85a83870ed202fc137d0f5017502fe05f808105da342c6c58cef1b5236bc01e816704de0fdc8c347699a4a0acc69146778146020469f82b322e90bd6051842100ee0b541bf807300ce1c1417a80970336450408481e701ce116c3b480c90122024c33b4769814601dc16a8383067e019c3b6886d0f061da48c4814a8ed302048b04743a15a028a210c0a30d7e1acc210873311721cdc1ab919e8e6703c4051808122e91086051842105620bd445c912e8cbf028c45c82d9225d10860518421228a11be45c912f0145108616480811a82353469e842108ce11746a9911b1a9d10860408d4d0126028c03b8067019243043b687c51a7e21b416c87a521f60e0a164c0a3010201dc35f86b305960e0c8ac83568147020403b80670e0a1c0c16480a31a8e36948b180971172066c39b80310066042408a84211bb210ec6eb80e508b611e423884770cbe0a248f28dd31bba02440de87690191108604080a322c6351c382809700ee066c08a8d1102ce0b2439b914905da024c2108d79231e364443386191ba611bc8d781bd1bba17f623d91f088df11946eb44218126020405191631a8e1c1404b807703360454688816705921cdc8a48d2d0ea621fc3af819f014233d2051c2c9010201dc0338705014611bc039918f10ce151c21080b7018a15b423b858d0b1248bc68b84d1073e0ebc45c84e71a82352c6aa8de90b3a0f8c6a787ef20321d0a210c7030e0a026c0408077084237f46a5819b006610ec23b8df088431c0c382809b00ee019c2fe842103361cdc0198109022a10ec22d847108ee203c3998769019202440468d848ed3019c3b4876d10fa21b440487830e8634cc6ac8e0a8e870fdc8e9473380ce367c69c8d1b1c1a024401e816722d51086040807700ce1c146a08d1d21a63554078846d01921db443687f3084248bc1cf83af1a920fcc1f184d109b616346a945fd810201dc03388b91a82434c6aa80f108da03243b4876d10fa21b43a887f3084248bc019839f075e352402083f323cd151e23c91f088df1c14051808100ee019c23780b7018a15b423b858d245e345c268839f075e22e42738d491a9637a40208b7100f911be16492170e0a028c04d808100ee11bc6d48d4b1afa03c445c819b022a344a237c2c90146485c16b87030e0a026c03b846f033600cc21d854708e211dc922446fa42e0b5c04080671aaa350469e90e308da03c4210922f075e35241f9924721ae003c123442188ee23ca16bc703010201dc03384791bc248bc01983af20d635246a08d4b1a7a434c69f804107e603c403e875110fa1da43d080c921fa117c2f185fd1a9d028e04082ed05ae028c8c787c51172355c16b80a3231e1f14382809700ee066c08a82c90e6e22e48d4842100ce1ccc6988d151b2e00f40b380912152032422d90a308de37fc80a8e028e670b5c051918f0f8a1c1404b8077033604541648737117246a403380930e660324233846908ba4254709473381020bb48c7894f00ce1da443e87510e66186467c8d088e671da443e875100ce33e468d40a3884202043828709182e028c2b69015033e1152051c2c905ae10848d18c170e0a025c03b819b022a1cdc45c8d5105ae468c1648421182e1ccc051846708d211743a18e0c814745440498705012e01dc0cd811502121cdc45c80670192))))) (q (q (q (ReplayFast.packedGroup 6 0x21261258847a21a0f92421cf39056a09d419f883d83f21ebc3d1895d04ed1aae0df86aa8017024c005476f85661dba3afc2bd0ebd20ee04690ee906b023488b483380d64232418c06b10ad03f623280fc88530ad4214482f80da435a385c2bd0e1520b60799220905702348c34829811a46d240ec2bb151901f6033807c80f3019c03c407f80ce01fa03dc06700f50636047818c848b01ac12240a5811a0292139c09104e5063e047818e87cf01b41f343e580da0f9204fc08d013d1096049842487c701b41f143eb80da0faa1f4c06d07d109260358248849b01ac126424b80d6092a0a8c06902a10536034814c829f01a40a7414b80d2052a211c0930845109e0498426814302340504277812209da40ac875108d204e43a883a8f7322043dc473990da1ce23cfc86d0f3d1de64368778902321f48e6473190fa1cc23fec87d10a91f9643e87fc8fc71f943f147cd8fca1f32407c8351039201e43288528fff219442447fb90ca1fea3f9c86510791a9e44286a68fdf221442647ed910a210a3edc7db10551fae3ed88108fd31f6c3f647d99066216a25ac85909691f5e42c88308f8b2164414456190fe15823a0c87f0e811cd643f87348f7b21fc3f4479d90fe1e72353c8690d4d15864168560896b205425a4741902612d200cc74100311cf639e80188e731ce400c47358e6a0062398c73100311ed60db82bd06e51ebe0358e108f5b40e488147a9813241123d2c10520410ce6366833886771b3419d462d8e0618b212bc07304ad0a2604c828885030264140428381320a0a142c09905091e8604c9006850f026414345558e0a1552318c7030c61155e38285568ab31c142ac45538e0a154a0adc07102b50586038816082c701c40b1408b80de022a0afc07102bd0576038815c8bc31b2c2f0462f8e0618ba319c7030c6518ae381862a866f1b3419b433d8d9a0cf219ac6cd0669032620e80c8881f0154207479580e63fda3c9c07719c11e4603b8cdc8f1f01dc66a478780ee33423c2c07719851e0e03b8cbe8ef701dc657477180ee332a13ac2751f051dbe3d682728edb190c38c4755838601c40ba90a484eb3dbc13a8f588e67172401b47018f9621943de427581220adc13a87011e7207e4399816502ea1d5443687b104ed1d563aa8e3d1d721dae0788d2c8e6707e40e182b700e2056c08487328e6f113480b42759ede1c0413a87371eb11da61b18647054d1d7e04882770f6a20cc3b2870b000a027a3a1c28f051a39c239bc07102f6070c0ad810903f20adc399cf070e1702440db870a84eb0adc7968eff036e09d22c3d0eb0f5d09d60488071038605ec0ad8031003e042408e81131d5a09d473b80ed051e010c2c3427580e205ec07f808b07da02446bf81ad031a1e4c3ca886d10b21fac3d9827704ea005c00381f705163c4c19b823d0b9e0f441e48f428e033e0c3808f011e623d4476e808f036e044416081f90e1709dc3da88330f2e0632380cf391eb207e404882b704ee1ec443687a500d60adc20590868d7b167481443df87be3efa0c9c08f03251aae2b785710e7519de2d184a88b0f45e413a454780760a3c8bd41938326151c13b456d8b12162c25b85588a8f45fc3ca446f90661f6220fc2c100d606dc1b990870f4a21b43eb440b9e720d0c77242ed837641da0c5c7db100d03268568080817f21f43c740819b8636e4040819d033e024c0c586bf0d6622e41aa82ed0e0e161c385839d017e23e420f80c9231e219c69480690376102c12d8ce91abe343c679804901da445a205c5871b45066e23a8454819302040c586bf0d6622e41aa82ed0e0e161c385839d11f2107c05f8705012e07040cd8109003e067c04986ab0e121af42378547242e115422b9015205a028c205856d0e0213bc0b281e51a52052c3c288590ede032433b80ed19e519de6d98db109aa2c5c59d465f811a03b41498045013d17f600c916f0f5102fe049819d033e22e403b8705198632cc8428caf19620adc03481bb008617f404f875f10fe1dac05f80c919b2119c80a8ce08bfb01dc145828f22a232fa1a6c097039a0d322c3c2690841151e69483431aed11be034806b1a4102060408261084110ee0e180e6884301dc66343aba27609da1c3c099201102060408d448147015480940819b72370c040854b01450bf6886824780d6091a17ac0ff00de43da0c8c76f019102fe22e913881471c2c35f86b30e0e0d4c0c840818102028c0e380bf04d20bf205fc3ab0145020603b80808147351403b808101461c0c04c82c70512009c8c59197050a0a2c17a808f036e09a4891910b017e0bf41a6c107068b11cc07342fd80ee338c38d8ce085eb028c8cb870911de1152164c01923d21d8205fc077197a336465c8caf05820114077911681471aec3598703014602fc8eb81b71bb235e46c88dd30c3217cc9068dd6817f02fc6a392150ad902fe90a9242814701dc04086b3017e1aec2f986bf01460d6c1648d811a623814895834315f90b2616480bf0d7e1acc051835b04d201dc3818cbd1966425c67142c9817e475c35f86b301460d6c6c88d971ae2348c1a187050d761acc6ca85f30f0e152c59f40bf8d7e1acc051835b017e351c6a68d3d1a3a0d0c38286b30d7a48546a584f51aa6136c2a28b30817f028c35f86b306b6485405f8db90d7a1acc90a84f511de) (ReplayFast.packedGroup 6 0x156230fc64d0c3d347e05484549a3b16f43154d1b886a154a68cc3d108b1345e3de880a9a2b1cac38c4d138776174a688c5c10b7e00da685c0930122187a684c6d51a0f1be4682c7df0715340e0f481d901cd3406172829699fb07f41414cf9812602446794cf590e62142679c5af0c4133be16891528fef01ac3fb9115211e4464007824699d702548624ce9a23a48b2673cce9036a339a674cce91d9a06f47864ce9837606dc0df8ece99cf06e40db8ef099cb449c3f84ce381e603ac0788e8499c30f9466aca8f00f90d160e381050689332e2e1862a971f01041f983e5151e01ea3eac57f0f6b12dc2a947b38c8e115a3afc687061d1cce0dd83430295198625b85790aa5086e31b8b8e817302e47ac41938ea201f205cc0b904363ce40c98cd501d63c1c33081a91d191c2e0e1839303e119866708ccb038642aa2b8c03f00f9102e2e587328757150c2c642778ce618e465a41939e0e086c79c8ce30f6a064c126c2cb228d064e10d80b91e72335467187b50faa09340d981c3038e3e0c15d81f90122102c7d381931dc9093608181f902ca07c40d485a30b3a1c2c7728755067e3e0c1268e8d059a1a243af828b061d093615d81f900d606dc1d582770f621ecc89890cb049a49042b886611fe11c2e088816b0e151ed615d81f907261ed23eac21b1e7242b47c181f900d606dc3ea47b58f6a3e0a0c9c11103251c2e3858fc899c742b46654ce19dca059c75c47d59f063e8c7cc845f07551aae165830e83271aac0c947b58faa1ed21efc36506690eae04882bd075502e67ac8f0707be33540758e8d035202e21ecc40b1f0502e61ef8cd5016602e479c8eb9021a00f41ec439987360e6438c43d983f201ac13b87b11a6a44c439c807f03de0f647cc4cdd81620c3a1efc3df1eb132fe18c833487bf086c85683de92bb16740f843df87be3c1a34bc03b07fa215403d45b583a2056a1efccd51e720f7c0db8697036e0aec0fc81a91d8600f42da807887bf3ce466a82bb03f20f7c4ae82768d2f1a5c74a495d8576024403587b112ba34d4898919100f246ec0f7803b07b63a7a1efcf3919aa32fc1ef4cd98c7218c21efc2bb03f2024403581a91d86043401e80790ea242ec408873107be07ba66ac21b04d238f2668c75d0141332e7c181f90e16043475c443b80e210ea34bc03b16611a3e34b868f0e31331e2d685d6998703ac01d80788f6b0e143da833f0eaa102a65fccbf0ea201e400280070e1532fe15e80bf20e632fc0098276997f06dc0c64cbd8c7e1c6265cc1d3182d32d633a86731967170c3184cb187420f8a332c66501cd086e7b7821b1eb132be43483d698c311ec2a34c1785b240aa5c7c5bd0c612dc631a86308437086c7834b3fa2021222598c85500f12c5e1eb864308a92bde19487c70fba0e22546c14d20661cf241ec79f01f220f23cfc6910d161c623b7c0d1019e0dfa3b2c139044600da3a1c4cb0261151e16c8674869704c416b873c855318c42de85cb047909d6078828f1051086e79c81f9055209d410d8e8c84eb03c415980910a8d086e1548f3904ea1d0c0d4816501f20714078807703f201ac159809106d23ae4086816702da3b946e08fa504363c8c0d6834b03e2163c2d185990b4a3e8c7d387190372118422788110f3e3e3a1a5c1c500b206b40488385072e1dbc38c828b0c8611343b288b9069e0d2c0ae833709ca22de100823c90eb01f484f87ae905b34d403e479f901220b23b2c15b1172190c2ef84508e8707e415981a91d721dac2dac75120e609da154c2a9116e38f413382b30e863a3443a8f2285530aa43b28e3c843707e403582b301220a3443f8049103a09cc3d8879f22621ce410f821b048a16d418986e107161f74253886b074a174a3b2cf3904ce1d9247cc03102b91d9607c8165009e022c2088765051a3c8a3b2c1f900d60acc04882730f6206a475c8f231f323e3c086804911f10aa61548765116d253e1d083e4916f03b47464765855238f40d488b71e7207e415982730f62439c05b876502f6061c75c8ee51f4a04340a684d71f311d9602780f501d2022c20b8fa2895f18ec15342a99e7212bc0fc806b056602444a78e17051e207413987b12162439c8988765048a0cfc15487551c4206d4088814d22ce0f8472c42a99c2e0aa470e494f929e099c0c0903703f20acc1528743103a09cc3d89131048a1b8430686131d1a263c4ca88752295253e746828f03f20acc13990b10eca3ae474682a98086027a152c2a90e2e0a92257c1a9095d23e61d08738895f12bc71e48f385b20dfa477c6390e3112be25788b7851a22da45cc031023a0cdc11e44af9e7207e403582b30122207413987b121621de43cf9131048a1b8475c810d095e22de1338f22895f012400c821b043e04c42da83270782174c2578a90910b177c1eb483b851e0acc048883b000e1dba440c63b055521fe048828d03ee1dba43ed1fd00f921d602281f704e642c43b2809e90db1f8c1c5486987660ec4363486783722042432c2d90701216e15a885981da0114149883a86b30d640ae485390a61e8a42bc05d028121563a98853a24e0282426c0ed056a01140fa8293048a1e8c893809e908744c43d7483d8e6e12a23eac27712ba1f521acc6ef06a509d679c8275067e210c7bb8f51057a20f21a8c3510d720d62421c8431eb1)) (q (ReplayFast.packedGroup 6 0x1bc70d400d8fea44548199119001a05323c9c58f0f2601bc71d84850f260fb406f80cd00e601bc71f8e2d09523a144998e44a18f1b0435a84f0a18b082c039806f04d5430e012801b1c060502499c5e50c0224ca860d1bd0f453f867ed8e851fc1429681d8d1503e11e5e3e3832e8f2712141f680df01ba033403980270f263aec75b8eab09520fcc33c8eb5087a3a1475c8ec108ca0e9c16185e50f2e185c30c82891d5d1e4e3c9818321811e4e24283ed0f26037c06690a51b923eac254868b0d2206ac38c50a592364292860c3ed1236150285ecf9b21470fcc7c848858052006c44247f78fee00441f5448587da246c03789391c7610047ce848520463ada242c93900de38ec2008f9d00e23b8c24283ed1236059c08590bd0ea21d4c3bf912721823a2c0cf8f05036a428c0a650c180de38ec01e80a0a17b01bc71d803d00e23b8c0b38078a1531b4438e50a7886a18aa852c5190a1a2502851c4d10a6d42862a78588a127191c05884589273120c849855f1271424e1f783f700de424c71c5097874e108a6f7c1b51bdd425606d80252005424e014801b07da18241eb479381be036c03787050b121e4a848c5ad0ba5423e10a85d8a11b036c066816503e14226037808d012638542228e3ca10b01bc0388e1f036a0684713501385860ad472286871c65246e80c891b07da01bc014801b210a38ec809907ca10b0fb4037802900360fdc1f79084a0ff41f471d4ce1a0fe236248dc6131235005e00b800719c1421e1e487bd0ea542168098e38a10701bc71c49538c1e254a83fc48311b541f61fb83fd1f1941ee3a890af07c5339667280a0a0eb00a400d85dd07ad41ce322871895ef0c4c57b4b8f87422e3a47ac8f51abd39960378e650bca397282cd1bf05dd413e3de83c6a08b059c773503b81b6033481cc36103e11a2e06f80cd0d1540ae06d80cd03e20d8406f879f095124ce2af8932a0530e24812c7e3111940863e3832a8eef1ddc03c50198c26406269ccd390669406e039807106320d5a80cc0290036183c30583d701be0334254806f1f3638fc7c883f31237246c2af891ca027182c1eb4e8581be033474247f7856a1fda419c2b5106520be4178246a0130e841f883e2a00f07d47fbc2c3048d20b6244882d1019365e02780f70115201622e8423078e466440047d985aa48d23cbc4250cc61f64402418d851e1e5c0c680050026365a3cbc797219642c43b18271000e027a6cbc2b31b2d05460da811102a13fc625c8fbf876e1b1a7c7c17502b93dde21687d49edf341437d44978a4e16a46d584969eb321c425385d29a831bbc36346a18786350426786a10d4a175c710832a9a83206c40f87f30f9a3502196c6a306593d461e18f438b5e174a6c3c1c51b0d3cc621a84569e5b1bbc2754d31a092204c698832a9e471c3c21784549a8b19342d78d450c353c7632585b30c353c4e1b3864701620aaa786c36d071532ce04d809919653c061ce82dd0cfd3bfe7cb8e4507e63e8276ece2d1e6a0fcc79b4ecf9e563ce430c8f409d9b204c4304d3b8b5e175447acd3b108123ae47581eb11e923ae2af88ea962f026c04a802f003a2c5c2294e79852639e2761c09b012e155a756c2bb102125662b7856912b13a561d3873e9d0b1a14254468b8d1612a2741c5291bfd39be04d809904360254017801d0c7239ba319c6310c6618d433a4e778a5e13ba738c51702564172707c63f1c1d39be22b845509320f5a72cc5d51c431fcc3e54e1d812a025c0d84e1781b2035404d80971c12162c2ab4e1385220a347414e119cde0a3c78e4e0f8136025424f84548dc71b8c82745ed8bda1b1a3e8c5af0ba90d1e36b83468e9b1f444444347868e1be43a6887a9a4b1b346924e0d83f21cc2705c4a908a9382604d80971c0b12dc2ac4e038d9a4162700c02b01aa056c47581e50abe23d26ffc6e7209537f6850814a9bf7081410386c69bef024415991669beb16642c54df380d607d43984df188d20e9c2f283ea9bdf04446bd4ded9a9248b26f4c09308ce20426f3c2c1037e44626f2c6170505377636c871e9bb7040c6ecc1c501cd375e22187189b9f071c0734dc39f260ff47d54dbf858e0a6c6dac1fd050135867b68f81038a35826d9c0530115220e441886e9b6317646d7c8390ded36ae03884ec9b5301846574da599ea18726d1c67f1b3f1d2443b4d9d9a0a3fea6cdc45f07ee33541f44d998a9a108a6cbc28f013e45dc1384d9590aa01f26c8c6190849363e3b180a09b1706d4088818c9b13461404f474380961d0a6c3c09905a2039a6c2c6390c59360e07880789b030ffc265807b0eee04c26bfc7350ea535f603c8753224e20a26bdc069245135e603080369ae703fc0c3808a9ae3171437686c69adf034c06886728b0f0acc175858704e109ce15981f7051a09ca6b6c09f21da0bba6b4c1c90236058a6b3c31906ca0cda6b2c6e92095358616583829abf16b42ea4d5b8bd235663f688369aaf16b46f34d53827a0cda6a8c22d0669353e39387189a9312dc2aa4cbd8c9a1c7a391c6c90e4632f26a3c6350e3135162e9881310a1350619686a30bad34ee3e683289a731b0c2f04d37886a1982699c871229d34c635185d29a5f0eec81f4d2d811a02446804d2b8e521c62694c31306da0d1a692c35d0e310ce618c83389a470d7419b4d21886a) (q (ReplayFast.packedGroup 6 0x1e1c3c9803d1b7a3cdc77181670956052c83e8f9b0b4612a434a8f6d01e21dac3a991270f3e02840d68e8a829700140388ee30f26059c01e89531f3603cc4968793000a01c47718167021600f425589531f3603cc1c685991f3e06f4230848506d21dfc0a5833f1ac201cc79b806f00ca009c16e82b5102202440468f571d1609ac14f87a8890b01c477180731e6e01941a88f8105820d0c44890e0871b1e4c002803d00e23b8c0b384ab12a63e6c27b80731e6e246c242897112b60e341b4834306a223621c6cf6d1f020e4c489838d1bd71f7c37d495b87da01cc03782dd110a09aa4a9c44b1d1625360758b3089571e4c00280711dc6059c6de806f0f0e048c1f68e071f3a0624815859d1b5612ac7cf494785ca0e3a499c3c309f63f522fac0dd019a18fc2fa47f7835a1c62255c4d5113d069604881f90e690326756875c800b037c06480cd07da24cc2548005034a12ac039807100de01942108cc51c3638ec7168e1f1c7211ac0de84db07423a1434a8eff1c6617941f587f90fee38540d7879e926700140d2806f1c7638e41f78e3e8fef023415a80ed0ee5032600281a5019201bc71d8e3907de168c71f40779b3e19f2002c0c90fee168c3fb800500ee03241f68eb71b7a060c81547f78fee0ff40028f9a925b1d4403c468b8b461a2a3fbc005034a3e323a2c8770df500160d280c907ee00142d190bc800b00141fb83f3034a059403b83ed217a36ec815400587ee0fcc255846b034a03241f680df019a01cc03780650e8a06f426d90bd1e6a168c2548e850d2a3bfc7b585e501e21fdc002474580e23b82246c7450919225e0fa82448f1f19442f345a18ca20db46ee41a587da3d1406484ab01be03340378421112e10f42d08eb70b4612a43c781a50f3d1e3e7cc85631e0a155c2a6892d0abe255a2d0c89707da10f4224806f08423d1406484ab0ac601c44998e1b1c3e38f426d894d0b421c643c781a50a56389c2ab854d128d253603780df019a12a44428695218a38aa499c933112e0fb4014801b087a0f5c224806f08423d1406484ab0ac601c44a985a1129a1c641ee84db034a3b9476585570a9a17ec4ad495381be0334764494d887a11247a285a10e321e3c0d2852b0aae24ac2ae89469267225c1f6844b019212ac06f80cd00e601c40328ea51d56399c0de803b01d6221475490c322be3ac244bc06f084203241f68933112e3aea499c93307da01bc21080c907ee225c70d493380de108406483ed1d6e225e0c1878f0b4a1bfc2a0468f87f20fc471c43338daa1be2064c0c91d89001607882b5102235ec3a8800500f1032649984ab0ac636ac1f680df019a01c406484a91d0a0ccc1fc8ee309aa1a3a199c5631b5601cc0388f9d1dd23cf47d984db0bca18044a640c9926601dc06484ab0ac636ac039807100de01944a98ebd1f3a3ba479e8f7308d60fcc6f581bd09b60ad40788f93112e2044135875d0bbe06b41998e9110530a2c41449538956158c6d580dd01b601cc03883f91eda3b8c79b80f1037a05ac26a82b520ee486c44f833f1f0207b41bc49338956158c6d5806f1266108471d8e41198a134c1f88e3908921a3c0d590168d1f0fb406f80cd0952252433c851912a62552064c06f0192386c0648eb707f23af2064c1ab01920fb406f80cd00de3b147eb8e3b1c8233141f8868f1c723b1c2544fd79d8a03241f680df019a1a542548deb1f3a36f41ff8ec71f1937ae76283ed07e60fe46f58f931d8f112480b4ec5a1a6381e7eb83f91bf30fdc7d545f58c8e0c3a255cec5095617d47638df90356381a199c01b004e0ccc11e4fdf842a0cbc71085d89c0f0fb41f983f91bd643547ef8e069bd73d146f54fdf87f20fcc03b8719089216747ef4e0787f20fcc1fb807707da381c7ed90750e3137e62fa8ec71bf23f5e7ce8e6588023e6a6fcc4ab1d8a17d4763859d21aa01dc7f58df907fe10047eb8e651fcd435686a83f707f2167c2d38ff2a1ab3e747cf84010b363e6a763c5f51d8e434a441c883229d434e0378e3b1c820fd471f4ec78956167476350d18f3a1f02867c6410e31430e15a81f5052620d404f83db0ec244c41234fe1999e0fc46664fdd8dae441c8284f458052006c36583d69d8f01bc7214e658356112438c45f58bea01bc721859909551e3e83a90c28193037c0378029245e03243c7479380de38ea34ec8830de917d625585f507e60ff42d185991fcd17d62558ec50b3201dc1f6802900363e7c1fb85a50d3a060c2fa83d68d3b168c7ee45f58c86430a255c4ab1236434476244aba1a61e4c48d897107da037c066807300de24bc2898f451c5e12ac72a83ef078639842fa8964895701cc3c9891b12e224bc289806f1e8a38bc0388e2321a60eec37d887110de206480084cf09561a7426c894909e21bbc76387208beb12a474285f51cca25a27a2c793123625c4497851321a60fb41fb8f450052006c1eb80df019a01cc30484a912da3d2c37d88770bf61d244b485e50cf93d161f983f707da037c06680731fb63d147f090cf0951434e3c98ec5123625c449785131f3a43461f690229d9318242544ec59d6e24cc3c983ed1d8a3b2406f80cd00e612a47428ec11d56433e2f2860112d13b261fb8eba9d8f0d0c46c4ec592660fe41fb8ec51d92168c7634ec58b3a166476250cd8dea4326353886e9267) (ReplayFast.packedGroup 6 0xaba6edc2d30ce5367e286850f158d20b6079882c831b0adc0c64d9b8a3a3dba3b2c2330ec922e608988b8888711ac221478f8db21e3a402c3a31009360e7098e109afb01ac6f34d6181e6366a41dc0ed107503f607980fc885303c421448918daa224207bc09501ed1c2e081870a834b01ac0d24d5581de02826a9c2cb1bb535360e38df48d2f03bc34b4d4b857a09c2415c03b10551dae22e876a8d2707343494d3f86ca354a69ec1c31f1d1f660e787d8983f0db43e746bb811e024c6a68d4b012234fc8c78d3d1bc2355435d86b3183d00a638180dd00e200a438280df245a01cc89780809a3b18dc68e4d5b8e4a3a0a68bc13d1acd1e8616787a099c3016411e40178bca005a66ec47b05a6039a60fc5e50be623ea60bc2150531231e43986f69187231c2ae88c292b714bc2764953803e00cc1eb493999ea1be2496c6811b3e1bea48dc0f1002d20be362835687cf0e841f3467188f20b4c3148670802f005c417489189fa12b427048858ca2193460f474f80761d3a07bc06f01ee305a41ec17f082a365a3fec1f5058209123c9c5c7006d02f636880bc8ed70e8c211474f81d635f2349c47721411a3e31c85c9086618aa346c3670e52433a337c03d1b0519b633680e50cdd1a2e2d68d5f0ca2356a331c79d0f4517d61fd804701de117c1d085f520121fc488a87bd101a0f1c28884888beb0fec02380ef09fe14141e38d17091112ae27f85050a16311a221c08f00da134c0dc912120110e3602a841101150b2636985ad1eb21bda0f7d0c90ded052e2f28ff681931abc35484f4818b155491640bd8e9e1c72032c271216237da002c00500de02f403280c502ce05a472040c580ca052c038806f1c3e0fe47744065800a02f40b2806f0842052c1f6807100ca387c69383f709564112032c005017a059c032806f198a02f40b2842102960fb484183ef095638fa032c1ef00de02f40028167198a0594210814b07da01cc2558e3f08be0e34062908d0b4a166472181bd2112019438c85f504d50196039806f1c5a03740328027035a0d9c70a828101de02840648e30818b01cc03780bd000a059c71683ed0842059466284ab1c7e0e3471581f503de07ac05e800502ce4224085814b00de0194062844f0886385471e80ef01420e9c16440c5817a0594002903b00de059c6628421018912ae06f80db019a1a2c2d190a509510e361f68884818b3454039806f017a00140b38e2d198a0594210807120761c641cb80c483df01cc03780bd000a059c7168cc502ca108406d80cd00e2010c0258e151c7206b4225844f0e3238fc2d281f1072e1cac062c3511c6e0d0c67040bd82960014038806f017a387c08580c51c7e0fbc22f8e39095606f426d86631c6607bc346806f017a0fb400280711c3e042c0628e3f0296117c1f78e39095606f426d86631c660e343c0912700e638b4662842101ba03340329075110a38ac0fa8735074e38f422283991c2a03bc04f8d7b0516404c187468d817a01bc0a580c51c7e0fbc8448e388cc701bc0388e1f00e638b415a80f5211235ea255c0bd00de052c0628e3f1d8a01cc0388e430b3224e448d8971095623641a88369110512ae48d897100de01c470f80731c5a0d0c441438d817a01bc0a580c51c7e3b1400280711c3e042c0398e2d0e660a7c72185991272246c441897083df01241328e2a818b052c03780c5017a0fb43478e410b463a1477f846d01be033425486951c6601cc7169013000a38e40258cc5084201940f78e15011a03b43cf9085223d07be06f81ad10790316002806f00e202f470f810b198a10840a583ed01be03342258e15008610f471e8465074e0314254838d0f0207bc0da8e2703421e7a1c6c08d00e601bc71680dd00ca009c8de91270e6a069421281f51c62185c715828305160a6c04f80ed1c6507be05e806f000a01c470f83ed0296031423f810b029a134426b84ab1c81031605e814b000a048c038806f0b46167472081891b56390c269889e817b02f407880eb02960fdc1f980c51ee23dac2258e80818b02f4075814b07e60fe41f680df019a031434a84a903de112c2d18f9283df168c74840c5817a03ac0a583f700de10846e28e8f018a1a3434987f6818b052c1fb90bd017a03ac7478dc500de108406e80cd089e0e6466e40bd800a00f403c875303de02f4062800502960fdc893803d088a028474740c5800a052c1fb80711dce042c0398f3b0ea200f41f68fa301260e9c6f988851e4902f60f78753224e1d443fe8005007a052c1fc83ed01be0374066807300e2009c22580bd1da23ba473485a309523a1421e86790d2a3bac04f8ee51db611b42f282b90cc61864145861705063b6205ec3ed1e8a1d443bf8005007a052c1fc806f0842037c066810b071a168c254843d0f3e1dac0a6814f017a03140da879303423c1a3c9c7510fca42bc3a9807300ca0e9c21183eb0e6a150c12090951df91dae0a583f707da1344255d0190a6d12167da8fa70c323d7a1c6c06f0842052c002812307da01c40c4902b0b3a36ac7d884db113d0a7e0de84db029907be0a583f707e60fe47c98f910b46052c1f980731e6a0fdc7c8875921ba1d443fe90bb07da037c06e80cd00de009c2548e850cf21a5477f8f6b08da179415c82ef03de198c1458de51ea9052e00283ed01be0334039807100de)))) (q (q (ReplayFast.packedGroup 6 0x107431051f7849e0d5a8fac5af0c3547ce0a48ee8a3e30b948f44a878aba2a1a570c55d15c147be8eb833487130db41c451eb8da21bd48d7887aa3d319346d19052a3cf00740a08e1c9d8b192c7624fb5894e3ed28f2c2e50e3d478623b8ce8a3bf128424980e6a3bb1bac36387938b8a1e4a8edc87321e91a76368869c8e8b1d142ea50fd8e5643f2612c5030a1e30928ecc5030a1e29ba8ebc223046600da8eac20b2079419e3779066a3a718fc22c4d71897235c28e8c65918a9473e648855f189d45f68be8488a39b03d42c351cb8fca1d723a2c7f30e894726119833aa1f743ec37d406585660192866c6d72199471637a90fb90721f423ebc51709fa281a2bbc36d0c9a43ea0c8c1910fae15da350c12b0d412a16542855d14e5470e12e8356a3830c4c8dcc12b065546d684d87d0a367082c19a51b18fba251a8d7c7e3128d46b62b3856918c546ae2ad855f14e128162b385691409310e2d7861c853308546218298a35304ec05681b0982b30542ae8c00a2e7157c8b94c358abe30d28b6c55f22d934ee10a8d3a875b0eb4340515f8abe457a844c4a71e8530d62ad8c348a0b1244844405780ae0502280c50117f614144f25195a32a302c27f89e89e8b1b547a251a581a6162a8d1c51b180d1f863a487e08b0b11ec2c251a189721b1a8cfc64d227d465e20e83bb08a1465627d8515140d1406280851b13e9464e02d81b0a31f1934822518d85ca19fa42ec7ed10b9462e32686dd0e39462632682e5227d461e136861ca30b21dc3ff85e8a30307dc39c87b104e145fe09589f2a2f7193433e4d9f9b3e459288dc50f0a26145c4f44da59b4a1bda59ec55d0abe2cf261ed11b1879381e32180ad1c0d45e63218023015a0f5486751758b66196430e51738ab62ff26cfc5110a2a306a5e0cb4b0a1a2c7a572cbc1179d2b065608ac715ca143456a4ac19582367c28c8abe95832b042898acc978314645e05171964a144c58c516f8abe15745f45165943e27cc2868a02a2c711dc2c54e0b812a026c06580d91c15445e8b2911722bf156c5654f458b66192c8884df5a2c637d47a2915ea2db156c61d516ba2c637d48a98a03095630c28b1d16d22d6458a8b6cc27188e141c5ff516b89fa144c605516997fe15746095165a22e2b32176cee91e7a39047b98ebd1f0e0b041a1816701e20bb28b1cc1b09f631b28b0c31303dd457e6188501180d456e0ae8350a2b3170411285e0a2ab16cc325861c95af15a42b38ad6a2a71474281851913cd454606580d503e1452e8a5850b0a3e302a8a5c9e90a0e281a8a4c6d70daa2c228a3c1b101f207c2867d0cf08ad450e1638282a0bb1b4482e50f58c9a42a203bc07720a540a637690f48e3f40a438f51418ade42a289fcda3229d44ee328867c9edf41141b69028990315bc38e4c439ede1eea61ccc430abe156c61c4c439902310a89cc3dd0f1d44de10a90ff8da243fa57bc2e5042a2bda87fd0ff229d44ce0ad84f498bb159c62e45c78dda171c363512f8ade159c63642558d821adc12a85f298cf15bc633512b90721bd2894c1a908b140961b690c50b220e2c81287ce96472c8c2ad8b24a24b192416e8698a14336bc7a14bcda1422f3261ecc3d0ab6311a891c12b1dc932062ae855f1901448603083d6a23f2144876511d8cb21b6438e50cd8626433288dc55f0aba321288bc55d0abe2b7a350c5150d4144461ee850722221be2889c7ed10dd444643b87ff0bcd443e10a85ad1cb339647df510b8b5a1b4c802510586261b8435351038a1e2b8a880c5b30cb23b1287fc8710f8e0ca43519004a1fb0c2c1ce4e219c420cba87dd029208943de3768356a1c7438c7fd4e778dde055473b430d893e16a2060c30d018143d61298352a1e71b4c37b50f1842a3efe1898328876b0ed47df50ef842a0cba876c5b30cb2186a467c005119d0ede1db85cc911b11c423c869890db21b444650eb86da2c8a872c0051239438e1899164a1bf0b6434c50db88e212a286cc6e50be5435e195831315f5435637585f298470d7c61150d38df621c43e3832b06262bfa772cee50df1433e916847108b14326071838098bb15a462e490b800a242a862c36d1b39430e018803305120394916501981c2038c80c50bd83960dfa852c03300460502850c55b179d42561e89092a113127407350858d921c9438c5083897200da83bc2dd071d41d68c686f4a0930c0c15750458dba0db438f503b83aa039a7aac49f0e523d520f7c5b30da607ba815c80f107d40661448035245924e636989391e39404e7d3887390e622227fbc6c10d6a13aa7f5c65120dd3f9e08284a8918f459437d48518da2231c4284fd7909e3ed642f867c9f4f1b64328871c9f1f315c3288c509edf41241974c218c9a19646104c958c9a196464a4f5f8c9a19646294f598ace15a46124de78a22379a7aac3030d313d16281851917f537ae6f5838e9dcb1e5c4384ed989761b1a634c56f18d13b2e3ef86f69b87370c7204ec982562732013c02701ba0a226a7c6c91a9d3b1e07081f09d8b0f742f34ead8c9a02f2611c2ff055d22164428c229d0b19348374e2b80c21162439c873229d3856351832a9c2719446ee4e118382039a703c3d508b137de1e18db0859f33d430f420384060b3c1444df58a1a143c27c8c109bcf143427c89e69bcb140c4fa4de18602) (ReplayFast.packedGroup 6 0xda442f8f00a4eb19f476685d2a4cb0df4932913ea4e732f4932c36924c949c632885d3106e40043f68e130bd249be1b4823f06a549a63ff888aa3c70d7465f51b986ba439611a8cbe887310e42a9509b9c26426c6af48078b5e1fcc40392690ba93f5e7eb861aa0db0184743491b856a246a3a6c6dd0e9a1f3a1a2c34509d53c7e03391e29bb7063c78f807a9b0306f426a923a92e311ac804428588ca0e9c1f14207850a0a04103862a92db00f46c04391872e0e4438c496987420fc426583c692cb18a46ed495b9e7a0d0c7c3495781e201f2497c92f0ca525264379001183d090e12185e8925f157c487491d9f1617947c0484788da07d442344dd895a1372489c649017923662f280bc9193239c450c55f0ca701c487289710ca62524937896924e225b448988c912ae1bbc46c83130ca2453c002887310e224742b187c712b622848dc892e9227244c35c89130d8a43944b8927112da49bc4b486d30dee21bc8008653129201c493a4913a4e6244c872897124de25a436986f710e2129c836903d12ca082c6af5273a1ca25c4938896d24de25a436986f710de4004329894924e6168446c4957a1ca25c4938896d24de25a436986f710de4004329894900e224bc4ab927589ea158c7d349578ca6252425b8956a4e71bbc80d49578aba255a938c0050c222472329c65312d249be0028607123937ce0398f3709b63cfa329cdf321ca25c436a807300de09ac16e90e512e201cc03780050dee247443888770c221834253874912da25946af867f05921a04329804d105a49b671685e51c7537ce87289710daa082c00286f7123a21c430684a71abe25920c9c03f1be6064a935c45f1059439630990e4a4d3310c105826d054d499e376901aa4cb0b741ce47fd81ea01922fec1f50bfa1ff2345c6d90d151ece05887b2978b0d945e240f783a603da798c6391e6134f60898d3ca4af1ba43929256a1c301a4870475f859a1d7a006c0690019498e2f28df1221a092a423c5e5108e052a930c3fd008201ea6f7c08f1bdd0c1618282f901cd497e028808a9aa30d8c6a8525d9b921c6292cc3630e31495e29a904aa4ab0c7419b5253820a22ea807c647201d493e75e8e4102ce3ba291ec0e101c619ca42dcf731e4e3a4442d8f3ca43f025404d8456a2e7025c04d8558a2d345cc8b451a189b63e72897c4670a9a425a7a9cd9f243d0636076818c8b831704112824f063e08227a7c6c30d6a0d527a6c5c1044a093c1044f1fa16e1d4a58cc1d306fd1f562a985590faa07340734ae596322b9278cc0d11d8d3c5e0e090029a93017c0a04c85832e04dc0d84c65a25e3194642478589720ee211dc6ef234108ae11d822a8ef715e46a440bb8f0a02ec3bd4ed98dd63b6278ac76f03e139e67a68e791e2939ee7ae8f73051e3a426c1cd831e9e39ec1498f169d0f026c91e4e7f8e0a493a739ce731ea63a1c1488f1e9ce739cc14682931cfd39ce739828f1e3149461b68a40a49f367c6a0524d9c0a155c925c4730b15492609e81f0a41f065c9074d41896e3502923c2c7059a18b2922c2c705011e0e7938e9105263dca0e4c1c902b902ee84c80bb051e1e0a921c0471aa949060fe8286a47f072408d815a8397072c801523d875e00da913d22716e6144c5c152278a1e489a91dc10b02990c1e18382aea473143c4e0523785a20a2291ad22f010145c61ab8353039e0572279c5bd09e52c668b8851916311d1e3a3832884570d941155163a2c61562919c6dd1a5148c626d8deea45b13dc2768df4a457345c18c8358a45310c4228435986b20d4258fc1950aa92c6658a8b190a1e2c7a115c22b234648a290dd21b16d548a609c8336a2a700f403d514ba2a6452a913c51916d948961ab9223823e1b1a910cf731e4e0a347ae521f8dde3b6290ec139006d4846535850f14d1468e18d831d006d367e18f8d9ea2cb01cc06e92109eb329b4544850d14f913a627484e50d8d13ce279862c9b3f0c8401b456d834615b24f4c9e913ca14745ff49e98a2e143c4f44c658ad23192503cf59140d311e6cf91652346311a07ecfab1f4a3cf47c38f9d1c823ecc78582c30bca06dc07e49f3832e15624f1c9f313c5379e37784bb06421b1a619c56310e52fd60588454979339043a78e90978b04f419e4bc18d8a0d4a572cbc1165d284e5098bc917b214345fa4a1395ca144c2878bc4940f309c2b78c32940b2814509856f140d14066f38500a4370db45815219832a156290bc6e92425045e08b81190d8d485606980e303e1484e1908352a077071c2c5468783c240ea279c5bd0c7618c423c836704620a9c34384f2a42301c406d837f06a1483e25f855489e70d9c15385fb09e521ce43990a8a41b0db483749e393c62f624f9c9f309fa27cc28b89d6a41707948ffd1ff09fa145c5064c118a1628024f9cbcb0a16275227dc9f309f6145427f8c1097cf316c51784ff18f5278e5f384ff13c547868f08454a4130db41be5089a112221a903c99d0a3e2afa902c6d12407131c8504987a406144c28b8986a40729a428f8988a403144c28f89f4a3cf00ac8f3498ba40213f428b898aa40329bc2858988a3ff30b428589fea3fb10fc38c49f39862280c2848c0689f727cc27d8a10950729f454184ff132916d627885b509d52c4658889e102922f8a310c26d0c4147ee3928d648c43)) (q (ReplayFast.packedGroup 6 0xabc013912c931744ac7a1494388b211541dd841d1a8924fe3828b9c8437026404d821a92771b2c35686a90d92185412f85f2926f1b243668aed1ffa316a47ec0ff1b6523d66af85e9041608fc135486b885e18aa423c5f30c29209e41c8d5e904b11e42a9474d8a9e409a3a0c0f301e236b20a7c10b029d07ee0fa81fb065115f60fa82488a431b5c8838fbe8a371a8c19440078992001a275c07f064f2a3c1424007800e13dc36486cd064e26745648ad50a3e2afc308860715a6148456843278e9a0c9c00386cb0e2a1b2438984eb13f6280c28c89e50c0e27f489b910b0afa2622275c6c9064e163c3a684f70e82001c96286a90e2a1c34357816902da146c28e8c071862349c662841104c2021c133928b1b7a13ac6dd8d751aba0e741d08847197237423a6c3270b1e001c36586c90e260b743a688250a3614746038c4f18b6181c62a85ad104e2a2417f8bd9071e0eb43ee847f094e174c0589062904f08546af84a710be16543404825800e0c9c36586c913f6280c28c89e50c0e27f416e913721e6262443d82ff0fc60e3c4ea474d8d961b24181874d13f6280c89b89888e9b1b2428d851d0c22301a193c4f70e820c9c5c14741a58624aa193c007064e2704003812302d205b43a08d9719891d0638a81b10e9a0cfc3a0474d998a33c4134826704c236846ae884d1ae91d0691f8d268afb082c47e4327800e13dc3648611064e27d45018a010c0e27f4290c74d229d0c9e19385210c0e30aa290c0070d9230c43658c29226e262c879887b0fc6148416e82ff071e278a290c6cb18521b24618910b0416001c89b898b0e2a1c4c47e43a989de07a424b43278c0e05a430883ed0afa0c9c368914f10de1f241d48b291a522a421d4d14f10de400436583a9189a2c9c2d081eb17a10ea68a78127024a13dc2d6874d126e24ec47a4327824e049436586c91286313c62d852118aa2cbc49f8825064e1cc410882410d150c9e2d686d90ca20c9c2e988370fda44141d485e68afb18443648607024e04941f686cb0d521ac42be8943189e316c2908c55127e209c36c87410e6a49c4193c5ad0db20e841d2878f108a129c43583271abd1d0636486cb189e0c54968457d89ee181c30886cb0d521abc8a7886f200215f46248741189915f627b92c50c22181c89b857d170d2a460f58bd291eb453c43884a710de1b442e99005064e084435383a5208115f68a7874d14f6453c43790010d5a1aa438986af09d6158c2be8873223a192462b862d04f6340a3a6c86f20021aa435787419f4e158c27545d19522174a24bc70d092e039a2c8c21511e9001e00385910106174436583d7075e0e7c3a686c90c2a099c13082690bc635746ba8da11b7a37040fa82b508ca091c88683ea8ba34b346dd80070b221d340b286cb0d621b2436684cb17f6301c55f8c0121fe08442e883270c2a098413485e31aea419c6d08b15056a1b5c12386f70f461e9c43887c510d6148c2ad810f074a1d0266bc1f507d30ad412342fd83ca37d2003ccc50e9a1644003816505fa1b2c3648dbb0c2a178c6de83f91ac201fc6e28751087a4b3a17eccc50e9a164400381650d961b241ff807f0ea2185485785e307ce36f2003c6cb0d92001c01e8043009601246668cad196e1854222825d04ca178c2258ccf19a632ec6608cd708ca0ad41fa82fd07d14b4610888f48b2302241f6816509ee048c0f285911b7a331401e807f0ea242bc1428dc125a21104969841a99cb03bc6728284a5a31c5496852d584ae09aa969c75102460fb438a92cf088a4b4634981b0a59f42bc1428dc098f706ec91d45918b2213dc35486af09d5164626481e50e9a1b2463d92cf1862181c61590f310de40042c88fa6a59f1324613526181e64982938c5ad24e14b366dd83f11b791d360f284f70d521b2435786111bea1d3427852cb886216223a6c6c90e9a078c509474d8d5e1b246fa86a909ee13ac2b1815515ca050c1c286c914261b3456083130e9913be35486af038e070c27744978afa125a620cc410a3a27f2964c50f0a2e286a963c50f0a2e28723a6c36d0e994b1609187151c394b0e35486af00e213c256ecadd02562842504c51714113ff60958a2e95d728ac0958aea92d3012c4b44c7b8d923ff463d51b5a36a32f2960c5c30c5936962d9864b1b49201e16e8806a57f045c01b52bd86ca32fa7a9cf53006d4aee22787f6a57300ec78f52b78e0a1c6295acf510a2644aa959c64d0c394a8e23d92a2a5631e8c893865ea55f127c22852ad81320b4c9294c7798ee28ac27f8c54a55710c41dc4bc18d6e2f0200bc46d002d4aa6075807ca54f0b4c14452a58d4a1382951c2d90ce50536088814ca54337ec140529f851e0acc175529d9bf61ea294dc3a708ca0f9294cc03b00f54a5e08f8162a52b10742a9529383a205822c3c1f7051a161a41dc6191075420604882b3051a4202948c2b305e51fa63f48766a51f0d9c31d9084a51b184c6cb528b81fe070c0f851478386451a0e4c11b03914a260288140a50f03fc0f8528582c2057c067801f01154a0e034806b06914a066cb826aa4ff044c0af527d839e0582810c12b20414166078905900f949ee22e848aa4f3018411e498da4f226342878988951329f45448511132949e628e851714e52a0e4c58a82a4ef1c0c31c8d4e9e0319446af909b094e) (q (ReplayFast.packedGroup 6 0x1f7e1c587df229d4a3e377928e999719ac665528f89e24bb416a882ea517088411780369ed33e147b4867b1f15316e64e851118b549c664b911d1935498e20390c6a4631ae435886bf0d8a441a900c6d92401489637592f8a2370b049384d1981da4a7a4aec1c712b906de3218d18831b06dc0c6509788ca425a344c1070d11443622f910ca223070c88d50b583864b3205dd0b50175439e31f92aea05f1c0c9474fd581d64a627e9c03b25513e960bd928a92cb11e44b24d8182d236024b8c4d312e10c1e32083069cb71054979493f8e0624fa729c46b24611f5625b87d49ca30c849124d6d8daa44426a0c2c324c522e600f88b898271c146a0430786be0c1a27dc50909f5171e18f85c6981330242b48c12829b06d40a64013a1ce44c4009873287cb07d40a587ab0ff21794236894f1f26394c7488d6d07da0f941d38e509ca707d40a590bb0ea201149628e41256209a47b94d6d83ea052c3d587f90bca253c7c98d6d1ca311147d24d6d83ea052c3d587f90bca39443d1806d074e47e47208d6d1b2d39460fa814b0f561fe42f2808d01263a447d284411f56253c2228f929adb40dc0bd8ebd1dd20124085873499fb153c817462985a618a467e4cab81da35b2424c2c3109120be35b882e988f32ac62383f907ea0fc47294cab995639441ff83fb1cb539467e984011ca132ae6558fd4a0ff41fc7cd53298c8612641e88450861b1ca4186530f8e4e4c3a993c4170822424a992c2e30caa19fa991c2dd08fe1a02990c1a708a94bbe0a492eea63f1924439531d82ba495c0b1531b893211426d1cda30ded4ba61298350828f051c0a2873ea0e71b2c8394129825220b28f9c50b23e549d62d685e699574ba47f2486385ca19444318fa699530f5c02d8454994f329c65486591955329e3268651194d49a63218431079e115a344c4750d11212623685e5109148062d986590bd146563ea843701ce3ed62c08b1e984f16b47d392690f1d2ffe3268fb51e852fee318862b13f30b4c33a49e78ca249d2284c50913cb141c90045098a12142c28b8bfa8a13279427e89e68a0314048ca8bff13f21424613513d812244f298cc10303e14c5e27881130b69362695480eb1b11384e7108d5e90db21b4709531584d64c4e16a8256a62307ac29c530f86ba0cd435c904aa27f194489f52c38c6e4b0a47ac5ad110e2224253881511e91fa622f848a878f011c1e387e90141146e10a84a70f8e146c2ea530da5b61b046904b7188162dc2985cb8d0abe2eaa949cc5b0abe32726c8c4e7252511a62348d90a613017c85283d6a60f02741478e78a60b04fc09c8792a607017c657518b80b632ba844d08923154c063268c42826b132c09a496d821a25b297fc2c1220933561f98cd49b33119c6cc507ba58a117c83d4cd599aa0a12548c0931521420e08c9082a5fb1ca46a352fb8d9a468c91a86c6a5f314bc2784913922617ca853c639214d4bde89585d8a5eb00d4140828705a61a3a979c1851a510cb625387c7065a1752978c63f1a554126320822f2091351e3818d468ccb199c332505586ba478c02e9054a5df1bec0b7874b10f149663239258a5930d8c1168cbe92030d7418c91e312020e72636c4ab18da145c28e8c2698834b246204dcf813611dc6e74c838e1e1c5c1ce4c6d8956320c636524f89321162641c4ab0a2230c263fcee71d76059c71f4c5f98be15a463f4a11a35a320a3ebc7d7143e280c27c8a109bcb493c6f28ea502da387a6f2c16b02d2386a3ebcde50fae27e26f2c50f1bc94bb635b86c506a94bae15c8858a5d3311c1fe8e5ca5cf43f430a52758b5a49d2380c701065149663669258a5cb192c33e5145a28a0dfa971c6450bc14b861dd841d0f654b7e2d790cca5bb074c2c552db886a33625fac64717e9432e36186b506a5376616c8dd89a2b0d8468a49a7934e0db44de479982160d0c2fe476388c203bc2a6818f0f32432c0c587630846002405052d986ba41526c8c3a31b214b5e336867508f218c2969c42f24454b46281850f17954b3e02083fd1ca94b360be815ca58b0fdc72a494f88be0fbc4a752c38b7a178233bc1050d0a11d433b48bb820e22ea3a6c4770e9949c61a18244a4a30e9c21252238c72332a8cec0411059095618f82550b8d466e23182c5223122ee16688baa23705f489a400d801a0f8a886c3ef19611a2634484a8a20f37ec1444677882619da882c0f31e3d4386081843aa1b311741d18424823b0474911509f848a427c8dd506382fa466a6bcc8691af13f6e0e8815c8027004c1224e5581e601f26c9c0f505860fdc00b481d851a20722f7cd9309e905460a8919d1b1517b62f785ec988f311c72a83f71fb5311e1f783f31cc127a662389e92236147c28c89f8987f145c28e8c3ea0832d8c1b68afa95fb2d941b68afca04f49445284a89931a2a227fec1c302b90af604882bc9d2b0ebc1eb4e0b9af6003400a83e29b5b170c86c4d6186da2be26a2c5891c2e039a694c10124bd32d626583f113c9313e1b68af09803008401a83d697b304f470e4935914e145c49a49319146145c4984aed81ea161a15ec2bd21c12b5665a862e957f059c759495192a215a44b54a9188ca3a52547c6431c160f4490f49638e5634924a2c9630aba2512319c0d901ae026c04c8632864700d4019832293eb08b45e24027855a) (ReplayFast.packedGroup 6 0x940a08c7f1bca149c2c784f707da1b5c7fd887110de1f1c41091c1118a12b40a484df1dc6387c752846b025103760148165000a0fb444980db00e601c40378025003603744608141112a379484691350a4e31fc4958fff10e221ec3e387e307160da41a888d320a205241b581271dc6387c768845f25fd037e45e88c506a23ffc1b48d0481bb1b744a040cd92b63ba2014c1650dba036c06681f106f2067406e8941005225543bd855d12c100a636e80dd1282036c066816506f206a40f883650d9a224c014807300e2037c0a488df06a2499c1b4897b10da4bc44bf40df89fe036c0b280cd03e2163c00283ed00e201bc7718e1f1dd239a489a803b24d63b9a06ec0fd01be0cfc06d889301ba0e04472814911d903f606f86d71126036c066816503e200142938dab0ac6252437b40df81b603340b28379033a07c41b286cd000a00a406f80dd00e601bc31485271b5625742cf841b0e324bc431c8dd70ce60dfc8b280fd0a2e234a314c0db019a05941bc81a9024607c41b286cd000a1b74449807300e218a41a8901b06d21b3c68385170a1624aa314c0291ca6235c469857b0df212b4438887b10321f8c26783bb091e4bc4457894711b50de66b388cd1126036c06e837900de23941b6862891cb01c41b68ede919f07944504005800a239236ed1650db917462d684ad0dbe0f0c2e846dd8c1e182c4678613112601bc36e80051252247c48b904511161d2433f82dd0c0a23d4491491780e61924328864d124636b449248cf8c26233a48ac6e5209524462d683dd0ba635643c7490f8b5a4612485d0a70d82346a449c92f122e242c44989110a4e3aca449c90f122e3ae448c86d10df221bc800890b1f8a242c48a890f122e3ae448c88931ea615cc2ba8679000a037c06e807300e201bc2f186511fd619d472f84db1dae3894206841305823bcc77d8ef89cbf0014039806f1e92397c160840d08263f647f48efb8082441248ac90f122e19e406f80dd00e2438448a85e30ca219d47f684db1df5245648a860712153bbe6088eeea1c3243c48b8eb912321b4437c886f2002242c7e2cfa71ea5243e4878eb91231243e48b84f71d66244427e890e9ea7181c48a4eb98c26242a759c90b00e236ac86385631d66184c48c4eb39d4e404c48a4ea780e64c7c86a49179d4e245a757c3bb099d3a9e308890a9cdb017c8c94e538daa1b5c46b418980de01c40c44e1184ba211a706c62b0c620b4c950438381ca0e0a0b9d07501e205ca705c1bf0321193e32784810cf929fe8ec8a7f09fa29ca6f4c033004a359c3b28cbe96771c5c22c4adf812e384256bcad716762b7a6d2cda51d1e03d47404da581da03bc7b84011851a39b2006ce0b0022003266ec0d506fd0af608582bc98db08ec7a947d798da1f5a665c08f1ca5304660884db09aa3f0a608cfc509ae3f3a1e5c4cb00960f2a55fc7050d8e246e25f84bd006d219e7d9867b1ee5123e323924e88c7118c33d848e857b06ec15e482d838e16a2406c5bd1017332c5fd461d8dee21c44278da3051a1872404c6d30c9643cc401910b1b4621dc2c3874901ea19f2401c6d31b4918a655f8e368ad701f47e9803d1ccd159664a8c98853713f46084121897e0482141c09919b900060008ebe8007023c43340019d76118403583ed1d6e0a6c70d80f30002000c75882b51b26246c76085e3081a3ad41d08041259e41ec41687510eb634d42b58de90fd64b1475c848b1d5e19e4338400381e6118403583ed02062024244858f0aca18a43f891150ff246f43ad88031d4a06f400187731afa0ac415d82c31d663abc76081c507260a0c0f88ea902ca46da001c00300f9200e0818d0f1a1a070c0be870b03e23acc1cd8d7d011a024c7338eb9088e1fda2b2c58f00d6134426d856b0aca3a9485a817d0e16042408d8eb31d4e0b040478802901301ac406880b101244548de862909a2136c75290b50056046c753808f0372204415882c321c23b0423c912f1d7118a61f68cb1081a3ad2000ce1b01e6118475e8593000220b214dceb71d7611841f6829b222a203420c8ebd0b26122407a82691d610a6e2088eb512e2106475e428383fa0a6c14186290c2e494475c491b87ee246a6dfc0eb002d33d606780e309512cee2b78ad894d7418467a9154935b144c2878a6a8eef01bc02892be84b310dc12c457b8af61ddc4dd84fd13591dde27f8517167515ee4d58b210a162cba12cc57b0aad07fe309853a826b0f3491440b384ce0cf202cc365067a099c1b28337063a0cf475d83251c7e019c01e80591dce31fc085812f0eea0b5c3ab807900fe19bc05980eb000a3dc47478dbf04b202547ad8f3b1c1a475a02ccebb007a0d9419b831d067a07fc6b3832500e2016491f8d69033e05940be84d11d1e3eac9718fd50ea21d4c857909d026a3e4483692f31f4501661b28337063a359c02c8165259901666b38e0100e23aec784810d011e00f40338365066e0c7419e81ff064a04bc3ba877701d603c47478f7100b209646df80371e763d6c706c39f1c191dde75d8325007a3c240868777025d4bce1428f9aa5c70fe47cd52cd8386056a962c091056644621f2cfb31e4e3eac7ce83e51e7947b684b91ed05093bb626984d51dd94abe0588647219d4aa611892e2a53f10d491152998c92429a104c5cb0411437e1bf82cb21bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52495286e29f1330b40a489fe9f0719348c64f53968a157c5934f49824a091a2dcca23231e2772123c7c902921b8c1a481f50582091c3d187350b7212c43534f178b8a0f3425e92aa9de33b5c81e8d2304663bc277dc64d24192af6555918f15793bce6518ca11d73196490645798af23bca14dc29b185e145c50749b19362143c28e89aa96673ae45998b249d73143c2818b2095b3143c27e8ad89d133b7c0b58e3698cf0ad482c4c5d98ba319a3b1cf851f063e2478187631d112cce27e8b3298d30d9c055904898bf1b4c75c49b19362145c592456798be159c6344ef997a6145c4ef4d15a2062b4261fcb470a1e2ca250ccc3f143118f631e86cb1a293afe762823304463afa5a4cb490abe2caa779cdcf096e483c8994ef1924a4c5a76bc6c5063a16d2762c36507be0cf409f88cc9d7f0d9409688cd066d3ae636a86d7166d3ace1818ea78462006a752c23517893a563668d3f06ca1afc9784e8786f641047c34e7f952e26cc5938e718256435a5b8cffb16e2438a72fc6d7062639c2729c51f0a2627ea542d1ab15093946396900a9c4b2e2c2ae8b9e988b4b1c622851d1401361e6c38c529c3f08dc11280369be7158c94a4de786ca34aa6ecc12d1acd35fe36587030b7a379a6bcca051f612f769688bdd09fa2f3a251c4a3092a039a647d047022d28266bf8a091851282e5058c2b0a1627f2505c51709fa282a50cca190a1e27ea2ebd02b0bad2b8e571855f15a131f66bc8c8e98cf319c63e4dd79a7a0d426e7c4b71f69081e103862e9b7f36ac1ab4dad819e46926d5c31902ba044c19b4d9f88a2462c22a4b978aba157c5cb499b8a2e144c4cd4d878aba322a5f9cbd70abe2fca6bfc50b09fa27ea090c197024135e62af8c489aa739448b84d4b918a478a1c4d045224a0e22692c49f00362fd484980611d29302e25c892290cf219c7d54aed95da19f23efc36d0fbd0096105802496e7223c5be4b6d8c7e3492447c88f16e6157c5b6488f83d6223a604cc090ace15bc6054d118f8e43c20c8c55d0321223e5788b6d111e2d6486285171a21351617f928118451b7632686dc9a2307944df4d09962a145c4d44d0785ca0e22682c6690cd6039a627cc4f16b1340e6fd828699d70bdc18080e69973070c0b04ca99e2e06c2636d3232125306e7df8c1184162afa5b8c87b04162b7e3f18abfa0ee006a536d0fb155525864b08ac68fc30d9c3f0497f839e13d24bdc1c9228d258e91f914692c30854536426f861209ba141c20b00e10006000828292b7000456f495580022afa48dc001123525260008c6c92830004945492f80024652060c001018124ae0008b70925300046e749258002420a3c9c0010f25248e00091dc923f0004982491980024bea332c0010cc9245e00090e891eb00046bc48ed800241b245dc0011175239e0008dd8892f000424b48e58002344246fc0011a890ea600083a884df000413748db80024ab2182c0010609235e0009252868b00041a2468780021a1a3eac0010fa9234e0008e86919f000473f422b800208aa466c0012345232e00091de919300046cf450580021412462c00123ad23060008d86917b000489648af8002354a456c00119d522960008d028ecb00043b248a1800232e21a6c0010699039e00080e6806f000401b489f84ca1a62402c8050cf922662af8c1a912b09b416e8f129127082c611488f8abe2dca441c1e313d121b61b09276900f082c5e247e18c8e02c415646dd8e92201c33f40fba48e03ec1874673995240fa329c85f231910e6000891b087200da314c1f31afd102e000840a8a6700048f744df8002088c8eb85c9157d0de64a387e123190cce31c900d1a35062631d8718813f011414881f7013e45dc6a5412d800204fc90e412980623c5a093c11302b9047608e815c81fb16cc7624001800207ac46440df858636fa06ec50b25dd036e7ce8f3d0bca3eca05bc63f12c501ce325918c80df1b4c03740718606006a037c64b1b4500a66088ef0804b0b7400dc3670162191c1574005816e01ea000c8e70052001436e80010036232c45688a10a6604f40c4401b80520014449807300e2157c46780250ca601bc00d889e80df149c6d585631105006e27e8d08800300a400286dd11260004450812d02460fb40398071003613dc2998527115a227c36a8333095a21ec3f180dd0ac601bc07e80db1be63b4206dc88f00e2037c2358ee301b60e2a07ec0f120e9037e03d8d351afa0e2a037c07100de387c26d8e3a81bb13dc199887b0fc621bc41086d509be0e2c06d85991be5006e0398071031222b400d889f1b56158c441802586d20db401240db80e601c41b48343004b0d4444c401b8daa13f4199887b0fc601cc038806f20ea0e2c16e836905d900061928029000a009400d800101b603742af865303ca227c0a084fd1d79037636e802901b9036e36e80050052000406d80dd919e22b206dcdab0ac601c486383250abe194c0f28073004a006c0a08eb71d563a9c45285e510e500061928073004a006c2af86530a66050475584990b320002014c0050dba224c06d807100de009400d8165005203740a08de5211a44d42cc852701be232c4aa812b1d4a3adc26d8ebe81bf01c4037801b02ca00940a08de50a4e166403980fd01be04ac0008eaa81bf01c403980de81fb01c4037801b02ca) (ReplayFast.packedGroup 6 0x90c03988030c964b942f4824104e21ec406e81711a6a00f472a4809829248cc569421da2921bd443884a7101208745838b051ea22c342fd8b051612452437a88770ffe2c3c07e86091625087637991490dea21c4404853d094e08742fd888f13a6379c5e58f5117bd274e4ea8f5113b9087637991490dea21c4404853d10ee1d243ff84a713a62f0c5e58be11ea22f7c4eb8325046a18245f2821d1e4d274e8a486f5101221bc41088770ffe2ad44ea89df13a612b41a0c5b303de0f742f5834111212ad640486f30a7a379a404c6070c2218345b28b6910122d8a4ebc9d71cbe2ad23b4c22d0ed108762d982431006192c03792e503ee187407a82eb21a208726f3ccb923e52b9e3668de68cb72b9c37a43e18b66196c1f085e6848716cc32e82429bef0a9458e4de9877616c2606c65123192b6e37a88770e923e0a562ca5300e62dea51aca3500e62b1251cc7490ffe2b6c0398a3895d32a040398c72957b21bc8008abd15d12b0e47d8ac313da1884606489590062254037462190e21f1c4378fbf0c4241426f0c2a7055e1e549404a3d98362aaa4cfc9a501fa267a51cca3901fa28f2152c5b31006192c037826d0bd20b74152823f25012d3e5a88b4d169e03f459a434581ca0d126cec70511dd34b61b28de888c703d42314d23893e474a4aec10512b9051e03481468f3301ac3cc45fd80d617f2548c06d15210d1606c8344925f12dc4974d0387ee41ea66ac04119a931de16e930692db05b44b643a98a4e0ea2505ca0b18ed0b0e84c929c802f0b0c00b44f38c7613ca4d6c9ad1eb103f636f80fc845708ac7624b71818a18042fd8d0306261bec4388d23190e2dc45e8902113b9348e18986fb10e22dc4683cbd520422782681c6fb10e2213c2538aab12ea279266ed13714c1321e37d8ae790e2213c25389758b5e3d0c331c7d10b730eec123c20b0b6104965a791371499003e2f1800f10f61f8c437900110e21ee409282470c4216e4512462180921f2418992831e91091e6968974824b251c639400f931e2a04024886f0f920c4c9418871109e04940a482470692003c68590070cc6087a2d8c7e10c421eca1dfc3bf0b62174a53cc947156d29ce8698aaa93cb2a5c5738efb157526b690889ad0a3229ca4b1d27f02be0c74691495f92be13f428b89c292bf27042858b7e927b191c0548de0818b0314493c22d1aa20c6c4914921855e248415649238fc2006c490c2f705111b768a786dd10ed03162fd86010189018e1e980ad00c524665ad836d15e5201e3669303239232ba2bcc3cd07a6246219cd0411b39031619c80c503ca142219cc0c50de615e4376831904a60d4c1ab81cf100e0d748f18dab1172181c0f58541067224f42af896e900f15e418c86ed04a60d4c1ab81cf1fda181c4034579818a15e44908b8b0abe07ac5d4492185362c04353d0c516d113062d790a109821a9a2bcc0c50dd614245c5855d0af22e7a454c04d048d14265d481218abe2e2a062c1211a2e03120e5c0d719b9031609083190dda094c1a98357039e0da430386cd018a0d748f190551b5622e4920850920de3a1434e86491246072c454809b12be151405c48a9a0aa094c37687938f2617ca284d1e304160c64376825306a60d5c0e7835d1b561b441b484f70672142428f88a9236a228a19cd1e30446415496c89250671142649391b512410ce682a83190dda094c1a987931e5a4a8c86a40c586321bb4129835306ae073c1b486cd228a201c08e81c902ba1b042d585c50226340c1bf83390a12039410590531d0a1a744388563094e155406285d501721514643480786321bb4129835306ae073c8a291830ede0dfc40380d7123d248e3828e09096e248a48fc3190dda094c1ab86cd02ae35c446248078672497c13541218c0e1bcc5b98121123e078c36888070a0e144c53c8b20923f04843038963123d138e38d84e292c71bcc5b981eb13ca258c57f89e512c61b4437a887b0fc62d9c6838a60923f048430386f316e6452c36886f510e2213c253891f070a37dc5a48f5323d24c047a891c5051a29126fbcdf71d972e242af8ba69bef2bb4621cb8515f7157c5d1491f8da21bd443d87e312c62bfc5b390251a0e296a090c6070de62dcc0908afb03da3b2c3688807923e258c5958807169d258e8298871109e1b44742864d23d241048138c4305ce47141728586923f414c43886d112c6247c5c48807900e37da765c1ed0a262bcc53cc6d11de22f5453c8ecb1a0d3bc6326920916b52bee09086eb0c0e1bcc5b9891303d6414c43884a71de22bec57f8f5117032e045224ef1a0a621c44b1891f171215742bc8b9c92c741047428bae923f129c7a88b969227144c28f89c08243181c090922706ca34fc09e8bc50d860c7470e88c5167a1bac21887b504ba158c48941218dd6181c3798541024223ac75f80351de1048630386f30a8227a43758b731fd212dc76b870506ca454436686c70b8a247c19d8963024223127ffc4a908a53fb61b28daa80bf08cc02f833c9fd32c8c54286d70dea21c443d84a70fc630d461c8f51128e2d6a61acc3517453f66379857b23d62bba5cbcefb16b52e068c48b06967b2e5c5c0855b17052c8e59e8b2295db1b5c37a88770e9221c442791c50b5e19348f48aed25653f16326885f110e49cc33f4fb58b561b0c8ea85d48dc7)) (q (ReplayFast.packedGroup 6 0x1bd443d87e314c2251c5dd40dd80de031400780dd028e03f463a8c0f02e631c207ec00f00de031406e814701fa083e4f78a27144605ce1e182c881fb01bc06e86f30a7a052407e414798be1bd443788210f9221dc3ff8c4b13fe30b46018c511f120f7493a84e30dc50376007806f018a317c37a8b6710de400430880dd18ea05162d08c7881bb003c03780c518be1bd45b3861110de400406e8a27024b168451640dd80de052406e80fd845a1f842dc8ee881bb1bcc29d8647016201ce206924e80df003c57f800f155601bc03986d706261bd4438887b0f8e341c3f180dd0c1203f48e08a2d128e264207ec6f30a7a27fc6f38c2c81bb1834039c00f155601bc0928aab0dae1bd443887c719ba312c8e08a2280df003c555806f165626dc0958a7280df003c37d887b0fc621c455583131a0e3044463400f843a0374007806f018a317c37a88770e9203f40a2860900e6317c37a88770e92123c0a38b5523e2292a0a3c5b306c50516493806e81fb01bc0628c5f0dea21bc41088770ffe21c4253800f0de6037429e80fd068e223c0a28f51166a2d3425690570ac60c347a9414598be1bd4437882110ee1ffc43884a71356234446a8b21164e2ca452291c50b5e0efc6b683dd042e083c32e85eb048a1e8c39a84b3028a138207ecc5f111e2d3c95a824680df003c06e821d0df621dc3a4806f0bf6182462f82470492123c03980fd153226e40a3912281fb1bec43b87ff01fa2b6c5254147895a1bec43c874b10de208443b87ff10e2206454c89b911ba2d54527812b0b660f846b683dd041a084c0b984cf0cba22441de814680e72c6c5218073163909262fd8c5f0c12173c37d88770ffe08c4322824916720a9459b42498df621dc3ff8c5f06821bcc29e8f27051609241b38de0849309a412f8e411e7a00fc0fa821f0f3642ec12488970b6619746b643419bee2c6a123cb1516422ca47a28b2c80df003c03781ef0df621c43e384a701ba09064478f511cfd07be5498b27226e2912037c6fb10e2213c25386f301ba14f4007888f00de3d4454b89b3166a04ac81086d51dca3af4351820b261216c2037cb2115262c9c36a81ee801f037410e806f0482003c062824709860d0477d8b9486833fec437882110ee1ffc1a08efb176d0d0625686d70681130e7fd88770e922b145bb4247924e003e37980dd0a7a087400785fb048201bc12384d909863fec55e8ffb10ee1ffc4cf8de71471130e7fd88710f8e41448e084c31df6188226ccffb10ee1d2443887c70dae2b0c2d98a35219a130c8284247843a003c7fd887b0fc608c455f400f8de6037410e824100de3fec43887c70dae185444792b5048e27947df800f20a1091e12080dd0de62dc430a424180de1b5c37980dd0a7a18245b992b51d0d01be10e8ffb10ee1d2437980dd0a7a091c06284d900de379c12045b982be058401880e1051113663048247018a03744478b85170e2dfc2d783638cb235b21a3c22d00e1091e06e8247172e1bcc29e8a011bce30ba123c0dd0c12091c7fd8871109e1b5c1a3834994aa44dc54f42478de614f44fd8de718510376308821d048e031406e834906c5123e59c8b3700e6291a1b1cc5f0dea21dc3a48a4106c647ac5aa436380e62c021a4c2470c22031462f86f510e2213c06e822d0c1a1f841a3826d16a245545a6424781ba2bd436a80dd048e265c1a4860d13650d2637d8871109e0d1c89b8982848f183412384ad0daa184410e86fb10f61f8c06e834906c62d444a38a4886c70d8c51891eb15310d8e89b8a4086931bec438884f103202c42af8347152e2d140958eaf091d0d1e8e285af0b72262a123c6d501ba2a4c0f7860d164d07be37d8871109e47142d7898b226e082c1dd85b11489037606e81ef043a184477d8a0e83df087406e8247018a18443068ffb10ee1d240f78c7318de225457441ef9ff621dc3a48871109e1b5c8e285af1316082c1dd85b1172a2e440398a5680df30bc6158073100601bc0f78a6e848f03747fd88710f8e091c8e08aa0848f03747fd8871109e1f1c5648fbf048e1834614424784161b5c2d7898b226e0eec2d88a6e81bb08741a380c501ba184430689cb139216cc7fd88770e9221c442786d7238a262c1dd8247139e01cc4c2424193fa2804039880300de26240f7c26d05ba1da206ec61103de0d1c1f6860d018a090406e8bac8483087406287b11de6037636b898b099a03720f7c21d068e03141f686110c1a3fec43b8749069209040f7434986c629545c58073170d07be5c386d70f6207bc6268311238a082c19d812301b909061928ffb10de1f2436b86a509664a0c12088fb18924714454898a84831ec462686d702923fec43787c90d4a0d241209283096212cc438884f238a262c67c804d01ba1cf416b8132868f08741a384ad0c221364303860d0c423fec43b874913024b9423f88089303268c96f8a2090133fec43b874910e2213c2d980731e3a433420e8bf5130118865149161134913663088347043a181c7fd88710f8e47041f68aad0f622aa21a3c607043a3fec43b87ff10e2213c3e386d707da184431089fd140226742d982430c963c7403783131f7e414486685e90bce0ba40fa804909661364548836b068d18867fd886f0f921b5c40487b111f6188456847b182923fec43c874b10ee1d243ff86d70b66) (q (ReplayFast.packedGroup 6 0x1e6e79b83f71e7518b696b862c8ef730247d8476985a60a02317c62d0c5e026c20546e3a06e0cf2353ce2f1e8e0fdc7a546639eda3dac1f98e328cb7140c67a90710951188632183cf1a71187673e8e9b0c323a722ffc42b01cd17ae37980c50c2916e61ae83190dda0d4c1bb83190dda36fa2daca030abe287a2d8d315073902ee05d839c8a1f41fc28790a31c7d16867d78fa30c323d6a2bdc57b1c7e0fd471d457b87f239921f4c1f525620fa22a2d1ad0a89152636183b889c313847c9454598d615bc508450fa0fa0fbc71c450381ca42fa1c1c1d307064b72270ce4107e63e7226cc3830951130e64c855f18ad12d638290728967444c37b430d8e520c3424f90e7105a4422258c5b30cb2447426985e6894b29642ae8a54891f129c4278f43232e47d21f0cb990aba2e121dfc6d10c9a18721dec49f23c20c32163c01b0fc20b1c88343a5a1da37cc88e43718862065c01b424780363c4c8498bf503fa23b490790c281fb091c28e8517179d003e07e800f02e705cc5794019841643fa007c019001e0794765401981fa00641b886d70dee21bc800918f0a11006630480188677026404a82ac803300641b2800f027a07941d28afb0dae1bdc4378871094e1f44105833b0622130200cc00f03ca05941d2855f17461b5c9018018874b003c0f28371204a2e0a1b8c0fd028d0d8e2d7866321410d2e8b78bcc854b401410590a107761bdc1528870857f33e48fa8cf3057e46021a3c0f300f50d0656c8ac90a062b3200cc019028b2a7c2af8aa480331b5c8e2898b009a1bdc438884f19f216bc43787c90f8e0c4c8288211219a05149418019096212cc1a542a5909e16c2060c0c10d3107be06580d7061d06de18891b281fb0794007c00f01fa06dc8a689b6836f03f415287df13c103f6007834101fa07bc4d989ab0a2626a44d886f30af615744d7877b0932067c0db41ef81fa0d040079205135503f600785170a3e0d043798b070af626c468480fd03de17e459441efa29e21bc8008871109e1964876911d06fa10742a2866121d503f61a0800f1362453c437900110e2213c25386d109ee2c9c2d790a10fa2082c0f78de901fa1ca425285a90ac6031488e8b2883df453c43884a7164e1f4410586d121420eec2d7884f0b6207ba1a0c2a5001e0d044e085130c1a26fa1a0c00f054a1b5c37b8871094e0d042638f4313910d064e082a58fbe0a9219cc6f710f61f8c78642a5801e145c5ad42498c1a13ea123c9d50a1e276a121c5ff170d09064ce850f134108762188558842f190c1e79228829315042da406fa126234c5fa400f801e01bc57f40dd98da006a037c00f01ba01bc0a440fd97022cb2037c92700dd0376007806f01ba2bcc2ae83650d9a469c97840dd801e037407e81738abe2be207ec9ab164a24646cd406f801e01bc07e814995de1bec43b874916023e0c52040fd8c12003c03786fb10e2129c30887c7048207ba037c00f06ce1bec438884f00de03f411886450bf618346f082dd23d22d543f085b30cb2461a07ec00f0df621c43e38c871cfd01be181860900de1844692406f8c120d9c0378f5281bb2c2c2af8b0680df16bc0378744801f052400780dd02e61b5c07e417382e6052411686d70dea084e56f887a841f0e8468141738292003c36b86f510f61f8c43887c71479037600780dd1d960d9436692f106f61eb46dc4149801e2d9a06ec6d7001e1bd443887c7155627348e08b8880df082c300806e801f431436b81490dea003c26880dd018a051c2c78b5b16d2085c2ae88770e921ffc438884f0dae16cc325893904864b942f385e90cfe342c07a845d00da23647058e84828f2d6c2af8b6081bb052406e800f02e6051c2fd86d70dea21bc80088770e9221c442787c70426083c330841d16d23c7410bcafd1d09084e5338bd7121a2acc5e991e91d0a43d41b882e706260ca453592e508c242020a3c6d70dea21c43e3814716b5083e2ae8ab7238227620a3c55f028e2ae20b9c14901ba08c432285fb06ce18346f082dd23d22da20a4c60901b9051e8e089da81bb052406e817316c6083c0628146841f1b5c37a88710f8e27948e08efb144905ce0a481731df61a9a0b9c14915da2da20a4c14906722d8a0a4c0dd0dae1bd443884a71ea2184444741479df63bca0a2cffb10de1b5c0a2406f8c2201ba0a2c3130981037606e80c516b63ae45c341259bd23d0a087c6b91dad037636b86f510e221ec3e387e301ba3c340874019a1e20062087cbd114ce43c455940dd8dae1bd443d87e310e21f1c09280dd028900660268cf90b5e1b5c18990510422433494183a5021e006439e90b1096a15248fa8cf3057e09c20a2cc1b159d049636b86f510e2213c253897517a1037636b865a80df0c0c3208de0801f01bc06e800f06ca03145a98c5f0d9a04945268b4116921c149788fd916ad0496116801b05ba0c0c5ab86511b45037603780c518be003c37a886f200203740a2806f01ba031462f800f0dea21bc410900102e6083c0a38a270c1204920a3cc5f0dea21bc4108149112218340a38b78841f03145888bf911220f743068bc682e72f54628860902e5051663a8be30c1205120b9c5a118ad037603780c5001e2e2406e820f0de6317c37a8b9310de20840a4889116e6051e1ee8bb481bb003c03780c501ba2d9c3088c5f01fb) (ReplayFast.packedGroup 6 0x4b61b4835d0d9a304c4a48633072e04b461e916d1d0a30e2274c7a900b21b3427384e909b20edc2e6866d005e079c282879289b318e411d40b58e0619b413280b48707037c37780b906620c6e12e83528477172431790310ce908762198cd883ff287c50e8feb143504b64b589671e0225ba06fc0590c22136405c88eb044604b411980df043a246c0ce845281bf13644b180b9045a23ac111812d04760c6c198812300b20fb41ae83850d9a160c0ff86130fae1bc41e692f509ea4c4c28183830a8e02d41da81a901be14442b5cf7d1fde3a8c7fa883b1ecd144663290530f1a21e227ac39d09ea1c1c1da44698b9211a227acc830352115a0ffc1ff09b32cf405c88eb044604b4218819d1c0912162af8c9688d318ac31882d311a1114e8b18554887731947d8433d945631542888c96866b316c517431b84ca02e210ec4bd032a087205cc0590c22016481e86b90c2610ec47583350d9a0d7419e86bf0d860c6c05c8777010a021c362860704c20bd41c683b90fae14ec3c8842b0a8e0f9221dc059207a478c05c8419021d0cd613480b980b2184402c903d0c26478c18d86c506ba0cf419a826b0c0e4c4c3ca825719060a9c07080e5033a06a405c853b0fae162c7398555150902e605c810f081a11621c1c5831af10cd602c903d066a478c475831b1d8a184c3eb853b05f60bfc303825706121b0c36283830cda10ec1dc840907c910ee1d7841b03ae245a1c1c2810d8605ba19ad1e305f6016481e88eb1d8a0c2436186c5021e10341dc842b03ae039a0ffc1ff00b108ee303805881772a1c53d40b98d72104c76b40b39b66022c028833c80b301641ae9037016501660f5805925b2478c05c82650e0e0d740d480ba817302dc02c92c900b246e402c83830dde0c6482a86cd195e1e8c05c416f8c7218b205cc05920aa0c641c186ef0d9a32bc96c81390246478c19f84d11d7e247c1cf823b1fe21724920866d02421c9c6ff890109ee099412e837506ae06a40f3819d028610ec27387d508b602e44428f751f4239147cb8fa901e2335205cc66d0cc63bfc76e82b501720cd40b78453100244c43d7824b0bca3d5a229ceff08a638e471884691c79114e242806b056a114c0788751000642bc7828df11e0d0cd63c584a71f6a30d205cc0b9066a350440088431ead114e661861d07e63a8474f8d991cd50cd621280b880b307ac02c86bf06ba0cdc19a87070352099405d422b8a8217b202cc8eb00b227d402c838306ba3afc1168d5105fe00d401984b90d7216c202cc8eb00b208ac1ae82350c41052601986eb0291016605b835d00b20cdc09f8139066a237447583830d9a048439386e7073a32bc0eb81e7035213643b28ff108a50486366861518163afa02cc1e306360c7436186b90d8a2374475838306ba0e143668ebf004616c4105833104ba05243938605073a075c0f3865b06d20b0c26c893907761f246a784f52546113c2b187cf00b2231c4428c7f0ad6391202cc059090604823e7cba91746176441b90011e021f3c5a349398e4e0e7428189278d861ae43628785259613d22d8c5b1029123ee5a58c9d1936422464848dd84ca0f7c35c835d070623ac19e830905f61b140eb875501ce13d42bf8b3c91b345b45d448958eaa17ba3d1c0950136032c06c8ffe8f2711f40734791990644a2371cee71f0a0d0c79d46a78dd61e4a32dc75524aa056a2f6c9e90f210ff62f688d907e60ff47e045ed9f72391c1fb8fb68bd71c0c2e18ed9181600da2dac98714fa14544ca443f91fa1b8a1c1c383206e0e0c1ae833d03c623f21c1c8fb087e07ac0f1835d0e4e412c35c83370a021adc6b28963261e225446e825d04ca0e740ce81a924ee19b432d83830aaa1a9c3d18c0901be398a21fc43f11ba07ac2da85df079e2a3c76245b583c607ac8b5835d087e017c46e88eb1d7e0ec41d983af124e08b42f585b5076600cc01a92f50f9117ae46e843f03c607ac8b586150b72258c4758ebf07620ecc1d7892704ba1e443668de5033a0cc42ac85ed0d1e17ac5b9893908921e8a49cc391019a2d0c2ae8b2e924f1e4449345b58bd616d2493c3df0d720d7419e81eb033a06a42ac89390c72249a49cc6cd18463834493c5eb187924563218e02887f10fc321835d046a34e221fc1e311ba185421f85b9122a311c5b949158c2a16e44758ebf0b8a258c3968df519ea245412e89270bd6196c0668b2f0abe2d2a493c70f08661a3c22b80a71a092456396903d0d8a0ee4486c42b1fcd10fe0f581e309f61e4470188dd0c2a16e44758b731d7e370c30a85c506ba3f9c21f84750d6e1b14708833491bb237447dc1e32621237639581e303d614043c88b6c91b339241f78e4a91ab283c7428a0c91a336d431890791905231e4f889ed1e0227aa3cdc79b1c5922a60b38ee28b73094c2dc443f887e0ee2442cc211109225639389148ef7160c3bd456b99c615ac3ac90dd112a22a40b38ee31db6364c77548a99d6e3ac46c98ec0912b3cbc7958d191ce9037e404889502d63b8c73480df1dd522567488f9d01be3eca404cf3d02d63b423efc63b184516c639386050b611f264698cd88f631cac6a347ad9a0a1a3a353c77b0d4e1eb43d88e291cba386471a8e231cc603b415a8cca8f630fdc7ce47ad9ef6398477b8fe51e1e3fcc15a8ce319951e8e7ce8df91c81)))) (q (q (ReplayFast.packedGroup 6 0x8b413b805f02420cf437887030d9a21a41da87768243017c090833d9cde3afa18ec8ab114e426c451412180be0c7411683df04660cdc09c802f0e0608d4090422d84ee1b0c3198ebf004608b413b86c30c663afc011805f076640bc19e43b384ee1b0c3198ebf0c42017c13b86c30c663afc18e8614845b08b419e431d879a18e4219931a84ef0c7413b8d5107be17ec69f861d046601641bd86050c0e099c12e8b7309f614f40668485001e0ecc1eb84e0890b0dec90d861913750ece017805f03d207643d6431d80be016430281e5063a3afc737800f12110c7613b80590c0a181c1bd84fb0a7a0c74347800f0ad50c7630282770c0e14f427d831d02be01641bd85f1019a0ecc0078d6f243626ec0598618876700bc02f86690cd6229213bc3b3066e04e41ef8233044617ec375805f1ab601643038267090a026404d80d701b2356c44a86c104ee3842242c37b0d9a17ac090800f24361dc21d9c05f03ca1b1437585110bdd052607290c880bf01641d9814900be01641bd86cd0c22183c300860916e61594347800f0c7e1a0c1dd83af0762473c040879f08aa029c35386630d1212148488837200230f42af85530ac649c2353c267178a0e32341c1490c7e016402f86110d1e003c2b286090c1e2dcc300837b0d9a473c3418689078637543cf922918791a268e88c588d073ef41e18b8c8cc73f1c7e683f71c9d159602c860f24361a3c00745458b5a179c6ac85d48293017c34781490a8a01641bd8f8b03ff17142af8565192a07fa2e2cf5f1f1d151602f868f02920164007921b0c1615141dd83b10b89151602c805f0d1e003c90d86130a89175e11689228b8b24648208afd212220dc80087ef0abe2cf46b083a517e1151602c805f02921a3c341860b20822bf42d68c4f12320f0c2a2854907be424413388370fda157c5d486510f1e279c1fb8e568a8b10c459e414980b2017c347800f0c0a486c3038b730e5e0dec36685c5075e0ec40408e03201e112497a9293029237d429b85451f96120c64d41498c0e18140118033005e1a9c0a4825d1789171630386050b8a008c01780350bae1e141dc891b0cc5175e3038605004600cc0178431121a198c1fe82610d4d13fe48c8765134e13fc2eb45498d8a1522341c059001e0dec90d8615194e3a942a089e91fa1189e2688d0287673afc09ecbd922a1017e02c837b0c4e020402f863f0d06380a02fc627027a017c302866c80bf182c3bb805f0766184c1eb43b3806a00cc1d983cd0c6208b4037868900351dde31c921f0f6617fe75f828f8b92087697a821c827b01641bd862701021b34397925909ea380c48a800f070e19b46b7923d24361da42ff83bb089e1124949877702ca34fc09e8bc50d8a0c7470e8ca91d7e154c78b856316e6099c47d84831ec23de474b8e4b051e1d3a3bbc05903e117fe2ff8d3f027a1b143618e1d07723afa2ffc05922a23afc2e287850a7617fa313c6270c1e026c75f80590866003c2188c3c8c4f016404d8ebf0866003c21880330cda35bc91e87770c0a01641bd921b0e5e189c7014777888e492465446278d7e1dc413383de8baf410448c8afd0eca12b42d685d7099d188e06880d30ce908ee336840b0c4e188c06b823a8ed30b341874765a38e2d721aec49906b9198e29b8df50b0631947e7465b8cda22145298f291eca0a4474c46318c7233643b4862a8c3b22e40af44698cda11a230cce891f0d17fe3eb8f868b73038406783828b6322147c54579937226d484d89b28ad7486c7c345459f923d8c30c8fd08a23070c32d44f58e0623ba26cd21b08d3329c7c5443b8c1e150219ec8cd25ea0cf21cbc0e1019e0c3a1c1c30f25a90d761e68334867b1b0c10e88cc83ff1944649410f90261a8c2ea405983c6016206fc2810c5902e605a808080b307ac02c861100b20d7406f83370c2602e411692d911d608cc46686c30446043c4b1833d06d21ea4303821d0fae14ec1338de503fe13642af8a02867b037c96c810f00b20d7419b8613017208b44758233119a088c30382651906075c1c182870cda0cf412e82da867b14ec19e4383886611a2087c35d01be0cdc18e80b925b223ac11988cd00b2043c1c18503072e056c2068926872f1ae436281d312fd0e0e02c835d017208cc06f92d9066e23ac466831d021e1ae436186c507060384072815b0af2249a1c1c40d03ae079c2ff878481bf016430880de825b160c21d40df80b2037c309812d0fae14ec2dc8139017208d4116822307061ea41cb866d09ea0da41058385012a026c06c92dd1d8609942b5895912a2151484d894a89eb02e406f8139025a0164309853b07060ddc1ba8d4b067b0f3419e44d98da21bd4437900103fe455c46a4397845a088c3d483750466136411682230f520dd40b7438384ba375a096c39700b202e411180df07060dd430383770dde08d419886cd016a13d409685cd005e21a419ec505066b099c20d412d89ea02e41c18059044608cc06f8607016a0da43098331046a082c3668949025a144419a833d12fa25e436c91b48a233114620909b143104b602c82230466181c05a8613066208d4105812c89eb02e41c18059044608cc06f813906ea181c05a822d0f520cc436684d909d318cc4a4439780b202e4111823301be04e41c183750c0e08b41bb86ef066208d405a84e92385) (ReplayFast.packedGroup 6 0xc6436680b500b21bac129835321ee05648a28d7100be251475f40b5805a345c059802d0dda0c641299171005634b2059c0b300b204e46ad8365027a3afc01180350dce183c30586cd005a0c6465f80b51bfe184c387870704ba0ed44a483531fee1dbc80f40b58d9a02cc30581390dce01646ad8365027a3afc01683191ace32fc29680b90046345c115860f097209741ab835302b2139c3b780b506fe3fc407285530952143c8b440b98c1e4c0c1d780b8827302cc1b2802d06321ba468b8d67197e04e41ef413f87ae487a059c0590d9a0d94059802d0632345c6b390e5197e1bbc09f81390446057c31f831b027a376449286110a8208ac2f6894911ea3fc41da84f11fee115c24a81590ad9057e1b2802d197e082c87280b30dde0c6402f8b8d02be157c64e8c9108fa325a0afc05f02be0d940168cbf21ca2e34111831901661b34119843e82bf00b40af80b386ca017c02c802d2592345c6b390e5197e04fc09c820b044602cc219863f08d204f475f8c3d123610c42ac85532432068c925845488d318fc6b3813906ca32fc68b831915ce0974359917088672efc5b58ca714ca10cc766918c887f15745d0415f82be4af2219cbb91abe2eca12dc3d50bc108ae12d822b01150f8616c80c487bf09748b84235986231541ee8c068243093c12880de80bf017c964802c80bf017c11a843280bf017c300812084571dbc1a9412180be00b4090822b0dde0c6e31f831900b21ca424f83df15ce227c834831a845700b409086ef00be18fc18c86f300b21b3468b8d6706ca04e41ef91510a6618441158e030d220ed2115c26704550ed67f88d9e8243017c3798121076a07944af43b58c2237d2090c05f0c7e00b418c86f300b20f841da853d02421ca424f882d21be359c09c83df04ba48aa090c3e1024200b418c80591ace0f7c09f915104460c641ef820b0da21bd4437900110e2213c21f8c7d186a246c1d28bae876b184402f423398260edc3304121886600b4090815f84ba11a2059c0b302bd04861f084330466017c381802d06321bcc3668611024214f41da849f207e0c32234c23304461c0c18c80590d9a1bbc274835706a617240ab81cb118908767ed855482bf102c0af40c5a17a2c642aa40b381aa072c319815d1e9d017e016831900b2017c376825321ee03141a981cf0b8617cc335837e80bf00b402c821d07c2257c02f83190d9a0f7c1118469090a286472989311d7e02cc60a44858d9a01640168319043a017c1f0895f07be088c1058469090a442c6c34485805a08741f0831907be082c4af86ef0de611f449a8c411d7e02cc30a447da13649bc345446998260edc3da86610ac6311407e898d10c6310202fc05f005910ce95e802c87c3345c016421d805a0c6402c8d1706ca0f7c10e86ed04a643dc0628353039e36ac38181cb123d0876016831907be082c234805f08660f8202fc31907be088c6b3813f02720ed431c8e6f00be0872234c059005a359c18c83df044604fc234847d20a621c443b886f109e1d248008b63175a12144bb8ca312360e92242c651231a297223ec02d06320f7c1118d67027e04e468b847d0d6e1ad48b9821c88fb0c6402c86cd09be03540e58e0902ba0d52234c20b08d210fe21f86f5238a21c42538d5f176911a6111820b0da21bd443884a70baa16ac319821d843a3762219c433087f1a6c3a244338dea471443884a71abe32242ae8c50885734146c243fd8b5a17a21ecc47b17f50ee623f903e876b0d9402c813d0bfd0ece36986d7187d0e0e4e3851717050d766b08b60867b3ddc21a8bfa866f034431182068663158c324890a863b2714187c55d13810b6e14d8be681831994060427795fa486c4d3904121221b4428f912a84770154045402d86ca00b2116c5cb00bd06de923830e82bf087401b4121995e0f5c35a821c8103436c22b405f881608ec04c862e805b016402f86cd005a3a54394837b024218fc9788e0f256e020475f860f075e0c34308853c824300b4308805900be1b3401692fd001e356c90d837b1d2a1ca431f92f11c1e127c95b80810ee23afc2158d9719d102ce293835c805b09dc02c837b0242003c336802d0c261362016c05f02be3afc70e8123005a38040f280cb02420164007837b04ee02cc116860b1ab606dc2eb80d7019600b41c1820b162e0c742d18618845b486c1bd846882bf0164090800f02be184c90d837b04ee11a20afc05f067a1c940af84bd045a0cdc35c8431209616642a9422d82be12f4218819d0ab106de11681b70769057e02f81e500be0cf4019815f066e32a435f9085088e113c2a4415f80be0cf4198805906f6356c392843f04ee04843058d5102460f7c105822d0ee242141328035050e19b412e82db086600cc0af83b30af20f641fe904b0d6e1ad436783b9089216a40ce85631e061c84443854b094e28546af8a1687fb182c21f87710dfa201c2d1866d07fa16c2219c02f085622921d9c02f0c3216642d188a5085611f2198c05f067a356c392843f0066057c305803504ee048402c837b06221ae4198904b0bae4bd42dc900303d20e0c072858d076a06a42d1865b07fa0ebc1d943b59232410457e87650ba2313a1d9cce71dbe3c0c0888762867b09dc090866d00b2003c1bd84d88243017c38181210c724212116c9192082313c1e184fe8243)) (q (ReplayFast.packedGroup 6 0x99c6e88da1198a33c46db82c5007632aa09cc0fb00c60c0c00d820b21260eec3088267111e1b442bd92f681f70164007806301f6453c43884a7027210d43818685214e1b042d586ad0ab21e7c0d38d131e6104e6016806301f6127c27f40c183b207a406040fb805a068c03186110272173c02c800f01f6018c0168611051e0cb431c86d10e521bd443881990a3612920d1c1e501f7068c016853303461bcc03180fb0a823eac30081b684ab01541eb41b780b21bcc2e7837b111e3e1c18d82768347018c02c800f0b9e18e430881a3005e035c06c8255243d068e0318059001e18440ea81e1018200b431c81a2818318e438881ad08aa026c21780c08347068c00f80ad2352115421a90028347016400780630cca1a3c2e783d700b2003c81f84fe81f718440314073815a38aa031c0fb00e6018c02c800f034602ec24c8913111d02ee7378bf5085e076405d40fb80e600b40d180fb0273261c89b843281f7068c303807300b21b4437b887b0fc621bc8008871094e03ec84884c712323774328838b17ad03ee77c8afd071501ce07d807301620d9c0318059001e18e43818e6f1b92403c0ec90171e4602ea07dc07300c601640078e6f03b2168c5fa842f01772294675827b1e2501ce02c86f30176003c039888f01f6170c31c85cf051e0dec7c38919204e0f0c7c983d7224202b409c87828177016400786f300c6068c03980fb0b8618e4659802d0a7a34dc36880bb0df221ec3f181d90b4607a468281b72446361421788c11ed22464813855d226e29e207dc5cf0c2901ce30385cf00b2003c31c802d00e610d40318499207e0f4c15481a308aa029c1dd86fb10e2129c2e985ab25b603ec3ca8456855308f40fe82a880e700b4039805906f63e1c48c90270aba44dc551407380b2018c24c858f001e18e438185a50b320ecc3fb807287670fb46e28dcd08c2103420c8dbb233a3312196c4350c7219ca12ac25507ad0c6e1bd83c307de24647c041a383ca018a05dc0bb226e068a09dc3d90c55018e016806300b204ec05886f3001e0c6c21a8f3117ea0ecc20484a28637126c09d832d0635126e03180590276003c379849b09471c0c2a08dc90e5e403a24dc6070276126c105857889370fb4058828b09464c9c7938e911c8201146c4413b89fe018c299813a80c7126c03183b386ce0164379800f065a0c6c39784b4865b1bcc1d9431b8dee0164591911710f61f8c43887c718363f742648bcc80c7126c18d80890c0e016436884ff229e21c43e38589001e10d470281971c2e36bc18d832d067a082c031840a87671b5c26c83b28b130d0459990f114fd126e0b28059001e1c0c379872f0b120a2c058900f09363724678874f198a020c6b9449b81620a2c0b283ed0112128c24d458989fe04ee02c800f054624642af835c80c704ec0314579a21643fc5714059805a01621efd20f07bd15b631c80e5085e081c2b5c639085e11d422845659b9e3ddc137433d8c720cf2080c101011501662e780590aca078c32380b11846082c8a78871094e1f4455587971d922e222b2c36103c6479c2a4c1e703ae191c05882ff18463c4c13d80e7085e1ecc5fa849111ae1a3c89044bba14a352486744b980422482251c40d0826424a24dccdb105633fa02cc4a3070a152402c84b9097501660f581e300b2079c47583610de618fc39585650a060e4c4738699093615046e5925c8acb0d8487e454999ba2aaa080c10120c9115e135838d08ae114420b8d968a671bcc54491370483090428b851d15990bc631c858905e221aa251c1eb094623ac0eb81e30a6613fc3608639086a346c690819f247e3cc422a87a524c6492a299c1e703ae07ac25184ff066718e421a90a725b6341400088db17f60ccc2ab852d833e3c8a28fc639086a429c2888d0517f5144621a81950aad13fe88b91371509128e0f584a289bf296c2af8a5489470d843d886f30c22078c18d83838a82372202cc05907050e2641390608663239c4608d84854741bc198869c854341141988c1e833306642ae887b0fc621bc8008ab307122a4a0ccc87b0fc621bc8008a9507122ada054ce0f093e1ca431c8435094640fc22a805b01520a8c1508699261a24ac0cc8664891f192424744d98c0e2b92251c647086a367435786ad0aa6156485381cd0cce19942518d1e8977453c43884a70fa216bc43b8749109e298c519864d233e4acc10891cd0cf912e68a78871094e44dc55585af0fa20efc55640af815e0f4c79844b59b3a1abc24ac6ad090b429c68d864918650afe20e82be88d316b489c44339336481a0e7c1cf08650ed631b83b480270d0c009443f805a22da21cc0490f3110ce6d5927c87bf3b0c21c43b581ca2032009c2c100250e1e29d8dc886cb20148fa432d8bb2357c68a914f10e244dc19684cb14ed0c6e3798ac1226e26b218cc3670969055e3778157097613c212ac01d0d0d01960fd8064846703943e9422b83860d42111c287070e09520e5c409081a16a20d1cae115a5057e3b28c4f07ba2bf209ecc53185e0f746024139a48e407205cc1f52562052a05ac71903ca1cba059c8e512a9017e1e6901e80b3147491c402d8166181405980b50dd60164366802d0632094c87b835302b2451402f84b70b8e072c05983190d9a0164375825306a643dc0ac91451ae2376202fc0b3005a) (q (ReplayFast.packedGroup 6 0x1dc40af8786823348547f34115867e365c13482671d223dcc4268f268203070c11640c58232021c19f8539018a178c302916b1e7a040424d814110ae015c01c8f271d2204549448e40822b15f40758852820318148b58ebd0202365c08e86010c0a45ac6e486ed01f6403c08a8f9317662e341e184d8822b015493c80a307ae022c1f2828f1add0406302916b025a1bb407d86011d7a390401e86051b923cf419f872f201e040467092791d223cc407580a104461d844218f5c820309ac1cb9318818b14e408c8087018a04548b586151f3a4c2411a863f113213840288100822b14e408c8087096a40dc37485011f3a4c247c983a11e7a0cfc27088491f661dec1f0821c818b03148b581511f39031637484b520961c440628d97023903162808ebd028625ec08a83511ee60b2c062411982321bcc29f914b04c2097c7b9825d04a6185404381710c820d9c15781a9022905c608c86f30a7e452c130825d04be094c30a867904a2093c7208f27007e3dcc7ce82811eba48841599059195613841fb8e9108963eaa08cc119010e05c4130860f0a7e45ac1818f73051604b433c8251049e390407881b318d2246c0628f87056e0bbc3e18d3526123e4c270804100f906ce1b3811482e3098408c860f04a6093c0b841519d7a054411a4171a2d614fc7ce823502a23af418d93091e4e13844b08c1c82a3136457583dd15b9046608c825f04ba006a08ec71103620704943411984a61854374808704c2097c12e85390a02412c7b98711022a4c242708a530f42488208ac97b1dd20aac0d981bb1e2a3e1a07bc4750ce9021e017860d03d6021c017860b070a14fc8b580f71b2e09a4133885a81ef00bc043864301ee08c46a240f78c1645ac29f8e410b9e03dc1358f730bbe3e4c0208f9d09c20e84843895681ef1b2c1c283610eda0e54175408784c2021a061c3610ed9021e017860d005e182c1c2853d09f6390412f825d1ee63c9c078801b0f42161c7ae408585fe3a9a017c1eb005e184c19f80c30fae14ec04292890232044c08a8ee91e1609841a8837708a6160c7d891a102a102160618269005e184c29d87d71d7a3724061807504ea0cf408e86130fae14ec1bb8143010e0dd40738085070a099c17a885b07ca03dc41241438b06092c7d8411d9b920cf41a890cb028607240e18453023a160c09686cf1f621bd450288790e9605c213ac261018700bc303802f0c26030c17f82750fae14ec1c2839305d73cf419f83511f0e0724785841f1eba49140e188f884eb097c061c02f0c260fb413a837506ee0c1c13587d70a763dcc72080c3024e215c774803105e5030e7208f7306ea0e140618ebd069e00f407d8957237e0baa19ec6b709450c1e13a837706ea00bc30983ed070a093c3ec87d70a763dcc7208ee901860bce0788dc907da06740d481e71e163a440738391011e06d401d845b1e3e0ae41598fb31eba189495340c39c823dcc0788ee90556379406181bd23763ec43ac92dd08e611ec86e886705e509d6017861304ea2f041a8826b039234f40e1820b08a6160c3eb853b1f623af46328a050ace2b5c0958389170909d6017861307da094413a87d70a763e1c7b98e411dd203c415b81bb0556079c0ce8f0b03ae039c0d4808f08b64ae474842ab9dd2390419f8de51d7a19bc0858dfc84eb184c0e48d3d0386057408f84530b061f5c29d8fb11d7a092e5028ad70256281a017c1eb005d08f6018801f047900be155853f22d60d8401782750c2a178c376825301f63cf41ba8385067e0e4c7b982b5049644c43e182eb1b2e23f442d42eb9e7a3dcc15a8e4104d603c4175828b1b6a338473d427586ee0dd41c2830b03ce3dcc07382751c82365c47e8e911e4e0c1c42c833d05663d7213ac45b1ee61cac33c8dc9070a09d47ae900f067b1cac19e908a84eb03c4033833f012210a415992911e7a1f043df87d9224e20447748275036a3a440cf8f0a805f00bc97342ab83d60aaa2c6c4370aa507e603581f8857707ac3eb41f983f20aec89e4589887a49322bdc7030c6e39420ffc6490af207fa25ec43109790f5614780371c3e0f5496145798b7a429a299c12b189914be1e783d5119112f625e92292496154a27fc3bb1e61131e5ff92e11fad0cf60eb8361073a079c1ba84c6845708ac19e44d9a2fe2b1a1b8cf130162006c3d981fd036208bc1b8416f8c7205bc0908db504d5132630982ab8a724132101c36106a2320c101819f0555131e31a80e70cca2234103433da42e456a116c1c908a5073631c833d045a0732104c703063e093c1008dfb04110cf631c833d045b34840cb822c896b1ba436484a38d821b146a94457895a115c848449d8dbe3d446ac9100843b484c1a881c90439126e19081130765115e22b883e865b0a3c1964457901e133a219c6230ed1073668d90a725b634846d681cd00010f6684b90c10f5d0f4e31c8d1b086a04ea1d9c25321ed0dfe3798ac1244a345218dc05d04790b162178206855312dc97c427d84fa0f7a13bc49d07ad06de04c8095055506660ea819883131c0c0c441a3a46e080c1a9413f84d2099c00d402f84a61bb497492131ff9007600e802f027d06662978155251e1bbc97c837f25d904e61ba80e681f700c418f824f22e1018e07d80b106ce0a2c0318059001e1c0c181801b06f604e433c86850f3e) (ReplayFast.packedGroup 6 0x19f45bb8483174900d659e86431c2e10d42de85790276188c288833280672cf40ff80270de605cc01a866d0c1a220c7d981e30a81009e0cd8b3d0e0a0d8401386cb26161c9c3b6402798860d8459e8705004e353c9854027a61621b4387863f004e009410a851b00661f2c3f987d10bb2017c3028c5080bf157c1e18c930c063062019c3610652142434f8fc51d95009e01282150c7e1c3c1b080271e02130a013c50903ce009410a8d5f094e217c42087cd106e1fbc1928b3d06c2192c78e867f083a0b7464181e323ce43c40b984c906ea1f52012c02d0066009c61e802509be021461a80b10c8e445c44990fe804f03f401284df1c2e017c357870d0162191c1b081d700c20be41828f77085a009c2294061a1660e7202fc0fd015e009438284df0c8e0d8495b805f0d821b0c35a82c70402068c1cd8f1280bf009426f864706c24adc70b80fd0e56017c07280d301c610b417a8bf50f66407c094405f804a137c05787051c2e03f402f843100c201bc37788cf045e0b1a037c6470e0a078c0eb839107320404101845280c3191c1b08705016212dc2a881b1072234f4976405f9c2e03f405784df004a017c35b86c5097e01848f1801b00de0c12030c4df0f661c1401288f5044e07f403783051e25017e3d98bf50c8e0d8495b872b1c2e1c142a992190b160c143778c131e26006c6fd923100c2034402f808081fb009426f80851c2e1522057c033004a02bc02c930a815f009426f808518850096019930b032a00cc26f81370162018c0168025015e0a0c87f80fd22bd02be2ad855f0a3214740578c2517fa06644fb40af850643fc8858134804b04dc03180b1004a02bc10590ff221603f409ac24102ea0d0207ec6fb1072060a057c1370abe018c012801b05ba02bc5f980fd0df624b4438847f094e424c5fa83bb086a3d0c5ea40fd942603f409a8bdc815f006c16e80af075a142209ac6ef02aa0aa2012c34b222e236487f8025026906560198bab0066137c09b8195032e066e0168144832f0a0c87f4195967a1c1409b864706ce142439786dd201e404424a8ba68307176427f824a82eb12dc0aa837e826f008c5d1855f00462e1209ac3ad015f16546f54081923627cc01b406f815e1eca019c4df167a183c70b8605006600b41b387050d92008c32380b100de020409a909317ea10b40578ceb003608844a082470b9a065c2c581b10dce045a057c0b106ce06546e781b1207607549078d48810302c470b802d06ce124404080e1032a373c0d8903b03aa4294907894102821f840108288810312442828ceb1e26006c13c80810b120f340cb89408103006c117891b00460d9c38286c90f660dc421883b71282065c08b86e708a501be05886471c2e00cc1b386c900de02bc67a924b241e04a404084bd128224f2094c0b10c8e008c1b38705087a154c35b86c51b5212e465740af80460d9c8498bf512a60ebc216894107ae1f8400d893d1cda070445e406f8046385c01987050d92373c25b8f770dce33ac789801b1bf6441c11780d10952424c4a9806e8067181401980af015608bc11083de815718ec1b382af095e02ac13e40af9c2e0c0405786c1086a242c28f847517e902be2a98b1f086e33aa019c63b086a2fd409d84730d8207340578fe6806310bc0cd8d1c804f2fd41a6855280470d9c01180270c121b2c27a80850c161cba013c02304361b2c1b384f50e0602c4322901709e63c8c13d88a48047191401181d503c2009c018823106ce02c40d884550fc2006c45e842d02522482018c02302ea060c0f080b10c8a009c22a9093079e496c09b82290fc2381c03782791252075400d88bd08f242540f2860b245a0c62013c60b027e008c0f28609151e00c40f08165016219141458033004e006c12f860d010214bc83385371bea2f22013c085001e008c0f28609151e00c40ea816501620a2c01987e10036097c2fd8bb911b6009c722874f1d25009e936874f004d00ce05883670bbe08a464292ae80630f3c2df92a8804f3a2c2f28e74804702c41b3802d004e00cc0119269069d009e016830901620d9c32286cb004e124c80b90b92469009e1188027006202c4322836712410c6612f83e4804f02c432284550612381c92d8027085a0d9c81884bb025206c2013c1e903b20d9c32286cb19d24adc2cf920f0452009a184ceb3010a485418480b106ce1b2c305802d0e5e403c18c922f22f200cc1a7c14119510c265fa810506110c7e80c906a86132fd43d983d109510c1e20583d285eb14145fa42f38d9615ea178c6db0c9a3202175d21b00c6410213fc9e306f22a0a104ccb31a0900a60148eee82df0e8c6cc91cb0141055e369890f21e500d6042860d043600b438181e3010e35fc1ea821b005a1c0c0f180870c1217ec6bf86ef0c1616f436581eb004200d418f8f4d049e0824175827f09ca27a479e811502ae05ba175c037119247da0abc1d7061224bc0f581570e06102c1788f2d0d5e1b14274824f215a0d62159c241143244dc54440c38d96030a11cc51b0ca508a611c8229006d0ab67a384d51da50aae15a889684eb115422880ad07ad092e87f8a6c846b016400742239c7a390c2a68e26843b319402c8c5c8367127c394863f091e1a620b8c215198d05461f787e8828748543118ec70ce900a67768028825b09ec156411d86f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1447164047808e002c08ac3ff00dd040608084d71e6d04060238d8f001640cc0a6819d1df901be7ea80eb10a90146089805102ee01ba05bc18524bd027e307901e810b002c2c18a051e7d01ce632806318b9014e1fc83271fa9002e01a8165010a38b40398f3d101205b40e18eab0eaa027c00581f1209a27a2005c02d1aee014c79d8073010a38b44048f3d02da3aac0b28113035635d40ce859d1e7e169c77e800b1cea00ec0758d491e6a05bc8fe8f38813f014c79d8499006a05940298f3b001639d40428e2d00e620240e18f3d02da3aac04f8f2f0eaa044c0f8819d070a3bf405b8f332456063479588db1e82215c9758f10816f021471680731e7a05b4755803502ca20240e1819d1dfa07c43aa800b1cea00ec07580531e7635d46bb83750722245c9268f39202a3cfc0b784491e69027e0298f3b09320214716807310123cf40b68eab1a7a1d5437781130386002c73a80eb00a63cec0b280350e163ccc5e0922b068a22f4795809f10ae3c42039c0531e76168c0058e75010a38b401d80eb02ca35d46bb80b7033a06ac77e81011e6a1e7c03983ed1b2901ce0058e75010a38b401d80eb00a63cec01a901f09523cfc2388072820300b42d184072612408c21d86431a9e046207cc02d010e058205bc0851c5a3aac0b38ed100a63cec0058165006a104c051d11106c2028c08d81b0810b002c0298f3b02ca00d404284151cb640b4056c01f0147168c21d8119203e12a467a836108e206c480187b50a7102160298f3b02ca028c79a8085015a3aac05b80351b663c4479e81691da20764045801f02ba356c26585a7001639d46ba8d7704d23cbc80782930b6a29a205bc053082e3cea056c0531e7602140b284991a5102160298f3b02ca021475584171a5102160b281231e7a05a47688035038640e47d2800b0362046c91f81c9209a134465489e90a8612dc1f68f2d1e6e1a4c8f68f388017014c79d81651aee06a40cf81ad1d5602140568441089a112c79c8f350746002c7168d97205a0fb479e8f3702d211944b48ed10fce451c8578d4f09560f8a005c0531e76110479c844d010a067c77e81a91d5604340b28d751aee059c0b68ed11e7a444408080fd07220e6479f8f331e5e119c2a682b701e2002a042c1ad00a63cec6ba8d770e6d014e79b845f00da014c23f8165006a35dc0d4819f1d563bf408680851c5a1e6c079816702da00f47688f3d038602dc0f8810101f23cd41d080fd1e7e0454799812707c613440b0822b0a75049e04787f1222a42dc88c919b031e0ac47a0854d115a11e479c4115838600f40d68627012a05940b081cf010d03f60e180fc820305940e181b91e7e03f683184e7023e08b42c140f99c5a023c6ba8d77089e0e441cc8f331e5e0adc88240b780a606a475580851c5a163c01e847f0f3649ac79b408582ca014c0d48eab016e021476881691e7a03a620c8d96816f07ac0b280531b2e0fb40d48eab033e3bf4086808f1e6e184c20c8f3d0956029a042c05302ca365c20c805302ca365c1f681a91d56067c77e810d011e3cdc79e808509a2029e0368035071a099c79a8f110742012c265910d0fe21ef484e87350796084409940859e7a014c0b28d971f4a184c0cf8efd035a3cdc01a8d7513c60e3413486070c223cd479782db05d219ec1718f4104fe110c79f859f031219b2029c0531e6a059401a838d00a63cd471680851cea00ec72a8753224e3552042c47f02ca00d41c6879a80a7014c1f78f3680a739d40298e2d259e1d4c893924280a739d40538053010a3c42057d0b51da102160778165010a09a4797865f0ec21d9c88a87eb1e6e117c2fa910d09123cf4268858f0a71029e73a8165006a022c042c4191e7a17d479b40818832022a039c16f1e7101be016814080b345f4921403581fe03e473a8e2d006a03a402c8fd280bf134488640598076215201ac10501fe1e6a019c179024d009e2d780b1128611fc26340258336009c01a8033067e003c985860b00660c4c01280351d9634ec6214035967a00d40138c430c1217ec02f4035967a00cc0138025028e0a8401688871a220512019c173006a142459e8e17004a0a2c02c8639051e10d401982530b8617ec96d86310042081403780a708aa09dc798406fa53e19a42e186ed0c72082428f81d103a60d6a019cb3d00b210d4012828b0c7200b4013805f00660cdc3098435004a0a2c147863904ea407c25484751215018621a8639214e0f4c09d8bfb0d5e155c23a932109e9017e21a86390d9616f4305813b17f61cbc2ab8031034e13d202cc027028e009401682e51d9605148cf864d261608e43058c42806b183c304802d0067310c9858025226e0512017c6e106da194438f40278066180401a8059167a385c382802d004e078c017402780b22cf470b8dcf1eee159402f870d004d017e1b081e702720e72013c03300b2181c59e8e170aca3ddc25b8dcf04a600b401a86ed004e009414586f30e0a078c159854103ce3cf407384a9022a0dd41358c8300e610fa02cc02700b2310c01ac5fb00672cf4019872b06c218fc95b80270e0a02dc31e802505161bcc0f1861105660e0a019c025004e00cc0168145226e310a019c02700661b5c59e81ff004a00b40a280350dee148443b87490c1a017c146867f0a11017e36b86f710ee1d242848ecb1006) (ReplayFast.packedGroup 6 0x13e79b8f3d005638b41fc80471d5600f4005804f00de39d2027c0471e6e3cf42698f3f005638b41fc8eab007a134400a8f3908ca002c0cf8efd0ab2043435e8f3b01e601ec3a9875b213a1fac09884f90911012e6ba8d770b3a167c006804f083500ae268800503863cdc02380351aea35dc0bd816102ba359c015801f0116021c7d2861308323cf42698f3f0b3e2574025800d009f4aec73a404b9e7a00140e1815d0212005479c8f37074e01b404980471d56002c79a804b0e86132c16b83351406267439e860d1e22084450440059e6e3b44002804f09ae3cf40c380e9008e00d473a80ad0019013e79b80151e723b440278781237a425c00282671e2201642a58efc80b301b400a8f390126011c755810b074e012439a80471d56012484e91270016067c0978e75041a0292027c0151e723cdc76883a708ca00140238eab021601b4049800b029e0a7c0a68c7b067e3cfc77e8f3304ce3c44024804f084a200439c81f719de3caa027c035012e228400a8cef1d9d00167688f37002a3ce40238eab001638b401e808f009e0014142404f811e01640238eab1c5a00f4768810b002a3ce479b83a708ca01b4049800b07da1e6c1fc8f3d0cee3d040278f3f037a0a7c54687810f1207cc8de87f9084a0fac30b8ecf0cba35ec07880eb1e5e39d414e9142809f002c6ba8d770f4a112c3cf804f1cea03ac6f781a11df9023e02c8e2d1da23cdc26884db09ae3cfc79e81c70b32023c925879a811f16640e380471d5600f400a8f391e6e0e9c232800b015e3cec079807b0ea21d6c85787e50fd64a6c84b8425011e122a057cf37002a3ce400586bd0a86112c84b8e75100234d47ea4059808e3aac716803d1da2042c00a8f391e6e11940058f351dba02fc02c8f3f09a2135c79e859901423cec35e8543212e200469a807e8143071c00a8f3908ca002c93080f30ea21d6c5c787e50fd643643b5927b011f192c2a185851e8101660258cb1000b1fd43fc90330eb6001491d404f8d2a1a1402c401581de39d42208f3b1e6e002c0508f35009e38b4930875b0fd61d448578d3501e6019c0808015129e02bc768804303863bf4047811503723cfc23b8d4c822b117c0508f35013600d488c82b101ce11e47a0865502a102be22f80150202020400580a11e6a013c71692610ea21dfc69a80f300ce00d414f8f3f0b321d344948efd0562023c0da91188103011c7558109021602ba027c0ef1cea005401a804f030e0202080c0a11e6a005400581150ea2498471681870201045626880a11e6a42bc8868f36820303bc73a80e9002903be00a80ef001a061c23885a3082a10ec7f340ef9c5a011c75580a11e6a012c0058edd00dd02b68168187082a02b205fc29f09b61e243fc8cb0814311140508e748087046c85a4015802a39d402180ef1dfa040479f81b9008e3aac08680151cea3cf400584cb0e861dd43be80bf0fb6063c2208f3b07f6164c2b785228203005473a84471aea35dc3fb859f004903be00a80b7833e39d2021c4451e69005679e80471d56010c71680eb002a3bf44b680b6802b010c716800b1e7a3cdc1fc8fd50eae1f143a987bd0ea242bc20e80151e7e011c755854f001a10f435e8f3509a2132c1d0900907ce14941e5846d02ad010e02180b79e6a028621e800c80873cdc79e80b700aa3b4426b80471d560e841f880a10086003479f90090f4a11b43428f4080ab3cf40238eab001600d40bd808b00aa32d479a40b7882e0032021c4cb0086413c3f840a19b0240d44b840159c5a03ac00a405f9c5a09a479740159e7a3ce40238eab1c5a00f400580151e7610042c98461016d005679e80471d5638b401e800b088210f473a81151e69003602f80471d5600340858ed1002a00d40bd838c80bf38b40238eab1e7603bc021800b1661003679d80471d56010c005805f1e7a048c006806f1c59003679d8f3708be005402f8f3d0202048c07780471d56010c00580a10ec21d9c3bc87eb0262122427c8411001a2dba080c05f1e7a3cec07780471d56010c00580a10ec21de4098810102470fd479b4101808e3aac0218f3b1e7a3ce407780a10ece1fac22e848909f2339479b405f9e7603bc0238eab0086002c02f8b311c59017e20780159e76011c755804300163cd434b92431c5a1d8488a8779002a0fec79e805f099a04c200acf3b1e6a490c3b08779222a002c34b8e2d008e3aac02181011e7a0054262805f025e3cdc9218761233244543ae808d00da0e84886894f07921cc436f8211062a355a02fc0471d56042c0868ed11dfa05fc0e4805f1e6d005692187610ef203bc02183c7002a04c2080d2430ec21de407784cb0e8600541e3400d888a39d40778101075e3cdc22f803500aa022c207817b09a23cdc04d800b006a3b4427690c708ee24a4158800d1bde06ec77e8f33066233f2080c47f1e6e0fd43cd840f1e7902de59f807a80a712640124047808e06a473a4047816e38b401d80471e6a0094005819d1dfa04047688d3d09a2014c3cd806e80a7002c2d1843d1e7a3ce40298f3682030404716803b01d63342080c0bf1b1502de0238f35004a00d40f2838c80b33d0415c8f2e808f009402380ef01d63cec7168499206d011e012858f006a011c79e81011cb602dc79d8f3707da117c02c4101801638b434b85a31e75011e0808ed1008e)) (q (ReplayFast.packedGroup 6 0xf0c488404d805a2ab2009c6f3004a02a404284fb229e07ac43b89e30e92004c5048609004617e414d8a830b8a4632009c085002602ac37984fb015201345bf40ab810a47fa054c51309fa2dbc30680a9004a079450440a9804a4814905409583d6003a009c0130de602141248a08810b07940124013804a482c90285af004a13dc00980b1010a025436a82a4812b009c6174013802600b404a4013846a009427b850b0daa1bdc850887110de0eec2539001061a02a400991371a2e2b2c1788aac815329ec1788a70812b2b2489b8a6e809b453c437900110ee1d243ff8871109e129c36a84fd07da150c85087d1012a013412180a90c9a0d92054c60718a5029e3e88aaa80f300b456840778a3646c2030c6e90de6184c30580c50e0e412a015c0250012184c015860b001100ae01589c880b316f42fb806080570024307804f139d007e1b3818880271f4401682151331002600980a7139e002432889cb0b861924853831c8013007c00489c913a21b446d8802b00b1007e05389cf13a201dc43b87490cfa11fc4379001003e270c8a089c51a5e004a015c9d1014e273c03b801310de400400f89c32282271443b87490cfe0b748548563041602aa009c009139201dc437900110ee1d24438884f094e029c4e7801f1386274444d89cd0b5e193487a87d1260219fc33e85730aea0efc0fb87fc8013183403b886f200221dc3a487fb014e273c00f89c313a21b4444e889b137e141c00989cd21ea32f432782f1005647a42ba8487056e20443b98751031602a484b876b0846101400480788153227403b88770e92029c4e789bf00262734327886f200227443688cbd003e270c28391e9056e43d42ba889b0056121c8b390b105e2271438286430c9a00943658871109e186c30f85bb04e2463472889bc802716f430b89bf13a2007c4e1850700ee21bc41088770e92029c4e7889d061e27142bc82a3086a4b6c32483b5017a270429e85630ae615d42ab81c90152109c400802305021e8400981f311223b5433e867f07ba121c4194013803e270c26d87a100260ab2054cfe309b63bd2053c609004a27244e880a7139a02a402cc059130902a603b8871060606ca053c635139201dc4379001003e270c4e88059130a02a44e291410c923d5202cd13700b101de8a789d0803f029c4e489d100ee2734012801f0bf24ca44e5841d223d007e03b89cd014e27244e8801f0c12273c4e084d1113a226c4df851300563ab474291e9090e12040df82b7032101de01289c11a6e01da053c02d13a2266489b89850162453c43d87e310e2213c25386d121fe0d8c10589cd00361f7c16e838f137901de2ae89c4809f183c6ad89bf0c0a272c4e180771f4e19441ee8911009e15bc7d083bb078611fc336903f13ed02963078b7a814738840b8405f8e4a017a018c63700610286382831e813f18ec09640978cd24b4a04ac6d90961023e36580b2810f0fb42da40858c7e0ef2040cb7500f7182c0128b7d0c12008c040860900f62dea040cb7b06c21cb417985fb110a499203dcb5914a60b9489f85fb16ed01de2d68651110e222444584a7102a1d24848878f07de19f2037c6e10ca20db48f2405f8e4e0d7202dc995147e04ac53e4059805a266202ac5310049013e328846910ba19f2025c5bd00c1011e39280248087127c01240278c9a191c013403583d60092015c64d00ed007e2c78024802b1b4c25985e8801b03c4139803f10f9002e9368e44800b011c01a8f37000a00340058015082e015200ac17b082a20f4051400b801a00140e18f371aea35dc716800b07f23b7479e817d0b4644d433b8f41089203f41c88f3f0e363cca005c0471d5600f400f80151e723cdc00584ea801b007c79b80151e72011c755800b1e76012c14287f90eb60034716803d068d003600a8f39003e3cdc025804303ca011c755800d1cea067c77e810d1e76024c015800d1cea012c02181e501d1012e0068e75035a067c0028f3707da1e6c02a90f91ae5010e79d804301e603d402f4043802a3ce400f8f37050a1fe43ad800d1cea025400281c3008e3aac0058d7722a638b40bd8fa501f2001400580471d56005479c801f1e6e0a143fc875b22a638b40bd800d1cea1fc48de819f1dfa043479d8093225e3cfc273802b814e3cf200fc4d1000a070c00a8f39008e3aac005802b1c5a00f400f90b502fa0204021811f1dfa01bc2cc85a31e7e3cec3cd81b90a9a03cc6ed401f805638b426880051e6e3cf41fc84d31e7e012c00f8fdb03ca00140e18f3700b2492c73a8f3b00b6028479a404b9e6e3cf42698f3f005638b426880050386012c02781e502c247ec27d404f9e6e3cf41fc80050386013c002811f008e3aac01e81c3002a3ce479b83a700da024c00580591cea02540cf924b1dfa3cec08680f3014201ec79a875107621cc40f98036809f3cf401a8df5013e160c00680b708a5012e79b8f3d09a63cfc01584d1000a070c6ba8d770096013c0f1816103920cf4037c4530109013e268802b1e6e3cf42698f3f009600140e18015009e4a5c6b485591e7a134c79f84d10b05013e00281c3006a13440158f371e7a134c79f804b03e238b41fc80471d5600f400a8f39074e01b4049800b02a6013c02c8e75012a067c77e810d24963cec20d80f3076201ec314803680b300140e1924b0019) (q (ReplayFast.packedGroup 6 0x29200bc0250932010400b86cb0d92011c02286150bc6014c66d8fe1196e336c0398cc1008e1b2c38a86c90e26112c00e82af195a0094149865f09261284043876103ba44c40738cd705aa32ea029c017008a011c029807b1b910116364804480831b240208413008b168c022817d0a81011636487a50b46032429b40418082181c00b804700a63724023801700e601ec6608cc9199e0adc03683f1199a10f42258cd3195a119402280ed052620d40df87a519bd01ee02380730e2a1b2438983ff07f2378c6d3844b055e33dc149874f02ca021a029ccb71ac60fe46b540418d961b240298614802f09740208dbb198a00142048017008e36f41fc86771b9101060208cc504ba001400bc0731b4203c46e886cb0d5a1aa43648e111b7a0fb400b404180e6097435486b11b4233140028dbd01e201041f983a1008e255c30384130ea21d4c6e490af12e2373463083531b6e01ec3388d8d10ea06941a181091a4e07440b184d10eaa03aa03dcdc9198a01cc6d080f10d5e370466a84d109ae349c6b485590d7901ce0408dbd00f6011c1fb8dc500f602fc34a893b00e622ea081cdbb089633c205fc07b0d961c4c00e407f9b9a136c693407b817e040c0b283ed00f61aa435886c90112097c1328cc5000a35740fa803f00fe1d4485d824d1b6e0d4c88d8d2702fa34f46e480eb123213f490d40bf820607b40ed86a9072605941f6807b0d621abc6db8123198a097c1328353000a35740fa803f00fe1d4485d911b1a4e35a42298583017e3732091c17b083206046938dbd1b92135c0754103820601ec3648269028a097c1328073198a00146ae81f1024637240a38008824700fc1f68413081a16640b78dbd1b8a36ec6e684db01e60e846938123021242d20a3c7150e1a1c4c0b5816d1a4e34f4057414580f61b240a2407380f61aa435886af038a071c0e181c106aa37342aa81d900e505160f582bb070d041e5df864d17790366357858c80e71b2c3648072817f1b2c364821c810309a4662407b84be09a40408607008e01ec06c80e3028a04da03dc07b017e23ac13740bf8102181c0238269020e01ec05f81ed19ea04da05fc0810c0e01ec0ef86c9017d041e185807b810218040a386cb0d9205640aa81070d5601ea0aac0810c0e0554023415982b2051c0e282f7070105660a386cb0d9201ea0a3c14702b2020435883b2828f02041298607008e051c0aac269026d051e3658713003a051635686a9117617ca040c14702e2097c0a28155010200920b9c66d194e37420aac6ad0d521ac436487130596491c16683532436329c6ef40818d921b2c0a3826502e202040aa8614828b1b24365814704ca05c4040825f0c2a051401281558a4e13bc0aa901c828b1ab435486b10e260b2c0a241718d921b2c0a386150e2a1b3417d81e3004a479c1d4416f882610346de8dc5041e36ea0aac30105ee125a0a6c6590299054e64f864d194105363288ca2828f09a466286950c2202960528dc4828b491c1a9800e827314ac01240a5814a011a09bccc5025f3714052c3f71b79020638a8713067607ba03dc2eb1b6d01be13d92471101011e0a38b77027201bc52986510cf2178c0a6812f0d92011c1b3801f0e3219b46e94047808e04ba037c137028a2dec037812f0102164410a831115e21ba423e406f80de01ec5ba802d221e00d4558406f825e01bc052414d826e053401a8b590e1204bc38b81530e462dea0a9c1530c8e294a0a9c2390c9a18e45bc41518ca208e20a6c64316e9051e302812e828b183c0974139814a04be01281eb005a2a745be807b025e2dd45ac90ff0416084c8a74137805a2a72077c1bd09b603ba09ac2151e41026e11b825a8133026404d8cd8811b179400240119cf202340088e8081fb11840df80fc812f025c45240fd81fa0dca08ac6510b5a0cfc8a78015202644fc885837d10ee0aac3ff874922621e3c89d845f01ea045207ec46f01f904ce1a48b84826300b45298131004a0f0c51992570056145409586051ab6297c22b8a568263294c1e18a650a261bec164887114be12942538f430ba629842d582a3090a0da43629028825f294c0168b7d16ea44dc54e412d8d5a1b2c423405980b210e2094c0590bf9049e02c873e824701640c9411b80b2123208ac0591af9043602c91908203016440840fd80b2459a07cc0590e7103de02c883081df016439d40eb800e372206bc66d01ee11d421e880a8143085472c403b8076319a049c7010529023673c8c7705223c6a003c0071a19016602c808d1a65024631c842f0ad618aa046c09101de0284049808d086a02c4746409181ae23dc3dc80a101d6023404888b3004a305c680802d11862ab424f86110659035e459808d01d61ee40488d010c12240a050c0d700b2028447f40d791fe035c481860911ed03be474855d11e103ae01a88e281d30d5c16a835481af01640498091059e453a050c85119f1016648380250d921c9402c902f201e024c04680910e0a1aec0588ced014233ea02cc035005a079447488bf0e4a024c0468091113a157447888b311c6035c30489031a021edc3f780590c3e23fa06bc08d012204ac14c88f68143430c05040c581ca0b1205fc54113d2372205ec63f22b902de04c809b01ae036456a40b38a4e0092057cd0d1a1e1c62056c5df1b5102ae7ef8ca08153) (ReplayFast.packedGroup 6 0x11432385cf06be0bfc0db801b041615240534045806a00b403e8063008a453c89b887b235e2ab203ec02d153644dc031ca51229e21ec3f1838f008a018c8a7886f2002298c08a8a5f04a61b4419f82e905c601fc82f871d06de195c03e407fa29e21ec3f1838b008a018c8a78a6305c60ba408a8a5f04a621dc3a4833f06de1c6c33e846100fb03dc0024045805a01f4022914f10de34cc42784a7004a29844588a3314aa1b447a187d109820eec1e083c5062e0afc873407d805a0094699851b008a213c2538aab1e860eec873841d21da18045544045804a18d43818045093e0302027c98f009e264a03dc215014500060008c8e80e70004056401f8002007a036c0010169019e00084f480bb0004346405b80020b0a029c001201d014600087f68097000408b4045800234aa021c0010e31001e00086c68007000c04a80248007010c00680030046001c2ae914f10ee1d240228b2d148a00941798b5b181a17ec59440458006010c006855d004a1b44179833916b5010e00185fb000e000c2de92c3086a00943218bfb04b2429c06b852d0095001e304800380c6021401a80471ca6010c0018035008e394c0218007008e394c8624043808a010c59390c516b501164d990c513b9010e82988710f8e39c2020c55d0019005e2878046801b00d40068043008e005c0288bed0c1e2fbc0208bdb16b6182c0548bea8083010c0238017001a183c5f78d5b17d2120c0288bed16b601043058bea8083010c02383c313cd005e0168017154500ee92b8024802f00940f28041008a00ac00682150076014402986a1002d014e0228c3b02a230da022c025008a2962028c6050019011600680430c0a00343928e8300020104022800d0e4a007c3078047191a322c631849d18750116000800d0e4a007c33c866d008a009c6444045800219446e9900e8087184c0064041801a182c5cc403b8c1e00365d08041001a44dc021400d807619e4006404194b201040118b98808329640208ba1229e21c442784a70da20d8a020c04114b22e8401d8b9d0c122e6431a8703004a44dc5738aa28083000401d893f0d1a009201dc03516be2e8401d8043226e29645d0914f10f61f8c0208abe808700b4551403b80762e62020c20b005a00ec5518ba121fe2e6201dc03b173e008c2fd8a5917420b9489f8b9a807700d45af401d8786011a00bc613008d00365cc8609173d001e0168aba800700b454b40018006001c0288003002e022400684f700021aa436486af0c0e09846e88dbd09e20072003c003002e022400680010d92001c268860704c237446de801d811a282a003c0070019005e00b800d0d920bf4001800d09ee13440c080ea802f003427b80030d9213ec268903701d500360068003082e1b2c36480170c2a00043868073017a009200bc5e300060034133841704c2005c041902d1b91005e00180731b2e35746d0800507d233c2006c00100e61c34389869900061aa43648dc9083209840964001804a0004023800d1b8a000c6de83f507de005c6e44001801a37140398da10c92000c38a870d0d921c4c3668419082236f44168dc90b5236ec07f81230002158c6c68873001217d467881a904ce02bc6ae82a7051a016a006c499000600340398da10d961b2402382670c2a35746de82610bc600141f48cd719e2040c3d58d9708820e841f887f91b823724232859702fe01fc1f5400d893e36f4001800d0832011c6e283ef002f103c6dd400d9b8a37240068dbc802b0fec023400d87ea0032001c0030086000c3088137008d00363088046800700ec0398017198a1d0400e8047002a003436586a90d621b341358607010a3714002867b056a374402280410ea21d4c3bf912700063734630835300a6215c0d4823d105233c2029c7150e1a1c4c05780531972364426880ea800711840014053800a1aa43588d2706ae042c0b387331b6e07144324041802e007466280730e821c5438687130081011602380730e2a1c34389839d18c2373423080030ea201067e9807d19e200f40d480ae8007019c38a870d0e26000c0808d43037a067469380af039200f4268816f01d500ee36486cd155a01cc00b8cc50e8200740238015001a1b2c135820b0c0e001415a803b02ca46ec3a8875921764374177828b008232945dc80530b5a07cc050909e80831484122914f20b607ea01dc6cd155a1b2c38a870d0e2600ec057803d126e319c89b8533144900ee36586cd00ba050411e81a9051600ec678401d998a005c097401580e63682006c0171b8a09740398017198a1d0400e86cb0d9218541f680150f2a36846ae8d8d008200346e886170cd9005636586c90c2a0fb411f807304a236846ae85710eb61fac0228015051a3634012858f08c637444fc845b091100562b8875b0fd61d4c3ce8751215e00fc0398da100da00fc0398da10d5a1c4c33d8dd125ae25946e08dbd23f200540ab85b7043d011636586c90c2a0fb46ae85710eb61fac3a887e5215e00fc0398da1049e0944356870d0e26011430b862d00f601b433d8dd113f2259423d80d91b8236f46e690d9050a36ec26881cb18c901ee35687130516037a036d059018e122a029c6cb0e261b3493c8ce108b101163648172803b331400b801c808300fc366867b155a0ae4365905912ae08543ad8c4d0fd6157c231401d8c0e)))) (q (q (ReplayFast.packedGroup 6 0x17608992888073000c01c833f02ca184c47e8d9704c209a47928e8f000a21347b84039800603fc0b2805d1ab6184c65c88fd24be365c045823b1dce3c9475d80391f2201a40b4810b1f5616647d681bd1f360e84235826104d200147b88da503ea0ad4093405d80060594946800302ca03fc02e80390c26022a02ec05d04c2001202ec03500063e94773805d1f5605a475d8613013d017601a8fa51dce059494381c51f0a0d0c160921501fe3c644ad8f090222071c7d6840f1f22017479282631b4a02547cd405d868604a41d08f9a809b1b6436d8b90808b184c00140418c16000a01bce1b016e3ada018cf971f5e02fc7d0402f838a0e02013cb910ad22d1a011c023004e39240588fc2804f02bc05d8e4c80473eec72380b51f6d006e71b8f87016a3e0200cc605000500263078003804a07ac016803700e20174020802f00de002403180190102006c2fd82390005006e0328071067e01fc2d98c0d10be21842ae884f102a45d4876878f07b2480200cc06300de01c400c809d003601fc3288239000616f41728c0d10be15743dc80a301220a5a00dc63900e2018c00d806e8033018c038806f003218e400dc5fb011e000a00cc63900fe194411c80030b7a00c45fd855d01450026037803700e20174020802f067e0d9c32380230006006403f86d90ca2009c03287030012384c105821900360b7433f871f10be21843e388151a620cac1fe83c1062e04a2004c12b00da002200cc023000600640208025008a009c0324045808a025a020c05d009900360518639001a0294360813a805f021c02e8037009a01c4020808900fa15740428063005e0b7400d820b0e8d00be2bb802f1ede019403f86490189021657b82e5010a000a043c02d00dd01760128037005a01bc30480030132021c3e587f300ba423c031408780ba018c304800321de04ac043409981b200da02ec05d0aba026206cc6090c22036206fc0a317f5034605b88a91d6d031e0638223016e3e7c782854d1f3102860688eb4813f3b9c7d5816b206e38fa04dcf911c7e02ec7cd407b825601ea009c09b0026027c05088de818f031c7d140d9803a000a06bcf9701763e82068ce1b01763ada064ce8f1ee20a4c79240c79f5a153478440c58146488a006c0a30019011e20280468187100c02340c187b6011a05fc3ef008d02f61fa804681770fcc02340b787ee011a05ac3f9008d02c61ff8046815f0fc402340ad8802011a054c3dd008d029e2868046801b155c00640a58ab20032051c435001902862bf800c813f1604006409b896e003204cc7050019025623580ee812718e4062409184da3362047c21504721924960826d052a024c08787ba811b011c3b2815f123224cc820408986260102043c1e50011021601785fb00fd000e0018bb28103000c083407f80062ee203ec003243501c60018b6a80df000c557406580062ef2031c00314c901360018bbe8083000c581403780062e3200cc0031211004e2aa800c801f05340a94003801e008c001400f810a00644e480130da2003c2ae800d0e0a0094001805d0a2e414c43b874910e22064891820b025600645d8905d0d4a3abc06e400f80322e12001c025009a01040318563001e00dc304800280c700dc00785bd253221ca007c04d006e0194031800e80cb013401b8063067e453c437900110ee1d243ff88710f8e1b4402680370c12004c2ae800d00de01c453188b114c217ec8cf91db197a45ec52f82e908c20dbc4018065240101c68a7886f200221c44278071120a2eec32185fb176e0e948ba86b70d821b1425f826d013617040474071a29e21dc3a48c0d05ca467c2fd8bb480df453c437900110ee1d243688a5111c22d9c5b4919f23b632f48bd82e105ce03f2031c72d0aba003438280c2809b01bc01b8609006e17ec8a788770e922e1c52a8c0d171500de01681330026009401b812b003207944e44037a29e21c43e3801310320cac19786a30d4a00dc2ae84cf001a0eec3828025003229740268bb10e52348c31f8050809b453c43b8749003207ac1df8b63175e0ee47fc4037804a079428b802a8027009401680630046004c51b804d155a00dc555919f05ca01be0f58b5a806f00b40268aad00c6008c0098a3705e62d6c172913f0bf601e2009c041004a018c016804d155a004c2b191db155616f494c8063004a01346198013805a2ab40018aab006e004c289851703d612dc02389991cee003a001d20f1d86008c31b85bd05e6183404d83df044a45642fd80030a5e0c1c09085790a221adc4798352806f414c43b8749241e3b0c01686170c9a19f423f81eb001e381c10b85fb006e17041368a6b1551018e0168019154d013600c8609005a2a9a022c5c301320344070827b0855006600c914f10e2213c2d78045009a43fc10584a70249006602690ff229e006443d87e300c6011200cc04d003201143238071016e00d437983670162007c04f872f00de02ec465859b0a223892038c0710089018e105801b05fe2afc5b3404d805a453c43884a7009a029c105884f155601142d78124809b0114381806300de013402e802480df453c43b874910e2129c33c80450e06014c05883670c8e1bcc05b872f00de082c00d809f05ba1a0423f8f23114901be05883670c8e17542ec85ab077601bc04888a480c700b48a78871094e) (ReplayFast.packedGroup 6 0x3140028023006642ac1a840239d523b0475b82150bca312200fc00b002a01fc044807101f60104040802d063649e40504011802e09ac3d08010802f00b400a807f0102365c134826704c20044002801700ba007a010c0250082006404480150102008c01c8267004204f4626813514f500e601280210032022400a8081027a38ea011c089003201340328041002a020427b8167004204f46298c4d14f630bc10a851b0fba208c2a284e3071500860328041003200843288c4900ee29da010c06506f2295200fc00b067e3ac4733884d1d51006e0768546802f002c038882f00b60d42009c00b00e203a2005c009002a01040058023027202cc03e80210026056c4a980e7002d004e00c801500a201040058023027248fc27380b300fa008407080cf01c633d400b8c0104ae004c063801b075e37b400f80c080470054011807f0049008e65c800a8043008c00a800b008605fc942400b804a0054044808100e600b400c802101b200ec0208c0100a649e42d1804b000e2c5c022803f0016097c3ca80110139002e0168073002a020403f85a3000e01040108089003200ec06c80391802014c93c8b17008a00fc0f4826b010a027c05280d10015011628188af262900fe00a80811f0202dc71b403b802a168c0108081002d00860108035881e0052010c269002a168c0104029802a01fc0408ee11f2a136c0144021800e00fc00a807f0102365c0399093167635cc47e806700420a1c008809d1efe02fc7c0402f9f4200bc7c6401b808a254c1d788ed04aa09aa00ac09b004a006c28180e301a6039402280410032002401680730112015435981e502c201b412b8015006a3e4c984823b00a602ec17640358036034c0228493000e02f405680299f1a08ec71d40158036140c0228009005202bc00a80070f4a11d47cf8fa10e363e02014c01b008a140c020804f1f0d009e22580068037006c0228009004e07947f34027803605940228007004e05ec0c0826904ce09840148f731d7a03d47748007003200241f28f9d0a8e27e422f8f87019a0af47ae402980320114003802704c200140358267003606040bd80830052010400a80bd004a01cc04481dd1f1a3b8c75b8f2112a6042c02481f500be0954469839f1f3203e42d4845d10020eac21140298076006a013c0271c8202dc7ce4027815a02f471d401b8036008e04480248037011400c8009005a008c01480df01d640ec280801b01aa07140e1806100be095c0668fb101b6009a00dc045005a016404a80cb00c232e400d4029804600640228041005a032465c81e9007e0234984823b010e379404f402380de002402281051fce032465c87a50032010401f81d90036099c04c823b04d20984045803511b600a46c18a56803700fc0208019005a006c98480350045022e064803f008a010400c823b006a00a45c8891d000901be02280091fce01cc02a86b300a5006e6f2809f0035017e037805e810f022c04380ad017a3922045ce4b1f8202d47e540879c9a02dc7e1405f808200fc0458035009e021c02f8f9281370324012408d806a022e0458fc31f9602fc7dd408b81163f040578fb88117005405e8fb680df0104600405f80be029c04d406d80823004010808d00da01bc038803f006a008c0f281e9011502360398054809f026c00e80b08007013c0014035806a023201dc03b000503b601a823281d700d478c406180c2000a02fc05f0005039e01a811881bf00d40a140d9806a0472064d1fb0005031601a8432818300d41cb40bb806a407205cd31d000502c601a9040814b00d457e409f806a269a04ec035204d026e01a891881334a340014097a05e000a04ac035250d024601a876e811f485c00140899ab6000a043cdff0005021601a875e810314c4001407f8a6a000a03ec529000501ce392800280e31ba4001406f8dce000a036c6e5000501a601a8b5c80cb00d45ad4063806a2fda02cc03503e10156825800280a31bfc001404380aa000a01fc03506f500f631c80de800f000c3098003000e00ec01e4007807e099c001803f000e371c01686fd0c16005c0398323224100fe02180071e4a38fc01f8051002d010e00381870079001e0018605000d00be007801d0b89001e7d5803d1f3602d40578e3f1f2209a47b8804304c2099c22280051e4a3e8c00380591f0a0b641688faf1eb616842f2881c800f00d47d580b51c7e00f4003833f02f600bc37140079f5602d471f82691ee2001401e82ab0f4e40cc003817b03023b9c75d84d7029d01661d3817b03023b9c02c8eba8087000c7d580b51c7e183c1348da51d1e3dc401e82671e4a03241308005056a07d41f492b1112e052c0608faf0cda185c02182d305b23d6c7c281f906d621fa021c035067e19d40a4817b0dc500f6001803d1f5600647cd80b5015e38fc7c88d97047609a4747860f04c2099c3118f71000a3c9405c8fae807b000c305803d002e099c001803d000e424c3078d9704d203240278024807b010c75d840f1c7e00f4028c003081e38fc6e380070dfe012c4a68e8e8097113c0284043805a371c01c9037002d00e66a4930900061bf42ed804a800f000c0168045000e00e463f809f1b8e05940d586ff0086005c2ee9308800f000c0038d5b0049001e0e1816502ba32e408f80030dd2371c1908007008a00e404d85db12a5)) (q (ReplayFast.packedGroup 4 0xaa001c089009a005403f80810016000c095802102622a2a010c00b0112005404084f70ca204c454084ad0152133c40d881f0ffe1f3470a85e6803f0044000800b004a010400a8081005a007c0988a3a803f005c012808900320134020802d1552022400a8081005a194455390910b5a20dc25387ed10be179c8c680a900d1005e012801900220004020802d155a298c044804d002a01fc015812b0156022400a80810b1e13dc095807b12e6018c63984ad0152133c40d8817103e1fec41087e30186011c26e846101e615d408d82df071d004e000855d0022024c31c80250032022400a807f014600f400682070d8607240094011804a01cc09f842100a5000601280410032022400a8081005a01940008acf15a601e45648651009a16b4054878f0a8a211440a820b094e2184848918d0776037451b4001800200940398019012e19b42e28dd300a5000601280650082006400a807f000227f450089fb02a22622000c02500ca010400c8089002a02042c78021000229dc53a8a7b14de22d42d680a90f1e309c42588150aea15bc2b987e310c2410c99285610219000601280150102005c0088001006e009c05040018016108403980410032005403f8071005a015c0d78067000100460128017003e002c020801901120054008825f0182) (q (ReplayFast.packedGroup 3 0x41308035000a0d4400d80130005001600a808100fe365c044802d00ba07240d885a31675000e0058025003200540408089008200bc130800500ea0d4404885a30b32001c01880bf0bca00a45c84001804a004400080150102000c1dd801d001a15b4009802500160064044801b0cea03841288351011e02e2006c3bb004a010400c8015010219b400780d71c89000e0008015004a01fc0208017003e15740018651001a0084011400d804a0044005801500fe022403880fb003219b400d80a3001a18c40e48f4e8047005403f8081005a3e5c9848ec08007009400a807f00020064020801100062eb47ef80218256) (ReplayFast.packedGroup 0 0x2400580250032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35579 : (runProg 6 (evenMask 217) (s35579,get4 s35579 0) p35579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h63 h64 h78 h80 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s35579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4865 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R Z5666 u106 106),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6660,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z166 u20 20),Z3875,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1070 u93 93),Z5279,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2036,Z5819,Z2036,Z2036⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6982 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4408 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),(R (R Z5428 u29 29) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2247,Z6092,Z2247,Z2247⟩,⟨(R Z3120 u92 92),Z7347,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u80 Z583 80),Z4768,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1604 u127 127),(R (R (R Z5543 u29 29) u93 93) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2440,Z6428,Z2440,Z2440⟩,⟨Z3424,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4889,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,Z5699,Z1888,Z1888⟩,⟨(R (R Z2744 u54 54) u61 61),Z6758,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4022,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1110,(R (R Z5331 u29 29) u93 93),Z1110,Z1110⟩,⟨(R u102 Z2071 102),Z5854,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2945 57),(R Z7019 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,Z4492,Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5464 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2263,Z6184,Z2263,Z2263⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7524 u28 28) u92 92) u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4792,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5564 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2497,(R (R Z6494 u28 28) u92 92),Z2497,Z2497⟩,⟨Z3498,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R (R Z5208 u29 29) u93 93),Z932,Z932⟩,⟨(R u102 Z1954 102),(R Z5769 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2813 126),(R (R Z6844 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4274 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1146 7),Z5356,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2141 46),Z5986,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2961 121),(R (R Z7136 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4582 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1355,Z5484,Z1355,Z1355⟩,⟨(R Z2294 u106 106),Z6252,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3325,(R (R Z7596 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4816 u29 29) u93 93) u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1720,(R Z5588 u106 106),Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R (R Z6546 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R Z7777 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5231 u29 29) u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1986 7),Z5792,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2842 63),Z6874,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4369 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1186,Z5394,Z1186,Z1186⟩,⟨Z2213,Z6020,Z2213,Z2213⟩,⟨(R u57 Z3033 57),(R (R Z7249 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z544,Z4642,Z544,Z544⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5514 u29 29) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z6368,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3375,Z7655,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4834,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1782,Z5620,Z1782,Z1782⟩,⟨Z2611,Z6600,Z2611,Z2611⟩,⟨Z3617,Z7814,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z4870,Z859,Z859⟩,⟨(R u116 Z1856 116),Z5672,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6676,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u84 Z187 84),Z3883,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1075 u93 93),Z5296,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2052 u38 38),Z5828,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2914,(R (R Z6992 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨Z387,(R (R Z4416 u29 29) u93 93),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5434,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2251,Z6124,Z2251,Z2251⟩,⟨(R u126 Z3197 126),(R (R Z7357 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4774 u106 106),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5547 u29 29) u93 93) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6448,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3430,(R (R Z7738 u28 28) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z4895,Z897,Z897⟩,⟨Z1897,(R Z5755 u106 106),Z1897,Z1897⟩,⟨Z2761,Z6775,Z2761,Z2761⟩⟩,⟨⟨(R u102 Z289 102),Z4036,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,(R (R Z5335 u29 29) u93 93),Z1125,Z1125⟩,⟨Z2081,Z5866,Z2081,Z2081⟩,⟨(R u121 Z2949 121),(R (R Z7085 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z455,Z4502,Z455,Z455⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5468 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2274,(R (R Z6196 u28 28) u92 92),Z2274,Z2274⟩,⟨(R u126 Z3304 126),Z7538,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4801,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u1 Z1674 1),(R (R Z5569 u29 29) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2501 u110 110),(R Z6508 u99 99),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3505,(R (R Z7758 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),Z5216,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1962 102),(R Z5774 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2825,(R Z6849 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4286,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5373 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2149 46),Z5994,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7167,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z503,Z4594,Z503,Z503⟩,⟨(R Z1365 u28 28),Z5490,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),Z6264,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3335,(R Z7617 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4820 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u38 38),Z5596,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2550 121),(R (R Z6554 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,Z7783,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5248 u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1993 7),Z5797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,(R (R Z6907 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨Z334,(R (R (R Z4383 u29 29) u93 93) u106 106),Z334,Z334⟩,⟨Z1202,Z5409,Z1202,Z1202⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨(R u121 Z3048 121),(R (R Z7253 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨Z1553,(R (R Z5518 u29 29) u93 93),Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z6384,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,(R (R Z7688 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4842,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1790,Z5625,Z1790,Z1790⟩,⟨(R Z2635 u52 52),Z6612,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3633,(R Z7826 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,Z4874,Z873,Z873⟩,⟨(R u116 Z1860 116),Z5678,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6700,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5307,Z1082,Z1082⟩,⟨(R u102 Z2057 102),Z5841,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u116 Z2921 116),(R (R Z6997 u28 28) u92 92),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4434,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5439,Z1235,Z1235⟩,⟨Z2255,Z6136,Z2255,Z2255⟩,⟨(R u126 Z3203 126),(R (R Z7491 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4780,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u80 Z1635 80),(R (R Z5554 u29 29) u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u46 Z2455 46),Z6460,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3443,(R (R Z7743 u28 28) u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5193,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1902 102),(R Z5759 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2770,(R (R Z6819 u28 28) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4197 u29 29) u93 93),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1129,Z5340,Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z5960,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),(R (R Z7118 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4568 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1322,Z5473,Z1322,Z1322⟩,⟨Z2285,Z6212,Z2285,Z2285⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4806,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5574 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6520,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R (R Z7763 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R Z5222 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5779 u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u63 Z2830 63),(R Z6856 u99 99),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4329 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5377 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z6004 u99 99),Z2189,Z2189⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7217 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z519,Z4604,Z519,Z519⟩,⟨(R Z1388 u92 92),Z5496,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,Z6280,Z2339,Z2339⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4824 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1750 102),(R Z5611 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2570,(R (R Z6566 u28 28) u92 92),Z2570,Z2570⟩,⟨Z3575,Z7793,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5269 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2007 71),Z5803,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2874,Z6953,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4391 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R (R Z5419 u29 29) u93 93),Z1206,Z1206⟩,⟨(R Z2239 u99 99),(R (R Z6062 u28 28) u92 92),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3069 u127 127),Z7262,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4666,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u63 Z1572 63),(R (R Z5524 u29 29) u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2415 63),Z6404,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,(R (R Z7692 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z809 80),Z4846,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1820,Z5634,Z1820,Z1820⟩,⟨(R u116 Z2646 116),Z6628,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3644,Z7841,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,Z4883,Z884,Z884⟩,⟨(R u116 Z1864 116),Z5689,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2735,Z6727,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3990,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5324,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2067 102),Z5847,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2928,Z7008,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z422 65),Z4462,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5447,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2259,Z6160,Z2259,Z2259⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7508,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z638,(R (R Z4785 u29 29) u93 93),Z638,Z638⟩,⟨(R u80 Z1646 80),(R (R Z5560 u29 29) u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2487 80),Z6476,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3449,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z909,Z5199,Z909,Z909⟩,⟨Z1914,(R Z5764 u106 106),Z1914,Z1914⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6840 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4240,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5345,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R (R Z7131 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4578 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1338 u92 92),Z5478,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2290 u106 106),Z6232,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3321,(R (R Z7591 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4810,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u99 99),(R (R Z5579 u29 29) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2524 57),(R (R Z6536 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3528,Z7771,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R Z5227 u29 29) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5784 u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u63 Z2836 63),(R Z6863 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5383,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z6012,Z2204,Z2204⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7228 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z538,Z4624,Z538,Z538⟩,⟨(R Z1392 u92 92),(R (R Z5509 u29 29) u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2346 u110 110),Z6356,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3357,(R (R Z7646 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4830,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1768,(R Z5615 u106 106),Z1768,Z1768⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6580,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R Z7802 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1050,(R Z5273 u106 106),Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z5811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,(R (R Z6972 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4402 u29 29) u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1210,(R (R Z5424 u29 29) u93 93),Z1210,Z1210⟩,⟨Z2243,(R Z6076 u99 99),Z2243,Z2243⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7286,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z576,Z4688,Z576,Z576⟩,⟨(R Z1600 u93 93),(R (R Z5528 u29 29) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2428,Z6416,Z2428,Z2428⟩,⟨Z3415,Z7700,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),(R Z4861 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z5643,Z1827,Z1827⟩,⟨(R u116 Z2695 116),(R Z6642 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4866 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),(R Z5668 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2700 116),Z6664,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u84 Z181 84),Z3880,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1072,Z5283,Z1072,Z1072⟩,⟨Z2047,Z5820,Z2047,Z2047⟩,⟨(R u116 Z2909 116),Z6983,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4411 u29 29) u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1221 84),(R (R Z5429 u29 29) u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,Z6100,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7353 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z585 80),Z4769,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5544 u29 29) u93 93) u106 106),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2448 u127 127),Z6432,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3425,(R (R Z7735 u28 28) u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z4890,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1893 u38 38),Z5702,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2746,Z6760,Z2746,Z2746⟩⟩,⟨⟨(R Z270 u38 38),Z4028,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1116,(R (R Z5332 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u102 Z2072 102),Z5857,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2946 57),Z7031,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨(R Z1282 u93 93),(R Z5465 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2264,Z6188,Z2264,Z2264⟩,⟨(R u126 Z3301 126),(R (R Z7525 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4794,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1666 1),(R (R Z5566 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2498 80),(R (R Z6496 u28 28) u92 92),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3500,(R (R Z7754 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z5210,Z935,Z935⟩,⟨(R u102 Z1956 102),(R Z5770 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6845 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4275 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5358,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2143 46),Z5988,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2962 121),Z7139,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4583 u106 106),Z493,Z493⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2295,(R (R Z6254 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3326,Z7606,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4817 u29 29) u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1726,Z5589,Z1726,Z1726⟩,⟨(R u121 Z2544 121),(R (R Z6548 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,(R Z7778 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,⟨(R u84 Z1008 84),(R (R Z5232 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),Z5793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z6878,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4371 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,Z5398,Z1191,Z1191⟩,⟨Z2214,Z6028,Z2214,Z2214⟩,⟨(R u57 Z3034 57),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z545,Z4644,Z545,Z545⟩,⟨(R u126 Z1544 126),(R (R Z5515 u29 29) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,(R Z6374 u99 99),Z2401,Z2401⟩,⟨Z3376,Z7656,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4836,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1787,Z5621,Z1787,Z1787⟩,⟨Z2613,(R Z6602 u99 99),Z2613,Z2613⟩,⟨Z3619,(R Z7819 u99 99),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,Z4871,Z864,Z864⟩,⟨Z1857,Z5673,Z1857,Z1857⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6680,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨Z1076,Z5298,Z1076,Z1076⟩,⟨(R Z2053 u38 38),Z5829,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2916 116),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4422,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),Z5436,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,Z6128,Z2252,Z2252⟩,⟨(R u126 Z3199 126),(R (R Z7358 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,Z4775,Z599,Z599⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5548 u29 29) u93 93) u106 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u127 127),Z6452,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3433,(R (R Z7740 u28 28) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z4896,Z899,Z899⟩,⟨(R u102 Z1898 102),(R Z5756 u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2766,(R (R Z6796 u28 28) u92 92),Z2766,Z2766⟩⟩,⟨⟨(R u78 Z290 78),Z4040,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1126,(R (R Z5336 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,⟨(R u121 Z2950 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z456,(R Z4554 u106 106),Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5469 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2275,Z6200,Z2275,Z2275⟩,⟨(R u126 Z3305 126),(R (R Z7568 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4803 u106 106),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u1 Z1677 1),(R (R Z5570 u29 29) u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2507,Z6512,Z2507,Z2507⟩,⟨Z3506,(R (R Z7759 u28 28) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),Z5217,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1963 102),(R Z5775 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2826,Z6851,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),Z4306,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5374 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7178 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,Z4600,Z514,Z514⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨(R u46 Z2304 46),(R Z6268 u99 99),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3337,Z7623,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4821 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1736,(R Z5608 u106 106),Z1736,Z1736⟩,⟨(R u121 Z2551 121),(R (R Z6556 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z7787,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5251,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1995 7),Z5799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2864,(R Z6925 u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4384 u29 29) u93 93) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5410,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2236 u99 99),Z6052,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3058 121),(R (R Z7256 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z555,Z4656,Z555,Z555⟩,⟨Z1559,(R (R Z5519 u29 29) u93 93),Z1559,Z1559⟩,⟨Z2408,Z6386,Z2408,Z2408⟩,⟨Z3384,(R (R Z7689 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4843,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1791,Z5626,Z1791,Z1791⟩,⟨(R Z2637 u52 52),Z6614,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3635,(R Z7827 u99 99),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3699,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,Z4876,Z881,Z881⟩,⟨(R u116 Z1861 116),Z5680,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6708,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3923,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5317 u106 106),Z1088,Z1088⟩,⟨(R u102 Z2058 102),Z5843,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z2922 116),(R (R Z7000 u28 28) u92 92),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4442,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5440,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z6144 u99 99),Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z7495,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4781,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u80 Z1640 80),(R (R Z5555 u29 29) u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2459,Z6464,Z2459,Z2459⟩,⟨Z3445,(R (R Z7744 u28 28) u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R (R Z5194 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1903 102),(R Z5761 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2771,(R (R Z6829 u28 28) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4199 u29 29) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R Z5342 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),Z5964,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2954 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4570 u106 106),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1331,Z5474,Z1331,Z1331⟩,⟨Z2286,Z6216,Z2286,Z2286⟩,⟨Z3318,(R (R Z7588 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4807,Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5575 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6524,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R (R Z7765 u28 28) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R (R Z5223 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5780 u106 106),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2831,Z6858,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z322 71),(R Z4330 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5379 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨(R u57 Z3020 57),(R Z7220 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,Z4610,Z522,Z522⟩,⟨(R Z1389 u92 92),Z5499,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2342 u110 110),Z6284,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3352,Z7639,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4826,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1751 102),(R Z5612 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6568 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3579,(R Z7798 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5270 u106 106),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5804,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2875 u127 127),Z6955,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4392 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5421 u29 29) u93 93) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2240 u99 99),(R (R Z6064 u28 28) u92 92),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3071,Z7271,Z3071,Z3071⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4681,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1574 u29 29),(R (R Z5525 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 Z2418 63),Z6408,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3390,(R (R Z7693 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨Z1822,Z5635,Z1822,Z1822⟩,⟨(R Z2665 u99 99),(R Z6632 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3645,Z7843,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z4884,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1866 u99 99),Z5691,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6738 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3993 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5327 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u102 Z2068 102),Z5848,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2939 57),Z7010,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5449,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2260,Z6168,Z2260,Z2260⟩,⟨(R u63 Z3231 63),(R (R Z7512 u28 28) u92 92),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z651 u93 93),Z4787,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u80 Z1652 80),(R (R Z5561 u29 29) u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2488,Z6480,Z2488,Z2488⟩,⟨Z3488,(R (R (R Z7749 u28 28) u92 92) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z5202,Z910,Z910⟩,⟨Z1923,(R Z5765 u106 106),Z1923,Z1923⟩,⟨(R u126 Z2807 126),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4244,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5346,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),(R (R Z7132 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4579 u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1339,Z5479,Z1339,Z1339⟩,⟨(R Z2291 u106 106),Z6240,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3322,(R (R Z7592 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4811,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5581 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u57 Z2525 57),(R (R Z6538 u28 28) u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3530,Z7772,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R (R Z5228 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,(R Z5786 u106 106),Z1977,Z1977⟩,⟨Z2837,(R Z6864 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z327 71),Z4358,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,Z5387,Z1177,Z1177⟩,⟨Z2207,Z6014,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7238 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z540,Z4630,Z540,Z540⟩,⟨Z1393,(R (R (R Z5511 u29 29) u93 93) u106 106),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6360,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3359,(R (R Z7647 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z790 80),Z4831,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1771,Z5617,Z1771,Z1771⟩,⟨(R u116 Z2589 116),Z6584,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3613,Z7808,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z163,Z3864,Z163,Z163⟩,⟨Z1053,(R Z5274 u106 106),Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z5814,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z6973,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4403 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R Z5425 u29 29) u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7289,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z577 80),Z4702,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5529 u29 29) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2429,Z6420,Z2429,Z2429⟩,⟨Z3417,Z7723,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z825 1),(R Z4862 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R Z5663 u106 106),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6644 u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4868,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),(R Z5669 u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6672,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u84 Z183 84),Z3881,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1073 u93 93),Z5285,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2048,Z5821,Z2048,Z2048⟩,⟨(R u116 Z2910 116),Z6987,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4412 u29 29) u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1222,Z5431,Z1222,Z1222⟩,⟨Z2249,Z6104,Z2249,Z2249⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7355 u28 28) u92 92) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z587,(R (R Z4770 u29 29) u93 93),Z587,Z587⟩,⟨Z1606,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1606,Z1606⟩,⟨Z2449,Z6436,Z2449,Z2449⟩,⟨Z3427,(R (R Z7736 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z4891,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1894 u38 38),(R Z5753 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2749,Z6763,Z2749,Z2749⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4030,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1123,(R (R Z5333 u29 29) u93 93),Z1123,Z1123⟩,⟨Z2073,Z5860,Z2073,Z2073⟩,⟨(R u57 Z2947 57),(R (R Z7043 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z443,Z4498,Z443,Z443⟩,⟨Z1288,(R Z5466 u106 106),Z1288,Z1288⟩,⟨Z2266,Z6192,Z2266,Z2266⟩,⟨(R u126 Z3302 126),(R (R Z7526 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4796,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1668 1),(R (R Z5567 u29 29) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2499 80),Z6500,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3501,(R (R Z7755 u28 28) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5212 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1957 102),(R Z5771 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2816 126),(R (R Z6847 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4278,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5360,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R (R Z5990 u28 28) u92 92),Z2145,Z2145⟩,⟨(R u121 Z2963 121),Z7163,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z497,(R Z4584 u106 106),Z497,Z497⟩,⟨Z1361,Z5488,Z1361,Z1361⟩,⟨(R u46 Z2297 46),(R (R Z6256 u28 28) u92 92),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3328,Z7608,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4818 u29 29) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1732,Z5591,Z1732,Z1732⟩,⟨(R u121 Z2547 121),(R (R Z6550 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7779 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5233 u29 29) u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z6880,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4374 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5401,Z1197,Z1197⟩,⟨Z2219,Z6036,Z2219,Z2219⟩,⟨(R u121 Z3046 121),(R (R Z7251 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,Z4650,Z546,Z546⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5516 u29 29) u93 93),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2402,(R Z6376 u99 99),Z2402,Z2402⟩,⟨Z3378,Z7659,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4839 u106 106),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1788,Z5622,Z1788,Z1788⟩,⟨Z2632,(R Z6604 u99 99),Z2632,Z2632⟩,⟨Z3620,(R Z7823 u99 99),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z869,Z4872,Z869,Z869⟩,⟨(R u116 Z1858 116),Z5675,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6688,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5303,Z1077,Z1077⟩,⟨(R Z2054 u38 38),Z5832,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z2917 116),(R (R Z6995 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4429 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z5437,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2253,(R (R Z6130 u28 28) u92 92),Z2253,Z2253⟩,⟨(R u126 Z3200 126),Z7367,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4777,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5549 u29 29) u93 93) u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2453 u127 127),(R (R Z6454 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3437,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3743,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z4898,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1899 102),(R Z5757 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2767,(R (R Z6808 u28 28) u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4042,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1127,(R (R Z5337 u29 29) u93 93),Z1127,Z1127⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z7101,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z460,(R Z4558 u106 106),Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5470 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2276,Z6204,Z2276,Z2276⟩,⟨(R u126 Z3306 126),Z7572,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4804,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u1 Z1678 1),(R (R Z5572 u29 29) u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2509 57),Z6514,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,(R (R Z7760 u28 28) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5218,Z943,Z943⟩,⟨(R u102 Z1966 102),(R Z5776 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2827 63),Z6852,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4314 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5375 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2154 46),Z5998,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7179,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z515,Z4602,Z515,Z515⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2310,Z6272,Z2310,Z2310⟩,⟨Z3339,(R (R Z7633 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4822 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1739 102),(R Z5609 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2556,(R (R Z6558 u28 28) u92 92),Z2556,Z2556⟩,⟨Z3570,Z7790,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5256,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2872 u127 127),(R (R Z6949 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4386 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1204 u20 20),Z5415,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2237 u99 99),Z6056,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z3059 121),(R Z7258 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z561,Z4662,Z561,Z561⟩,⟨(R u63 Z1560 63),(R (R (R Z5522 u29 29) u93 93) u106 106),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2409 63),Z6392,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3385,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z803 80),Z4844,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1818,Z5627,Z1818,Z1818⟩,⟨(R u116 Z2640 116),Z6616,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3641,(R Z7829 u99 99),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3703,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4877,Z882,Z882⟩,⟨Z1862,Z5681,Z1862,Z1862⟩,⟨(R u116 Z2713 116),(R (R Z6721 u28 28) u92 92),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3935 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5319,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2059 102),Z5844,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z2923 116),Z7003,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z5444 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2257,Z6148,Z2257,Z2257⟩,⟨(R u126 Z3206 126),(R (R Z7502 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4782,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1641,(R (R Z5556 u29 29) u93 93),Z1641,Z1641⟩,⟨(R u46 Z2465 46),(R Z6468 u99 99),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3446,(R (R Z7745 u28 28) u92 92),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5196,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1905 102),(R Z5762 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2800 126),Z6835,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4213 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),Z5343,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2105,Z5968,Z2105,Z2105⟩,⟨(R u121 Z2955 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4572 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1336 u92 92),Z5475,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2287,Z6220,Z2287,Z2287⟩,⟨Z3319,(R (R Z7589 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4808,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5577 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z6532,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,(R (R Z7767 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R (R (R Z5225 u29 29) u93 93) u106 106),Z958,Z958⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5781 u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2832,Z6859,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z324 71),(R Z4331 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5380 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨(R u57 Z3021 57),Z7223,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,Z4614,Z529,Z529⟩,⟨(R Z1390 u92 92),Z5500,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2344 u110 110),Z6292,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3353,(R (R Z7644 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z4828 u106 106),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u102 Z1757 102),(R Z5613 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6572,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3608,(R Z7799 u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1047 u29 29),(R Z5271 u106 106),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2013 71),Z5807,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2876 u127 127),(R (R Z6961 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4396 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1208 u20 20),(R (R Z5422 u29 29) u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2241 u99 99),Z6068,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7279,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),Z4683,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1584,(R (R Z5526 u29 29) u93 93),Z1584,Z1584⟩,⟨(R u63 Z2420 63),(R (R Z6410 u28 28) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3412,(R (R Z7696 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z4859 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z5636,Z1823,Z1823⟩,⟨(R u116 Z2693 116),(R Z6636 u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3647,Z7850,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z886 u20 20),Z4886,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6742,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R (R Z3995 u29 29) u93 93),Z247,Z247⟩,⟨Z1105,(R (R Z5328 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u102 Z2069 102),Z5850,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z2940 57),Z7015,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4486,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5451,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,Z6172,Z2261,Z2261⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4789 u106 106),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1654 u92 92),(R (R Z5562 u29 29) u93 93),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u80 Z2489 80),Z6484,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3489,(R (R (R Z7750 u28 28) u92 92) u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5205,Z915,Z915⟩,⟨(R u102 Z1951 102),(R Z5766 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2809 126),(R (R Z6842 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4254,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5347,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5980,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),(R (R Z7133 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4580 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1340 u92 92),Z5481,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2292 u106 106),Z6244,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3323,(R (R Z7593 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4813 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,(R (R Z5582 u29 29) u93 93),Z1714,Z1714⟩,⟨(R u121 Z2538 121),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7775,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5229 u29 29) u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1981 7),Z5790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,(R Z6865 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),Z4359,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨Z2210,Z6016,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7242,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z541,Z4632,Z541,Z541⟩,⟨(R u126 Z1539 126),(R (R Z5512 u29 29) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6362 u28 28) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3372,(R (R Z7648 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z791 80),Z4832,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1773,Z5618,Z1773,Z1773⟩,⟨(R u116 Z2598 116),Z6592,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3615,Z7809,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3866,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1056,(R Z5275 u106 106),Z1056,Z1056⟩,⟨(R Z2024 u99 99),Z5817,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6974,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4406 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),(R (R Z5426 u29 29) u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2245,Z6084,Z2245,Z2245⟩,⟨(R u116 Z3105 116),(R (R Z7322 u28 28) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u80 Z579 80),Z4716,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5530 u29 29) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2432,(R Z6424 u99 99),Z2432,Z2432⟩,⟨Z3420,Z7727,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z843 65),(R Z4863 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z5664 u106 106),Z1831,Z1831⟩,⟨(R u116 Z2697 116),(R Z6652 u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4869,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,(R Z5670 u106 106),Z1855,Z1855⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6674,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u84 Z186 84),Z3882,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1074 u93 93),Z5289,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2049,Z5824,Z2049,Z2049⟩,⟨(R u116 Z2911 116),Z6988,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4415 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,(R Z5433 u106 106),Z1223,Z1223⟩,⟨Z2250,Z6120,Z2250,Z2250⟩,⟨(R u126 Z3195 126),(R (R Z7356 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4772,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z5546 u29 29) u93 93) u106 106),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2450 u127 127),Z6440,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3428,(R (R Z7737 u28 28) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z4894,Z895,Z895⟩,⟨(R Z1895 u38 38),(R Z5754 u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2758,(R (R Z6769 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4032,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1124,(R (R Z5334 u29 29) u93 93),Z1124,Z1124⟩,⟨Z2074,Z5864,Z2074,Z2074⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7058 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z454,Z4500,Z454,Z454⟩,⟨Z1296,(R Z5467 u106 106),Z1296,Z1296⟩,⟨Z2273,(R (R Z6194 u28 28) u92 92),Z2273,Z2273⟩,⟨(R u126 Z3303 126),(R (R Z7527 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4799 u29 29) u93 93),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1672 1),(R (R Z5568 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2500 80),(R Z6506 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3503,(R (R Z7756 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z5213,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1960 102),(R Z5772 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6848,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4283,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5361,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2147 46),(R (R Z5992 u28 28) u92 92),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2964 121),Z7164,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z500,Z4590,Z500,Z500⟩,⟨(R Z1364 u28 28),Z5489,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2299 46),Z6260,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3333,(R Z7614 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4819 u29 29) u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1734 u38 38),Z5594,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2548 121),(R (R Z6552 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z7781 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5237 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,(R (R Z6891 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4382 u29 29) u93 93) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1198,Z5405,Z1198,Z1198⟩,⟨Z2222,Z6040,Z2222,Z2222⟩,⟨(R u121 Z3047 121),(R (R Z7252 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z548,Z4652,Z548,Z548⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5517 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u63 Z2404 63),Z6380,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,Z7682,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4840,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1789,Z5623,Z1789,Z1789⟩,⟨(R Z2634 u52 52),Z6608,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3632,(R Z7824 u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z871,Z4873,Z871,Z871⟩,⟨Z1859,Z5676,Z1859,Z1859⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6692,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3895,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5304,Z1079,Z1079⟩,⟨Z2055,Z5838,Z2055,Z2055⟩,⟨Z2920,(R (R Z6996 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z396 1),(R Z4430 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1232,Z5438,Z1232,Z1232⟩,⟨Z2254,(R (R Z6132 u28 28) u92 92),Z2254,Z2254⟩,⟨(R u126 Z3201 126),Z7388,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4778,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5551 u29 29) u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z6456 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3441,(R (R Z7742 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),Z4901,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1900 102),(R Z5758 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2769,Z6814,Z2769,Z2769⟩⟩,⟨⟨(R u102 Z292 102),Z4194,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1128,(R (R Z5338 u29 29) u93 93),Z1128,Z1128⟩,⟨(R u57 Z2091 57),Z5956,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2952 121),(R (R Z7108 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4562 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5471 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2277,(R Z6208 u99 99),Z2277,Z2277⟩,⟨(R Z3315 u127 127),(R (R Z7578 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u78 Z695 78),Z4805,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R (R Z5573 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6516,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R (R Z7762 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z5219,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1969 102),(R Z5777 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2828,Z6855,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z320 71),Z4322,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5376 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2160 u58 58),(R Z6002 u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3018,Z7185,Z3018,Z3018⟩⟩,⟨⟨Z517,Z4603,Z517,Z517⟩,⟨Z1386,Z5495,Z1386,Z1386⟩,⟨Z2336,Z6276,Z2336,Z2336⟩,⟨Z3341,Z7634,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4823 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1744 102),(R Z5610 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2560,(R (R Z6560 u28 28) u92 92),Z2560,Z2560⟩,⟨Z3572,Z7791,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R Z5268 u106 106),Z1027,Z1027⟩,⟨(R u7 Z1997 7),Z5802,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2873 u127 127),Z6950,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4390 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),(R (R Z5418 u29 29) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2238,Z6060,Z2238,Z2238⟩,⟨(R u121 Z3060 121),Z7261,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4664,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u63 Z1563 63),(R (R Z5523 u29 29) u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2413 63),Z6400,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3386,(R (R Z7691 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z804 80),Z4845,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1819,Z5629,Z1819,Z1819⟩,⟨(R u116 Z2644 116),Z6620,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3642,Z7837,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,Z4878,Z883,Z883⟩,⟨(R u116 Z1863 116),Z5685,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2719,Z6725,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3939,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5321,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2061,Z5845,Z2061,Z2061⟩,⟨Z2924,Z7004,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z421 65),Z4458,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z5445,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,Z6152,Z2258,Z2258⟩,⟨(R u126 Z3208 126),Z7503,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4784,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u80 Z1642 80),(R (R Z5559 u29 29) u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2485,Z6472,Z2485,Z2485⟩,⟨Z3447,(R (R Z7747 u28 28) u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z5198 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,(R Z5763 u106 106),Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R (R Z6839 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4236,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5344,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z5974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4577 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1337 u92 92),Z5476,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2289 u106 106),Z6224,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3320,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),Z4809,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5578 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),(R (R Z6534 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3527,(R Z7769 u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5226 u29 29) u93 93),Z969,Z969⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5783 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z2833 63),Z6862,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5382,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨(R u57 Z3022 57),Z7226,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4622,Z535,Z535⟩,⟨(R Z1391 u92 92),Z5503,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2345 u110 110),Z6352,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3355,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4829,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R Z1762 u106 106),(R Z5614 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6576 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,(R Z7800 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨(R Z1049 u29 29),(R Z5272 u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2018 71),Z5809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2877 u127 127),Z6965,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4399 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R Z5423 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,(R Z6074 u99 99),Z2242,Z2242⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7283,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z574,Z4684,Z574,Z574⟩,⟨Z1585,(R (R Z5527 u29 29) u93 93),Z1585,Z1585⟩,⟨Z2423,(R (R Z6412 u28 28) u92 92),Z2423,Z2423⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R Z4860 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5640,Z1825,Z1825⟩,⟨(R u116 Z2694 116),(R Z6640 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4887,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z5698,Z1885,Z1885⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6754 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z268 u14 14),Z4014,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1108,(R (R (R Z5330 u29 29) u93 93) u106 106),Z1108,Z1108⟩,⟨(R u102 Z2070 102),Z5853,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2941 57),(R Z7016 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4490,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,Z6180,Z2262,Z2262⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7518,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4790,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1659,(R (R Z5563 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u80 Z2490 80),Z6492,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3491,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5206,Z917,Z917⟩,⟨(R u102 Z1953 102),(R Z5768 u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6843 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4259 u29 29) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5353 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5984,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),(R (R Z7134 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4581 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨Z2293,Z6248,Z2293,Z2293⟩,⟨Z3324,(R (R Z7594 u28 28) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4814 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1715,(R (R Z5584 u29 29) u93 93),Z1715,Z1715⟩,⟨(R u121 Z2541 121),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R Z7776 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5230 u29 29) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1984 7),Z5791,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),(R Z6868 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,Z5390,Z1184,Z1184⟩,⟨Z2212,Z6018,Z2212,Z2212⟩,⟨(R u57 Z3032 57),(R (R Z7248 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z543,Z4636,Z543,Z543⟩,⟨(R u126 Z1541 126),(R (R Z5513 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6364 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3373,(R (R Z7649 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z794 80),Z4833,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1777,Z5619,Z1777,Z1777⟩,⟨(R u116 Z2602 116),Z6598,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3616,Z7812,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3868,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1062,Z5278,Z1062,Z1062⟩,⟨Z2030,Z5818,Z2030,Z2030⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6978,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4407 u29 29) u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1219 84),(R (R Z5427 u29 29) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2246,Z6086,Z2246,Z2246⟩,⟨(R u116 Z3114 116),Z7326,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z581,Z4722,Z581,Z581⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5542 u29 29) u93 93) u106 106),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2438,Z6426,Z2438,Z2438⟩,⟨Z3422,(R (R Z7733 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),(R Z4864 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R Z5665 u106 106),Z1833,Z1833⟩,⟨(R u116 Z2698 116),Z6656,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35579 ok35579)
