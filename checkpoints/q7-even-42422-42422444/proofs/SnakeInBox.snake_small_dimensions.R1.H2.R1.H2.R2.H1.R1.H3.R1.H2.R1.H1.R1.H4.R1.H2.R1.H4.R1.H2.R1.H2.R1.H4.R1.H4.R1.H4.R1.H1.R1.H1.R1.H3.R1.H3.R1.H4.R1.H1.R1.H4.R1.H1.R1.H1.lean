import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s39976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 855768595756744730) (lf 57349)) (node (lf 35736342700049) (lf 8486367048604578218008) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732696719070564040734) (lf 8412580088802280210486) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15503777959) (lf 828747002958528520) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 909828290939273254) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 810733703289798684) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575865442438) (lf 15033172044) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192090831) (lf 8781541966586139164680) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456905) (lf 1035927978913873974) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8855473069064303984668) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 8634112159970596012096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039993) (lf 7231979437793722482700) (lf 2039993) (lf 2039993))) (node (node (lf 13745439023113) (lf 123154363039840) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 819754093328646196) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101321375) (lf 8855464099248444571744) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 8191237155624174780436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204357) (lf 3490135) (lf 891803990382395424) (lf 1204357)) (node (lf 11476967587) (lf 1053925882802569240) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 1080963973643862070) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040049) (lf 999873890375434248) (lf 2040049) (lf 2040049))) (node (node (lf 81000834017446539126980612) (lf 9060728843) (lf 7231979454286396899370) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 125354795368476) (lf 1450121) (lf 1450121)) (node (lf 15772246211) (lf 131956428636256) (lf 15772246211) (lf 15772246211)) (node (lf 16175194349) (lf 7453151215494289850380) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 15301640203) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 7084369473998944649260) (lf 35737416605713) (lf 35737416605713)) (node (lf 47834326425623) (lf 1117015860944044104) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 8191029990041315360788) (lf 3162371) (lf 3162371))) (node (node (lf 10404098780955983101962) (lf 8264843990133075312664) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101717107957927) (lf 864790089333997620) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 1080990362862747750) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 101165136347158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 909831583300042784) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 1026904286380720152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644359235) (lf 8634103147273783115830) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458690218) (lf 8781397851398063046664) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647199) (lf 1116976279532273688) (lf 936853188446388286) (lf 647199)) (node (lf 1417261) (lf 85767007830044) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 16107159664) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 6051225687487578062860) (lf 679987) (lf 679987))) (node (node (lf 10537345173) (lf 1080969471201902603) (lf 10537345173) (lf 10537345173)) (node (lf 16174686381) (lf 126455380754476) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 1026943867054456908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227913) (lf 882786895388737556) (lf 3227913) (lf 3227913))) (node (node (lf 1946329101) (lf 8855211858086892765208) (lf 1946329101) (lf 1946329101)) (node (lf 9076653868811560468630) (lf 1008905279020564532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7674593214670058078230) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 855785095276511268) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 7895981168451274506268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 125357211287616) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 936849886690279432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 1026915282100977708) (lf 7305793463174249873470) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8486466129995403804700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 105561572606016) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 936825693675978764) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 128652189450316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 8486466138791496826924) (lf 12282388643) (lf 12282388643)) (node (lf 794701) (lf 128651317035084) (lf 794701) (lf 794701)) (node (lf 3178773) (lf 828759098391920660) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 819738703521300504) (lf 4228112411) (lf 4228112411)) (node (lf 9150449853405433594008) (lf 1035926878798266420) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 61029808365639) (lf 5682272789415183171592) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 999900282413105174) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 828753601236353050) (lf 548869)) (node (lf 87046200935750735069642768) (lf 864774699795087384) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105565935550638) (lf 864791192469504054) (lf 105565935550638) (lf 105565935550638)) (node (lf 135805726941383) (lf 7674539163777948139528) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 684626317392527492) (lf 3539327) (lf 7305766428382346068006) (lf 684626317392527492)) (node (lf 1450151) (lf 7896026204447548293148) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 16107044940) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796814) (lf 8781650052977196253192) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1204243) (lf 100064618856502) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 9150638988642703196188) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 1080969472141819968) (lf 132506252353681) (lf 132506252353681)) (node (lf 17181802684) (lf 8191291194421656813580) (lf 17181802684) (lf 17181802684))) (node (node (lf 1261025489527685128) (lf 125352782102539) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 846776247694688404) (lf 819754096684089396) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008928926440472734) (lf 8855473106447699329120) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178785) (lf 8781541973183208931348) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3244383) (lf 936842186350477344) (lf 1335431)) (node (lf 12013854883) (lf 8412679151501408124952) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695665) (lf 8486466144289054965814) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630363545429098570) (lf 828752500516749320) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6346382602072256233604) (lf 810731504870522904) (lf 936849889374634032) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 136349911810076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 128658162139236) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177937) (lf 675616912067182604) (lf 16175177937) (lf 16175177937))) (node (node (lf 29138736029715) (lf 16107044875) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 8264961094718503436332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 126452293746760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 6493947549655459119124) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 8855139800492854706200) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802505339063) (lf 8412580087702768582708) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181492323) (lf 1117021358905032810) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 909809593067241494) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 936856480001851424) (lf 2483200005)) (node (lf 125905692565667) (lf 1035911485635477528) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 16175177963) (lf 7674611221371986198536) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187975) (lf 85770967285788) (lf 909834889216999492) (lf 1187975)) (node (lf 26941055082509) (lf 1053928081825792028) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1035933474257174592) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 828747003226963980) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 9328754760) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174817457) (lf 11543756844) (lf 16174817457) (lf 16174817457)) (node (lf 16711950551) (lf 1117015860944044108) (lf 16711950551) (lf 16711950551)) (node (lf 3178765) (lf 828752501322055700) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 810731500911099928) (lf 103914386137229) (lf 103914386137229)) (node (lf 136901614297269) (lf 1116991671688069172) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603336999258325028) (lf 666607513789169672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 828755799991205910) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3252619) (lf 7231979450987862016036) (lf 319495)) (node (lf 56628540203047) (lf 8855211860285916020764) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 136352327729216) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826572574767) (lf 7305766411889671651336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214731789) (lf 12080701492) (lf 7674755366246876266558) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 963856090620674076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 8855401031261475225664) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781943) (lf 828753600296828940) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 1026938369496236043) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140480991253) (lf 8486511174787770613804) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 8412724221582542372950) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 855785094202769428) (lf 3293461) (lf 3293461))) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 117659958689846) (lf 12685058221) (lf 12685058221)) (node (lf 65427854647335) (lf 6272568599774962565128) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227973) (lf 7453340372176197894166) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 909828290133966874) (lf 286731)) (node (lf 87046201075363972785569808) (lf 1053925882802536472) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 105015575691422) (lf 1080963973643829302) (lf 105015575691422) (lf 105015575691422)) (node (lf 9076870067985174806694) (lf 765686706262507528) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 105562176487435) (lf 7674737338654227218470) (lf 614411)) (node (lf 12416589989) (lf 8633895967397272535068) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142154248) (lf 125358687682646) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1080995317645164718) (lf 6051198665889813790732) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5570207763) (lf 1105996) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 98967589650476) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 126450682921032) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563509310) (lf 6272568606372032331796) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268893321) (lf 1080992560946429963) (lf 10268893321) (lf 10268893321)) (node (lf 34638307581975) (lf 117659824472116) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 9150666047623862812768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293473) (lf 693636808134836246) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597579) (lf 3440993) (lf 104465953177632) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8486511163792654336024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231151792) (lf 963870384271835190) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407546245347) (lf 6494001586253917896712) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 774704907278172292) (lf 83567715745803) (lf 7674701315354766327856) (lf 774704907278172292)) (node (lf 129204361732267) (lf 7896071240443822080028) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436448837) (lf 128658296356966) (lf 5436448837) (lf 5436448837)) (node (lf 17248952497) (lf 6493929530858903093260) (lf 17248952497) (lf 17248952497))) (node (node (lf 10182728842672787832836) (lf 16644137080) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 16577716439) (lf 1117024657037197384) (lf 16577716439) (lf 16577716439)) (node (lf 3350935) (lf 7674539170375017906196) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 94568200896536) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642742935) (lf 864790092957876276) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 5682227753418909384712) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 6493992586751244533782) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 999907975236206624) (lf 11074084997)) (node (lf 15369347237) (lf 9150666008041444212760) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1053942376819408950) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 7231916385199915925512) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 1026906486276390940) (lf 909835988728627270) (lf 1302667)) (node (lf 97318390292645) (lf 963856087936237596) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 105561572573248) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 8781343810401557757964) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 136348502523976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 94566456295468) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 1080989262411497548) (lf 2039961) (lf 2039961)) (node (lf 3293453) (lf 828753600833699860) (lf 3293453) (lf 3293453))) (node (node (lf 846763051944411276) (lf 100065759117336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622839) (lf 8855401024664405458996) (lf 16711622839) (lf 16711622839)) (node (lf 15369789605) (lf 828743704423596040) (lf 15369789605) (lf 15369789605)) (node (lf 3211583) (lf 828759098526138390) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1368199) (lf 3449251) (lf 8191246171619522560036) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 15033172040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3288473609) (lf 1008905281637974068) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8855446047466539712540) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 8634085138372831739968) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 828759097855049740) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782210711) (lf 1080981565829988363) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347742228) (lf 9150620983040286703660) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364418639) (lf 8855464093750886432854) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 936849887495585812) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 128655075131446) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 7231799291609604079624) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 936838887815544864) (lf 548899)) (node (lf 6644080675) (lf 963853888912982040) (lf 6644080675) (lf 6644080675)) (node (lf 175926223028256) (lf 1008906378532192310) (lf 175926223028256) (lf 175926223028256)) (node (lf 1974503) (lf 882780298318970888) (lf 1974503) (lf 1974503))) (node (node (lf 1663115) (lf 123154362793995) (lf 882806693443436586) (lf 1663115)) (node (lf 1515685) (lf 10469572636) (lf 1515685) (lf 1515685)) (node (lf 99740291179273090748661770) (lf 14362329174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713616) (lf 828743704692031500) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 8456339528) (lf 5839151123) (lf 5839151123)) (node (lf 17248952545) (lf 7231799298206673846292) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416393353) (lf 85772107743256) (lf 12416393353) (lf 12416393353)) (node (lf 11437512784544503578646) (lf 128654940913716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821471) (lf 1080989263351119972) (lf 17248821471) (lf 17248821471)) (node (lf 3227941) (lf 7674539171474529533974) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 114361557975072) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 8486529178191163850776) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 7305658325498614562824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1026904286984699928) (lf 8191246178216592326704) (lf 647185)) (node (lf 8633859947400709554314) (lf 8633941003393546321948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12248998395249496195084) (lf 131957099724906) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 7305586270103599759372) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 963875882433953856) (lf 10537312403) (lf 10537312403)) (node (lf 16174686383) (lf 11543347244) (lf 16174686383) (lf 16174686383)) (node (lf 16577650839) (lf 1026938369496236108) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 747678904554356756) (lf 3547567) (lf 3547567))) (node (node (lf 2214830107) (lf 8264916047727113371672) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651925158) (lf 1080962874132201524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 828753601907441700) (lf 13221601413)) (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953832472922519257092) (lf 12885491776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856929895) (lf 855785093397463048) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 11543085067) (lf 936859785516154954) (lf 1433735)) (node (lf 103915460059277) (lf 1080949679992700956) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1035933474257207360) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 101164465258508) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 123151745384455) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 1080958476085723180) (lf 3691405347) (lf 3691405347)) (node (lf 1818778) (lf 1080990361923141708) (lf 1818778) (lf 1818778)) (node (lf 3244303) (lf 8781397857995132813332) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 8412535036313332006936) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 8486529193584326639668) (lf 12416622745) (lf 12416622745)) (node (lf 15369543845) (lf 7453151213295266594824) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 7305703377987562766374) (lf 40133852274697)) (node (lf 12282355879) (lf 8264952078723155656732) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044291) (lf 16107044936) (lf 127008023044291) (lf 127008023044291)) (node (lf 110621361578709332567638062) (lf 8781532959386884407304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436219409) (lf 12214255627) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 8634103132980131954716) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 8486529200181396406336) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018103) (lf 891813890684928012) (lf 17249018103) (lf 17249018103))) (node (node (lf 7896026205551489900678) (lf 1035951068658057312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995733) (lf 9150666019036560490540) (lf 103915996995733) (lf 103915996995733)) (node (lf 105785658228184424395685918) (lf 9150666042126304673878) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424537) (lf 7674701299961603538964) (lf 3424537) (lf 3424537))) (node (node (lf 35736342732825) (lf 864774696171208728) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956079) (lf 864791188845625398) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577847527) (lf 8191029983444245594120) (lf 16577847527) (lf 16577847527)) (node (lf 3375433) (lf 8191246163922941165590) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90117) (lf 3539273) (lf 891797393312579610) (lf 90117)) (node (lf 53328528744465) (lf 8633941001194523066392) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691372719) (lf 8633941017687197483062) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526599) (lf 7010456377123196321800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9740205143287027277830) (lf 3408255) (lf 936849888703545382) (lf 9740205143287027277830)) (node (lf 1368229) (lf 100066027552796) (lf 1368229) (lf 1368229)) (node (lf 8486466157489704943750) (lf 15301640268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090799) (lf 7674755336560062316552) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940553) (lf 1053942377691824182) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 9150620994035402981440) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105581) (lf 7305766414088694906892) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768329) (lf 1053967664244621323) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571364) (lf 7896026217641687826484) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123710025162959) (lf 9150612004428334268512) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 7453376399873705295892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335429) (lf 3178845) (lf 936839987327189024) (lf 1335429)) (node (lf 12013838499) (lf 1080947480969445400) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744825) (lf 1116992771199696950) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355549855972) (lf 1071931485487104008) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000834017453136398098442) (lf 702645113813434392) (lf 855785096081817648) (lf 81000834017453136398098442)) (node (lf 1515657) (lf 126454307012636) (lf 1515657) (lf 1515657)) (node (lf 1053955576127045770) (lf 136354475212896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952559) (lf 7674512144379207122956) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 819749695013699628) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1053968763756265544) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 8781325800401094754324) (lf 3187075) (lf 3187075))) (node (node (lf 1270031589472165898) (lf 8412417942723020161048) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 101717107957911) (lf 864790089602433076) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 1117019159881777254) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 855766396733489174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 936853181466918944) (lf 1409392645)) (node (lf 11611185315) (lf 8634112137980363456536) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 8855464076158700388406) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458493610) (lf 6494019600652427411464) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647215) (lf 83571944439832) (lf 999903583229689918) (lf 647215)) (node (lf 26941055131685) (lf 963856087936204828) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 16644030584) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 6125012663782550487052) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190661) (lf 1116998269764829248) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 128654404042796) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843415) (lf 1035951066443415628) (lf 1843415) (lf 1843415)) (node (lf 3260681) (lf 891794094777696276) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 9150359763266782461976) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288719541) (lf 1026919677798481972) (lf 106115288719541) (lf 106115288719541)) (node (lf 55531981545509) (lf 8190984947447971807240) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375413) (lf 8191102048734865047574) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3391859) (lf 882806693040783396) (lf 1105927)) (node (lf 1368103) (lf 8412490002516081475612) (lf 1368103) (lf 1368103)) (node (lf 47833655337027) (lf 126456722931776) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856897103) (lf 999900281473581064) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7600842271574581133446) (lf 1035922481355735084) (lf 7674728344649111994430) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 8634040082585348653084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 8412679173491640680512) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 1071933684510359564) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 131950455947340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 8634040091381441675308) (lf 12282388627) (lf 12282388627)) (node (lf 794653) (lf 1117024657037197388) (lf 794653) (lf 794653)) (node (lf 3195157) (lf 7231916391796985692180) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 105563317338136) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 105565330604086) (lf 12953559221) (lf 12953559221)) (node (lf 61029808365607) (lf 675614713043927048) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 7305658335394219212826) (lf 155655)) (node (lf 87046201075363972919820312) (lf 83567984574488) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 105565935550622) (lf 100060658991158) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805726941351) (lf 8781343808202534502408) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 83571943604235) (lf 7674701309857208188966) (lf 106507)) (node (lf 12416508041) (lf 8264961085922410414108) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 16643981388) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317913796782) (lf 5534689831825006821388) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 1105992) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1053928083168247836) (lf 11745452199) (lf 11745452199)) (node (lf 131956429430990) (lf 1116998269160849472) (lf 131956429430990) (lf 131956429430990)) (node (lf 69826438225983) (lf 5682272796012252938260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527668744) (lf 1080990363466727526) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846777897163456660) (lf 105565196386356) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1843297) (lf 1035951068054077536) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 7674755343157132083220) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1071950177184858144) (lf 1597575)) (node (lf 15235080355) (lf 8634040080386325397528) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 8634040096878999814198) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1630363545429098538) (lf 7231862342004387381256) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 702640716170477700) (lf 10201653272) (lf 999900284157935664) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 10470015004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 131956697071716) (lf 5167996997) (lf 5167996997)) (node (lf 16175177905) (lf 6051207673089068548108) (lf 16175177905) (lf 16175177905))) (node (node (lf 29139004497941) (lf 16107266160) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 8412535047308448284716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 1080992560946430024) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260675) (lf 828747003763834900) (lf 3260675) (lf 3260675))) (node (node (lf 10671595675) (lf 9150287705672744402968) (lf 10671595675) (lf 10671595675)) (node (lf 101717107859607) (lf 8486367063997741006900) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181459523) (lf 1117024657439916144) (lf 7181459523) (lf 7181459523)) (node (lf 3162411) (lf 936831191234117654) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 999906875724562464) (lf 4630814725)) (node (lf 125906229436579) (lf 8855491081263790243864) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 15906726117) (lf 8781415865796572561416) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302673) (lf 963856091224653852) (lf 936856486981271620) (lf 1302673)) (node (lf 1351106279510458404) (lf 1080949679992668188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 1053947873035092032) (lf 6375989319) (lf 6375989319)) (node (lf 16510632114) (lf 7010456379322219577356) (lf 16510632114) (lf 16510632114))) (node (node (lf 10537312389) (lf 117653516124167) (lf 10537312389) (lf 10537312389)) (node (lf 16174686353) (lf 8855301941074556616748) (lf 16174686353) (lf 16174686353)) (node (lf 15101255833) (lf 123153758814284) (lf 15101255833) (lf 15101255833)) (node (lf 3195149) (lf 7305649324896429572116) (lf 3195149) (lf 3195149))) (node (node (lf 86321998758028) (lf 7896017195049270280216) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953526455) (lf 98964502839348) (lf 12953526455) (lf 12953526455)) (node (lf 1603336999258325028) (lf 6051198663690790535176) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 7010528442413815775254) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3375481) (lf 7674701308757696561188) (lf 581639)) (node (lf 10846928735012479320070) (lf 9150359765465805717532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 12885934144) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 7674701293364533772296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473613) (lf 12080021515) (lf 8781587032269226901566) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 8412724189696705167388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 963875881829974080) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 7305658327697637818380) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 1035945571099918422) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347856932) (lf 8855446056262632734764) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701911) (lf 9150593984532266614870) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 882806691967041556) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 123157516910646) (lf 12685058205) (lf 12685058205)) (node (lf 13208400242012121219142) (lf 6493929528659879837704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342661) (lf 7674701301061115166742) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 936849887898239002) (lf 548875)) (node (lf 1335331) (lf 1080947480969412632) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1116992771199664182) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 792708304429383688) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155211) (lf 9060286475) (lf 8191246172719034187814) (lf 1155211)) (node (lf 11879620745) (lf 8855256896282189807644) (lf 11879620745) (lf 11879620745)) (node (lf 1477224663142137864) (lf 128657222615126) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1076488969238724782) (lf 6124985642184786214924) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812127763) (lf 622603) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 810742495758942252) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670224) (lf 128649974612040) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884026638398) (lf 6493929535256949604372) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416393367) (lf 131950456062064) (lf 12416393367) (lf 12416393367)) (node (lf 65424633159703) (lf 123157382692916) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223393) (lf 1080987064327864416) (lf 6510223393) (lf 6510223393)) (node (lf 3326241) (lf 6125012669280108625942) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3514795) (lf 107764488110112) (lf 1335443)) (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 8412724203990356328502) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407546245323) (lf 828753600028393480) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 139271) (lf 83571944030232) (lf 7305793455477668479024) (lf 139271)) (node (lf 129204227498147) (lf 8265006121918684200988) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 131956831289446) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 828744804203675660) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182836931262867980292) (lf 1032203) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751783085) (lf 819749698637578284) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038103) (lf 131949851967560) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 8191048004439824875540) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 774702703623634968) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 98961147363380) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789603) (lf 630578716770140168) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 828752501456273430) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 1071965570347876384) (lf 13221568645)) (node (lf 12148056197) (lf 1080947481909264408) (lf 12148056197) (lf 12148056197)) (node (lf 55530236715075) (lf 9150666024534118629430) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676909) (lf 7305703361494888349704) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 1035913685262712860) (lf 936857586492899398) (lf 1433739)) (node (lf 97318390292621) (lf 1026906483658948636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 963875879145537600) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 738667307118886924) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 9060728904) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 963864884029259820) (lf 3691421747) (lf 3691421747)) (node (lf 136354475983000) (lf 1117018059967332428) (lf 136354475983000) (lf 136354475983000)) (node (lf 3326221) (lf 7231871355800711905300) (lf 3326221) (lf 3326221))) (node (node (lf 103364630315148) (lf 819738699897421848) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953526453) (lf 963869284760207412) (lf 12953526453) (lf 12953526453)) (node (lf 125909316706469) (lf 7010429355525432049672) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 7305703369191469744150) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3473785) (lf 828755801064947750) (lf 1630343)) (node (lf 11745419427) (lf 810733699665920028) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 15301640264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291535) (lf 7453367386077380771848) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957257) (lf 1116991672695062580) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 9150593952646429409308) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 8855446067257749012544) (lf 62127843418185) (lf 62127843418185)) (node (lf 25233924214) (lf 7674638245168773726220) (lf 25233924214) (lf 25233924214))) (node (node (lf 6715326495144419672198) (lf 1117010364392734806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447603) (lf 1035922480751755308) (lf 103916265447603) (lf 103916265447603)) (node (lf 69825364418591) (lf 8855473100950141190230) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293463) (lf 999900282278887444) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 131953610063926) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040911075) (lf 7305586267904576503816) (lf 16040911075) (lf 16040911075)) (node (lf 3260743) (lf 8191237156723686408214) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 101166210138144) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1008889885857775640) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 1026920777310109750) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040039) (lf 891787497707929608) (lf 2040039) (lf 2040039))) (node (node (lf 1155085) (lf 126452897726475) (lf 891813892698193962) (lf 1155085)) (node (lf 1351817) (lf 10469605404) (lf 1351817) (lf 1351817)) (node (lf 12175328513094792527882) (lf 125359358771296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723713584) (lf 7010429357724455305228) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10403094675) (lf 15033171979) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 8855247897879028072492) (lf 35737416622125) (lf 35737416622125)) (node (lf 1613973) (lf 1035945568885194824) (lf 1613973) (lf 1613973)) (node (lf 17248952513) (lf 7305586274501646270484) (lf 17248952513) (lf 17248952513))) (node (node (lf 828746454143238280) (lf 702645109585575960) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437512780695877238806) (lf 131953475846196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248821457) (lf 1117018060370149476) (lf 17248821457) (lf 17248821457)) (node (lf 3260709) (lf 738672804677025814) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3457381) (lf 122058139484192) (lf 872488965)) (node (lf 55528894341157) (lf 8634103130781108699160) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 9150593966940080570422) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 7453232278088559411208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 1035911486239457304) (lf 882809992917844030) (lf 385035)) (node (lf 1053937981860438154) (lf 8855301932278463594524) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 136355146301546) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7674521151578461880332) (lf 974899) (lf 974899))) (node (node (lf 12147925139) (lf 1008911878707740736) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607919) (lf 117659287601196) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653068487) (lf 1035945568885194828) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 792714901499150356) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 8412490000317058220056) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 1116991671688036404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442819) (lf 828739306377019400) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 7010510428015306260502) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 7305658340891777351716) (lf 11074183301)) (node (lf 125906229502117) (lf 94568469331996) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 12885524544) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574827) (lf 882806691161735176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695879) (lf 94567060308012) (lf 1071967774337515594) (lf 1695879)) (node (lf 130303739125901) (lf 1116978477548535836) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1053947873035124800) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 855760899175350284) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836387863) (lf 123154362794060) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 1116987273641558060) (lf 12282405043) (lf 12282405043)) (node (lf 14899822746) (lf 126452293746764) (lf 14899822746) (lf 14899822746)) (node (lf 3260687) (lf 6494019607249497178132) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 8633895965198249279512) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 8855464075059188760628) (lf 16711622837) (lf 16711622837)) (node (lf 130307497435301) (lf 7674512142180183867400) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 891813891356016662) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 855785095410728998) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 8412526031313100505116) (lf 15503646887) (lf 15503646887)) (node (lf 963883583311200390) (lf 16643981384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110621361578709332299202606) (lf 7453376393276635529224) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 8855464061865049227292) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 8634103152771341254720) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040055) (lf 909828289194442764) (lf 2040055) (lf 2040055))) (node (node (lf 7896026205551422750854) (lf 1080987064931844192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 1116987274044571692) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357382309134366) (lf 1080981566769725526) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3490073) (lf 8191210134026410508308) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777241) (lf 7896071238244798824472) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956063) (lf 864791189114060854) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911047) (lf 8781325793804024987656) (lf 16040911047) (lf 16040911047)) (node (lf 3408201) (lf 738675003700281370) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 936833390257373210) (lf 155653)) (node (lf 53330676293657) (lf 8855301930079440338968) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691372703) (lf 8855301946572114755638) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526567) (lf 7231817306008113594376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731907717) (lf 3441023) (lf 999900283486847014) (lf 9731907717)) (node (lf 12416589991) (lf 819740898920677404) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 15435874380) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994831) (lf 8191291192222633558024) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 1080963973643681803) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 1035913684658733084) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 1035933475868033088) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105533) (lf 7674737324360576057356) (lf 2105533) (lf 2105533))) (node (node (lf 18143619751945) (lf 1080989262411497483) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571348) (lf 8412535051706494795828) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967038159) (lf 1026943868799320160) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 7674737328758622568468) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597573) (lf 3162463) (lf 1071947978161569824) (lf 1597573)) (node (lf 15235063971) (lf 1116976278525280280) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 100064014467126) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 702645114081869848) (lf 882806693846089776) (lf 95118293082253)) (node (lf 828759099600830600) (lf 128653330300956) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 15033417824) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194321) (lf 8191020978444014092300) (lf 16175194321) (lf 16175194321))) (node (node (lf 801725406134829203) (lf 15435874315) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 62125695672337) (lf 819749695282135084) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426780905495) (lf 1080990361923141704) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139))) (node (node (lf 1270030489893355530) (lf 8486204919017992585240) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 105015777091751) (lf 7896071253637961613364) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806339) (lf 9150666053121420951658) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 882787994900365334) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 1071961172301299744) (lf 2483134469)) (node (lf 12148056227) (lf 8855473066865280729112) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 1026920779055136822) (lf 13624713411) (lf 13624713411)) (node (lf 1062978719843958954) (lf 7231889363602151653384) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 81605370723245044590002182) (lf 810733704162213916) (lf 1071961177267748926) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1008892084880998428) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 105558217130048) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651))) (node (node (lf 10268876933) (lf 105562176995392) (lf 10268876933) (lf 10268876933)) (node (lf 132504104607917) (lf 131952938975276) (lf 132504104607917) (lf 132504104607917)) (node (lf 2040023) (lf 1053965465221333068) (lf 2040023) (lf 2040023)) (node (lf 3293449) (lf 936830091722489876) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 774702707247513624) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639157) (lf 1035926877187440692) (lf 12416639157) (lf 12416639157)) (node (lf 195719848542276) (lf 5534689829625983565832) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391797) (lf 8781397859094644441110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3424627) (lf 891813892295540772) (lf 73735)) (node (lf 30239724199971) (lf 8486276978811053899804) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 128655746220096) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856897071) (lf 1071957875511640072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187857) (lf 1116987273641295879) (lf 7674737351848366751806) (lf 1187857)) (node (lf 8707655931444491223180) (lf 8855401011470265925660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 8486466149786613104704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 828752500785184780) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 136347495530507) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 819754100241744018) (lf 8855401020266358947884) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 630813) (lf 131949851967564) (lf 630813) (lf 630813)) (node (lf 3227925) (lf 7305703368091958116372) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 10201137176) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 12214403126) (lf 12953559213) (lf 12953559213)) (node (lf 56631493189671) (lf 6051207670890045292552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 7231979443291280621590) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 7305703371390492999706) (lf 548871)) (node (lf 87046201075363972919820304) (lf 1008889885857742872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105565935485086) (lf 1035927976699035702) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143297191) (lf 738665108095631368) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 85770966892555) (lf 7305793449980110340134) (lf 221195)) (node (lf 1515687) (lf 8412535038512355262492) (lf 1515687) (lf 1515687)) (node (lf 1477224663142154308) (lf 1032268) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8855513644349823500462) (lf 5682263784414951669772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 589835) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 1080949680932519964) (lf 12819226795) (lf 12819226795)) (node (lf 123159329751184) (lf 117653516157000) (lf 123159329751184) (lf 123159329751184)) (node (lf 1720444884563640414) (lf 6051207677487115059220) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715094462613) (lf 1117019160485757030) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 12080185396) (lf 1499191) (lf 1499191)) (node (lf 6510338129) (lf 9150639026026098540640) (lf 6510338129) (lf 6510338129)) (node (lf 3244321) (lf 8191291198819703324692) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3318163) (lf 101166881308704) (lf 1204363)) (node (lf 12013887651) (lf 9150548914451132366872) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 8855401025763917086774) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1630363545428901930) (lf 7305649318299359805448) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 774698310208405636) (lf 864774700399067160) (lf 1071957878195994672) (lf 774698310208405636)) (node (lf 10994736874783047434250) (lf 864776895194464284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 136354743648356) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 6124994649384040972300) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29138736029701) (lf 16643981319) (lf 29138736029701) (lf 29138736029701)) (node (lf 91882494649641645491191824) (lf 8633895976193365557292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856248573974) (lf 1117021358502264904) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3318163) (lf 7010456383720266088468) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 702645113209454616) (lf 10537361555) (lf 10537361555)) (node (lf 105015642841255) (lf 8633941016587685855284) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 999881586956828694) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3260783) (lf 1071964470836232224) (lf 9463472261)) (node (lf 12148121765) (lf 9150638986443679940632) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 1035927978309894198) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 828759097586614280) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 963856091493089308) (lf 999906881764573252) (lf 1433745)) (node (lf 1351106279510458380) (lf 1116978477548503068) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 1080969471201968192) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 7305604284502109274124) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 123154362794056) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607889) (lf 94563100852268) (lf 132504104607889) (lf 132504104607889)) (node (lf 2040033) (lf 1035953265466703948) (lf 2040033) (lf 2040033)) (node (lf 3244301) (lf 7674584206371291693076) (lf 3244301) (lf 3244301))) (node (node (lf 103364630364308) (lf 8412526029114077249560) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115288719513) (lf 8412679166894570913844) (lf 106115288719513) (lf 106115288719513)) (node (lf 195719848296484) (lf 6124985639985762959368) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359031) (lf 7305676347593705472022) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3408249) (lf 7674728330355460833316) (lf 1122439)) (node (lf 10847144907794593103878) (lf 774704906270769180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687883331) (lf 622664) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833871) (lf 8191210127429340741640) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 98960878764039) (lf 7674737355146901635140) (lf 5435957261)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 8412724209487914467392) (lf 62127843434569) (lf 62127843434569)) (node (lf 1117028512710705334) (lf 7453232280287582666764) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 100615985504407) (lf 1080981565829988359) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347856916) (lf 1026915281496997932) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701903) (lf 8486529212276024311894) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 125356540198966) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012121219110) (lf 828744803935240200) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 8191210135125922136086) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 101166075904032) (lf 286739)) (node (lf 2617548835) (lf 1116976278525247512) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 100064014434358) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 101164196823048) (lf 1892581) (lf 1892581))) (node (node (lf 1269899) (lf 9060319243) (lf 8781541983078813581350) (lf 1269899)) (node (lf 1450149) (lf 819740902544556060) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 131955757547606) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 6272559594774731063308) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 14362001419) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 810742496027377708) (lf 16040583343) (lf 16040583343)) (node (lf 131956429430928) (lf 131948912148552) (lf 131956429430928) (lf 131956429430928)) (node (lf 17249018097) (lf 828744804740546580) (lf 17249018097) (lf 17249018097))) (node (node (lf 10268876937) (lf 6346382606463792283672) (lf 10268876937) (lf 10268876937)) (node (lf 11437260579116744491030) (lf 125356405981236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1585320401457250336) (lf 1117015861346893920) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178789) (lf 828747003898052630) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3375461) (lf 108863999754272) (lf 1597587)) (node (lf 29140078338083) (lf 9150593950447406153752) (lf 29140078338083) (lf 29140078338083)) (node (lf 1153027620096901296) (lf 8486511180285328752694) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307900137643) (lf 7010510420318724866056) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 963853892201398296) (lf 7674728336952530599984) (lf 253969)) (node (lf 129204361715875) (lf 8412580074508629049372) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436448781) (lf 136354877866086) (lf 5436448781) (lf 5436448781)) (node (lf 141303419117745) (lf 7010438364923710062604) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876947) (lf 105557948629003) (lf 10268876947) (lf 10268876947)) (node (lf 132503030849709) (lf 105564659515436) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577650887) (lf 136347898544200) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 8781343814799604269076) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 774702703892070424) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322647) (lf 1008905279020531764) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772475619) (lf 6051162634893771505672) (lf 15772475619) (lf 15772475619)) (node (lf 3391789) (lf 7674584207470803320854) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 1071967769371164704) (lf 10000375941)) (node (lf 15369412773) (lf 1116976278928293912) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 1080963974583681078) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080994218402152620) (lf 7674638242969750470664) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1695883) (lf 85770967695388) (lf 999907981276201030) (lf 1695883)) (node (lf 103915460059301) (lf 1035913683047907356) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 1008911876090331200) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 747674506507845644) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 9329164360) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 1008900880974053420) (lf 3557187619) (lf 3557187619)) (node (lf 14966939803) (lf 125352782102604) (lf 14966939803) (lf 14966939803)) (node (lf 3162383) (lf 7305658332095684329492) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 819738700165857304) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 8855446060660679245876) (lf 106115288703129) (lf 106115288703129)) (node (lf 15906676933) (lf 7231790284410349322248) (lf 15906676933) (lf 15906676933)) (node (lf 3309887) (lf 7674638250666331865110) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3506553) (lf 828759099599880230) (lf 1122313)) (node (lf 12282290339) (lf 810733699934355484) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 15435874376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 7674728314962298044424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 98965107228724) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1008892086894460956) (lf 7449485359) (lf 7449485359)) (node (lf 44535388905489) (lf 9150593972437638709312) (lf 44535388905489) (lf 44535388905489)) (node (lf 25233924214) (lf 855785093665898508) (lf 25233924214) (lf 25233924214))) (node (node (lf 7895918115861830975622) (lf 117656804900950) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 9150638997438796218412) (lf 101716973740181) (lf 101716973740181)) (node (lf 12913153249393488019486) (lf 1035945570495938646) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326231) (lf 1071957876316946452) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 136351656640566) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007367) (lf 7453160220494521352200) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 8781532967083465801750) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 855775192826560544) (lf 1106053)) (node (lf 3422871587) (lf 1026904284635693080) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 1035927976699068470) (lf 106115691421881) (lf 106115691421881)) (node (lf 1974501) (lf 909801896485847048) (lf 1974501) (lf 1974501))) (node (node (lf 80999653353768227677749252) (lf 131950455947275) (lf 936849888971980842) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 117658213859356) (lf 12416589961) (lf 12416589961)) (node (lf 13893198019) (lf 126458870415456) (lf 13893198019) (lf 13893198019)) (node (lf 1657386792661942320) (lf 7231790286609372577804) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013707411) (lf 15033524320) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688749) (lf 810742499382820908) (lf 62125695688749) (lf 62125695688749)) (node (lf 1605780) (lf 1053959967663112264) (lf 1605780) (lf 1605780)) (node (lf 17248821441) (lf 7453160227091591118868) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 702645109854011416) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503480342) (lf 136351522422836) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140752589668560) (lf 9150639029324633423974) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309861) (lf 747680004065984534) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 130854232637472) (lf 1409359877)) (node (lf 55528894275589) (lf 8855464059666025971736) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033746499) (lf 1008906380545622070) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 7674593206973476683784) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647179) (lf 1080947482513244184) (lf 891817192172601406) (lf 647179)) (node (lf 1053936882281627786) (lf 9150449837458353291292) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465227) (lf 15704506474) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 8781325796003048243212) (lf 811091) (lf 811091))) (node (node (lf 86321931657349) (lf 1026926274868150283) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 123156845821996) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 1053959967663112268) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 101165002129428) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 8486276976612030644248) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 98964502806580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 7231754255613330292744) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 7231871356900223533078) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 828755800930730020) (lf 13221666949)) (node (lf 125905692565637) (lf 774704902646890524) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 117660629778496) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929871) (lf 891813890416492552) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433759) (lf 963864887317676076) (lf 999913478834339920) (lf 1433759)) (node (lf 97318390243469) (lf 85770363306012) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1080969471202000960) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 891789696731185164) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 123151745384459) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 94566456328236) (lf 12148170915) (lf 12148170915)) (node (lf 1654938) (lf 1080992560946430028) (lf 1654938) (lf 1654938)) (node (lf 3293455) (lf 828755799856988180) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 8855256894083166552088) (lf 6375612447) (lf 6375612447)) (node (lf 12953526425) (lf 1026919679543509044) (lf 12953526425) (lf 12953526425)) (node (lf 1062975421309026468) (lf 8191020976244990836744) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440961) (lf 909828289865531414) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 882806693175001126) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 8486313007608072929308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 1032264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361574202983892762670) (lf 7674737322161552801800) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456909) (lf 1026920777309929479) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 1026906485403975708) (lf 4228243495) (lf 4228243495)) (node (lf 62127843385361) (lf 8855464081656258527296) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105593) (lf 936849886958714892) (lf 2105593) (lf 2105593))) (node (node (lf 1253401) (lf 1117015861950873696) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101321431) (lf 1117010363788755030) (lf 15101321431) (lf 15101321431)) (node (lf 3162395) (lf 7305793440084505690132) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777233) (lf 8265006119719660945432) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672815) (lf 7896071254737473241142) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040911015) (lf 693629111553441800) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 747682203089240090) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 828752501724708890) (lf 286725)) (node (lf 87045020344130017658339344) (lf 9150449835259330035736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864796144030826654) (lf 9150449851752004452406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 127008828350631) (lf 7305604282303086018568) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10268844169) (lf 3473791) (lf 1071957877524906022) (lf 10268844169)) (node (lf 11879637129) (lf 819740899189112860) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 15704342604) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994799) (lf 8781587002582412951560) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 936845489248239752) (lf 1116992772206690358) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819243183) (lf 8855491083462813499420) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353743) (lf 1053947874377547840) (lf 132506252353743) (lf 132506252353743)) (node (lf 1941693) (lf 8191246158425383026700) (lf 1941693) (lf 1941693))) (node (node (lf 1261025489527685140) (lf 1117018060974129252) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 828761849185206420) (lf 8855256909476329340980) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038111) (lf 8634112177562782056544) (lf 14967038111) (lf 14967038111)) (node (lf 3326235) (lf 8191246162823429537812) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3211615) (lf 891806189405683744) (lf 1204359)) (node (lf 11476983971) (lf 8265105198911463276568) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171377) (lf 8412679167994082541622) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 774702707851493400) (lf 891813893100847152) (lf 95118293049477)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 5436448843) (lf 126459138850916) (lf 5436448843) (lf 5436448843)) (node (lf 16175194289) (lf 8781316788803793485836) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 15704342539) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 7896026213243641315372) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 1117019159478976584) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847))) (node (node (lf 1270031589404983306) (lf 8633778871607937433624) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015777091735) (lf 8265006135112823734324) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806307) (lf 1080992561886003306) (lf 6778806307) (lf 6778806307)) (node (lf 3309863) (lf 891795194289324054) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 891820483057057824) (lf 4630618117)) (node (lf 15369281699) (lf 9150620972045170425880) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 8634112154473037873206) (lf 15235326147) (lf 15235326147)) (node (lf 1071985919098699946) (lf 7305676339897124077576) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187979) (lf 10469212167) (lf 891820490707484740) (lf 1187979)) (node (lf 24741897609229) (lf 1035913683047874588) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1008911876090298432) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 6493947545257412608012) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 105561572507659) (lf 12147957909) (lf 12147957909)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 1761433) (lf 1080987063388209228) (lf 1761433) (lf 1761433)) (node (lf 3326217) (lf 999880487445200916) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 98966247473176) (lf 103914386186381) (lf 103914386186381)) (node (lf 101717107974297) (lf 1080962874132234292) (lf 101717107974297) (lf 101717107974297)) (node (lf 195719848542244) (lf 5682263782215928414216) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424565) (lf 6494019608349008805910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3506547) (lf 936849888569327652) (lf 188423)) (node (lf 56628540137507) (lf 8633850931400998748188) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834058006599) (lf 131954281152576) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574799) (lf 7231979435594699227144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 8781541996272953114686) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 9150548916650155622428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 8634040102376557953088) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 7674584201973245181964) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 963864886713696300) (lf 1482805) (lf 1482805)) (node (lf 191321466306588) (lf 136347898544204) (lf 191321466306588) (lf 191321466306588)) (node (lf 3277077) (lf 7674638249566820237332) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 10201169944) (lf 6375596055) (lf 6375596055)) (node (lf 12953559197) (lf 12214435894) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 7305766419586253045782) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 891813891624452122) (lf 155659)) (node (lf 87046201075363972919787536) (lf 1035911484024619032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 864796144030826654) (lf 1053942375476953142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805189808295) (lf 747672307484590088) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 100064618266635) (lf 7674728331454972461094) (lf 352267)) (node (lf 1368201) (lf 8486322014807327686684) (lf 1368201) (lf 1368201)) (node (lf 1477220814650114056) (lf 123159664394326) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080995317913600174) (lf 666609712812425228) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3422724115) (lf 1138760) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 1116978477951549468) (lf 16040452267) (lf 16040452267)) (node (lf 131955422773392) (lf 123151745384520) (lf 131955422773392) (lf 131955422773392)) (node (lf 1720444884563640382) (lf 6124994653782087483412) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268893333) (lf 126452897923174) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 12080218164) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338081) (lf 1053965466563592288) (lf 6510338081) (lf 6510338081)) (node (lf 3277089) (lf 8781587009179482718228) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3342687) (lf 891809487940616224) (lf 1335435)) (node (lf 15235113123) (lf 8412724187497681911832) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231151800) (lf 9150548930943806783542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1630361895557480490) (lf 7674584199774221926408) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 774704907479523466) (lf 83571943997464) (lf 7305766433879904206896) (lf 774704907479523466)) (node (lf 96218878664867) (lf 864776895462899740) (lf 96218878664867) (lf 96218878664867)) (node (lf 5167996941) (lf 15301853284) (lf 5167996941) (lf 5167996941)) (node (lf 17248952529) (lf 6272568601973985820684) (lf 17248952529) (lf 17248952529))) (node (node (lf 83417800140907063963435012) (lf 16643981323) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 8855256905078282829868) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038151) (lf 128651317035080) (lf 14967038151) (lf 14967038151)) (node (lf 3326211) (lf 7305604288900155785236) (lf 3326211) (lf 3326211))) (node (node (lf 10671579283) (lf 6715389545532692463640) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841239) (lf 8855301945472603127860) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772459235) (lf 5534653800828964536328) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 6272631657866327261206) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 936857579513495584) (lf 10000343173)) (node (lf 11611185285) (lf 1053925884144992280) (lf 11611185285) (lf 11611185285)) (node (lf 1017924579749298371) (lf 8855491097756464660534) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 16175177957) (lf 7010555456314998652936) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 1008892087498440732) (lf 1071964475802632260) (lf 1695889)) (node (lf 1351104630041640972) (lf 85770363273244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 1116998268757803072) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 7674539165976971395084) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925125) (lf 128649974579211) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 1008900880974020652) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1843353) (lf 1053967664244621388) (lf 1843353) (lf 1843353)) (node (lf 3260685) (lf 6494001592850987663380) (lf 3260685) (lf 3260685))) (node (node (lf 103364630364300) (lf 8855247886883911794712) (lf 103364630364300) (lf 103364630364300)) (node (lf 12416639129) (lf 8486466143189543338036) (lf 12416639129) (lf 12416639129)) (node (lf 15369789637) (lf 6493920521460625080328) (lf 15369789637) (lf 15369789637)) (node (lf 3522871) (lf 8781415873493153955862) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3424633) (lf 7674737337554715590692) (lf 1237127)) (node (lf 10847144912193109417990) (lf 6715425576528734748700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 14362001480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 8781505937789120135176) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731785) (lf 98961147199495) (lf 8781587036667273412678) (lf 2214731785)) (node (lf 3288719403) (lf 8634085118581622439964) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 8486511185782886891584) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 1080981567373705302) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 8634112148975479734316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701855) (lf 8634103164865969160278) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 909828289731313684) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (node (lf 864795044384964764) (lf 126456051843126) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 13208400238163494748198) (lf 7010438362724686807048) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211591) (lf 7305793441184017317910) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 855774093314916384) (lf 548883)) (node (lf 2885984291) (lf 83571340017688) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028272) (lf 963870381587398710) (lf 175926223028272) (lf 175926223028272)) (node (lf 16712081639) (lf 855758700152094728) (lf 16712081639) (lf 16712081639))) (node (node (lf 1400971) (lf 117656804573195) (lf 828759099868315690) (lf 1400971)) (node (lf 12416491657) (lf 105563585773596) (lf 12416491657) (lf 12416491657)) (node (lf 12175202411205714526218) (lf 136353804124246) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856716849) (lf 6493920523659648335884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570224147) (lf 15033171975) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 8264952087519248678956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 136347495530568) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 7010438369321756573716) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416393365) (lf 6641530511643681980440) (lf 12416393365) (lf 12416393365)) (node (lf 11437512784544503578662) (lf 126455917625396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321425) (lf 8855491123045232099428) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 7010456384819777716246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3391845) (lf 111063023042592) (lf 1597603)) (node (lf 55528894275619) (lf 1008889887871205400) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 8634085132875273601078) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 7231871349203642138632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 1008889888475185176) (lf 7674737344151785357360) (lf 385041)) (node (lf 783720904639398026) (lf 8486367050803601473564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167947789) (lf 15436071014) (lf 5167947789) (lf 5167947789)) (node (lf 9445818464107209818288) (lf 7231799293808627335180) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339626131) (lf 105562176585792) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 11543314476) (lf 12953460911) (lf 12953460911)) (node (lf 14430036119) (lf 1008923970718318668) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 738671705165398036) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 7895981166252251250712) (lf 18143888236557) (lf 18143888236557)) (node (lf 7010591510958326464662) (lf 1035926877187407924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 8191093041535610290198) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 1071971067906097184) (lf 11074117765)) (node (lf 15369281669) (lf 6641602571436743295004) (lf 15369281669) (lf 15369281669)) (node (lf 55530236715013) (lf 1116992771602710582) (lf 55530236715013) (lf 55530236715013)) (node (lf 1957999) (lf 8191147077034557440008) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 11543085063) (lf 1071965575314260038) (lf 1302663)) (node (lf 95119232770189) (lf 1053928081825824796) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1026926274868248640) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 765688905285763084) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830433718291) (lf 117656804573260) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 1035922479140929580) (lf 3557187603) (lf 3557187603)) (node (lf 1818826) (lf 1053968763756265548) (lf 1818826) (lf 1818826)) (node (lf 3211535) (lf 7674593213570546450452) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 8264961083723387158552) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 1008905281033994292) (lf 136902151184565) (lf 136902151184565)) (node (lf 15906676901) (lf 7305577260705321746440) (lf 15906676901) (lf 15906676901)) (node (lf 3326271) (lf 855785094336987158) (lf 3326271) (lf 3326271)))) (node (node (node (lf 40133852209157) (lf 3539321) (lf 7010555472807673069606) (lf 40133852209157)) (node (lf 15503515811) (lf 7896017197248293535772) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 15704342600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 8191237149027105013768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 12214255623) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8486529180390187106332) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1008911878103760960) (lf 62128917192781) (lf 62128917192781)) (node (lf 3080313) (lf 882806691430170636) (lf 3080313) (lf 3080313))) (node (node (lf 7896026202252887867526) (lf 1026943869403299936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 1053936879261270060) (lf 103915996995749) (lf 103915996995749)) (node (lf 12913288357932668928030) (lf 8855491115348650704982) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408153) (lf 7305766418486741418004) (lf 3408153) (lf 3408153))) (node (node (lf 35736342749209) (lf 10201579544) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823350956087) (lf 12214845494) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007335) (lf 7674521149379438624776) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 7674737329858134196246) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 882796790993436704) (lf 1138821)) (node (lf 6644097059) (lf 1035911484024651800) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 1053942375476985910) (lf 106115691421873) (lf 106115691421873)) (node (lf 2040037) (lf 936823494652723208) (lf 2040037) (lf 2040037))) (node (node (lf 81000833945388945089052676) (lf 136348502523915) (lf 1071957877793341482) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 123155772080156) (lf 1515697) (lf 1515697)) (node (lf 15772278987) (lf 128657893703776) (lf 15772278987) (lf 15772278987)) (node (lf 202317723467824) (lf 7305577262904345001996) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 100067101294636) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1026943867054456904) (lf 1761367) (lf 1761367)) (node (lf 1157561459784024256) (lf 7674521155976508391444) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10404098780955983101962) (lf 7895909108658213191704) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091763) (lf 12080627764) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859683) (lf 9150666050922397696102) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 792716001010778134) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 891817184522125344) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9150611964845915668504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570617411) (lf 8486529194683838267446) (lf 5570617411) (lf 5570617411)) (node (lf 1071986469458690250) (lf 8191102041038283653128) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385055) (lf 1080947480969019403) (lf 909831590682116158) (lf 385055)) (node (lf 1053937981793255562) (lf 864776898818342940) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465223) (lf 136355548954736) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 693631310576697356) (lf 811059) (lf 811059))) (node (node (lf 99516339658901) (lf 1035933474257108999) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 125355869110316) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 117656200593484) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 855765297221861396) (lf 3211529) (lf 3211529))) (node (node (lf 2214830093) (lf 8633850929201975492632) (lf 2214830093) (lf 2214830093)) (node (lf 9076653869361651826838) (lf 963869282075770932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8634112179769926238370) (lf 7305541231908302716936) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260721) (lf 7305658333195195957270) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 828759099465662500) (lf 13221798021)) (node (lf 125906229436549) (lf 774704902915325980) (lf 125906229436549) (lf 125906229436549)) (node (lf 125357547602052) (lf 123158187999296) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856929839) (lf 909828288926007304) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695903) (lf 1008900883591462956) (lf 1071971072872398928) (lf 1695903)) (node (lf 130304007577741) (lf 8412679153700431380508) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1116998268757835840) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 909804095509102604) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 128649974611979) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 8412679162496524402732) (lf 12148170899) (lf 12148170899)) (node (lf 14899822746) (lf 1117021358502264908) (lf 14899822746) (lf 14899822746)) (node (lf 3326223) (lf 7305676346494193844244) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 9150404799263056248856) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 8855473082258443518004) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 936849887629803542) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 891813892429758502) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 8855247889082935050268) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575395639430) (lf 14362001484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192090855) (lf 8191246156226359771144) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026940557) (lf 1026920777309929483) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 8634112140179386712092) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1026926276613275712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018041) (lf 1071957875780075532) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619768341) (lf 1117015860944044043) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 819754093060210740) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321423) (lf 8486529217773582450784) (lf 15101321423) (lf 15101321423)) (node (lf 3195163) (lf 7674728321559367811092) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 8412580072309605793816) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893667069982) (lf 8265006136212335362102) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16577781959) (lf 6125012661583527231496) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 101165404782618) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p39976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df23d3c2f101d645a416287a6a4e3022c07582c9008a0272937c10b02fe0582936c09503de497a044c06d011149ae0b48124a4d3014c8895267861e1a4a932c4df0c211d6e16480eb22cd09b6034826c818b1d6c06252638582498602680fb2315497e082925d89aa038a92dd1b30141496654183f7152d495e19b80e2a4ab0ce40714767909e1d9a929c6970a01494620a8206a49f1fb439e473180ca02443989224a49b1864287524b879e0ee2911c0712445492634a850e8eaf03144038756a3d747ac1075247887a486a8c9d1930189491617b9168a48704148ca52418fde201e43d8806a32b025c18180e28eab0194062875510f21cf403f8007242515ee385857a8fe303148ca81628eb303143aa875910f221a439e87f100fa00242375235818a1d543ac887910d21cf43f8923508dd48fe1d88410a47b321c646923b8cd6321291cc071060a038a91bc48b09fd48be0f0808d245d48d6004807ea46710545565231872245f2917c113245b0e448e2522b871a1042914c03b0141489625e8065087a4892913c065244b122423852238c0212023afc75f018948863858400a43f03143aa88790e7a01fa90ec0650306058a90dc6270935446e2c8911aa4331d0440b52178eaa031290ac6b30a25484e8b5826ca40b481406251bd829a1472431c87d10c61b0a3d3c09d237a1e9a906c065241948463a087bca41f03bc041c0650105483601f807aa417060c07782f122f948260329162a40f105419751a18b2214128bec065234220b43d3826b002a001c8be51a180ca1d143b991a0a327464c13752058eb61f4e42787d2a4070c1c8ec52018ede1e028c1c01b018a460c39247b3905a1eca8ffc0e10a2547f603781f30a6605d23f4c8690fd147ee11082e6a3f304648e747f78fb21fda8d9d1b3018947de3ab80c4a2370314282911b0ea9475601e806501de06d403e91d5025d47d68f2841aa3e7472410351f18e821d328f7c1ed23db0c1c20642a9811e0aa28f5c76f0f1947a640d87d90ea5479e3d991bd905a1d4216ec09301fa0b748de51e590de1f72396c72d103545fe8bf820ca3c71084204486f90e221ba3aec75d018947860bf836ca2630a6417547ab8f5644c419451df84fe0ee28eed15b06d5476e36c856b0e2147660f68410a3af0a341e0487f910221fc8af51d58ec621ec39f51d389ae038a8e8c3a7082146be07d91aea39f01bc0f883a702e5473643c87aaa397086c2f382708f4721a43d151c98f1a1d064348740a37f01a48df51c78306081a8e2c067018a46540b351c381be10428e0d15b0de546fe01e807a8e9721ec3a55165a2ca0caa056c093015946f602b80a8a34f023c034821b234e0aac3d091bb90f61eb28c9d1930f4546e60498057015b03fc05651b780d2469a8dac1d7036e031404f91b38eaa21e43a451b181d60b2419551af81260134054518f94ca29f411d8af68f3f196c58247318fee1cb606287310ebd1c8e3cf87a70e461cb439e87f5231d46b63ac80c4a31f463c03f51ab90d21fc28d4c7a7105a1fd28d3c21b04d9469616080aca34710f42918476a34301ec0028160a33f0274194919d8e96466e43d87baa333026426880e2a32f46540625191a32203123b7c8690edd46563b7919390d21d628c8c75b225205823e0c72d0f81463e0048470a31b015c8c5c09301591dae43c876aa313019c01f80ef0306458e03d80c522c61cf23c1c84f0f0502ae04980aaa2f345e43cf518783be05828c2c8790f3d1dfe43d877e8fdb21e43f6518390f61d5a8c0c789041145fe06291630f111c9e06287570e4e1dfc0d047718ee2213c3d2517d82c201ec8bdc76b22f321e439e5177840e04bc8bac78b22e721ec3b151718e5a1e9a8b7c883108b21f4422516d81ee081a8b5c7a7018a1cb43ae5169843609aa8b3c32922cb03143dc916390f21d5289bc29508694416065885b819a10423e7c8870d361cd639a885a8e73095489b440b8d9e4412204c40b01ba1022115c7390f9d08a6114822b0d951cee39d887ea2c31b44378515f8d9e1c428aec6f506da456e43687c590fa1f12399c86f0e661f7420b473b8e7621ac37a51598dba11ac293515786b60e128aac51b0395454e0fa840d01c216228a8c12706d9453e36786f4a29b448401c514b8db61c428a4c20508311f3644087cca28f0d4c1b650ef8cc211ac877486582ba0e623bdc8650d851cde39b877a903b220440e47c7a2861b2a1a6c8710f8d0cee1a6833b01c545163508708a28700cc01a85bea2830c3415b513f864e080420d513d8e1a1a6443f888110a9145643788711061142e28580cf0a2944ee36d83f7072d0b5611082d5056d44e629e8124a26f0f4c89ac3e3070544ce3cf913190f21ee2897c3e50e1144b6039847d0dce11ea895c7f32253213c3b8512788fa44962fa85ff0d95448e06a80db0071448611182250d95447e03984d908f5447627180e2904b21e4412511b90f2204a88cc3090d21445e269911580e6110c23e511380da040c044424b84be092c01c511187da1c22887c3e70e11443611382b6a2171bcc2e3910990da20de43e8836a20f1b3c3088657220b1bcc387886b2207220443f51018da61bd287fc6d50de943f637a86bb06d543ee191869ea1f3089c185827ca1ef13c487850f586460b2a879c4f309f23522878c46b0919) (ReplayFast.packedGroup 6 0x22c04782cca6c7096c1c4536187aa0e2a9afc255070d4d763758540a6b71bac1dd535987c609541c553578e321c229aac35307ee0e629a9c3e30e114d461ad8386a69f15a42ac462d8cb618b29a6c5af0c7d4d2e38d834908694d26186840ca68f21b437a53458e361c229a1c14b0a394d062d985b100714cfe048808f0c594cf68f28418a67705341c442cd86460b3299cc22105714cde048808f265d4cd61e9838aa66721bc4235331867a10b2997c5a30c5d476618691d8a65b01a43fa91ab22e246b4008826ca65702442648832a653110c23d532781fe4c9602c80aaa6471d2c3f74ef381e6039c0788ef2a64311c498fd24f00fd219e033852310ce44ac0b3531d8ed61d2298dc5b50c7d4c6617984150eba10cc1ff53178082121c2389315a49e01f22c2c5850aad4c4e0f5811f03614c4606780cd252a16d434752bd813a4af4104530f824606c2986c41503b647ca985c1e507220582984c53302f54c1e07680470966028295bc64b256d4c16070850ea60701648c5530183ea162293bc5bd24ed182630186090d954bfe2df86caa48f06dc92352fd88961b2a97dc7f708dd4be61f58382a2f345e41364e5f8542397a97bc19323f94bd629b8176a5e70854906917904d54bc61ad8382a5df137c24152ed898612fc86d90d10bf611f2975c1b7040d4ba62608832a5cf01bc0f880e2a5cb01548c552e3884e1c22970c03b091612cc03e92dfa3e2027a96ec1f302e54b6e2108406a583007405551818ed6460235ac7a325811ab635a86ad0e114b662d085caa5af039c01d807aa5ab0bec8d652d381c21432968c1e103414b3e18381f524bd4b360fa911ca5971a4434792c98b6a1912963c43908dd1a0634080e2a58b04640bd527b83e201bc93d52c382ea00d423d52c1871a488a95fc209013e4af63a5878aa577138c94a52b9876a0ebc365511d862a447295bc5af0c894ad604e812f25671d943a652b18c921912957d1c90411491e1639246a55b027c955c56104114aa6259809ea54f134c23d52a589a61432951c6af0d521c22950c0cd01961032211c4230e114a7e297847aa53b00dc22f529b8a46059a94cc83323014a5e0198260a52b0c54348520182c648040d052938a6605e2948c44309054a3e8908260a51b1d0403f528b89c24452944c1b302614a1e8df9279807a49e2942c64d05c50b9608c817285c30b9438382e0a50706cc0555281902613fa410c03302420e1413046c390421b0a93fc413080d49f63a0807aa4df00f48cfd27900f51eae16282ef011e467c00387aaa4b719341735247808a085c04e91e7055548de8bd807aa45f1f8420c5229888e1b2a913c1e31065461e03d917b230d487618a840ea4371f343e1521781d60114164919ea42747540ba520b8306461a903d279237d475637583b8a39714dc23d43bf8f4609aa1dbc3b70d8e0efa8d4c26f235211c23d5c2ef0f55467e045919e8f4f022c3d3475b81161d6a8dac08b24b5469e0349212a32701a48c951a381d246d2893c073224d1cc626287308e4701ac391518983b246228d0c0f3246d220626091a090fb0bcc903487b8122486a43cc091248d15ee267857a90e30bf4917486980d6472a433c4c72345218608691d490bb0764937485383b24872428c1d92415213e25f92269097022c914484985ee469a03fc06500fd01ee032807a81030194040407d80ca01f2135c06904d5028604580a08557023c15541a1811a06820d3c08d034d11ce035847288e301ac238409d8116027224cc091093111be035846e88ef01ac23b447580d611d20d1c08d034509c6034827084df01a4137416780ce059a0b1c06702c50596033816482c3019c0b044978122125a04fc08b013d028e04580a2855b023c156449b8122126a0d2c08d03491dee438877a908321c442047fd90e21ff23bcc8710ef120e64388838901f21f440747b590fa1ed2394c8690e511e6643487988ecb21a43b2483390f2485a390c8790e41201643c884a8fc721e440247e18fc61f823e5c7e30f9520864198820900320cc400484390ba212241fc85d10851ffe42e87fe9077217441d472f91021cba417c881107d1f663ec8852905b1f64417481b8fb2206a3f5c7d90fd520ae41688508f3b20b43ce4823909e20aa3c7c84f0f1d1c9643d87248fcf21ec3f3479790f61e5a361c8670d851cbe43086c28acf208c2b3401b8e5e006a395c72b00351ca6394801a8e4b1c9400d47218e42006a8f9c0ef00ca47ca922c1e105f20ffa911c0692489461e0898067230d067e0eb819ea3f3134c9115141812e450216ac09705a902c604980b089470264251427d80e209f215fc097057d0ade04b82b68573025c15c42bb812e0aea886c09722190af604b82bc88fb01cc23e417380de05ca0bcc06f02f105ee037817a8153024c05440af812602ba0bbc06f02ed05d60378174836302540d8447f80e611fa240c073090111ee039847a831b06348fc511f8892447a87cc07121f149ee18a91d28f571eac15552798e7e1d8e43d8763026147ce8f9807a833f023408681b5033d49de2dd8038a4eb1c7c384527380aa02aa8dfc0f1237d466e17980f5082a0ca23d6d19b0f59481602680fb015546962ec845ea2d3024c8d247d5a40a1002241c073090510ce41687d4885710cc382842a901b1f64406477d90f2)) (q (ReplayFast.packedGroup 6 0x39e4350870906fa07140a85197887a125a708c1df27c123ce06c80d711c71074207488f80c60e4417e888f232d23861be83e702820f82464d4bb296e121424484f12906036403680290e1223241f683eb056e0a7c14c86190c3a531447986f710da20dc4708e110b26384a470c8e329822382708c2c30b263842479c8e711e608ec4c354c580da164c70654c38f8a0daa464c563119153062d085c4a97f52fc6e48dad036e371aa5fd4bf1b6606ec6fe54bf837a06d46d854bd84761732a5bc485091201b472d851b296d52ee015801d2973175422f54b780da01bc73184eb09f613e4a4294b7033622f2a5bd48500e201b471994af00da01bc6f68dd1021652d428f94b103b23852a5ac0db01ae1622959c09f256604c2a59c649094552c63f888970a8e222aa57c2ff05e239943538e4ca95b528c72e53218032001c99054ab8b1238821a2c3e5068a10d2a54c4f11165526e039949b0912122c7be549b80e601b46eb84851ba95216037806d2935520e380948301b6035c2a285891216521403684891cc5529e28d8f6ca94b117c28e415582b205548c154a38912122c86354a18e7a1fb4237549fa646027aa48c6530e114c5e21c9316a6d74dac9c1548381b6035ca419490a937525ca4d8dd100de01b4a4ec17f1bd9526e0379497293301b470a5497a92e060c0c28f14a92f3cf40c08fa0a92b09c43b88166a92737dc0bf8ddaa9231c04a4690dca91f060c81d548d81b6522e064850ca9134a8c2894f478302060c7a3548780de01b46fc8e2102fe3772736c06f00da37e41c88e6ca90b01cc86a54838a8a1622a40c41728ff1f84444547d8f8a0db2a3dc183030a3c7a457c8bb115e11ac45a53698ca6096c9b48382a833036c0649418a8f31d0c3f9848908de002403e547785e24cb2a3ac2f1234d1c8e391826ca8e7048c08e81cca8e307aca37c537032205d2a36c21528d70bfc136546989fe519e9468816a8cb013407d80888fd312f4252849708b21fa44045463a24611f2a30c4e108f9517e2da8646a47f0c4491f545d819e0334349545b821a06ec0d042ab808a0bec10b82c70e521ebc15551e785ea03ac8d64785858a1e140d08005002a479a3c2c7850f061ecc3a782a9000e0272910c1e9060248828f3c2ef23cd51660ef811302cd515e03381e70eb9515622686caa8a70bdc138545183864ddaa27c1e502cd48060ef8113036a05fc900544d8bce0244313821b234e09b442487a9064a1f6433b5405a80a19daa25c45d00b61772a24c205288f4cf437b5445838a4ddaa21c4dd0c6e1134251544190da20dc2e2543f8dd61b2a897c71d225d50f62d185c4a8770f1c9c6543988aa1712972c707039e4b940e653738b5e4adc9b9863ea6cf0d3441c936706d94db632d85a326da18a2a1bc35f02760e22a1ac6590b5218a2a19c3f7083150c602c80b0a593026404b92c8a85f0c6434d542da19e399424390d6a85738cc83e848720fd50a641c8858a6d74dac41e54278126025c329825b05d1509612682e0a84709341c55179a2f201faa10c81d0a513bbe1648eeea83f13cc34c541d813202542ad541b887a460aa0cc6a50a25401e76482c7200d505e881870ea82b191432386490d213cae79e8f2b036e3a62a09c83b0f9150461f28093012e0d149ff540f86a604ac1b6540d812602540e8540b87ce4fd2a04c4c9280f19eca02c82b0eb9500e79b81b71d21219637088648be717cc36554018e6a1a629ffc65105cd3cfe2d185c69d973cfc76553fd81a200b40bd854702e54fce36a93fc9e7f4fcc79f81bb1db53b2e7659000a7f74fec1cc53fd87321bd49fdc22b10ed4fe604c80950ab94fde1f381cea7eb024c04a81cea6ff06f40da8ece8ef71dec4424f2d87ca4dfa765cf2d037a3b2a9f9c1b5036e3a6a9f8c6b90d7a149a9f7c22d045e1b2a9f6c08f05de1d729f5c0ad07da02aa9f4c4c5087a11dc920849aa7cf01a410a8720a7cb132421e85e708ed4f8e2f38474a7c3044c3f853df8122131c41953dd85fa07a48d653db81d603d46d953d9842a08fa9ebc0fd05a6462a9eac1ed03614f4e31282b8a7a31b5c38753cf89c212029e6c6b32797134c28742d186060b449e4c221056d11b608981df00ce47dc8d691c50e4a1e8c2368270a1fb21bc87e53c780a2022243fc87f10d54f162d1910aa78717349e0d1090de514ee29d92fca77f168c2e553bd8952129474e53bb8d364ee639a8872a63f4cf487f5315a62a11ba00dc80d00350e7625f8489263e11d21cac3950d760e729dbc2f105ea3d629dac03b276712a404f51e7858a02748f382a8a763044c0d053af860e101a9d6d27d0e9948de91b8162a757025c18680e2a75303c403d53a78216044c74653a58e4a1cfa3f8c0670fe14e8e02f8038a74316dc9cfc6e90d954e7606780cd0d1d1eb617783290f5a0aa29cdc2ef042e0b0c15553998d2e0cba9cbc537272b07ac08f817aa72714bc9c8c4df09014dbe26c936ea71f3c842978f1aa32f07648cb8164a71b0d6c1f58384a71707b41868406a7130b7c07e918aa70f0d343ee538589c644629c1c5a10b8d4e064178834a6ff0cf421a537d827e0e129bdc24d07054de638b8708a6ef046c0d853758cb61c3a9b9c30f05a94dc63248708a6df112423e536d8b8a20e4423536b8f960daa9b4c6c90bb94d9e35f85c4a6cb) (q (ReplayFast.packedGroup 6 0x21ac2ec85c90de2261aa3bc1d9234d110610f821d0e5d10fe03680711b9a01bc6e28063112e25cc1c7947705fa0e448d691c52356005c08a811708ee17a42f294ce872746b48d58477002e110421f91c50726533a1c7c5e705fe46b48d58477002e110421f91c507260e3ca67c6f10e5e21aa331c54f0cc551de20589748cc701b4a5a8ddc817b036c064806d0b1621c433180bd0a1a376a469c7f3235644a48d6800f02c502f62c5866310e202f403680730b16523473e4779804e007438d870926a60f9c0a840bd8ef221c433180bd00da523414c8e2e8ef3234ca4188710cc61de406d80c900e201bc0368e611c6637b428981d90aa6146c28f94190d66396c7328e4d087213342f380f528ee11da469c8710cc6036c064807100da05f40cb8e611c66144ca0c88d31cc9533628d8e5a90631bdc46040bd8cc6520c43880bd0ef316544188779031621bc03686f71182065c70a54cb80e201b428d8e36817b036c06486630a1a02f2469c5e70c32234a959c6f72347124c446c80110e902f603688711d0a3984a41851b032e39d421c804b111a02f48c3c29f1ca902f6037806d1bee07640388e3d042a03d405e906e911b01b4045808d1116370470481fb03862232837c2f100c647dc3ae94750e4a45c42f485e5022a045c135872f02aa21ac37888c0817b01c40368e3d05e201bc6fb8063017a11a4262826d1d061e8439281131f071554704466390e201c40378f832566146c0cb906f0cc6121c80580ef291a423c7f8821503064834445873d053e461485a82f1231211a4136500d811a468a805c51b291a4122331d483032e154c28f866300e652348274663807e520c06c807300e201bc013801d005203bc33194cb0d664a8c1be81510366072447083ed038a0e3415b8fcd1f7e402c0c191869f9b01cc0378063201a3ae47e987a71f994036077818310a2461c80654cb81de01cc0378ff70306230490686f70e7a187430c886b0ed622e445d88530b421b4408a81170e5d198e077948301b60324039807100de144c8488ff7042a060c460920d111622f437b873d053e21cc8c290b70e6a0bc48c4826d0cc61a62837cf8310e2532c243829900e6523483754cba566146c43894cb291a41b2a65c2991f05532640387a0a98f0bf491848d3917605042b188d2a96f1f141b852b390e2036c0648073256614347c252b39f0621c4015801d090e52347bf92b308bd52a614c8f4ca94f01c47ab82f101e208540378f1f01ae3d14a3d81d910a24834918838d0e7a3de48c2921d04da179c7c752b380e23d5c2e085d91e9a00fc10a92b3058209043cc87970f7a1cfc14f8f6701e20bc4194807b040a3d12959c0c9003a462c75192b305924b0614f8f66a567158446d528383b23ff285cc03b22c53e0e43880db01923e0c2868f70a1273f647c4c18320653e0e28d807310e25234783d0d31c83121c8654dfd839202a2438c07300da21c46fe8e5d2946529c6fe806d00de049c0cd887100da01cc6fe8e5d00de3f6c0c094a89bfb21c4039806f1bfa39047fc4dfd89f613c44388dfd298e52dc0be84eb00e63c1c7c38f4321263e2400b800502263cbc2aa8f83092e49f44044f8980e63d0c7c4920d05323d2a7c4c1d900e201cc7aa80d700c61cf43a1876b0efa1e3c98581610342081c7bb838d1e5e104c90e85551f123e0c17f932aa127035c0398027036641c474f81b703623cba838c0c925813c1e27d84f110e237f4a5b817d019201cc00e803d0216390482890031e0e4a0c0388073212600f409887670e8648348df9071052242e2801c1bd2565390672094b49d9b3b3480181bb1db93b360de81b51d99531e0cb94b6a98b187422f54bb8d821aec29354b79c824806a4185529c8337f4245887100e601bc72092010a364f967f78183208d48067208dfd10e201bc9008e6ca71f17543845201830a060c9c74e6d80e601bc7d381811e8539062a394a89c471b3c3864e0b8a3e16226fec07310e201b42c98e1a9203188c14f82990bbe394471588c9842a51d2438c4f910e213c44b1489580560074327845e90e3122427584f109f6520c06d80d700de01b403188c90e361a8c35888711bfa24042c48e631bf2395c2a9817d032e3774710810b03b222547058e8905ea4642705c0d901ae0e342078e6c920313ec27884eb0912232438d86a30d6221c44808dfd80e201bc03680631c7e379c7208e310aaa0bd471d8091087a125c406875f03b2383a480c9010aaa37f2480c0d901ae01cc037806d1d1215042f386eb0dce103c73689009bfb147c6fe47578eae125a6fec06d0b26388c70e843d27ca490424b487189f613ac244848511921c6c35180db01ae01c4037806d0ab2162428f8dfd1c6e37c473c8e0505fe21c26fec51f00de01b4031851b296e382c17f8dfd1bc637146f0810d036a02340eb87269bfb52dc03688711bfa371c0ec810b02fe52c2438c0d901ae01b4031808d0226077c43893e123ee47143bf838d0342103c0fd8e169c1701bc0368dfb1c16377c9008e22a96f01c4037806d1bce37fc6e692011c1d2326242848909d613c427d806d1192396c0368e7700de37c40388e372906036406b851d032e154c28f94b71c0a15744388e6729661c2420e840ca967036c01594b2a96f01b40388e37004e00742aa8e73087a125c40491ab27ca) (ReplayFast.packedGroup 6 0x21fe43f914e91ab06c470347bb8f2e1eea454c0c9003a4fac05686ab8ca21c22354c0c9003a37f2155c0d900da00a416082b7055636d41618db687271b548e0914685570b141648e24817b0b1c721401b817a0e4c03688a90036165c7318e2100da0aac14f8e56855701bc0368df903b2065c06d80c901ea0aac28782db8d521de2155c06d00e238fc1788701032e01cc73f80db0192007428792a30d4a0df49f58e8907c2370c26685e7022b0e340459192803722a41c9806d022a006c74284850a3639da00dc393017a22a408a8599003612142a7806d2996533425f82ab0006001c16d851b00de01b40318027003a37c470c87090e02076407b837d1156054417b88e1235a0e341df42db800612fc064806f00da007428d8df11c321c040ec80f705b6391435589010ca6175c8c58e2b008a36f2355c2f700da1aaa155c06f00da0aac28d8df11c32076407b8701097e01b403182db1c8a023c17b88330e92235447889010d571a84a5986ab1cf239cca268e5091e3036c064806d0056007432985d72316128c7158dbd1ce60b1c25480a091ab1924325890085b70364036802905b60ae4324864b0c6a24040488e7285b7194c32882db1202022c6de42ab8e121c0415588ab81b201b4013801d00520df40a8851b07da0adc72242ab91560a7c15548ab897e03e41bfc8f104360bdc047806f00da009c00e81510a361c246f881c511c238141c6846c855701b428d8e50803702f42cc839311520364038806d00c6009c00e80291c7a39840cb87010a3639d400d870906fa05440d983ed11c2072415b838d1b823924023829f0f4e395200dc115115201b41c980bd1cc2146c73a84390a86065c0378df700e238f406d80c900c600ac00e88ab029a0dfc0558e2f1b82012c10a808b00363a0c2aa84a31c121894319863502263a1c1558e488037022c21c8063098a12b44598957092e055c00d48ab80da009c00e8151122222ac2aa81c31d0612b46e048ab81b60324015855d25ca19342514115915201cc03681151cf9149e31d82be822b22a403680731cba1c0405e8e7f1c3603dc0378df303b201c471c80630afa39ec293897312ea1b3c8a7886d10d6440c388870d05fa0e4426191c5235a005408a81170f46218c2f182708a4f01b4454807300de37cc0388e39072639740cb80bd1cfe386c0ec80f70e0215f445580d901ae0574293890711aa250c14f8e53082a23a62068e6891ab01b403983cb1cb9149e03688a900e601bc6f980711c720e4c72e8197017a39fc70d81d901ee1c042be88ab0a3639c436986f110da21cc43587c5107e440c40e93f12976149c28b806d00e601c471c8e5d11aa0bc414f8e5291ab01b4039806f1be6057472e839311d21c4448488d523c223d246ac14d078623540fc894491d301b4039806f1be605740ab8e7f1cf603dc0ec839300c623a43ea84c309da17ac4c98619131d23a603680731cfe39ec07b870d098623a273dc07300da02440468e7b0aaa381a474c06d00e601bc6f981d900e238e472e8063235a23a41bf8e2d0096085439448e986da23a2455c0631116230445a88c30da6453c4359103103a1c44386852705fa0e442618519232122a605e839300e601c403788ab0916121c2a1854f0a9a22a48488ff7209e03bc0c181d9118222d436986f110d6440c46194c70e2122a6039806f0b2e166c86a8ff920a2060c46088b50da61bc4436886b0f8a2074a5d8f8d0e120df41b688a89f1b036c06489878d52143a455c0bd0a9e0e4c05e898711553e1e81c848920693e06823848920913d1e957920c930f146c039806f130e12249f24987930e3fc40c19048930f165c7f98183209524668658597219902f605e891891e30df438448df87da237a2f4c07300da036c064861d0a2625ec73e84f312b50e4e05e8073005600741c985e91f0a526c478893b92b6117c279861d12f523c61c9807300da375c2f48f8500de3c6c7a18183106b526c015801d08be153c45984f30c3a22f22f4c07307263e1c2cb85e8887f01cc7978f43039610fc74f45e9817a0e4c27380db0192144c30c8979290625f436886f110e61ffc246844188a214721c9c393017a1104a46848900de3c7c7b885e9116e060c7a245e9a9520f7414f94a71ecd11061c98487091201bc2a185e90b2e3dc43808f4501de51ec2a780711eae01bc78f88b51116230423585210a4a119c378886b088251dc17f82fd0816230a331d2a30a1d17a62a1806f1f1a3c847c08f470b93036c064802b003a143c22f86130a9e22ba2a4d17b10a510fe0db88a2872710fc1c9854929050e4e05e806d1bba10fc2a3851f0a62150c03680711b9a01bc6e28dd101ae018c44c88b712fa52346ed84bf106a1724331838f0eba377c3e09171072617a423286f110ea1cdc0c5829f1b9e0a646e588f1042a24ec1358415071a48746e948f19132018c20983cb07a60ca447d88f1046a08e40aa439391320e4c4bc466380da03dc6e445c980de01b46e281d91b910e4e0368dd1106a01c46e6806f1b8a018c1c783931bbe0d442f9443f80da3774331920100da01c46e6806f1b8a37446e481d90b2e376ca4d84bf090a03dc380843f08d6148429285c9106a51dc048808d1bb215546e3483580da01c46e682f1053e373a2e4c06d1ba21c040388dcd042a087c2208dcb106a)))) (q (q (ReplayFast.packedGroup 6 0x167426581dd019200749f5870106fe0a7c06c806d0052373c7138db9032e242446e82b701790dfe382870700da03d417882ab08da37546de8e2b032e22ac022837e88db035c0368063004e10e446e83ed07d23d4c0d88dcb1b5a371c10a804b011611b40aa93e091bb150c46e488f80ee10fc00d807300e201bc0368e391c66379c6e68e370a46065c2428e3d0ada242414c85430d520a7c46e82ab1c6115b606d80c90cc501de06d80c900e601c40378077111e122c2b6907f1eaa3efc84890210306198c0cb807100e6242414c86a9053e229c82d8eeb059241e22b6c88f008201dc00d80d700e601bc2b68e491e82162c2cd8f4b01de07747398f6d1fb61c247a68f5307d251143548dfd201e06dc77c4f53804e00742a781509e9b01bc0398fdb01de06cc6fe4e7381de166c06c80d700e601bc7a68f1b1ce61c240c18f53106a10747b28f191eed3d4e14f8f6510a248c41c684071eed3d3638080d9004e007401481970e120df448481510d520a7c0d981c511c20adc1c68fcc9e9703640398063004e00740148f43206a065c380870906fa24240a886a9053e06cc4708edd205e0adc1c687a7204d3d0606d948b1c913c560e285589c9315b4447848b00ee10fc00d856901b2035c039806f21a63e147fb819703ce1c0414c829f216e3c542a98e490a82177437386eb0c461de4207904f21ca3c661c888509e2b0bc4078806f00e63fdc06c80d7209e16740c188510e3a48c41c6840f21c937f60c18943a55e01ea2b6c88f091601dc4a1856d00e63e347c24943911e122c21f80db019201cc4c38f0691871cf403d456d8e02065c447848b00ee006c06d80c9053e261c381856900e601bc0318ff7216e413c2ce81e70306154c44588b70a3e263c2b688c2915b0b24050488f80ee10fc00d8073218e3df44478943115a411a4c9c5df0c4522b603990c70e0243b47be819700de3fbc2b481831182167438e8719053e22b446188bd216625ae34b84150815250e03990ed032e01bc7f78f810b22060c45b488f887e01dc039806f1fde411c0c184e7218e3df40cb848d0e021dd63ff88c10a9721cc37b42db86fa0f8208ac575105a1dd203bc489090e10fc00d80db019201bc2a5896b00ee22d44578523249a3fc203bc01b087e121c244894312d6223c38084cb01b60324038806f00f201dc7f88fbd0a1e1abc35282db254622a47fa8fa506fa3adc17f85e703ba04541f0498b871a464a03bc0790a96223c3808489090e006c265843f00e2079c2918183112e25cc14c829f1316423c83690b5042a01da4c5c0db019201c4031850f0d4a407c1c7904c911f121c21f806f1fb23e24447496b803610fc2438489128605f40cb888e928701bc78c85231285223e2a58489090e10fc00d80db019201cc038806f1e0e3f6483e850f13261acc852454b8912121c21f801b01b60324039851f1286223c0cb854b0a1a3c1a4a1c4cb01b60324038806f00c63dfc78c8f530a1e1abc0f386b311523d047b18e9d0306022c4c7488f803615a428f8489090e132c21f807300e201bc4a190cb1fe2423c38081e70a861504375900b00c603bc0c1888b1182223c4b588c280ef01dc23294749287036c06489118a86143221fc51b087e37f400d80db019201bc036894302fa153c2a3850d131637146e489111bb5262e038806f09123c7c7ab89932581250e6fe87010056007428d845f003610fc26580db019201c403780631316250c244861d0a1e3c7c7ab81e70a46225c4b988b512de1bdc03c8873071e50024a1cdfd0e02262c2a9806d0a3610fc00d856900de37142918ddf0e32250c2ce4ddf92ae036c064806d0a1e25bc2798dda93170074015845f0baa17646fe870100da146c21f801b0ad2036c06c80c900e601bc2a185410a1a1b9c3758f4b07c220d430e86911e9a376c6e78ddf1e2a1a5c4c54f4d899601c403784891e3e3d5c7a68f671f1e079c10a80f11ebf0bc42f3889b234d3d2e00d856900e601bc015801d0a821b1c28d845f0bb2035c013838907d606c42ac4f1580e201b46e685e71bbd3a26037806d03ba079c6f14e7b80e201b471e80f71c1d01de17880f100c6263c8d6817d00ee46ac8378477002a099c8e2483588524b8a396c72d0a0510fe6fe801b00e610fc28d8f85106a16447a1483580e601b46eb8e73098201bc78d802b003a3d0c0c1845f106a176444c91891e9539de10a826a9ce701c40398f5505e20a7c7b24e578cc217aa724c07300de1b142a046b58cc20fdc9e8443f9bfa006ca46851b00e601b444a859b0e12162c06b80c900de009c00e8dd71e363d0c0f3818327d6153c2a6843f036201b40398dd700de3c6c0c180ef00e23d5406c802903660fb41f383eb04120adc1f0878d0d6a3d7a710c88d091937f66fe801b00e601bc28d8f6d1e2a132c0f385231e7a01c47a8806f1e2a01b46e880db0192018c0c1819b111622d44c78543242a3d826fec07300da146c6e1cdd11eda12247b849938996018c0f38523112e263e07882f110661fc439e800500f525ae1c7840a928b0a640228dca928701b40388dcd00e6375c015801d0d4a117c6ef86130bce25aa488c5910a46259a484c027003a0fa41f68150920f086c8d3490184760dc4a0985cc91eb0bdc8db489581b6032444a850e91e30bc40ec806307221054135889122d5) (ReplayFast.packedGroup 6 0x4214474c2651065201639e876b00ee1224243801b00de3f640858805123240cc2918852900b01dc243807120fa122486587450f821cf4402918501b60364064807300da00a428994190d2a1acca1690a5099a179c17a832b236e19dc16093d32131238e08587638ec61db2470c73f22e62356064801d251202aa45dc2c9042a0bc490b88a908261d343cc87a327b209ac1b3838d07c122a6164809c9137006c275c1270a3910fe191841a80ef01cc275903500ee0a7c8174197819200748c54077803601cc275807701ae009c44d81b3087e006c03b84eb032e226e039806f1f4e042c0938e6d00e24a1c81044eb803601dc01e807300e201bc0c284eb1152226c45d80bf03b2076c7ed8fbf1fee3f4c1c791bf0e7a1cfc380918522e604c400a810f04d64fcc4be854f118122ee03b801b030a00f4039807100de22ec8488ff7216e042c90348bb80ee006c0c280ef007a0e3c4a1489b915201dc077801b007a01cc03788bb071e0a7c44d8fda871f162c1c748bb915213ac03b801b00de01cc7fb810b030a03bc93748ab8216061493c48a9803606f40d98073019201bc00e88a901563ae2454c1b3003606f403980c900e2007445480ab1dd522a60ec801b0366009c03b88a9037a0614077807320e23be414f88ab24624f5478148ab80e6009c17882fd27aa42ba454c1b300e6032400e80ab1d99226e0ec8dfc91330e3c467488d8e9602723bcc1d901de37f2396c0d7004e071c0d844eb89d60764037807303ba3fe42cb948c89d7036c064850d00ee006c0c280ef007a13ac37fd27d0f1913ae2c580770036061407780d700e6009c10481b3032e10fe0d88ecc85a7166c3844197836641c203bc07300da006c064806f003a39746f9810b00ee386c0bf81d902c61dbc3c682d3032e39f421f80e91b7e4fac37f443f8b1601b4039806f1be607640bf8209087e06f437f8dbe832f162c036807300de37cc0ec810b02fe058c3b7878d0192007407b819685a701b4039806f1be6006c03b8e1b03b2042c0bf81630ede1e34a468e7d01ee0e3c10481b3037a0b4c6df438f8b2221c2169c0f700da01cc0378df303b2042c0bf81630ee61f0489480711c720324031801d01520e3c723872d05a613e42768e5311320bc4062438f81ee01b4039806f1be60764085817f02c61dbc3c680711c72035c013808f05ee1fc4275838f04111cb6064801d01520b04038807300da38e41698e5305e203d419545e9837a03a404f407780da01cc00d806f1be601dc0bf8e1a80ef17a403b801b024e153446086d3088202f22f4c54f00ed10fe036807300de37cc0ec810b00e238e406c80d700c610fc104878d0ede2174985838d11c639a221fc0d700e601b401381b3071f06d446a42db837a4afa101c04301d2400a0cbc209036606f40558dbe80ef523403680731cfa006c03b8e1b032e1644038807300da38e40378df31cba036406b83cf07ba103c47d83911cd1065e039806d0a3e036c06b85891cfd02f6378888d091d01de28f806d00e601bc6f985532906523473e8e1b02fe164445b401b81b6032405e850d00ee10fc039806d0036397472d84851cc1006e21f807712de02f400d856900e601c4037806d00c6065c38085531d12223c2a086e70dd60b6c1018e811ce238e473e84cf05fe03dc2c8889912f226042f4866112ee11543964203887e01dc4b781970e02006c2b4807300de02f42a985410dce1bac16d888f0a3e3a24038806d099624e410184850b2238dc73c85e712f1080e038806d00c638f474385e712f222ec4c6889b04060e3a16dc0db01b21a4c34886490d461de416d8708911f01cc03686a99c32387c2428e1a8adb121471e42ab9ca2121472a40bd80ee10fc00d807300da223c05e856d1c3601b470c806d055611b614f8e12855701b403786a91bc6148c6e481971d12166c26582f111561c2414c88a905564f6c23648ab8ad21c1c45546a9890a01b470f456d817a01dca4c40bd911e01dc21f801b00e601b40ee80bd1ba2397472d84cb090a10e4730856d11c236ec37f86a903920fa47a948e181b603240368063011603a43af94af0a1d236e9ea8e008adb01b40398e5d00de37b429184cb01b603643fb84770bbe179c6de8e64817b223c03b843f00360364039806d00c600a405e8e711bae065c38088e91b7e011c2b6837d12123d4c14f81b311c2394c15b838d0f4e391a2b6c8e90ad215b403680731b7e39c42ce8e7d0e061c7438c84b305320a7c4b1893705d6394c19188da91d3065c036807300de37cc2b480d901ae22a437f859d1cfa1c7426080f705320a7c7168e53042a23c447446ff8b361bfc38448a992121aa237fc70301b60324454850e817b006c2b4843f00ee1bfc381859d111e02f42b646ff803610fc03b888f017a1c242cd89390a461bfa49cc06f00da37c444bc4851bed1bfe2a1843f00ee006c44780bd0e121c6438e86ff12ea25cc49c86cf0dea21cc39a889692df01b4a4d8dda912f25bc44b801b0996077403b80631bbe255c0cb84f3116a1a64100838e9b9b4ee434c4dbd8d4a1a42455c0db01921c0c331859c86ff036c064806f00da37c424286631bed02f606c806f00da018c01480bd1be237140cb837d1ea61c0414c8909036607244708de5053e0adc6d7838d009637ac3d38de8817b0a6429185690e0a)) (q (ReplayFast.packedGroup 6 0x1c742cc8de31bf23a242f285df28ea227c448889d12d622822f2c06d00de01c46f380db01b21a447af8dfa88c70bc423584630da651d413686f10f4221ac43a8725103a1cdc088818903ba14a2292c077055601bc132801b024e12243808fab28f603bc2a782ab00ee01bc2448265118214942e4c29f1fa9149644582ab00de01dc24480711f82006c01e826500c60bc48df873d053246147da821525e609b436a84650bca1bc4390886d0222043c431451580de24e424384891fe10aae44d82ab04ca006c22887950e0214540bf88c12566099438082ab003614540bf81d9021600f407785250b92154a292c51501de006c01e82650e020aac0bf88c111161144085807700c6150c3ce88af08c61494378886d106e01ec30a873d11721c842d385c48b93147c91b451584ca1c04155801b00ee1e543cc84510a2a1dd42494515803601dc13287950f3200f43b485150b2b150c2e44515803601dc13282ab0f2a1e6438085950a2a20c22cac10b116e16543b188fa8f33042c09380db019201b40c08e1f112a201414f8db31c264f6c286806d00e2383c178808b05a6165ca4381e70996148c8e2838d11e60e4470b473b8e761c323cac2ab00ee006c015801d0f2a05fc1c788b708be150c45988af09e6184c45e42db80860b6a3cac07709120aac00d810b04ca01b44388db30e020a7c70980f900da01c470782f1019200ac00e845f231602ac2e085d9058206cc7068049042a09043ca879b0f3246143b387bd04d604cc194838d06ce104c1f0487180ee006c0858265008600ac00e845f0b82022c244807100da383c2ec829f1c1a384c10a82f1059209043ca918527ce119413644fb87ee21fa155c0770036099445588e111b612fc273807100da0aac73d8e0f1c760e3c04884fb053e38c227dc06d00e2383c0ec817d0216009c27d81630fe21dbc179878d1c6a08240d981b527aa37fa27dc06d00e2036c06b851f0a4638fc2a785888557153c2a382aa88db1ccc37b42ab80ee006c13288ab11c2236c25f817d021601b41558e1d012223a443884fb03ce148c3f882f108d923a6455807700da036c06b89670a4652aa155c01b00ee099445582ab11c2236c015801d071e259c235897911d213cc22f861312f523a603b801b04ca22ac47088db071e256a46dc8db00da387c8c3806d1d06131404880711c7a05f408582f1111e147c2918e850a9e52d2470c2ab115605f400d810b00ee049c064807100da00ac00e88db08be153c2a389091c7a387c0ec88e11caa23a417880f51b82462c05583ed039a155474284cb0a4652c2484c0771212256c4ab852310e1242627884f312ce25ec235861312f123a6021810b1c3e07640de81310ec21dac3be88fb03423e0c742488f83b203d43f842ab91b60aaa42ec08d0116023c06c80d700da009c014856d1b6236dc15b83ed036115b6064801d27d50aae03b88ab0ada01b447082ab05e2099444780f503b205f400d810b00c62174484838f041e23a41ee8890921315b4178888f01ea07640be810b01ae01b4013890926161dbc3c68207036606d40d88e08921301b4447817d1cd60f740ec810b00c622444748919040d217603688ab11c201dc1558265111e1054209856d05e203d40ec817d0036035c0138909090a0e3c733885d041206cc0da81b11c0924de15487b327d921760ec810b00da018c3c688e90ede023c046885d1c8a38141c6938a9213223c20a806d121239aa48cc06d004e06cc0da93d51c11242620980d901ae0f3c20348e98f1a1e243b7883308ce058a470c29f04c915b6038806d0ada38da455c8ab11b7153ca4648d58116024477648b585ea20ca455c077003600f4132817d0a9e1da407788ab00f600f408588e091570a6408588ab01de122406d80d71dce483439e876b11f6214c7058f08915703bc01e807b037a22aa3b4c487091200f4085807300e2018c7c090230ed23b8404580e70532406410a88b5241a118c9d247698ed20a6480c476980e2408c01e8768916b085404580e7241a1cf43b5918527ce058c23280bf04d91d8e2b1876284cb006c093948504c91e762a1854f116909963ce806d11aa398403b84bf003601bc6f6810b00e238cc09380d901ae018c0cd8e151116076407b838f11b61dbc985885d02c639641c6846304ca03143c7927f041d0996445806d00de37b408580711c66018c17882651c9a1ca402482951c51236e036806f1bda07640388e3300c6009c3c691ad04120bf40d981b511b6396246ac0db019214342a1806d00de1e746f680770036049c0cd88b50a46165c7314805912a036c064801d0a1a143c9f593568f3b201407780f1205a036c064879d0d66143a3cec07300ee1224783880501ce3bf400d806f1fbe042c0389083007a0a548338769842a0324015801d08be462c46a85c105821da43ce8240900b006c01e807b11d22012478c261054923a6478806d0036049c037819b11161cf43b5873f00ee122401e807100c640e47ef908310ba0764085816308c6119c474872491e3036c06488950a1a1d0c3c7801b00de162c2cd85970e1223c47d08fe103ba08240de81b51d661cb47ca48f180da006c093806f0336222c39e876b00ee042c478903b11f7079c291816291e3006c085873d0ed61cfc01e807700e2018c429885d03b2118c29184670e4a) (q (ReplayFast.packedGroup 6 0x2b4a557caaf19aa15945594aaf8ac2158c5574d419a82159457545958dd216525e1cbc31a96159457a4bc38ac2158c56e4bc19b0a15846aa4841908e21042f64a7997862f042b28a78978715842b18a7494f72f0c2b28a7a9dcf017c75dc05b0a391cce39986f29d6f4f04a1e4e899c8e45bc743c66b0dae1c32742c353299d2d9e5998b6702ba2712741c56b0e193a062358e810de920be417886a9d0321cc41f85ea9cff1684368910a8dbf0d4c36f872e9cfb16a433589809cf7504c1b84e738dd20ef2738c23b1c1f383c87f434b8696495271fce3f176139b613d924a9caf08ec726c35306d5392611d83709c8f16a433586289c8b015c0554e3f8cd62eaa71dc0ff015538d63698cea9c6311342df4e2989a2128a70ec44909b2128a70dd22f1111386612882e29c1f0d4c8ee4947882a1c2c4a34e0d86da0d4c5f64a2f83fe07e45174e0b8dce18424bdc3e512f5381637b886d0f8a0db41a98bf0931b26342054dfda2b61bda448c09900720544448496792ce2ad26f3c0df081d37960fc8dd49bc70f2c1db4ddf823605424a8c01b12a137561fb931e9b9307b42064dc1a3ea1bd26dfc34105d536f636d83f70e1d36ee6c4897592ea22126d9c661081536c68ee86f690df21bc37b4daf908a215e42b869892d70cf44b54d898dae19843864b7f97420fdc5bf4d258cb619ac6924b898cb619ac6c4498d8cb619ac5ef498782de4d7206cc7190b3900a601480d9057d260623585ea92fb196c292497b867a0baa345c68b1a5525e632d840a92ef09742ee497590de453a4b9c66127a125be19e842a92d70944175496783f627fa4b1d3330c59256e113830b057d255e01981b092870c3c347493b8d9e1b545c4493981e651a23c2c2f30f09246602f91a4921303a495e48f383e64c22410c11910411e9e03487a681af03d406b42db81d20b6a474c6d71cad239e07994788fd310ec3f448e18116479a46fc0f92731237603493dc873b03cc1ce486783ce219a200c2f908011eae07587aa8e6303cc398468981261a22456c0451159236e3839372919f13349f148c181da4aa245ec105279922ee07692e0910303dc440487d81ea21f243dc4c910f521e626288788af707a42bd486985f621a2430c18510c10e3e25e838e91730fac9be45e9808617a21a2c71b068922de0f8923e9167047ca3848af87ee452a455c0ff27d522a61e993589097039c42548a78c964d32450c30d05a9227e1f49426913b04fca1d489b8616443244cc05704c122562518891888a1472445c5e70e450ae606680cf057200dc251487189c60c3c071485d89be14bc9944831863210c2402c23b059d1d663ac800300264c523cec833002611ba3cdc69f27721bda3ccd17b00f91e56161919a8eeb1374187863b0d191c8e99087228ed3086ca2947638dba1b4c36c8da28e774e0c2e385a31aad1cb63458d290cb234ba345c6610cb6348a344c06d01f644722f2c21505fa09aa2e4c1ef26ed165636592290adb16e401c45258d9e1cea28ac443254d118e38d86b6871f10ec252849686ff17eca3042d9823e473a155c3e926d109961f681978e321aaa06dc03d2751032634480e10d1501de3cb87a080c7014c044402b8da21684a2086f2803b179ca35401b80de01b4155807700c6006c6f1806f01b60324244850d1f55006e03182ab04ca01dc00d8197030a03bc244803d00de036c06480710056007428685151f82117c2e085d9053e3ed47ea8215241a1cfc3a5879701ae09048b48eba832f01b4155806f032e018c03b82d90a2a37dc1c7802b003a24ea16cc0db019252220cbc26500c601bc03682ab00ee006c06d80c905b2378c0cb850d1bed065e03682ab00de099400d838f0532379414f8deb06fe36bc39681971bc20fb40da88ce86ff0e3c00d81bd0592237c44c42d980de049c01e8489291a0a647da8fab28f603bc906873d0e7e1d2c2e4918500de01c47e0821505e209b423280d71d761cb47cc808d021a4f9a06bc1bd1151018e155826500ee006c16c837f00c6166c06d80c9130e1c22031c487007a165c06c80d700e201bc03180bf016a118c0c281db03ba3fb47e18299083a101c7db838d25e5118e05a80bf00de036406b8071004e3e947ce8fad100a1c0414f829903c607a47548f9f1f363e447d1841d080e06c41c681b325e605f445d4063890e00f42cb806f00e2018c2318fa51f3a3eb4402829f09963aa47cf808b01ce0bc48fb88330e961e5c39e807b05323e6c10a82c9115204ac11f4463890e061423180c900de00749f585951d6d118e0c280ef007a162c0de894286ff0b64037806d055601dc1bf82d30ada21746d7806f00da0aac16c807704ca165c6fc8e890996378c00d804301d206f4036806f00e2379c031829f1bd60bc48fb874b11520a646f2437f8e0e22541bf42d9855601dc015801d0a2a52e403782ab00da14946fb826500ee1c0400d854f053e37ac07c80711bce0bc425f80d7004e0a646f282150bca1c2416c8463225e0fb41f481b107c2378c6f08543071a06d40eb919308d6232a231c2ab0a4a01dc037806d1bee0994380801b0a9e0a7c6f580711bce0a646f282150bca1c2416c804901f212fc03181971b5e0b2447388a708c6237216cc0d900de01b4014808f011637a46d782d9056d179607c84bf00da01bc0388de70e32) (ReplayFast.packedGroup 6 0x3972a6fc86d08a2537aa78c837108a4e0c8ee8233054e0b8aa77c319085953b631d84e306c23d5c93354eba7de0afa4b5c3e512d5035e02180d691cf12fc47348df85ea237a200c1e10801539e0bf94e6a7a70fac9e952a987c64aa2a74c71d0b391a260fa8688915b03ac456415580ce0552a04c091281146460339190a633076c98c52ed897a4bb27a3c0ef1e8d234e03388d2a007010c80154e783b251c2a72c48b008201f2a71c7a50e8601ec003826ca62b060c47384892252214c00b8005262938460468e10a9c3013c04454df906e17329bdc3e926f5492e1f4870886770cec92587070d6d537611985cca9b704ac8ae54d98aca307aa6bc0dd01be1a3aa6ac64111361842a69c3a90d9553460b483bc8f0b03ac3c24deb830a05fc6f554cf8b66091c13a83610461533614283c087771b2436283baa99716cc12394c384ea08c2305c60b0d9552e61f381d2a96b07d420653e58aae15742c281ef01c54df622e93e48ec71d8c9be4335a8ba1ada12fc2e905d60cd415f413784be04daa59c35b274152763528640a92f525c70a949d1ba145d68ba8130a963041c2c080e2a95f116c28e54ab9672158459e50978ac2322a82ec70503a53bbe84b8eef20b91f5e04c87d6a9530fac09f81d2a94f0fdc58f549ba7e250faa4cc4d50b1152360d68558a917049c6fe548986060c24320548786060ada8b5c0cb22d552160f58174a903428c77a82c920c1230602388c0a8f3088415e547783d6047c0b947d7888a00e233cc6790fb21f5aa38c10b02c551ae18682bea8d30ef41dc81f102e94dce2d79372826f0fac09b5049a0921572349c3150d254d5626f847c835306a40e652138db64d5285bc35b287d42d690983b69cab395485a8487216d3e1e7c38e14a89b06b4a269453a0e21572a26c5570ab2128c0d69122a437393490d9354a88306ac2ac53fb8d9e4fec8a7439d807e0e7209bc24b282e04daa1dc6e927e21b2a9e0d3c118d104de09b8384a85b110ca0b542791e6066aa10c6450d060adaa0cc1370071505e1ae835f00714f961f5845b27c94fc61b093f0a8030e8c3655373a6e619029f8c36300714fae26a850ca7cf1c3436b8cb4931f01a44c753e5829a38fa855d0851cc642ac7f08851207538fea1b838906ba00e25d6ce3f175948ee91d8c86a7c732ec3358cb4a7c305341c553dd835607329edc6eb27b30d8c36553d3827e0e2a9e8c3f717d14f3627990f08eb301ac3ac53c187ee2fd29aec17126b94ea63729398a74b04743654c2f8d9e30ba9ccc36307714e1e9f490e4a6e716bc326864509ba0fb412882e30d4e4dca9bec6d11ae94146379914f20a14dce1f682e30c2a44629b5cbc709e22ee29b4c64d225d4d6632d8ff187ee102a7f7c883106e50f26f8cff11be212247f753539806280c0ae8ce6a69b168ca1c53218d9e1b4c6bd53098d9e1b5462a52e5a72a0732971c0ff26054b8606680cb081d4b0604482a49273129449c52bf888611fa95ec5a30c514ace82386f0a5530f4c9a552898e3a19549a9483192f244741f88830a50f08ec6d8cdb10d7e152a93ec3f7082d49e6228802a930319644c0526fa3d2140a42bc83710ad30be36c86db185d49561eb842ea49b0fdc70d8dbca4971c6c19d8434a47f1b9c365856d8b6e15b291bcf570071152e2a585c6a3b70bcc07c916692eb25d48ed5231a84221aa7a9cf530a3920e641c834d23cf0dc41b581270d7e479c28e522f848a094c01c521d87ba4d2a90ac5b71e05481e8f484fe90771f8c3a4454b9076152a884d1090ded24de1778936a40303e434b82f522c93a1636a8e84a213442479f4855a82e21521e4c3c923e943b606288230ae9364e191948097132e248768d92a36f08ec8db51f5829a0e128f3c4510b9547762d1862aa39f0c8c87d916f082d47068a4938706d91dde3e28776a36f0d4c9b551a58caa1c228c3c0cf0b1145be39a87dea2d7037c286516987b222e28a8c3d51171447632d8fa4a21b15ac6c450ef86461a6a876c6591b154356330869aa19b07746a050998e0610d283cc65b0db61c32838c4db094541be7cd93b922c10e661a98398a0db196c34c45ad8b5a4e7a82dc3530daa0e5a828c6d117c1412e2f39474a093136c2c450478d9e1b543688c4ca05f05d41db50278b66091c2ee502189b63efa80fc4f709f22eca807c5a90cb218aa5c1c6d50da62e0a7afcf5f0a39402e2b08bc69ff30edc3764ff38b6608c27f6c4f921f53f5619184169fa7113c01c4fcd826245d41044fc38ac2359a7e0c5611ac53efe22284a29f7b196c7114fb789ee13c46954f998cb63e627dac14103a53e3e3608f8e9cdb1ba47364fad90e613cca004fa5a776453a7cdc6610d313e6627c8dcd9b9a453a7c7d1510a393e3627990ee9f1352f4a1490fa96df00ac5b74f838aca2c2a7bfc4f90dae19842b5913c9efb08ec3678f7c9bfb37f41b84f7da29e442c43686bf29853d9e0b9854095df2bbc2b1856115ad2bbe6a2856515dd0ce619c82a49ecb0fdc8ed4f63858639327afc1410aa53d5e37485b90d953d562b08c249ea7114475b4f4d888a3d2e02e845e9e83049c8a34f0986ae0db2783c5a91d013c0e37386ca9ddb11442754d859b0a3bae56d856115e536162b285631a91350607a88c899ab0fdc87f8dd510d6163c569d10322952ace6a085610ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x54c6ed885d02ae525c4a284a91bb215540d08f0a928b1e2c3a58945013d2b0e38e859d0ad2026ca5c84130b16266c5618acd1bba371c6e2949702ba0f2c5424dc781d252148fe8dc71e2304240eb820d1e1b1e2c3bf81a09bbb03a42c5803b1e22076c43f8ace8d5b153c2a185970d5a075c0ee8f0d290a3cca356c0e9001606fc04d94b90a9e1ab46ee803b0826162c788c20d251a1e326eec5970a86377428a8ac31bae148c6e28ae7a90a1562356c4e701d2002c2a7809b2972150c0df841308a2162c78994850a9a165c78d8f0d041a1ab43c48dc51bba209426585230af22b9c36791a30de91ab678d803b00d65214074808b082608343c587890e96027416086ad133e060c79084cb1e463d6c41946ad80d65214074808b08ce1ab44198f5b0a463c447bd4f5b9e223c5a78dd4850a2a375c78d8f4f80761de2789c5970ab13c4617982fd05f23c4414f8f4f11363d6a788c42b05123d42786c1dd03b23c82356d485007603a4209904b00ca104c2ab84d1088a3d7435689191e263c343ad95511e213c8ea42806501d2022c20994ed1e42155c2ba84d11eba208c35680c51e260bbc788c2f51e2218ec79154ed807603a482553b7888e117a908c5d92a6947ae9f79140a2eb484419446ad883e1ab2825c1830dfe083a7cbc1db1f2d400e21386ad8d5a04142874fbf887a13142384f75807601f27b7c0cb01be143a7aec4d11f7d3cd624a85569e53060ca3d8f1d89123c6a787c1b10f5700843d54f0b9e5e3cc42448dc69da307bc0d84ecf83e605e2763d5091bd6373a762c05f0072116ca9a4b5987620eac215400b80a6553c06581010a86153c005954902ea0f2c1b1803508560ed436585cf08bd26b6047808d1d89237e2e9953480170a8c0054891842e0b0c3d64595821616523d5c03508bd1e9e22f8791806e00d478e400b8e3a553c081854f00a603ec28d94b90a9a150c2ce885d0202032c066858b086a10ac1f187ab00161e443d3841106c604923c8c4131d660764aa993a7041e2d643c687910eca1f044d688911d2e3a8c46f8ea6912306d444849ad9d9e3b1c46f8ed0912326ac4cb81310092383a005d54f020210ac06580cd2456002a2cac1d902fe06f40219175041d002e04580532a9e040c07d81010e3a167442e85430a36153c3d5843507ca0f8c383842b297201b42ca8109002a1e9c44889ad113608840058f0b021a3e52005c00b01163c3a448c8910ab93c761b29228935b014c03689ac9e1f076408581131e523cc479a8f2509860b2490049ad819e157478e88948f4f032c06680c700a601b4208855d088a1f5c9f8827529da0ef436289ac8b2b014caa7810301f6040438e859d10ba150c28d854f0f5610ac06780cb019a031c036855d088a1e9c20893f1024a1f5c2ca827529da1a4c31b89ad853608c23d3d54f020603ec080871d0a86146c029859d10ba153c3d5855d011610d41f28707085652e406580cd018e01b423187a72282226c116821308223d5c4d68fd11f2a3f6c7f18fdf1f72075c25f904a9e173c7c78d8f131e163c8c78784bf276e075c7ae49ad811607644d68f611ee23db47ba8f51276e12fc7aec5e7234d1e9e222808b08224fc409285950fae09d43d3806703b226b47b08f5d1ee23db47ba82c5097e48023d3c08b0f4e3c7c78d8f131e163c44791806b097e075c16292008f4f06f40218fd11f921e9c7dc4f1d8c821b242de812511211eae38e843507ca1c1c21594b901960334209858b0362155401980350212048c20882b708be0e342d692b728ba118caab808b0f56019c0ec89ad1ec23d747b88f6f1eea0b1425e920096b307648f549ad82fe26b23d5cb59037a3f447ee8fc91fc6189c3d54b599e3e3c747898f111e4612a434b82c516b126b680181bd133626a44cf89ad1f1a2692aabceb32aab0764aa991eba3d60582aa9c17f1d31554604782ef0586459aaa7c54f00c5553683f839121791fae3f58752aa972bb44d28205156d521608f9484aa9305e40bb80cb2a8f0084044554589b211242415543802633de00c91a693f727ec10281ff133d27ee4fd81fb15612bd657a8cf7141207ec55f4af5aa862bd40fc8a36aa8708140ff89acaa0f192ca83467d899e19f2aa0c06700d20e6aa9fd465054954f63b787290a2e51c2a9dc11902ed54e60a3838aa43b0f9c90e5537897a1402a9ac05f04c154ce2b48556aa6305349c6552f8da219ac386552d8ab2157422690708ef71dec388552b89e61154a14c699285217121e4c35b079154a620594ef1f49549e32d8eb7257a54962528698a9df0fc4a7755238ae203128edc4c103d2476aa90c4050855547e2798f9a9c433884378551787c6545aa8ec4a10aad546e1e6842aaa330f0c8ab551787864bc26d7cdaf0c51545602f87d6a4371b6c90d525381f2494a90fc065243d4976081806d03ea4972a89c4c5087a11baa88c10d03ae0682a87c2bb056e08bc31f529b83ce4a6aa86c1032a17165c9f549438c76250aa84c18503063c4aa83c5af0c815416078807eaa070f9ca7e55018dde154aa47c10b0a3214a27f0cfe1291e398aa7fd0c50bce42f2a7ec71b26e153ee31d84a2a9f30d4ca6d458d8b1a1a62918c6570a4944069189100a39303bc10391c900f953de1f381b0929b006c4a653b9a7721bcaa7ac6c90d8a0ef2a79ce330bce) (ReplayFast.packedGroup 6 0xa0474855938c4a0afa14bc2971d21564600a826cab1f177c3538690ab1b01b408080e2ab1712242cb8ea2ab1306cc0d8558783b60bcc41955858eea375c3528106ab07023c17c91acab0312fc25e84c31d3e3a8475385fb2a89490e17882f71d2e490c74a557f89ae165c2c453a3a4524e8a1d5ce9907563a2aabec1f302e94ef617884bf00d603e406784e309ba3a9475080911d1e07742c88833235a204c8d593bd090a3a740cc8062a77b12fc27f9513277a148c03181911d1555ee1618e94aaf305ec745525d89964974752557781e601faabace97053a3a62195c2c3065555ce1d58e98874b0e9474c4907811e241aab8ce9527163a32ab7c1d503ba07647528e8b09aa165c2998588918709bc8c991850006230aab6d5692acd55ae00c801c8333066474c556981f20bfc244888aa4bb131425f8ea11d46026492e55679b5a0a5e14b8e98a2f3000c0089178aacb556474c55619d2e0bd407c848911163a4cab0956385023a62ab0ce9709121a5c25f80f91d2200fc03f87471036494c2b08504aabf0a3474c555d83e24a4e949955b83263a62aacce8f03ae3a340c99476aaaf007474f555185463a622f9c5f90be5553e1f680a503a554de32883411e413cae8c581ca9147228c79553c1a78232bc65b802b19854f069e095110056549663083f717d9544663183f717dd14d629a86caaa132cd4a53d4a71691471e9e08cc29f6343fc6224eb181de471a755ceab058e0b0c7584eab9d560b147d85093a126396a7c5d5091f1612b4751550989661294750546781e6519ca5854ed83060592a72c4cf106552c62529536a347468c174545f83be1e0c0d04501a3d21402a0dc7f111a6505600b846ea8070fdc5f553ffa7f2038a9dcc10329c14cc61fb8be4a5e3305c2b28a88a53b07e4926529582261d24946c77d034125ae329896aa347007c01791a2a49f03e444851f387d60534a0651f18126025c92d51a3868209828cac093012e1c0c38282e8958700ec9278ac2a2ff026404b945e9ff7024c04b93fe9e6f4b2c3214f25a062060c7eb4ed383023da2766d4031e49389e7698ffb03763cda6dcc4c5283536de0dd8ed4919b3b344664db59b6e389c6da82c31b71389e16282c71c4d45d606980d10819412e06a80d30132025ca0a5003836e0822721c031003e117a712c3e5266136de6db8e250592390a7e6c037006a0d927bdc24d27a53d6e1f1943680530ba4175802923293d0e3698eb69e731574799ced10aad3cbe5c78c8b1c1e2f9a794c5610aca2a7a793c09701324ada4bbc65308ba25da791c2e901fa02aa790c3e9049a0b8a78fc4dd2529212e8f8884a9e3b098c1524f1b84f6188a788c6110c453c2e08581e702c5087610a821d06d53b2607f84d10a1d3b0e07c83289c130bc41364081a49e02023f2c7ed0fc9381e07994e49c071ba41e04e018c9a16d43204dff8cb25494a1a4dfb8a5e447a6fcd3a5007117262ae85c90aad37de011929c9beb03c4906436f89d60dba11fc065047d1eee07887ba9bd70d541b647bb81ea03e470f423f80ce01ac6f9421781e20bbc10b803f05860ca43dd823e9bd316441064de1882a0bcc90b4ddd8e0e073a6edd1752419376608581d91f99371e32d862a914b22448ee48a39b8e228c4524dd78d4e1dd26e7c5651159372e1e292f09157072c45581cc9b8f06f44524dc5837a06d4761488b899a222a561c0e700fd267e18782be928b134c24046c18d8214aa466c8cd1d3d232e4658e92919b3d0c0db8f2e91973c9c0db8f38914b3b640da8ec8914706ec7ff478ba7721a7a005c51b00151bfe18a868e8d5b083433fc78f0f7d16560198150884f044c0b143a9a74a05420dfc687056a1902051d3ef056d002e051867f01d2002c0df858b08261654213854f0a86022c1d4859710ba1bfca428ecf0d5a381c7008e0900d612fc1d383ab1c0637fc0ed82fd22fd1bfe074809b0826162c6fb8df3292e12fc37f81db03ae37bc6f08421012a041c6f585551bea12a42f48753103613fc281801b0d2e4b346fd46ff808603a4106878b0efe1d2c04f84a91bea1554a2d8de08753028c33f80e9001606fc021858b08261654213854301161c742ce85150dfe37e46f9949703ba01ac265820d0f161e243bf874b10660274a888de10aae0b0426890031bd60bcc1628def1bd247641d491ea8dff150c2a78ae68d5b075c106878b0efe544233fc1bf013652e42a78998884f162c20980e90146010c0df81850dfe0842051c0e90016153c2a181bf0d5a153456180a30e3a167442e842703ae076478594851e3a3c7a213c03b0e3a167442e80e90826162c106878b0efe109c794948523fa3c2c08481a0884f104c8f940a381d2002c0df85430a9e1ab438e854d1586167442e809b2972022c209858b1bb6375c03584bf084e37140ec80a3041a267c46588cd0f12525c41982ed128a12a42798dd915ca111426d90710c9220d4a58442790ba03a4209948523fa3c4478540a381d2002c0df85430a9e1ab438e854d1586167442e8dd708d6376c25f806b013652e404584130b160764106878b0f121e4c3a588331036371c4d284270a06027c0518045063a372c14a8dce884f026ca5c88a51146376c38e859d095213cc6ec89a9088a136c83886490cfe1c242c0833b084e1ada6e3c41301d20764106878b0efe)) (q (ReplayFast.packedGroup 6 0x3a3a2bdcea7023e3a340f0828b1d2601a404680b7241644e406291ad104646ac307851f0af63a7c2f38cf708ed15ee28f853d0af63a92307c11f1d1a023405b81e105163a4c03491390eba20ac01a898b1d4a183c2f3847f1d3d183e38580b70cfa1894307498ba27200d49778e9f1d32262c0c98ece93170a2c74985e7023e3a3404680b703c2262a89cc121023e133c26684c91d4a3a7c75091392a89482e753828b1d2601a408f803524161b9c98584c3099a3a8c9538e9ea6173a340f0808d016e03143c192f383c204240d3460f823e3a340f0828b1d2602dc019860ea417177c753811f1d1a07841458e93024202dc01986cb0b6a183e15f8e950436183c15686271d42241c01a84bb0945183e08487b10f06069a145d5730515181e14792431b590a2e090803304fa0a2c74f85f78c0e183c365428b824200cc13e86051d4e047c74680b724160a2c6d694750bee078c75284d51d46490e1449560a3a3564c24d45f78c0a0a2c6d68ea7099a01ac04685f723a1482ead6802d004e02ec07180e5024200cc13e86051d4e1334035811f1d1a023405b85f722364746ad29162a237075c74745f7817605f40bc86e70bee1b2a05bc2ed22363a9c01980b723a217f413e51d382c256bc74751d1816e0a1474b82f32b75446ead580b68c171224ade46058c0a182a1a1c51f26523a7a05bce9305e23a5c05d802d05da02dc17e8e9b004e038c17b8e95006645041a19348816f009c749911b1d460bdc74a82f11d2e0bf474d82ff1d4e02dc1768109006602ec2718ea50822103415f838d06c63a3c20984210c72164436583b52aaa3a2a88dc2ff1d4e02ec26b924291a70bb405d91d08f33077488d47238bf64e4a0dcc30923a50666469846e817756f405d92f31d46570c3918e9f2abe3a4c06f848b1d3a4454994885d0bbe17ec28f85371d4a3a9c74595cb2b720bfc1388e111d3607b474640bba5e63a8c05d84bd1d42130475287231bf63a7a05dc1b91b5a06640dc8dad25e63a8cae1920b0176557c74981d501964f1c74888c92ae91d56012808881774bcc75195c30e463a7caaf8e9301be024404680bb1d423a3422481eb03da3a2c74d82710a3e11ea0dcce8f25e63a8cae1955f1d2606e40468003001e3a340f581ed1d163a6c0c18799261506e674792f31d46570c905955f1d2607543aa82fd1d3607c40f695c71d163a349d380830e8606e4a2f55c381e656f2905d5bd0bbe1c8c74f81d501be482c23e936f08863a8474e80912b85482eaaf8e9305fa09a474d95c72b92482aae1c041243d1c8eaaf8e932b9e3a2c0f88e9b05fa4bcc7518e8f01ee570c6d68489097e1c8c2f38ea725e63a8cae78e8b1d1e03dc0f58e8d011a0754aaf8e9300d207c474d82fd03e63a94ae18dad0912446c34a80df01ba177c34855c3aabe3a4c03492f31d46573c7458e8f01ee12fc0f58e8d011a07540f88e9b05fa46b43d191ab01960644ae18089071a014caa48e9d0a3e574e24292c6ab9f4bcc75184bf2abe3a4c03481d51d1e03dcae785231d4a07d40f78e9b1d1a4e9c17e8391011a46b48c887a302fa060c6d695c3aabe3a4c06593c72b8557461519552ab9f4bcc7518e8f097e03dc98a95bcab97132cae78e9eab87179474852f3ab7a557c749806903aa4bcc74d81f103da07d4ae38e8f1d163a349d38ea501de0234ae18e9f2b9e572c89488531d32147c14f85151d2e3a74178804122c5572e9798e9b03ea3a94ae381ed1d1e03bcae18e9f2b9e3a34046955f1d2601a40ea8743241a3a44ae580c4ab9f133c2638ea729ca3a82ae5d55f1d260bc4ae555c3a5e63a6c0f68e8d011a3a3c07781f51d4a07c474593a72b8e557c74981d50996148c47d898f22523a5c3a1920d2b9d4bce97991caa9cb11241bf52f3ab724bcc7458e8f01de07ac746808d03e63a940ea80df01961054ae1820f0b16144caaf8e9305fa01a40ea86950d4a21f475394e50f71570eadc92f31d163a3c07781eb1d1a02340f98ea52abe3a4c17e806903aa1e243c7883329c6132c2ef95c31d3d4bce97995cd83063a3a979d55f1d260e4417e8e8f01de3c6497995ccab9f0a5474855cd9d22572e14a8e96ab9345ec04155c783e2571674781831d15570e26395c1a6de3a82adfc0f12b7b55446d6520b83e207b4747920b1d1556ee1d28e9aab733a3c0c18e8b03d656de0f98558ab6b3a7c2ef8480ab67133426784c91d3e3a946fd8ea0ab63148c23a55af830656b61458daca8eb03c4a3a55ab85ea51d2905d20b1d190a161428e98ab535694904448389c2120aad3c1f102f5569601f8280a92b12f421d8498a8eb0a2474b428b85163a628e5ce970cf70a7c74c457d9d4e1a5c26180f90bbe0bb4070851f23963a2c03381e504e23a4c1858e9527da20ac33b867b0c4e1c2c750857d1d4909c60f28067072251648d691c50f4600541385459801e0044a4a51cb88f2472aa02c08f043651d22bec4792b463a9c28f85df011e0bb4066853d0afa15547458e8d00ce077ca2c8e9727d641c475186250d2e03e4a02545985da0c141838e931d36086c1c882710ee25162ad1cea7099a133c74f95a18a5e3a92acfc1210d9556768f18e9aab3705f40c1959982e63a2a93fc2ef058649fc6ed55798a3e148cabc55978a7a3a9288dc4c12235565631d855ca5b74b6c74c42819d32) (q (ReplayFast.packedGroup 6 0xe4496d8e9a8523126c74f84cd2abe3a4c2f3816b1d16077c0468067016e1d743af91710fee262c1488e970c1200746d68019000e11dc0ae9162852305ac745955f1d263a6424d8e9f099a077c05b808d00ce1d748b885e7052251b4748498b89363a7c266816b1d16077c05b808d2abe3a4c2f3919290cf126c74f84cd2abe3a4c2f3816b1d16077c04680b7071a464c405c49b1d3e05ac7458109004e00b405d80e52b86038c75184d509a23a944338ea08bef05ac745808d00ce4c64747449b8bee126c3008e92893705ac74580350936079c75284df253d126e05b880b0bee177c0b58e8b09360e4474d882309360e34426c0bb0821208e183830d1d2e3a54adf8906901756f40b58e8b2b9a02e406084bb0bee177c0b58e8b016e042401a847b0a3e058c89494e31d261834ad98ea68f7f3a6c9d58e948ee305ac7458027005a02ec96781051d3648e41c88e928bef00d423e816b1d1602dc0848021019e12ec26f84d909a63a947508ea303ce0244ae185f70fe205f4044867dab9a36b22fbc0350a3e11fa24dc16b1d1602dc0848035093612ec26f84d909a63a947508ea303ce0244ae191c50a3e11fc24d84df1d4a05ac74584bb03ce134c75195c3016e1364750809100ce1d748b885df0c0209bc749449bab7a126c74b803508f6147c23e816b1d1604242978ea503ce059c89495cd2b7e177c0b58e8b016e538c74985f70c1a048c7538e8d099e384224dc67d1d4600d423d8027005a02ec24d81050372568a33ec03508f65684ae1803508fa177c23d851f02d63a2c05b810903ce13048e2808d28b23a3474981230bed183e03f800704d5126e0b58e8b021200d424d8305060e0c0c7498e9b1d2a11ec23e851f0bbe513c29fc7710ed1126e0b58e8b016e042401a8027005a02ec071958d01ca36b4747818303b246440468e8d0246449a142c2851d250a5e3c087a3043607f61c8826a82d707f40b58ea706263a4c14b830f1d2a0c2474b83151d36488c74c838d2b7e0a6474882e10586529c4484297823e3a3429f810905170a2c3d0416b83fa05ac74b8303060a3a5474982970f42126c2ef88f489370a5c3d081fd02d63a5c1828e9306063a5410d955703fa038401a847c852f047c746853f02120a2e3bf81a682d705ac74981fd06223a6c1858e9505161054747428bab7e2244140416bab7e14fc0fe80e1023e3a34046803509363a94267816b1b5a182474f828b2b7e0a5a304d5bf0bce0a5e464829682d714fc034811f1d1a023405b91ad23561d748b880bb02d63a7c2f3801d23260064003838d08ee458c28f817d02f105ae0fe80e1017605ac2afc537258505ae01a816b08f5126e01a855f09861334751849b1d3d157eadf853f023e3a3404680b703fa038401a80bb0abe3a7c2f39193071a4a4a2afc53d08f514fe08f8483a2363a320fece8f0a7e3a7c2418ea7006a07f426784c31d4a3a8c24dc53d254d07f608f8e8d03ae157c29f8e9f006a07f4145c5df08f907f61458e93023e3a3404680b7005a009c05d855f01c603940fe849b1d3514fe2418ea7005a009c05d855f01c603940fe8e9b05163a4c08f8e8d011a02dc2f384cd1d1e075c24d4483805a009c05d855f01c607f474d828b1d26047c09080350f7e202c75086090c1e14fc365863908223a541c6816f24461e8440384828c1f02ec0fe860f1d35182605d812103fa3a6c3df880b1d42177c304867d1d3d202e31b860f0d951efe2af81fd1d36048401a86930bbe182474f867d09463a8233ec02d004e02ec2af80e301ca07f474d828b1d26047c74680b7098a19f4752911b011a464c1c6955c8cfb02340f1849ba456464a241c6250b6a126c241843d1d3d183e1da84108abf047c3078e9f09be13642af460f90163a8c1458e930cfa183c74a84bb00d2047c746808d016e04243df8ea709c613747528ea103c610f4062875f0f0620340d08565092d1efe10d84bb023e3a3405b8021003a179c3d489070fee078c3df8ea5087a136c750480b8cfa183c74a84bb019e07f474d828b1d26047c74680b7005a134c93d84d51d3e3a9c75285e703c6241a33ed5511b5a03bc747460f83fa3a6c3078e99074e5562307c4bb05163a4c034811f1d1a023405b80210eba46b43af9171235620343078ea70cfa13642688e9f1d46179cab587bf819e213c6d68191011119f608f8e8d011a02dc25d828b1d2601a43af880d0c1e00cc15f8ea10976023405b80690ebe203431288a7097600d4010849b0876117c74e460f897600cc27084dd1d3e3a8421e91d083fb07f43c1811f25e63a3229fc5590176183c74f84bf1d4614fc2628ea08a7f1a4428494430d9614fc2c4460f8a7a120a0fec1fd0af6047c74681e105163a4c034808d024202dc01a80c50cfa3a9430784bf097a3a7c750853d0c125512307c035024207f408f8e8d03c2023405b828b1d2601a42bd80c5005a009c05d84bb0cfa3a943df87a500663a8c92f8e8f1d2e105419786950c1e3a7c2628ea10d22177c47a85271d2919f62658e9f0c1f1824a30457b804e00b405d80e52b86038c26b8ea283fb047c74681e105163a4c05b8109004e00b401980bb1d4e15ec07295c301c63a8c26984d509a23a7c7528ea10bce1c2c0fe884d101619f443c8625057e3a520fed5c31d46135475280b90f06208c0d0857703fa) (ReplayFast.packedGroup 6 0x19ec74b8e9903720a347498299020636b4748803f05e2033474795bf0d4a135c01380bb0e020a441828e9f0606003c2ef807f0d1a188c39e86250b5e47340c9939b1d163a548c4958501223a82182c5fb222a0dfc34686230896192c2ee400f8e020bc4adf802701760c0c2ef846b0d1a188c2d781931d16060c8c4920d001e15220c9c19302ea05cc29c94008607085417895bf004e02ec13691850e7a48340be81832b363a2c1d381751d36147c0ed828a8523009cae58ea500e24bdc74541b98d4a135c28741a788860dfa0b5c64d05d5030e0ee93de817304140dc40719d1e36b40c180b90182030c0d3807102d63a4c74b8e9905223a6c8f1838d22f90a4605c80c100e2531c74941a7852202ec0d3830924bd0a46013802f003e00c404c8ea1098a3a7c2fd946282d702dc05d807102d63a4a0d3ce8f1b5a3a5c0d38e9305223a6c1828597071a3a3c20a8dad016e030425d80bb0b120c0c28f86eb1d1a53b411487730866491474a82bf0c7250fc1d08e98860b3a6c20a8dad030602e406195631d2217f46ed90f92af50c0e25d80bb06061622148ce8f1b5a069c1488e928607155475084c50a5e3a7a148c0bb016e0e9420841a7816e02ec0b5c8511e320e342088e9a816f0c4c18a8e931e323a6a013c49b1d3e069c74680270996131429f8ea4804f069c746816b1d1602dc0848027005a02ec1488ea506160c0c1828ea70a4e138c07183071d4649b40818e8f1d2e36b40c1888e860f0c0c1488ea5060a3a9c29383070616126c74f816b1d1602dc0848e8f03b24c543f895d11b590c1624d8e9f060a3a4c2f382911d4a0c0c183830b02d63a2c05b884d05150c0e18583051d260a4475281a71d1a05ac74580b7021215547508091060615ec75383151d360794916457b8606069c74682911d4a1554750830b060a3a4c24d8e9f02d63a2c05b85e704e24fa474d8627061a3a52181c0e106160a44752816b1d16042405a95c32b7e3a8c74b877106120c0c0b38ea71d2a1db4403860686170c1474982911d4a126c74f830b2b8656fc1838ea31d2e03843b8830906063a9c74a85e70ed25324303430b82d63a2c426882302d63a2c185815d071a182474d849b1d3e019c05b91ad0e8215ec1828e93034e3a340b58e8b00ce02dc0198907234e3a5410a914127163a4416882c10826459c74b457b88d6020cade430b8c123a6c0b58e8b0a3e0a4475280b70212009c01680bb061615ec753852709c655fc96691910c0a3a3cac795530546041a304c49b1d3e05ac74583051d26019c05b8391061615ec7538527235a1d043d1860508d6179430795671d21181605b830523263a4a2bdc3051d26126c74f80b70bce208c8c9430b85223a940d38e8d0af60c14749816b1d16019c05b91ad0f460c2c753830f24463a52185c49b1d3e02dc2f3826e860b0a44752860506163a541898ea7011e02dc1828e972b7e05ac745806706223a6c0f2875f101a181e0d38e8d09363a7c2aa88791d4118161488ea5034e3a34091816b1d1602dc0848033060e181c3048ea70c0a149c13e838d109a4712304c609051e36b424d92431d3d181e304849b1d3e202c3038ea6901705ac745880b02b605741488ea5060e019c05b81090a4e031489491d2901756b424d8e9f02d63a2c30482911d4a0c1c05b81090066208c405884d83b23a3a411c2911d4a069c2bd8e8c9017019c8c8875f24120e343fb800904fa177c427460985223a9418381a71d1a05ac74580b7006a009c01680bb1d46135474780e303b2040c6d681830aaa3a840489209008200fc74e89191d2115ee048853f8aaa3a82183c027005a02ec07295c301c61354751429185220a76aaf8e9285230a4474b849b1d3e0a7475385e7060e05ac74580bb0af6202c1c68608860f126c74f816b1d16042418183071d2a3a6c1c8853f253515ee24d8e9f053a3a9c2f3816b1d16079c29180b705150a761488e970612149c14e8e8e8a4f00cc04780911d2a149c750429d85223a5c184857b02d63a2c0f3849b1d3e148c05b81090fe2060caa9829d1b590a4614895bc8bef179c1454291ab7e05ac74581e709363a7c29180b700660a2c2f38ea70522023c0488e951d420a5e1878526852305ac74580b703ce126c74f8523021257343f8428ba65a550c23b41a7834e0a2c753955f1d2605ac74581df011a126c74f80b70212009c01680bb061215ec14880e32b1a04146d68e8f1d46060c25f8e9923220e341c8959c85230a2c753816b1d16077c046849b1d3e019c05b84bb09ba138c26b875f1d423a9475187f7087a148c305846e834f05ac745955f1d260a441c88e9b071a069c42642919d2e069caaf8e9309363a7c0b58e8b05223a6c14b925d1b5a214474742979d2e0a4474d95bf05163a9c0b58e8b03be023424d8e9f016e0424013802d0176471428f85231d4a4b34abf9551020d0a460d395bf2abe3a4c2fb849b1d3e05ac7458027005a02ec25d84bf01c63a8c0818dad1e323a3a0d3c28b1d4e557c749816b1d16077c05b8109062a0c3c74d8e95052e069a145d55f1d2605ac74581df09363a7c05b85e7099a0a441458e972b7e262c1c888231d350a2e148849b1d3e557c749816b1d16077c0848303060e3a5474d8391051621a2148c49b1d3e557c74985e702d63a2c05d8867052256fc4058e970c13)))) (q (q (ReplayFast.packedGroup 6 0x5860b0917b241902de00c8e8b1d36079400780e52aa236b4a6380191d16554433e4019801e0394aa88dad00ca009c05d80b70a3e00640828ea31d1e0a2c3f682850372566c1488e991d260e9c29b8e9b1d3e076c17e84890f3906e60078019068e06e2142c00f0032041475180b7097e1304acb8e9e83730a14749828b230a06e41c692231d2a003c00c82d11d2217949508e9a860716442bc4285aae606e600c8285016e120c14587ed001e006474781051d4602dc28f80e52aa236b40138489097e233ca8984751d4e3a842ef8dd71d2a0bdc3ac81dd03710a2e00c82850e7a003c00c8e8f020a3a8c05b851f0a6e14cc74f8ea5097e077414582fd1d32234c74d4019816e120c74b833b1d260bc405b851f06061cf43f69185060a0cac293826d003211ca195d551020e003a182c3030e7a3a5c19d8e9305e202dc28f95511b5a122475185270a660c1475243039d2e0cec74980b70a3e0c0c2998ea486070bc426583030517003c07295511b5a019414585271d461224195433b804e02ecaad957302e50cae91a800309350c1626587ed001e0394aa88dad00ca11dc0098303106502de01380bb0af5003e1828e9f0676003c26f8548801f0c1474f91cb2abe3a4c19d80b71d16079474d80bb03be3a3404a807303ce3a949668ea7001e3a8c34b93ab1d2a0bc4adf853f0e8a1f041958e9905323a4205bc4e1001e3a8c05b83051d3e01cc8e5955f1d260bc4aa88dad004e02ec0bd838d0a7e1cf48c2922304d609bc74a80070bbe025caa2929101c63a8474e830f07563a9a29fc4e1001e3a8c1828e9f2aa236b413893291d39138619d83051d3e138474581e72b41138618284838a6e3a7a19dc00f1d4602dc1828e9f2396557c74982f12aa236b4adf833b1d3a0104245921f22f202442ef95c086770c1474f844306763a5404b800f1d460c1474f8073239602ec241847d2756038c23d8e9b061e15f2241d5511b5a01948e595bf2abe3a4c17883051d3e136475084df1d4a4f7c3dc800f1d4613847538697065e104c19d8e950176120c9a48e9a8907472caaf8e9305e256fcaa88dad00ca0c1474f84d91d42137c75293df0f72003c75184e11d4e1a5c43e8e8e8677003c75180b7060a3a7c8e5955f1d260bc4aa88dad2b7e0194047821b120e4fb48d685df0f661d041388e9d08864dbca308ea11d4e189c15642718082122cabb400f801e0c1474f84d300e655446d691cb2abe3a4cadf80bb0676120c9d58e950bee177c88b8e9d008209c440487410f4601ec29f922284e30c1474f84d30bee177c23e843704e23a8475380bb00e60cec24193ab10f63a522fbc2711d423a9c1828e9f09a602ec039833b09064eac74a86272abe3a4c05b91cb05e223d43d487d9249219da19dc2711d4202441828e9f09a602dc03991cb2abe3a4c17895bf017617dc483833b0f7d17de8e5955f1d260bc4adf82711d420244aa88dad00ca02dc1828e9f0bbe445c4a28e9d008214dcae29162867702dc8e5955f1d260bc4aa88dad2b7e019401380bb234e464c003838d0722458c19d8e8a89073a6c0ed8e8e84e30c1474f936f0bbe557c1828e9f2396120c74d80b71d260bc4adf911f0a3e09c429b8e8a89070c1474f844909a602dc03991cb2abe3a4cadf80bb27563a54953936f0bbe501429b8dfb1d16079c75240b789063a2c1828e9f00e6472caa88dad017656cc75385f71d4a13042638ea31d42466405b8e8e8bef56cc75383050e463a7a29cc5fb279d120e1828e9f004e02ecaad853702e90c1601380bb060a030424185390a3e15eeaad81748a930c0c752453f871a009c05d817d02b25662182c3051d4614fcab78e8e8a7f557c74983051d46149c8e582f12aa236b4adf80270176120c29c851f02f605d41c6817d1185149e2f385268a7314fc26585391d4914fe1828ea32396557c74982f12b7e17dc2934539860a3a8c26a95511b5a14e4ac5850c8a730c1475191cb2abe3a4c17895511b5a56fc445852689070c1475184830a4f003c7534483a396557c7498e8b060a3a8c17895bf017613342fb851f0a463a942cb9498860b11848e5955f1d260bc4aa88dad2b7e02ecab48305091212fc75384831d2a025c18780e300de3a2c426889300ca20cc8d6921f246a1cf43d18007010605741354483aabe3a4caa88dad239655a47538461060a149c74d83150a72213474592e7012a120a29cd55f1d26086c04784bf2aa236b424491cb05e256fc0328027017620cc8d692350e7a1e8c28f808304d605f40ae85388a4f557c749821b011e12fcaa88dad0912472c17895bf00ca009c05d8527106646b491a873d0f46147c041826b02fa0e4429cc1751d15149e25f95511b5a12248e5955f1d260bc4adf802701760794745852704d61ea48c2873d2a0a020c004817d02ea147c97d452783ca3a2c1c6956489371224abb43ab89ce122c7c59467087655dc32c873d0fc612621d2d59b1d1d0cee0be817286170bd48d643078e360cea182ce9f1d260c1c74883051d4e55a4ade430785e201acae184bb004e02ecab68ea709ba138c7508ea5012210f430583030eba20cc8d691710e7a46ac2379579071a183cab3430585e2137475084e31d4a182c04895c309764ef46d6803f243e0c0e0ee8e8e8523060c1d541b991e63a9203fc0e500fd064e2d785dc801f) (q (ReplayFast.packedGroup 6 0x1bca347c4e30d1d38662428e189d3b125425c4e9b84f6378a0abc15b02ae460a74cc5a1287138662d085ea9b4b194c1f2833d1c31367e84f8eff058a42b26cecd9d1b3e19ac6d24d9d8cb619846ce4e979b4636ac32c8da89d2b3c9472c4477a07a3f8c0c18e6484d3022c03280e721710596073803b00f61cf43b587ed011601940f384cb11f6148c8b1801702ca09a423b4dcf8f421d2c6e792709d2713342f391a89d234f9424f80e31d1f161ca2048578cb6215ca1e4e8d8c8a18fc187869090ab215434c457b8cc215ea48ec91d1d563aba745cfcd25f91dde0ae8776969f15345a78561169938fe80d8fb9030638ca71dc2a51c230c4413e4e0183da103a1e4c3eb0791376e37e87089baf49840cd41938c96064a2c7c87f0b1e511a3f5c04708b21fac04f4c8f847620dc3e291e697ff019c032818892a714cca424951862a07d44a884108f9f0d1c21a47138f9e1c4a4a8c95307ce254438d914492a30c540fa8bff12a60f9c0e9811b0aaa2544647809525764c442fd85f306c236fe0a5851b1fa536e61f38fb492a3254c6dc83f10cae25426dcc3e70ad2520c30d8db892a70c54a5a49518036254420589529b73138c95d87bf0d2536b625f931499ef07641044c8f83ea0c54966809517ff4fdc206498f8a663b3a4c5c60f0b7e450c0118150929b1c5c1f1925480e701cca16491d81363aac7d782c91f8d241e04d82c51ddd234e97e847a919f3fbc83c48c38cb64772449c1f10622101a43dcc71040a316243cc4c7092d21a624d84bf2941219e0e780550399214e0488db8909b0d6ca5992368d570f943554841a682096c293482387d2096c71f480d80aa38ea3bbc12b030e1ddc8a3480ba5fa11fa3dfc71926e11ece91886108f532ffc2b08bfa8f3713cc3cd479d8b0251023cac19527711e1e1ec93d28ee719441278dbe8d0707e498f46818d061a023b8c3e326c10f1e1f1951700b654620a1c35b078e050c1c3476d83f2511a3b4c3ed03991d6637b81870e6e21d233ec3e926c519ee1f4824d1b95189e1f1835b2a2e0f0c8ef842c8c1f00d401281508c1b28d4305c56114491826279906e8be311ac2f846079c8e16a442046058e3a0f9c21745f78b6a16bc311457d81160bbc16291648af71684a1445798c92229c9db863e8a931b3c7a9453f8cb21a62293c6530bb9138632b9506837f1b9c0df8c8e86170fac99d41bf8dce1b8c2a98ca50dce1b8c7af8c7108a2453c4398735061615a4a468557288206fc64f8f431936187465084739902108632d941e837f1b8c3738f5f088a32948a7886d106e050424f81bf1936117c02c829d17264a1c59e83ed03a506fe6408495194a453c43987350ffe21b440786e30dce3d7c2288c71123a2534362861d08ba192c650850b0fae13cc0df869f092612e4071831900ea026c083430b994a0c2c0a0914f10d6440c436880f0dc61b9c7af845118e21b143638525115e195c62f83e722a22e4c0e9809b00b2108464f8c8108e618744538ca1092a120e27984b888e7326c22f8e7109422cf4326863e88433ef4650861d1e86326a1d5c0f522c90e960ae93fa86874d3c43f429d87d61b1c14e433b88a25372195c64d1c020b8c32b942e86171ba45f54305a5ca066a14ec14d071208cc28e84510b99096612c814f07110a4607f80a885171b2436283b8850313040f48832844f0f9c9a241b981ea0c2a060c9d113ee0fdc4f140bb837a378205bc3e70861002626080ed095206843c38783101a1d3c24b8009013d01c607b92e8804f0f8ca8c401980b21f5a007c0c90d2213743224007853a3a6400382f1053e3a5a003c0072aa202dc0078107004e3a8474780711d3e00647458dad01763a4c060873d0ed6461488f936f0a3e177cac88852804f006474595510992131c01340c19d1e02ec74980191d1655446d68183016e003c0838227000e01c474f80e500f606e40028e9d222e14542ef851f29c644a442940bb8502006474595511b5a060c05b8e97044e003c07280cd017648343a287c101823a543ca927f1d350306113800700e23a7c30090f8816f089c00380c100323a2c00780e52aa236b40828ea31d1e02dc0c18e931d32478ca638e9a844f001c1c682271d260a2c2608ea500e23a7c297958085170064745800f2aa236b475181051d1e214474b4227871a01c474f80c100323a2c00780e52aa236b4ab18e91016e3a8c7478183241a1cf43b581650a3e47e205bc0711d3e13042618ea51d4e18349c9407180323a2caa884bf099a132c75180279d4e01c4752400780323a2caa88dad2b9a0064745884d016e001c7498027001e0394aa895a91b59009e0078027011e023474a8e8d044e0a169ea954f2281001eaa88dad00323a2cae680191d16003c07295511b5a0a2c20980070e861e3c74781d91d62158c1074007801e0394aa88dad00f60a140018006851702dc00780cd01761032142c019109a3a2a003c2851d2e0064745800f01ca033caa88dad00ca20cc8d69163131e1cf43d180070a3e020c136846b2b690a1605b80191d16003c07295511b5a3a3c0ec917d1d320e342108285011e0234ab8428580323a2c0078e8f03b2041475180e5019e55446d680651066458c39e80050082020c3f88e9d09120d0a0dcd5511b5a010400780e52aa236b401380bb074a01ea05bc0b70539) (ReplayFast.packedGroup 6 0x1f443bf81a2911b22343f749b789861a5c28249598b5e491474648f38b5e4a4a463c5090d6d224e23588cc90e30fb4553486190c2075c0ef8f9c90c34a0c7c947858c9a16f415986408f031e040ef81d903ca40023c0c78103ae07847d147819f2e3e423b0c5970a151cae7698e588ab70fa4a11453d95e22b642b18d4688cf1374a7d4407a28a4c8c9834367812e21c216ec08d244d0b46073888a84ff032c06f85128437496455541afa2c24ccc807406d80da013c6fc413392b243b2097c1af0b0e156206dc9c1138a26f44db8f8d136902be2dd84a10c8d020624f808081534fc4a6940818afe156a037cf7106ce020405793132026043403783e907c6036c1c6935101523bf402181bb043604bc3b0877d230a09fc45088930266427213fd0c103c2516a10dd039030a0a6c7304133a446420a06dc06f07c60fa404080af06ce3dc406d8121070e02a477e84092626404c0dd8043021a086c3c087650265086e989901325a2430206dc081015e4c4c8098f7101b606d481c40db80de0f8c38280af0102086c0be88c701b5086e0b992dd03e21674860903924b22bd206dc06f07c60fa47b88081015e4c4c809810d06ce036c1c380a91dfa010c3c2812f08ce1d843b2877d043607540d0421b82f6086c85482c5213a08849e49141061e430486f81e111c2133c26690dd0a7a434a10dd2d1275e430206dc06f07c60fa47b88081015e4c4c809810d06ce0ddc8338049025e1d843b3877d0e86036c77e91af1cc237d485492d1218207c49d740db9ee20d9c04080af2626404c0869067009204bc3b2874d00de0fa43c280db08cd01be7b88081015e4c4c809806f06ce455c1c5838527fa0d7c20390a905ba0b4413f8efd213a420c02181bb043601a43958437245d1cae086808d0e521cac3c0876725a204bc860817d03e205ca3c2c0e92071101e1c5824d080d119e08681bb2569101e8ab838506be02bc20390c103e205cc0be86c707163dc40409313202604341b380a923d63bf484e8043037603ac16292b4880f0e141af838b22ae3dc404080af2626404c086836703c2508c0548efd008606ec3c2909d279203740b9817d025e4a343b042178ba6117a0a9c4a30aad02be7b88fdf02160d9c81c817f03b202bc0a98efc81b7419c1c39271058e0d748549487213902be23383e307d240e40408367235e39840549067070e4d441ae80af019a032c07e82b7080e42a484e90c1082a085a057c46707d2020405740a98102015c06d80a888cf3dc47ef903901020d9c1c584671dfa015c06d824d0151119e0ec817f0216054e02181bd01d204bc3b2874d0f1a4ab206dc08120723dc407d8e61030a00f407e90a901ca0d9c06d8fdf2626404c08681b503ae04bc8bb8767082610543a190c1237e224c84140db819a032c07280fd215240e47b880fb1cc200f40c2846707c6054c0cd836701b627e4430841520263724860446783b23dc4085836722ae0e149879013036a45dc2098415080e430206dc0fb20723dc40858e61030a00f407e90a901ca033c06580cd06ce0b5484e808f05de119c80981b5025e1d9c3a180da88cf01940d8803508ce1cf403d446783b21dac41994e70a3e119c23d90d280f700f4077818500f502061f5838506be0e2c111938d03663dc41b390392586398401e80ef030a01ec39f9173025e042c0868fdf202601bc9ca88f30a3e43742ab93972a2a434c86584cb090e0202961c3eb253f0a6c1c54e97811e0bbc8d64d9d9b3a3a5a040d2c700820202920d1512482544a94dc3c52719386e70d8972a5270944293529187da2aa293fc2b30b7a530a936c087054946c62de8230a33b22b48ce91b08fb7106c6e087db0d7651f292fd33118f949769f782e0a47303b491c52558ac22b52929ca9902562792924c09305c13c967928418a48b1a1c98d52438486093c01c467f81ea0ca433f820ea47312a425e91b4a46f07e499e52358a860fb4918cf291902158c54d4af18ac21594578522da182428c34b90c48f8f4c3c3e381b0a4571c1c2ee81932a59487e10281f9153d48367b4903102fe3f5a905c28912b60b825e4c7ab0a392b6e5e4812b15b548063d58f38a3f31b5461242f985fa0be483941fd842a373c0fe51e7a64a0b828f2d0f904fa0c4ca8351e3873e10228efc1ed261d474e29991d1a62615628e5d525195d471636394eaa3530484ad351978a8e447c23d84df0aad30c636a86cf1861462661786e118ad45f609a814500713f4e0eb8fd2a2f707d4abf41fd85fa07f28bcc4cb2b613a0e36c8e829d63076475851638986494a83cc03320f11e160f08784a2a313148cb514d894a5252355c71b0d55451625f95d291270ec44494f7b832a538212cc3e904b1237e1ec8f7a844b089446f4f7581ce3dd24a1c4dd128544e61e695208ec71bbc3b149ad811626b2893ce2327cd446e324942084bf194412f51178986480285cc6d31d01427e25d92eca0f30084a264821804220823b1c6cf0ec53d5e1b08f56a007110c28e4115822a51c27f7c05b22993f4e0749002884f077c2134fc780b2111422f4425883e10943844e9385fe3a4a7dac1e90e16501a7d7d4ad21a5202e36286c910153e2e0a581390ad93c968f2914e9d5f0c7c332869a9d5738742ab4ea789ce1a7a752c65122213a8e0ae87589d430f9c3e74e9fa776))) (q (ReplayFast.packedGroup 6 0x495692a947ca95b391417350b788ba4cf2125c24b0b6242da53eca7d0aca2f12a50c56519b135362b08d4ca9371584641547da8fa2bb2a4ad3ef05c5520e2b08a1ea8fb15946a152558ac64952a3cc5410aa551d62ac84db0b91519e4c583a8a8c70f9c0d5945f90ce516e8c593f6a8b3543c3214f0f8a3a3c3c2ac544f874e0ef28c3c0cb230d513602c81d297af2f2c2b08bd6a897013c28e543b80aa0baaa17d23505d10e9e1ad83a702ea04641c2542d90ee453aa02c14f280950a67ef81831cc1509e09e819aa8474a340e94f358ad23cd2a10c56119c14cd699a8ceca83733b42b18ab4a83307d4071500b8afe038a1e1c3c32a612f568058bd4a80b04ec01c484d868e10aa0a1c6e904f60f3ca028143109950161b194d09c5315fc2ab94e9093a127c7144125835a0492a00c13900714efe773928ea66b158466b530b85e60a02929d3d928d1050e12981429d4f1b3c108860506320fc4378887f10e615a439a8ea729d1344e6898565159146e61ee94009ce30fc49ba4a5d94ba15945a64dd982fe37621cac35f072915ae63d8317a7da0c5c738856aa19b05347a94e7198fa31cc86686ab1ce1433638d83e726e231dc8a7886d106e053428e8451266a4efa487c90f07e20f9c43f8569254653a2487c34926e921ee250863e872b074c13291b924c2509c06c43178ad6497c5f28c7d0812316418b8c7112ea31bc2a389e510f64c7a18bcc590e32153c4f290ff1fe221fc43588770cae15a43e687e124fa0c6406c85430a1231bc0ae886524260e541a88557171a3a94131830b0f3a46649859479062d15ae63d856b121e2f945c686d506a64574560905b8a9e494a2b5c90f20b631cc63c8be5171a31f47be8b370ad60cf41f893751d81416e4878c73182a21ac3e6910324be31e44868be5171a31f462c840b0daa36c482d887f12e64c7c399866721994bce56785651a31243e9f68be518e631e463e914f10da20dc14e890f280a0fc49798ec0a80b36cc4bc8c7518ee16d436583512809243e63e8be5229e21dc3f0814d07d6243c92f8c5910fe25e493e856918ee0c8ca4685570942074c59b851d1bee029c01c5417867a54fc4bd53758e3a02da2b5d14f10d6440c36a840b10fe25cc9ba86570ad231d463b85b50c9a1e148978c710ad631bc781948d06c9501e1e9855aa80b453c43587cd0daa102c43f83970cae15a463682630aae184488f85610a8631c299ac2332669500638e8434982b1bcc8a786d518291a16342868701c51de601f8778a4bf497c62c5311a6224c6a9ffd3ef05794ff60f68558a7e3158c50653e782fa154a3bbc1fb0eed2b2e9f38aca87ab051c1ea4ac583f210fa560cac10aca158c6874ac1958a158456053ed953215946365305819a4c1219fc331067e038a9f3c5651a294f9668b856515994f7e2b28cc4a77b074c02c9388a1b34c0c28e4fc99d663ecc1638fc8a193436477dcefb0952129477b4efba19212cc77d50d99dfa436425690caa7770bbc83953b788a24ebe7c78e849d833b046384e7197ca2cdc7388b8c976b2ed42b08bb2a7570fb428e8fc703a544268848b98a74f040404453a3a90a07329cbc29b06094e36a3b81cca537053494d537da8ca074a92bc1ed03990d9e1a392568037006c1b34fef80363fba921c01b248545f600d917c8153006c0544f8b80363e2a748c01b1d210d2e00d834a9b7f006c6df48238036208a420c01b108115b600d856ca47f006c91f484d80362132340c01b0d01466600d91988033006c00c536380364e8a9b0c01b2a2902e600d80b8a683006ca1d533d80364d0299dc01b27fd495e00d92569d8b006c762430780360c1a999c01b27c91f5e00d87d6a663006ca4d4137803604da996c01b282d4c8e00d937ca633006c9f8522f803648ba98ac01b27554b3600d92cca59f006c967424b8036092a071c01b01c500e600d8038a623447c308530b87d64dc297ece1d0a814bee7b7859ca5ef16d4a6a52f387a61812978c45d28961472058c0b128624bbe02a851ca5db02c4a18805703254ba63738552a5cb006ca8e8038a5b71b2c93bc01b24ed45be21f916f21dd138615384e0a5a30f7421552c38c9a1c2295ac3ed166d1f560ed8e9f0f160c0426180f70fa905860788160a55b148c203528d80360524a0c4fad9f5a1bc2941c11902e94966acf8174a11f121c84749818b522602168c2ff05a1489e21c8458a3d31f14a0751bf828e154a108c71d04170f9c21a415982b207a49f940b5842202d41055177890e413a86ec65921dd400618f8f969f47194c8884f9d849a0c2a7cbc6d10cb23a7a485c1dd04111dc638c87708037006c4854f93aa9a3f9a3b8c65124950f561ee855b07aa15442a78d8507ba156c1ea854707c6455c3b886d30daa4bc23b8c77107ba156c1ea854f04663e4655986f129be1472788c2831e210c3e31f8645061e028a7c6c30d23893b4e7698c6d1dcb13dc63c4ed389e213e46444ecd8aca2a82760c56118d90f561f1814707aa455c2a38dd7839a074c9ca8dd69b8308046e080f10315197632e84ed0d3137e66fc8ecc9c4f389c0dd81b71e89389e00381b51dc137e671381bd036a3b026a3cd471dfa03e47784d4781d603b48544c3185863b920ccd41b00260662578c4cd08e927e63698c308fa312f425484ff23d20282200c1e10802) (q (ReplayFast.packedGroup 6 0x172425180df26ee51d2a80c33b07d20934a1b86150cf618641468d5104b215b41c486ef0ad63e741d3907113f227ac2a986f310da21140bb829f05460b0401c82bf1e425094381809b101a1b2c2ce85ff0ad208fc227849526424f8665c95772b0219c455d532193f21bcc436880f243e1a5c94485650972086c22a887f1d4d4a26643897d1919487e2928fad19193546377856b0d8e1b246a88451243e195c308885d1d550e9e4fc86f110ee1f841d387871576447463252538a860f1a90fc6f710da20dc90f8cb9287a472c2058d98a43f27e47d68c87287a567c6aa50719e723d0e222851b094641c46f2c0df1e1d35461ba851c8677185419d4b7788b64cb250cc565143127ae546892b15122a4454384551e8524ae2b28be6874f106c1d384168f0f2afc2b28ce0878f2f0c5458aaf1baa335490f89ea8677186419d43a7ab4a03021a1d1cb2a310cee19d83a7068624ac0a1433b874e0d0c1e3854f2aea32ac378886d106e2ddc5538787067646f25bbc56319410f1e2a383a79aa21ba41ad827b078a0ef45bb83e32a2e20841ad86e9078a09ec1dc83bd03e20f8c1d383c72b1d2dde6a8835b0dd20f1413d83b9077a07c41f8834316ee0e9c0ba925307d600b499086f110da20dcacc8a3d99fa28f43b68afa9aa335446f286ef2512154a6a8cde507a60d0c9848543194215842b18aa7237a22442288233278635426f2c34326121bcc4368837195637940a6851d08a250f465c4de5954e2fcc6f28aba91230fac9f0434391220d0c1ea83c50dd209ec1ad83b922ea050a1a1c89106b61ba41e2827b07720ef40f8834307c6545c1e383a71042563a2a5c4790c210d0e2a5835b0dd20f1413d83b9077a0fc45bb948506852dde1ad86e9078a09ec1dc83bd03e247b4950840d16ee034c61e454b86b61ba41e2827b07720ef40f8854b07c654041d3558fa7f248faa80c35b0dd20f1413d83bd2536474a2a5c35b0dd20f1413d83b9077a07c41f891ed254210340698b77046630f492c83a70b3e0fac2a58ea7948233fc3b68afc987b0d6c37483c504f60ef40b793a1245d2dde1e2935129c20a92448c6ef0ad6563c75383d516ee22442a789f90de221dc3f095a317e12dde1ea89f9195e153c37888730e6a30f40a38b76987b30f45998fed18112dde37888770fc214742288eb716ed3a9eac78ea72a0153be8c185190a553a9ead0959107c60f4c38e8ea729de2a94ad3c565190d53be4bc94ef223956464488bf113f21bc443b87e118ca56445a155a1a51227e437888770fc232bcad08c5113c22ccc6048eb70646114420b843f237a56960fc821aab431bc443b87e11692568475b8451237a31ac21f8aab03f227daa80d58f2a01568e6328cd52b222cf2ad0cd0710ee1f84ac88b489123453c43688450d9e25e432d911d239654248ee8325278a0c8c448558f8a86563aacfd1cb12f232a25bbcb772b22341aacec073247d563e2a386e72b1e48c41f591f3029a4a341c585b708f20734a3b85410ad20a0cacdc7b32ad5563e9fc86ef07a61c7cac783eb2349563e37b886d106e563c5598f032b33167c2db85b90b8a5014220559784a601741c55593a80a48bc1c5558f86ea563c28e5591864649f465e46c182ba1b04432558f88a21bdc4368837156650f457754d782821da27b3d4d70d1e3d9aac6c1290b5535366a68d7eab170f9c1ee83048b571f340ae88650736085417e826d0f421c942d585170e5d518e065946290c7145c43155858e061c141715555aaaa30e2ac0c991266e2612abfc15d242555ee2b28a22aaf3158c51955779aca159458651b987ca0cf48dc55758da61b5461652ad8aca2a9a861d0c1217a3f5c85d8ef5255a430aa88d5110f9621dc37a86d50da230faa88ce4d17d93ff61f680a70ee53716a888cb69b6f324459d8e5717d1232e4658dc51b6e3ff2614c6d1185155ce7068a7aaa9b553454541eda3be07b4ab8d377070955be5f5956d8ac22f9aab5cca50ac23232327c64f044d54962b4859ca51b05241298245251905261f592f907160524996528d87d64a349968384951754945454fb5899e3ed2ab4d1870aad2a2e54385611515537e3358ff098531b4c36a8c28934b537c4d25567951e159460e43178c3a0c5aa56d4ad05c5559622d80389baf0f746eb462d9f7a3cd431655638dde0c5a6f2c565144637946b24abb99ba159455d556181fa10449ba555f98421594549555d978e159453f555b84aa1e1aaacc45b06ba5012aabc561191155562b08c20aaa70954a9c4dd787ce151c0a08dd6aaa335542b28afc9c8b03fc72255258ac65492aa6ce0f14f1550e2ab855d0d96161c98755258aca3062a8ecc250aca2a52a8ccc9b263e08144f655158aca335aa4dd49b193530ce619856118352a365468565183545a6367870e8ce30fdc7f8867110fd0e561ec916907d604fc1ca87868ce319c41d5d0ff10ee1f847f884cf1baa49f40ee83aaaa0b05fc6ea4ba7974e15845d154fb823255f2a76c0cf069d015e02b805b03a5538e69d856515c1537e2b28a1ea9bb153c7af54d58e3a443a6e5c2551b95534e19e8210a9a3194c89754c984ae091c01c54c79e6a391a8ffc403076d108e06691fe883b107421154c387d64d5aa59c5810b394f6e2b28a72879b16bc9ed416d879a10140b683b6a8fb552c0fc81ff1461) (ReplayFast.packedGroup 6 0xfd42bb88250acd24ae41b8ac715ee4d3456a475786420b0c99791dd09921d5a44ecaa70e6a20fc32c814921de29820c4c01118521bc443688370312332c680893719f5062661486f1031221b441b889d03f232c46548c9300563bb4751489d9486284444e8a3a831321b441b8ac915fe2be474c8ad6830f061c30e818912562a0a0c4c6ef030e15ac4c183e1002230a44c289a5031208cc9e29511172906260c487d511ee27b20c4c6f10aca0d0443a873710e620fc5cb85a9136e098c15280751746271c0fc876d072206224dbc5ef08d62efa4d2ca7111ee2a824c2c6f110da1f1441b8b9913760e4c4c28b851139260e0c386ef120b1dc42a94433aa9651f4a5041878dde28a41f089b704a2004461486f110ea1cdc435881d10e620fc4c189a52ace16a44ed8c11180a2e1c5498c2d13ba24142358e810eda07e4a6d812b297619b4910866f030e37042199456934b1bc443687c5134a2e6c553940f2af5269612886f110d621cc41f89db124a2e5c707839329c6197c4d249db8b5206bc32c8f97054e17b418c82e104c654fa4c1cc290de221cc41f8b991306303c5488c47189e276c615846b29b6314435f88e893070e4c0938983130a14742288a2b145e292c3ea8b06945f21cc3ff93cd1a2528ae51087d515ad28a64db8251046a1f6e22d845d0a361f6a11ac3e9286e08d40a7851c93772be451d940f173126de37780110c45261657f812b1485170e70784510b864eba4c1cae3025628aa4c0cc43187e31040a48c26927b50f49a68c21127a30724b3caeb145e259c676496999f233f40a48ce2927b196470c853e926f3a6466d489d9d3228821cac89d0729231e38c88c6920f03e44db48fd8da64622181c4c106050e6e07b839a911703bc6d643d587c60f5219dc33b237921a601a907890a70ebc8d4415780ce055a08bc1172a79210603588528afb03ac2be46078cd6181a0f0c1e12529208e24488688fb7227c41147d58daa53e2397c319120d1aee07a958680e30774038430383ba0c0a004c1e3001116ae17f888a873707746f4426d8c9a4dca11ac89f1081052636e8980826f04dc0a4412da50e2c7a03bd2871685004630c86150dde15ac096826d0d761cbc0088c43184e1b4c60d8fad0cb63112008c12d0dde15ac13686bb0e5e1bdc43585df0daa383c03b8011127a27fc32f8ce28023177c008823506a621dc3f0886b0f9a21cc39a886d0f6a0e6c2d589ed0cbf01243e683532a8256322d5d36513090e6e51489691ae2197489f90ef087e197c0fb817f234e0e6a008c9bb00222d7a03bc2c11c1e1b54377856b0e5e1bdc4f68c910023012443587cd06a655044368845025205742d5839b00224cfca36807704811cbe37b886d0f8a20dc43585a3287a3cfc9a688f708a20da47c7872f0da6305a35dc26d0dde15ac09686f710ee1f8443a873710e61cd443687c5072637ac1b686bf0d761f6c6218c0111fa276447f865d1b8224dc59590ef087e0c8c32d87d50e6524de47e8c010dee21b442282c1188a25e488e8dc707f624da3edc6f710da0e4c41b934d17cd1106093844084db1bbc2b5826d00522e52136c6f710da20dc096934d00523e74096c6150dde15ac0148b990dee21dc3f0886b0f9a21cc39a886d0f8a177c5c187db19f635bc4c18c411476365c36983531c1e057489f812d10ca0e6c1f983f5043a09b48d387a109da1e5c87d82408fb700a43ed86ef0ad62e0c5cc83e1250e2f6c5a1445388a616942e24bdb87da049c0e981cd28ca51dca4b89f097072e6437b886d0f8a20dc1c9836d18821afca1c8c1e95d72ad44d1820515d528f627990fa91ef1bdc43687c5106e168c9db943c8fb718643ed861511ee2e0c30a8bdb23963a9c4bc8a3c970700a47028b8319512e160958aa49707147422886f710d61f3443688370b9a0da490589f091ef00a430a8b8317311f6e01481271c0a1854377856b0dee21b44398877106e1f1439a87e1170a37f41c98e0d1bd62a0c5f48bf317c6274447b88f9047a50f432e913f03f21db422987db0eb20bcc0ab4b858052049c70286150dee21b441b86ef170a15aa702ce0517312e168388b8497b71bdc220c86d106e11025c1cb830de221b441b8a7b08831104a1e4b8597ba2e145ed93591751482e4fc94db15c62a4455c957f161541c69a68f9d978e2e8c5c0935917950f561e9955307a90cee8f9932280530cec01483d907d20934a9c4d518aca2a422a5c1f928650f1e5108565134d00a619d8029067a501c1e983e9029e0f1c4ad90991e410e9e37386c90a964cb212cc2eb05d20cc415f4029867600a433d824d1122494c19d867b0052156c0a7824d1122186412c83c706320e9a1e3d37b049a0a94a328089284a03348e24259867619ec014855b2a76093444886150dde18642b582c12416256c3008289051e2034790823f0e060e9c4f583c70b3a15a428d85c9092a487c4fc86f110da21149f040298676185433d824d051a00a43738543078e053418586c92756155c2b4852f2b3500a69fc833b049a0fa430a867b0c320a34a1b8d5107121bbc2b58f9d074e41c44fc89eb04b2154c379886d108a05dc15182c10ada546401c9501019a037407092730052143c38186cb0b3a17fc2b4823f089e12549f0921f93f2102490f928926421a5c2b284b70436438aa8cc03728eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc62c8011030e057c03b818918521bc41008c772ac618744398735166e437463c42018cbe348a0c4c3172ac501de0af8187002230a4378886b00ee209c0c488bf18ba080430e85a90de221cc41f846b0bde099c0348e810cda0524435881d0f9a1ffc49b8a0512822d2c36f815d0d82383c11c889d0a32145c296872908a2237487884f519b9080641385a918523a0423586ef07c22eb42d48c290de21bbc47b889d13fe4afc0ae8fdb0aa61e740bc41898de221b441b814d062e1474228943d19f2338c2d48e810cd633fa03bc2010c3a01dc0c485a902be004461486f110e620fc1548149217219ac66042a998521bc44398735192a19647d690ef16a5080637782a907c201dc0c485a902be061c0d9801118521bc443b87e110e620fc3ff886d0f8a0cec23590b90bde19b4337806904c6099c1008b951c9a451c44e823308a2123c2a980750b160a9418c841708360fd40c28f4684031bc4435881d10da211441b943d266e114c47b8441138e115c751815d03ee0804a77433b90da1f1419d8db717990cee47b8b90855301dc0c485a9030e004461486f110da20dc0a683170a3a1144a1e8c91217219ac657418980ee057c0c3801118521bc419d82a90c3a249437888730e6a21ac338892b031229144de90fb09e6287a495c8730e6a2f7c58c90fb09e62f12338c8730e6a2d846b990fb09e634ea154c6f110d60aa433888f7172d19c64928a3903122f6219dc86d106e053418b851d08a250f4653407782be061c0088c290de21bbc19d83e117320e4c03b8127196219c430e8ca88ce321cc39a8623295e11fc338846b0aa624ac0ae89bf144228f4525492b9fb62694482c1791d9e1c1497d467196c635dc51e8d3c8677053428e845119620c5c0158ca8862f095419d415f830e004461486f110e620fc37783ed02be0c5c6658cc9120a0f843389563199a09444ed4905849a0cecab1431782be061c0088c290de221ac3778905062e21cc41f8c290dde558c128833b07c2197c4ed8c788cbf24945db8a0f0cbe346a482c7cd220600443778d231a3a28440ae892b120a2e649098d2e925734ac35a8d2e82bf061c1f6867102bd22fe492892b1755057e377801118521bc40c3815f104e22fc1f0886b103a21cc41f896912da05242358a0502ba14b42b485572882523488f81751fb525b64dd8ce892d3004461486f110e620fc0c3815f104e1bbc45f893710d62494495ca010312339245fc873107e21b441b814d049a241428e833b08a250f44b4482798521bc4435881d0f9a280c9a98ce7130634020afc18707da057c338c6510dde12ae9ab855285532f3c47b8d6c82bf1bbc0088c290de221b441b8873107e1cd443587cd030e057c4d183e105821f144d382a912560d4c72695410466276c45f867114a50aa64d386ef002230a4378886d106e21cc41f8735030e057c4d183e1185216a416086f110d620743e68873107e25b4235815d0bde1b04296826707ea26142d490b90cde19b433588730ffe21b442285610aee209c8dd82a90c5e129c25590f092db0b044dd896d12e219c46bd49bb8b521bc44398735107e196429f89db0bd63eb41198251090a4f0c69c49a78022057c4d38a4526b229224d3c9a7002224943778c290de221b441b8873107e1cd40c3815f13460f8432f8bdf13762f1232fc86d0f8a21ac726865f228d26ee61486f110da20dc9a683ed10e61cd4279869f0632329c4dbc2510ca61d9a4d3c01102be35cc9ac8d749347053412689050a3a0cec228943d194e268c0a48caa934735c469c8659283d057e0c383ed002230a4378886d0f8a1bbc0af8651068224141f08b991c9a08cc3b3c2e305d643e4a9f415f830e0fb40d9801118521bc443987350ffe21b43e286ef13460f845cc8e4d228e049c0248cb1192611ac4d2815d02be04c45108a4b0ece13cc3a1869f1bea12424d2c86b103a21b43e2852b1f1e4afc7ed81a982ee06a40bc49a390e61ffc008814d049a147419d8451196200ac6a78d6f279a365a49bcba5175605245d7492b939e05244e5489d90da1f144358f8f0dbd0626707865f0725061e0088189030e227461486f110e620fca6c85651816305c60e81490c3a557a44ec18700222a245478a91150a16a485c866b1529061e4958189030e004461486f1113a24dc9ef8011185218743788873107e159455d8cd90292334a49bc8730e6a159430e893713462d3486e8d1493471594439883f126e2616644814918fd24de50f81f9126d227644e8a989257569c4958ac8926f21dc3f08d59087e2d5a44ec92b002230a444e8ab7156216a449b489d830e0624495801118522a8c30e86f1113a21ca4c1c46b0d8214b429586bd1d021c2c683492b802230a4378886b2b4e20743e68ab9134e2bfc571846b0d820fdc58541898dde154c0c489eb2ac51d5e74c8c1e8313061c00881892ac61d5c495951518521bc44368837269a316a3abd563125615943ab8a1d03f23754657475798521bc443688750e6e21dc3f0892b0aca211441b8f3f08a6279c99b81f90eda106c5ff83f507e61d5ca84492b985224ac5568ab5156e2ac42d189379d0219ac55f492b98521bc4436892b2ac61bc44368837126e268c9a6899c926f1bc4435881d0f9a21b441b89371d322a8249bc5a90b162b44235815d21721b04296866b0cda) (ReplayFast.packedGroup 6 0x29024e5c9db146613cc50d499d8942113a4a6d11f1339225e88f93cf114d07b60f6889727f20f8c1c5814f226a0d7449587cf13960a9419b894d13fe1c74a598a01893a038a4ffc89713d73d6c79c494d929a07b24e5c1ed07c61c7414484349307272c719472d9be2260c396489783da0f8c44b49dd91ee15aa44bc71d226d1cb644b8df283db0f540f685528d171cb4345492ba65a24aa4edc4f109f2288a4ecd0990c89274e326897a939f064c3eb92b6933b4f3c323479b935226ac3cd899c939741fc2449082937f003c32049bda23e17ec45349bb8c82190c04c9276936f0f8c1eb89af8e2e10d244ec89d2071268682c8ee9058e41ca4c2c9851341216e42d850e934f4fc44cd48d38bfe234a4d2c65505a5268e7168e2f090a38aa4d0ce3d1c6e121471c4985930a122c244908c930b423c84849039ca21214729472d8e5a240a107c0ef041d260e24584871fed260671d842c92e34f1c044814f07151f3e38e87ce91fb28b452a88fd12db196c42a496994a235e45bc8c5302ba3f224a6c71d07c6165c21a842f052a44d48ef855891ef3ebc47b8e411cc1250610a8dcf1c11189e1ea855283db15344a683d507ae189c1f181ed113e156249ec6c9089d24de36485b70b7224aea0283849207349469948ff89e2358a3cfc6590f3d23dea5184851cb522fe07091c2913f07d498080e10821227624590328fb71764aac91348c4f1b941ad95170e2e0f5c1f18627080a0a0ca2742ab8fb60aaa345c68b1a5d20be99e9330904f34a46d08b73147a356a411c45d26851ea641786f28f4b129c0a48d368ecf3b346414757868611142ae45678ace1f8c24b46dfa74215b49a045ef9c8e3cd4743425b8da63c1a008c25b00210fd61198db0802355bc008854f0022151c36a85ef0de621ac88183f50dbe158464f46df9a8a35847b28d3c8bdf0fd42f7825b19e117be1fa85ee8cfb24948d34671812e024c17445c3a61e55c2247c651012e024c8d182e6887f0f649af43f58022153c00885c3087e556c2e183f50052123a21fc5c30022051c338843f156519c636a85c3219a526a2e1c0110a9e48c42e1867107ea1b5437988730e6a19f4360856119424d6465246c19902322459c8ed321f519f61f686530dde49d2338c61d0b8700442a7801129361b54379886d0f8a3adc2e18a79028210fe36a8f5284b7153c0084235913e096c11a867d295e117499643f58022153c62f856118b50d0ea298558826f46f48f9845b026d06260a581392679061e30a89b6802300441a181870312150c61b41878d820d0c54580110a860d0c1fa91bd08a20c5c37b886d106e061a1fac6c10ce20fd41a187a90dee21dc3f088730e6a2fcc5f5843f13a63fb44d7443f840a512421f94a68ce300442a1861d0ce10fd61fa86c18a8600421fac011246a0d0c1fa86f710e61cd437783e10ce2094432986150ece0c64aaa8f970d3e303461a84f1183919c61a18c330dee21b441b9563269a55b460c43f58c321bbc30e86f710da20dc91a83f504663cfc5f6466d8cb644744bc8fbd23b61a6228ccb0b281e293a1a1c3430a32004232fc439104517be2b08cda8a33150c64f84418ac2321a1a1c34308821464008452b9baa478490945198a8614649ac956a8a33328466a85611ac9129e27c853e868700442a184410686185436a8c5b0ac233cc5c48fad198d110630e834287eb0f8419d43438022150c220802907ea0d0c247cbc329be49521a1c3f521fe21b441b8011237a150c228943d0685115e2e4851c87eb1b5400883f50a864cd21fac6f110da20dc008943d08a246f41fa44418022110436a86f110ee1f8422b854313da326c8e5914888af23dc2a18b9319aa2e7a220cc610daa1bc44368837287a11443e2851d024e451c5c543f58a862aba19dc3410ca21d9a10ec0a501c508060bc93952a76032c79541d5a4f246f20c4c561183d061ea1e8c3282bf1964a1a84a70d31056e5c9812d8ac22e3a03bc9a10ac22672008c187002230a437888730e6a20fc3778077025a2fe46068c0f2ac60c5c1f0815b1646437430e8c1082b7094430e89db182104b603b8187002230a43788873107e057c1008189025a056c5fe81490c3a30120adc011030e01dc0af8201031204b430e8077040206240088c290de221cc41f86ef0e6a061c0af83e1025a056c0ea814917e5075659390dd0c3a30b20adc5a91852094430e89db185a42e43358c54825b1bbc1f0833b16fa04b45909287180104b62d48c290de221cc41f83f508d617bc03487ff10da1f1485c866d0cde087413587a50f4645c43e9812d11fe2764595844108a24afc878848f01e646b40ea815b02f23f6a220d0b908d61bc4435881d10da1f147c791590a56515c91083210e650fd66139287164d0cee3778c290de221cc39a883f10da20dc19d82650aa50cee614893d130106261008077030e004461486f110e61cd43ff8c031856062419d8b2d07ea187462743f5a1de1984628433b92060aa430e8451189e4f3460f418998520624378420180ee004461486f110da20dc1008c4718521bc443987350c3a312460e941f0cb63132154c65304a2149c28e90270b62052ca004201988e30fc9a68c1c82bf061c0088c290de221b441b814d062e1474228815f031250f45f6418990da20dc3ab8c4082bf30fca1e8c4680ef)) (q (ReplayFast.packedGroup 6 0x15a431282330bbe102414d82830d721cac4e5938721d11ae68e591c727861ecc35c93090daa54ac6124a3584fa02649468a29888a46f24fecc9927a231724ebc9fd146e275c7f88a3491cb3c8c171427d84fa153c4724a15802236746d18d031b7a312a502d0f31409269e0c9864b0fae0c3a472c27d11ca15446c2497193b23ce424e889491cb09f40a3953904aa08cc2a389f91f21208641081768d4307ec0fc8cf48b87361443f8a0915ea4c7c4f041ff946a07fc50343838c9a1be21bdcc53055705746bc427d855625c4a3280cd020209f49bd824d0d8e014213ec2ab04fa0a6c1c1427d855625c406585c304fa150caa4854d0206009c9709465019a040436380a3135a269c38c935726e200448e387570a3a0dec3c090c10d42520485190c511ca445a4d3c2ab253e0aac4b880cd004e4b8436380a3018e0214996835f06ba032c2e1827d0a9a0dec4d389cf0c2a00449ce8384934f15642cc870913fe195249bd48121850aae9fc82aa8ee303240088385a38e367486242ab870a09f42a682ab0ad6009c3b8854d0ab6150ca9d82ab081224dc00891c71d2a293451f8a5514a2168c32d952b144924de2ad8a2926f50e1649b838b070a1474122825306be269a49bc27d0a9a150c50a802704fa1efc00884092a76471c74a8936942b09f428d814f027615340138a4f04aa064c30a933d0bba0e0c381932d0b92112450a85971ede170c2ac4a1580222a145248a14950b23dc9c9859c949f09f42a1851b027615342b58a4f06f648bc54289a511ee112c36585ff0dd92a1609d8a4f14a727649174a4f84fa15342b5851b029e0e0c9968a290b92112432a8a4585a623da521c487206909f69fc827d0ab64dec1ae9405049a1b1c5218a45004e0d7c155851b149e15140bb858714a623dc22485c894a729142854a4f8aa615ac31184791401292600888f71a4e333c5668c131a6a34b4335929c945718846c2427d84fa28ac31080270df300446c2427d84fa0914129892b006a1be428e89a78fae3ce237cc27d04aa28ac4d386e30c461be48d246e38dc64ba24d3c27d06f60914129844d125509f61c18a2b0716053c013801104fa25c44d3861f1b09269e065930f273a269c06586230a8a16124d3ca4f051e0e9a13ec38314560d74a1b9593004e1024008827d0c2a187c28580c90aa636748e989a724be281486049a7881211dc06089cb21d509f61c58027149209f42c3c40924be3a544d3427d87160e0c28d835d14a60a942c3862304fa151406680e10a26120447b45878b0e2802529c0270a36142c47b8a530c46151424080e129d9294e28d88f708f2293e30d85529493474ca9d4a45849a186419d4a4392e2519408080cd00a128ee23e946126de0384a2c489d913a385251cc51b141d28ce324911b0c7d28be3eb911b0af128ae515824504a624ac4ecc03513b10d3e06e80cb069d28b6a3b92dd0ab128ae1c1838b14530d7450ec9ff2809286e31085529403142c47b49ff894217224f5cd670aca2c3a4eec2b7137d27662508f389293136432349379356159451248fd852a10aa454c5bb1376448c34847398b76191a2c2d0490ab11136365844d0b910f8e47e8a5087ab127c2c243d39d1e280499941ed95de14f46c2911d1785009e1e9802680a30b84175864d29d5009e01380510536545a028d2a900a2009c1f193f90e72095445486c70d920d740368195009e022422d834721321772028c1ed07aa009c14980510112233e882842a8fb743cc47f87da83db07b42a293f9226a009c1f1838b009e07b414782a10c460e9c21583150822032c0ca8088826f026404990c91291009e09b802707a618061268890826f009c1e9813707c60f4c30088cf0e3610d2467c02707c60f4c8fa835d0c02009c1e981ed07c646f44ff858507c60f4c9fc8027237a28440f6854506ba27fc44886c90d8e3c4431188cf0d0e2762467c3d30dfe10aa3edcc3b1b2236346ca88cf1b0518069fc86008e571cac7eb4601804e0f4c0f683e3237a565c22f8445066e0d1c9994027804e150c0f645878c020a92013c1ed0a8a161c1f18dcb2552188ca8b802703da30f404c85c88b0f161c2a281ec8b0f286c14a89370b0e4dbc4f5458787a6286c49b92a903da0d1c19b93f907c60a54311838b226a1f6c0a786c70d924cb4227849d23a6038c2c38540926f4fe41e981ed07c6277423c89371e060d7c1ae959293bb286c14a83e307a64aa4285838b0a3618544ee4a1b87a607b450d83e3071609141f1838506be1b24363838b0a3a4d84aa14a1ba5520f4c50d835d06f60a9450e8a1f9c2210aa50ed2a914360f4c0a793f9265a07b4285861508f215ac28d88f6943704ec0a793f903da1ce491f862294271b9c2b686109423565c0394a0f91ee2b02505c52f1d5500260868008936f232c1c88eca8beb17d429a46278c4e227e4db848709164392313d0e31cce12248704463a59a118a216c48b091242ca1ebc5b51e050f260fa92fa83db189c2a681ed0c4e1c5c1eb83e3079246f444881371bee27fc2ab8295113e10b2313c1ed07c60f4c31382110c0a0534a989203039928166988d1709ee34820f6c3d303d9280e5098a0b09ee28324dbce69090a39aa0f6c3d507c607b44b883470f9e26dc2a949d9a79227624ffd5970132111449545fd8bfa0a924edd3c310fe) (q (ReplayFast.packedGroup 6 0x188405686a7238e0e0430e856b029e04ec1bc877108120fa438393f924ee1aca353c02700de02b41f587050e0e1a9c9dc82a10d6e195c1ca840b17851a9e01380ad00de18841c0861d0ad6053c09d83790ee210241f4870727f249dc35386b3912226ec31f889b26de0a94359862691231a943138535279d1a9e0a7813b004e02b49fc92770ee201bc31083810c3a15ac9598873107e411c1f487071b8a472c2d086a7137618fc44d936f054a1acc47b46a78cae1a9c78e85ec8ee31864037438b938628fc5128455071518c62de863085730fac37c4277a72625142ce406f8572095413b806f0a9a188a15cc06f0a9a09dc0138409057222443b8489588ba2dda139c943001e09cc118489184ee01bc2fb86232096117422d932d07c71b2c2a186ec857309dc01380ad0e0e14740a7813b05720f8c311933d0bb90ae613b86010c4509de30d82770c2a15aa13bc0ad07d609dc15c83810f37095422bc4572402147222bc27d0a390f8e0088930857302b413b83eb05720f8c1f5851b070e0d7c79c43e38c2a3d0a15cc0ad07d6115c0378543015a009c30d82770022471c1f4840907d6447c2a783e30a3a150caa491af0022471c204814f277202249ce82b9020248b44b443e38a86189c27383e31d2a17f6a3b898f0ab10f8e1f18a4c85ab3dbc9bb8f1284ef1854056870707d209dc28e82d5048a17f43d593608bfb16d492293c90c890b5605682770e0e14740378543004e186c2b5854f0b6a10241f483eb070e1b1c1ae835f061e05dca1887d7223e014c97b85fd06320d3c987949701823b2c3cd4277815a1c1c1f4806f06f20e04013854f029e0b542048277112237dc85d4891815a009c1f583058436159439c427780de02b4383854f0702053c1f4837905aa09dc2da8231004e186c182856b07d61d9ca9d84550e7210249f785ff11223e4c242889516b6337c8e78d62912b316c98f8a9b03f2279a448ca87184627543b68bfa8e7332341bbcbe707ee316a16ac5b50be6190444d82b7290e0334960406f815a01bc12a82d50702094c1bb87390a3a117c91486fb0c451ce6013801107d6186c6c242d5815a0fa4037825504a609141c0870705aa1474360c45f0f561f5c2dd88a885ab0954129824507021c1c2da851d0f561f5c322924505a916de7bb8f790912374a182c37907ae0c12037c0ad07d601bc30f85b70d820e1c1af873890434c4c799855525f91ce628e827d1e711cae10d925f13fa224c6e246c1815a0fac2db9519015a0fac1bc806f0c3616dc30f86fb0d9638c42e445b7815a0fa4037861b07d61c1c2db86c1070e1b241ae835f13ba03740d885848d8302b4013870707d601bc30f861b0b6e0e542048ac1029e051c28586c1006e37dc23f86270112032c8c393770ab11b0609d814f0c62412c50e4631a4ee18c404b89ba8b6f1514037c027015a0fac03786f884fb40846f2889480df09f41c3835f06ba1b243638027015a0fa4383830f00de16dc311911f0e0e4bdc28e85530fae014c2fe834f02f6066a2dbc615032647944d389dd00a6522415245878d82316a1cac21b155e2f0c2b1940280df02b438383e904fa0e1c36486c7061e0d7c1ae802707d616dc4ee80dd0a1614742a383950fae05cc029806f0b0d16de05687070c2a009c1f4850b04fa0e1c1ae835f0d921b1c187856b072a01be204851d0a8e1f5c029855b1d2a272c037455b8a8e28b21cac51d0a8e1f5c0608053145a525a13ec027015a0fac13e86f8860b00441bc8f03029e04ec498856c84fb46fc056837907ae188c28d8192815b0c1413e80ad0f7e156c12a824d072a16dc41080270a9a102400891c7029a4df439589f48e2738545219032870b10241c240ad860a15340568a488ab7224413e438ba14241a41638f00815b09f405691f4827f39648188fd71e9e3bd2056c5b704fa04fc05691f3251904fe09f939727a502b613e8a330b6e186c30a86c90d8e009c13e87390ab60e2c14d8f110cae0e2c119835f02ee00942b5840903a6525c05680c111ee227c22285570ad2229c4e18a51140e29541918712914f27e44ed4739829a09f22dbc54306090cee0708de6860b09f4527827d0b6e0cec0138305114e004439c861d0c4215ac30c8409237a110c44892a3053622e446fd3e3198522e687390eb091239ba453c03709421ae219dc619049a237c19d4739804e18848e380110c9216ec514863e8bd716842f593810b8d16de13e8a330e720c1413e85b7146e187c0a686fd0ab646922dbc61b0b6e22e414188908e73009401a8031006e0c142dd8a850c7e1ce432682b701ba038497285890a8a0c142dd8a850c7e193439c889b04fa229c31188b9804a00d4018861114261b1c45c8552950b28a413e430584fa0c14527d3f525190c1613e83051467110c8de460184aa064a182c3050c421802454ce8d01c22772300c27d0c020c1430d863904fa22a4981814d03a522a68de827c8c73033406786908c63032493b86390c62034c4544447a4c2074a182c27d088e4f4c14d813f0a8e0c1235cc5bb1465111e13e93f5251a180452786b9004a00d401b827d029a46f42238a2f28ba4c0c0e94a4f8c321ae635c8a4984fa28de18b8622946b3fa49f48fe68d7316dc013871f146a195c13e86e30aa6142c18b814d237a224428f856b08a24e3438485410caa) (ReplayFast.packedGroup 6 0xf6c11a8011238e0dd46ce83d90616194c1ae828d12e6220c422829f1e420a9c8078cba86bb00446038ccf0db60e1a185c011238e0c2c1ae837312e622243f0841706460de21bac61500e50dce0088c4b142a2dc41fb8d92851b004450a947f148e312c2a58b02846b01bc1ed8235051a32fa1afc5af0462273a146c2351982009c0378073046a0f64633831706be0dd4792423580de0f6c1b98cc3004e01bc1ed8373238e102403986150c0216bc325817705460a3414f83d907120c5c28d823506f20c8c8e7841720ee393c85787df01e6122439a85ab21dd0de65b88a6b0cc20de21c4d1c7199e340c3308973110e1cd4a0f8cde86e701cc18b838b0712009c03780730c2a411c37988770fc218041ec851b046a0dca1c5c389004e01bc03986150c020f6418b90470de621dc3f0886b220621cc39a851b046a0e2c1c8c32321de49f43308bee871754244d889730eda29921c4c02700de0f6c03986150c020c5c79385af112a0f8c557438790aa13cc66f4383838649ca1bcc38313be0de4598438387ee1ad470d888703f21cd487789c286f307e48b7437593e607e4553437386e654240608ac504350dce20b8419064627140fc8a6c86bf0fdc5f9435d802231a2185c01119850c163ce80e285232aa4126c565191501ce03783db00e6188a0bbd36f251618fa09fc80b129901ce03782a3060a0a440bb824d07d60c2c1c486c706ba01bc09f8543004e0f6c00891c70d9215aca06828d03a6029c03986110cae0dd46cd8dab1b52359c2d1952a86bb04fc0bb8291049a0fac18583890c9a492c1af835d00de503414f82eb014e1664972430b829a05da148c305027e05dc1f5806f07b20f6c0138299051a0534a0683890d8e1b242a1829103a601649818073273a1842148c3eb06be0d7436486c706a215aca06845105220c2c32b81d300b24b942b48373238e0dd45bd8dab1a16359c27991ce86eb30bc1c58cbe86e727e437b87b310da21ac41b881d06e603048e589fd0b8a1af4294815d184a3eb462a43738dee21cc39a8c6b06e643bc660437396662d9c9f94305a37a05da16ac91d030236d20bbc2d508ae009c037829905aa0f6c182813f0a8615ac146829f0bbe0f64312851d0f5637dc0bb83750cae17cc2fc868706e60e0c8e384092862028c1c382b906f230bc1c5c85509e6322a1bac5b5238e150c204830b0d8e0e2438383e90c8250c415b80dd03623b2c554430b8b6a0a443084305804e0c1416a851d00de009c1ed86f710da20dc00885b5027e150c2b5840907b21eac6fb83750e0e0dcc1f485f32862190415b80dd03623c3c7658569061621fc35f955128722b721bac06f07b21eac0bb8027002216d414c828d053e177c1c486c705221844883868706ea0e0e32682eb1f8e3ce21bac6f718d621dc3f080110c4a1024a1880a3082e0e1c5b383232aed0a462da85fb223e4ca4988864701c20a42185ca9d15562a0c1d2899885ab01bc1468299027e009c1ed83d906ea0df42a1851b2a7610242b582d50022471c892862709ce0c2c15c8379185e25b458485651abd0b562da85f30d9617fc2da917f0ad610242a1953b0a360b5410d89ff0b925014118863505a6261439683912a3a0dee2b2837685ab146c16a862686f30dec528430b9fca37bc2438fe6857335f452a815d18ad0a4632680a2827f01bc1ed813f0c4507fe0ff89aa827f01bc151806f07b20f6c013813f06e60fac2a983d70df109de13e9200827f142c037828d05320a7c1ed80270e3e0f64a1b813f04ee05348de830b08a21b1c36491e30aa615ac888864d0022471c50580110a3e4e342ef86110a8216dc7b38569039a155417687db057239ac835908b216243a47f590e501ea076401f82150216210213bc13f00de0f6c013871f07061c2209fc06f0532142c146802707b60f6491885530ad604fca1b814d237a47cc18586c70d92478c148871f0e12195413b8378870f3eec48e88491f950de6312851f271a177c30885b70cae18cc51a82b902fe182c4eb42b99c2e410c80b839d207d0a46ab5910704ef5134ace413f829a154c9c691c706161b2436391bd1bee47cc09f8e0b074e110c02c9422827f195c0d385410ad21494ab540ada6de28ec01b86b880df01bc09f81470c3a02b42a383e907d6009c13b8e431bee1eac2a785510df2186437683350d9228bc029819b262656dc0bd4277828e147209fc29108a209dc3b8806f004e02b420483e907d61c1c310861d1c8637dc3d593c10572150c3768335027e014c4b8845e866b4d8c1c3413f8a8605dca1886c90b1604fc765930f1da23ccc06e80d91eba0adca4e42b984ee0a44037861d004e1dc431084512782102415c806f0c4202b413b82910c3a390c2a9802707d21dc422893c10f5637dc1f587070df2170c2b48335070e094c93b8a2e866b1b1c364830f26de156c2a042b98bfa4832148c51d04ef146c09d82b90a8605dc3b880ad0a9a1bb4013870707d601bc1c0861d0ad6053c20483e90e0a0de400891c7066a150c13b862727fe0a4474a838a86f31dc415c8543015a15340a7813b06f21bb49fc92da866b4ee4150833501110ae601380ad00de188415c80ad00de1884013838107d6053c09d837908120fa435391c70d6646bc9dc82a10112031c065927705ca154c29a86cb0a6224da359c02700de)))) (q (q (ReplayFast.packedGroup 6 0x4e9409191e50ab215a42169187264a1cac43f8ecb155510b62ac87610812153c04083e10b321604384833f054a481403188a30e5618e4916887087b70d9479c82b30f0a127c31c911923cd0f1685e90c1091239620c3c33f030d086e30a861d04360ee655385651911086e13186f710ee1f84439873504360e441dc92f284371e1c10d8db318c50ee61c890fb09e6323200ec2151b9e00721bdcb1b14d22cbca0789c086e732246508c95196643dc63c4339856609b219ac685074d0c2e62d8b39247a43ba14ec71d0e11098e59c82558aca296a10dc37b043504560f3811484a702940e7424d8da644020a7d36f28c2190a0a1c5b5262101ce89092fe80df158c2b08a5e8053050c2a2806f02861b9c0138073078a0d6c13d83b9005245d4037835b078a09ec739816f029e48fa014c06f028601cc1e2802926a224c461e414380de009c14e824d00e60d6c374827b077245d40a1835b1ce61ba41dc81f1290a1612126c54f00e601bc374835b053a09ec1dc8e7303e21854a348245a5062f2209dce55085a240a037c29d02764a6c0374231818e02220a3cd530ac2360a09dc29d00de0914372835b0276113403786e506b64d4414183bd0d964c4ca96413b853a094c03793f9028e276409d922f04610916126829d00de1bac1ad93f90a8e091409d83730899091614e806f04a60912126c24d053a01bc1ad814704a610fc22b424d804e0a74037835b00520c2c19a813b029e154c12682830a360f6c06680dd01124ddc2ac859711ee4f92126c5c9053a04ec0a7837300de0d6c22686cd04aa125401480270672098c4f5824d1606181c584433987b6188c066808906710dce9fc806f14a608c212ac14f02760a74037825506e6372ca3a845b0a950cd614e806f26a2094c3cd424586b64d44122825506690e7613a827913b9094e14e806f0cf60dcc8ab93510e0e0914129851d073a1b022adc9b71239152e383922b0bba025499e453b933a00e2255c5bb2949113622694748937146c2ee438ba8f6524a014c0290cf601ca1c4cec71e76384c0c08f9e8703272c50140298052095403983c50702372c38383890bba4d441ad92f90b6251d21c4c02904aa01cc1e2851b26a10e06014807306e709541e29351028e09541e28f27046100fe01f849a805300a430c838100e60a741b985430dd654c41ad8bc315662bbc36793c504664d4409d88212a5a1b2a1b9c38100e60a74a98837304a60e2c24a85c907110dce14e8073070254c49a8838b092a0dca1c5c7630de221b442288370ece0e2c2d186290956391c63a934d247512ae979934d19190e2e6898c870aca3a6457f4381871609141298073053a152c2ad853b00521924377839d0a3a0e04255455b86b6009c375943f077a0ee42dd816f22ea48ba2a5c283071514ee1c58253048a00a40a3851d073b117c3d587d70d710e2e039829d26a20d6c1c5814f027650fc9fc927687170e74039829d26a2009c09d838b04634d4409d814f24ee0d6c97c802713b2501413a8231056a0f6e1d590b5076e07cc8e843d984f20eaa1cec29d073a01ca1d5cdc9296a15621d3c9bb012e49dc43d8038873b051c9a84395a4da038a1c5c0d122ea412c0ba83ba805301cc1ad83870dd200a42da86ca8713147422f87ab12e10e1e3778622866b1474365914306690df62718e8c86f319848774373829a172214ec3c500e50756abc89a8815b26e42b1899480e701cc30e8027053a01cc056806f07b6471c0088649239618640ea8dc4853b0dcc03783db198601bc1ed837317ea01cc0378027081202b41be83db06e60fac3df8379053a0f641c38543029a17f464b937d02ba37bc0c28f16870f0f6c926861911bd0df6037837307b60a421bcc37300de0f641ed89f486e701cc056802700221924a61829d00de0f6430c837306f227846268a95246e45821bcc9f70d062aaa1b9c02700de0f6c1ec8073015a0a740088649298618641b989d1150607e4792437386e60de498f81f915464584436883715363a642b543798d062a821b9c9990aca279a14ec02700de0f6c634802700de01cc05680110c9218646308c6303ab00ac228935706fa1472056c02700de0f6c05680111946009c03783db015a004484b40ad804e075403783db053a328c14e8ca5004e01cc056829d18be0b0434a887f0816453c43b87e1082e0bd45f5891712360eaa14ec06f07b6425c05680732a6e0acc1f4806f004e0f641a08ffb053a163c7aa931f040a27da14ed42110fe15a45578ffd291a4b92056c027015a07560ea8ca52806317a0ead56b0ac20dda056c06f07b602b484b8ca2815b01bc1ed802706f2411c37a886d106e0dcc039864907b215ac056838703aa0e2414e8d4b1d32362a14ec06f07b6411c37a886d106e0fac1ec887f0ad2053414e938d28f10e262b0944913cd075637a886d106e009c0ea85611d3233ba0eac02703aa33621c3cbed17824cd466a8c9a86f31864039437380de0f6c013807307b218646c28395208e15ac1b986f310da20dc92a8e9906eb2a6c62d876d13cd0dce4b391cb17da4c7ca0d428d8d420a341028af286bb517446343179d0e19aca78888286174dbc2ab93550a764e42146ca070d422af211ac6a91f02122c8bb407380de0f6c0138235002232fc0398317004e01bc1ed8235002227ac039802700de) (q (ReplayFast.packedGroup 6 0xa94a3285470ec61bc4435910310e61ffc436826d06e5082e05e86ef00160e44105870327f20f8c2ee85b10a3a3d7c0a58139105d0f8e1f184468a4f09d47f9444788ba116c98c85cf287e154a1f1c3e70282074c930829c841710fc10580bc857b0f4c41740bd8102002c05e865307ca0bac90282e312b60f8a05ed2310052020400584470a8610fc097851d286211449fc861d01921d8c37888730ffe149c2ab8f390ad216042bf8597006610ac13182bd07e2100c6cf887f01c61a2c0838075051e124c05e89a10bce36842798d5a8a4f00a42238081025e147438e90211eba1672239c71d271d111e040861d0a9e151c3b186f110e621ac41f8735220614f45778ac117863ca432d87a51a763a0c6a14441832a111a21fc3cb00150f8e1e582a487230f2c108429d87960a945ac819a8103002c2d7819308b63c9c22e9319287e020432586ef0b5a18741e5829d07c6518c1ce83910b0a0d1c21281ad260636e485a43e38b5e116c793845d263250fc6d282b3007204e40d6926b0aa50e46377800b0c963c9c0c985af0102117422d93190b5a187414e83cb287e0e7415292611b72154a14ec3cb0d9650fc1c8833d05120a740b6855287230f2c1c889d3240a0a941d9842a87230f2c1ce82a5053a032c89c8062853b161498981b1076e00cc20189dc844f2c145868acf15d22b74279846b1c410206005864b0c2a1874793871d0e1244bca6a85af073a089ca44841f068e378c98985590102160407142278b5e064c22e8f270016116c98c86cb0d9a1bc443987ff0c96185430e839d079650fc976845100520a94a90842b07e2100c4ee80331e7206c424f855901c615a4043887f02a2228c5828b0d159e2ba49e68adc8017089cab78227053a002c30e80110e3a0f9c5f98bf110622fda14ec2272ade002c377819308ba116c2d78f27053a0fb419c80390c2a51cc1f1429d844e1874005864b29aa2fcc30a86f710ee1f844398735163e2fdc1c88be284db2114760956b0c5a110421f42278016089c13680110c9e0a742398561190e55ac7cc8ec088e71b5437988730e6a0a746528ec108e6327a22bc8730e6a1ffc2c3854b0ac22cf451e8c70844f09b4113861d0326114422b86150a4e1b54379886d0f8a21cc3ff886b0a56151c1b942278016089c1368615053a149e36a86f32ad621cc39a8ec1087e15847698f9b190910fe640860919390a76aab8ca084db10fc005861d07da194c14e801104da115c15881932922465419c86d50de221b43e280290dde451c093861507da553c3b481d31d2206b405386ed0f2200e221fc00b0a4e004436a86f110e620fc43687c50b8616dc00580110e3a150c1f3861d00522e644188bd3087e05242ffc61517c1170e00580110f8a18740148b9b0b6f3d042add4630a3a52e498180cd2ac1149e36a86f110da1f14325800b29aa149c435861d0a9e150c2ad852a8b1f34146708cd1279a33aa2adc19308a21b5437888730ffe18542a5855b196e323464c93cd18f9156e43b87e110d6440c43987350d6a0e445a0454b98b6316462e93cd18c514ae3e6835318ce330429589f28a4f002c32594d50c3a115e0148b9b00521b54378886b220618545cf8b970d6a2e2a226c5270313062428e443f977210b64188bbc844f192c11342c382020baa12dcbbd09e62f2a097c60f28e9002e097800b29a248c2005c61d04b614f412d800b00523ca4161914f23f21bc2161c8730e6a0b0c56b8a9f15ba25f432d858c858721ac881886d108a1f143778a7917862a2c0f68aef0ac6393431682c316a9096e014825b085a2f1c6108ad90faa153c511442da55a096e30a825a87b72e6456b8c1f281e288212dc0290016150c95988730e6a096c1ed84510a3a049c216868b09621a62216d04700523eb421685650f3d10b65cc83931aa1096e2a192b310d6440c439873510da21143e2842d04b61a2c6058bb30d3639349798a5d058618b2216c42d15ad096e959886b220621cc39a886d108a1f1412d8d5b183a2d5c5e2911d1ec618b212dc659201e096c34d8bbf16a6305c1618e0e885b2e6460f940f0a9e28821edd2b310e61cd43ff886d108a411c1eac56507aa344c0af8ac687ab3eb4279879f091a2bfc2358ae2801748c42a1861d0c2a002c37786ed0c9616bc365831301ba028c4df4313a61e1612005c6ef025e064c30e86150dda192c2d7830f093e1254365871d0e1211740bb92ed0626541c87c93ef23d6028c2a789a7290e0334176890500c64e94091850f047e1e042ac856918521bc443987350ffe21b4407812f001655dc29283db154d002e1ea83db085a002c56e866115a910b69798661158d002e228841309e61a7c24684b9099a002c3ad901887b752fc6fc88cd11963bcc10a85e7099a19f21eac5250d324bcc2798add1a7e224c6ad43138c2a30a4377812f03261874376864b0b5e0c3c24f86cb0e3a1c240bb92ed0cae250c78f86390d22446406e82ed06264b44987890500c608fc28d87810ab215a429289ad0de221cc39a812f08264bcca8e95770d3213f47d684ed1d3e459c2ad8adc8437212c96b418785e6105433f412f84360f6c91a86ef005200440c9864b0b5e3c9c4bb845b11ca0f54159854700720f84097818687b700440c985af04361bbc01484090c963c9c30e861502ee1bb436583db0066) (ReplayFast.packedGroup 6 0x1bc1858ab3208e1bc4436883706260b32185c6570692102c1f892d080df0c1409b8ab3060a2f0c182904700520c2c03743058a9e411c378886d0f8a0af432b8029026e1bbc1af83050a4a15a419c435fa08e1bc4436883700520d7c1bcc379191e0b321bccbcb17c23a645de43739bee0d921afc2bd0cae14942b486ef06731c6c2a185590aae1bb4a2186cb0d4a048c2954313a08e1bc4436802906250b365b982cd16a10c4e6478a7880df1bc4037886d153e26e458b91e916510af615e9230859b3a645ae42bd8a9e0af416681f527f90b361668029268a192409b826c859b04dc166430b9efa29e2182ca4115fa2f74a078c44857b0d2438d8029026e0af4968830b060a10c2185c0dd208e1bbc2a184310dda1c1cab180a304da1bc4320886d0b3e20dc3e2830b024e55cc2e284550b8e2ce411d8b8e8617147422885c50ecd0c16383916b0d6d0af609b82bd246200a416687bf04d90b361a4871b0e0e1adc2cb8559288a3c3a15ec34925a109dea058e29060909b6097827704d90abe8ec8ddc84e70f9ca7e8b42849b504ca5e41af991e159454041778e1609320afca570aca2c520a9cfcd28a904de30a800a826723dc09b409ba7f24d02040c7d70aad002e04d813301021bbc30e871f1f4600a40af813302a6026c377800b0102154c434861d27f2208c99e86f710d6440c439873510da21143e2943f05160d4428e812706da2f545d38b9f059a0de20a9c6ef010204cc04d861d0e3e3e8c9fc809b0266057c0058141295e21a4411834300724c640d5815301c20aec293415f80161bbc099861d013602040a487630de6064c38f8fa308a2115c37988730ffe0dca04dc0810c3a002c0bb81330a9e057c32983ed04e611342a187630de621ac881886d108a203c95f845d08b64c6422880c910d252443ce803904ea3fcc15382af26920af414f82eb0136029407182d30b32139424a830b062618b40d78cb68627321c2418c7686171d8c379886d108a330465c8e47196509ce017809304b1057e0bb861d0102150c3b186f310d6440c439873510da2114139830b059a32f40af8312859b0b342f7842118e90b366328c77147a2d0a139c7630de621ac881886d108a330465c85ef196508fe07687d0847304f4a26417783263c9c099845d08b605dc7d1833900721664a4642278afe127c2ab4177826616bc30e81930c9605dc019813913ba06b40669303039505de0c9800b010218740a487630de621cc39a87ff08a205dc2c7882718fa326464693cd1981087e0c08fa682ef00a4040800b026616bc30e819308a205243b1864b073a3c9c22d845d26320d7c153854f00720ad428d879d02ea0eac85a829f05461bcc435881d220621cc39a87ff10da1ed40bb838d043e139c23c8227047215a42ce905d01360b3459b84f3167108e62928d890d2e0e244f74227847e084c6448c95196631e45a28b9b125227cc25a84f509d211ac1c482cf063608e411385690ae6155c3ae827322e209ac84a870b2111089e23591590a5a145c0ab421f843e1a7c837854b06462d0210fcc95196643c463c41ed977e159453b41499e4e064c1e6828a82670524040843f0c3a1bdc4398735107e087c0998ac10a7a2bbc3d2925482671bbc37b886b220621cc39a851f158214f45578aef178607b41c89255094e40046c4865d064e0fec4ae8132843f052421f861d0dee21cc39a8ac1178614f42108aee8293187437b8873107e10fc2a18227043e35946b08d3f1ab6052468c421f844e002c2a18763010210fc30e86f710da2114435910310e61cd441f838d043e3214a63952e843f336c4af8d571a7a344c6ae8f9b08d636cc6c486611d5e13f427688e90be2237410f83be844f150c3b1843f0c3a1bdc436884510e61cd41ea8f830aca089c5828dff16190f562a18763087e187437b886d108a21cc39a883f0ffe159422383d5096241bc34c865b15fd111e5838acb15ca39f4580443f88e62f0c239800b0b5e3c9c0c9845b08ba4c64a1f87630c3a1bcc435910308a214f421f84471a1a343c8868d10888f16bca1f86f310d6440c21f844719024434642443f8de621cc3ff85610aca161c21f93cd15d911ce00585af1e4e064c22d845d263250fc3b1861d08a211cc11385651919163e2c78d0888e7002c2d78f270326116c22e9319287e1d8c30e84510052153c23993ec8b0f159454c447388e61bcc439883f0b0e3224642846b11d22e3c54d89e70d7e536a2c3c4730de621cc3ff85870aca2a8a2c3d3cd255911e62a58c6688e73254637844798fe10fe279856520de2b821bccb15178e0de45e24313904e341215ec95b238a0afc01990b48517117422d882e817b0c4c3654081817a0cf4377828b087e02f4040800b068e0cdc4348823231636e42a9882327f20af20a9c547028252bc0a9443f851602f4005940b07960d1c19b8605080a38a407143e387ce517a145c08107c602f418c86ef03da020423c802904da02f4145841f08e50a2e040800b087e1c7405e828b0eae4c4c223452ba96606c223cc081017a153c18c86ef07c607b20a9c58902a5111e14483b6851710bc38385dd05120a2a1f1c34901790e4629e8aef12f22f0a136c12f0a3902f630a80bc841700e423c8540817b020400580bd07ce1874105865305c60bac153809712b6113422883cb0422))) (q (ReplayFast.packedGroup 6 0x51a21bec2e312b60a921bdc43b0acd0dd61be863e861b00a405942d9a91a0c12139c71b1d49098e3f492bc84ab0cf4096c3e707ba10d2059c0b3191a158412a8ca50167104c13982c104c604b405982d90ac2321c139864d025a1bbc8a7886d10e61cd416c82630ac21f142e0956306ea13e434c865717ce321498d8f2f228e08cc09389d31f8e1472096c12d05b1098e1318c890ac20b6612a8c8104c609541398ca105b2327c8a788730e6a21b440788370d9e104c0ab81b30b821934ab18455287213cca0f93c30b3e1e2c32b8669242e3a7431f42d9a29e21cc39a886d108a1b3ca9340b3a29e21ac88188730e6a21b442286cf223a4f1499b88c3046e19b405987ac84e70954139812d250e158459c427397264a1c59e425584e60cf48dc936904c61704ab1815707ce4dd4108818d07e20b042c58413036622fc136856903ea21fc20880cd05da0c34287854313f21bc41e9886d106e095411982e105b20d0c2ae875708921cb409d82350f760ca40ec86ac85b3070c28e8451287a32f20c6c18d05b20732139c2630b8209cc32a94d502ad09ce0ab940b0e3a098c1398347066e0f8c1bd822701c50dee0f792fa84e7055ca05826326ea09b40fa8411019a0c3418a83e30aaa156c05781ad0c8e052c2de803884db22fc38e94e925f6216a131c6ab04c609b45eb9287169109b62e0815704c6558c8a7886d106e056c7be8273269a2ce2131c1570e363a94131854313f20dea131c90f02ad095641b87c51e7e31447268b9883db168485c41578b8200a40bb8a7902ae07b45d18b8114ea153c5e5826d1ba907b653c815717021b5403782332786442c22885a3173201bc9b48ee70a3a153c0f641f98a3a016c0f6d29702a1062e6fb953482af15940ab817787ea01ba0abca8100de08cc8a7886d106e173422a8db114e501be037817680f309ec2df406f805248c40f68c8d03da01bc12a8c8680df153c03781ed1536316c131914f10ee1f8443a873710e61cd443688370d9e2e3c6d8891313ce08f411b81f902563c948ae83f90d7e01e42e28c89227e150c63f8c6d03161d64229848b02ae199c34c40799226453c43a873710da20dc3df923518fe31b430c818b0eb2114c03c8c8502ae19cc85c426384c63df45c741ed805207b42b28aab24622a9412ac5490a9e04ba0f6c2550aca158432681ed15562a7c8a788730e6a0f1c0158aa30dd209ec2a186191532050c1d28aa6878f115454c4255877e4a1c12a43bf8aca29c21d2c657283d07b691881ed078e0efc2ef83d5191a01bc8a7886b10ee440c3e687e119122f9c62d891307490f561e38029171d0f1e01483c70d9e1b54a8e43c78aca29c409b86f310da20dc1ea85c50d7e45745558db1047a162c09b95630de621ac3e6856500de0f1c55384f30f162a5c90983f7064e376498f43c78aca2a0a1d2ce0f06a63fc4909927d07ee22bc89d866703ce350498f4375a29e21cc39a883f0b4200ac7cd848511d109b60fc89c883db07b464681372ac6186422a802b0aca2c120f6c54f00de07b41bb837483db453c4368837026e159430c95631d322a8a037d2310a9e01bc0bbc1370ecd057e1e5827b1d364e64abe406f82ee01bc09b86ef03da05dc0af83bf04da4a1c5ae856514d909b6037951704f61ba409b854302ee0f2c377826d13b216d4113847b074a1ecc1528569068e143ca7443bf826e0e1a0d7c6612171057e09b806f2a2e150c0bb83cb0dde057c374827b27f209b44ec85b5044e11ec1d28611054a0d1c0d78684874b1ba49fc826d13b23d5c2fb934100da0af6029851c82bf150c05883cb20a221b44398837057a1cd40af831914fa0efc86a8bc683db0f2c38e83e5067a38943e781ed1e360a920f6c33d240a02244e982e1004651aa0bbc54f026e1d9c0f6806f2a2e150c30c81770ec60e9415e9346874b3df413141ed80de545c1e583490a8605dc30c80b1074a057e8a7886d106e057c0f68a7d005639fc228851d0c1e11fc1df8bb308d63be416490a6877f159474c8a72874b2f4c369837b8de2186415e886c82ef0f2c1a2406f8a9e04dc3b3806f026e0dec0bb83a507ca4da41bd85432ac627e4379886d0f8a1c741df951d228e049c28e84511d6e14621dfc6f3077e21b43e2802910620f6a1dfc6f310d620743e688730e6a21b441b8565084250e47d683c715222b8c35e86bf10ca057421f43a5826e4a1c2a189f9077e1bcc436886b106e1f1440e8447074a558a223c9b5164a503c52f43a58aca50e47d6899514b2298435e86bf02ba0e9421fc70b0a510efe5998a6d0faa27120bbc13700de0dec014841302ee0b049b48b99127623ac3788eb72ac621cc43584550e6a440c477866d179505de09b806f06f600a42a181ed02be04dcab18177171d06be28783be82ef24ec379886d106e15940d78fad2872265c53786bd0d7e0e940ae817686f700a41bd9369087e4c24378886d106e1f14223943d07aa288c610940f15b1111e5258b07281e313a21fc0292ab90dee984955d268e1f14647837a87ab1154ab143d38112018ca25406f8d56186403743c980620f4a189c54706250b3632582cc877f1c74a594391827236fa08bc067022d0de6014928e86bf0c047da433981ee1e62189c55129b90c2e38183c8860b507497242cd81c2256215ec83706f101be18282bd026e) (q (ReplayFast.packedGroup 6 0x192c1b094cb0b5e0ad4274849e872b0d9c1ca44e9928613a2201c3cb0c3a185432585af13ba100ca44842a89eb00a479381071e4e14ea23ad2c708ea433c2f3907c806300a42a780310a86041a018c54f0052007c016803128163c9c0a894a4817302e4271859c89cb0c0426792210e1619e226bc1f5262912761a983f7238111e620f8e0e88c7094409b441f846604da202c6e907df09ec0a14231803e08c212ec6f3229e1b44694424984ba092401c43bb8d8a1b24a6683ba87b30bc473b43ab8f4639da1aecdb122110d3e0f8928286633e2c28e432f861a004217bc61d1dce0ba6110802904c10b3695b82cd27910a561ee8f2c852308ec96c40eb81d63a5a13bc4bd094a468213ac0f924c64592122c76b0fda148c265941511f5071e020807d1c0e03bc81141a59aaa306c1fb8cd6830327ec513416585620ba20b0c0cd25a504fe7a28e1f03023eaa06dc48108fe033c3aa40b18a2e11fa028c5530c36014408380b10aa60f4c06592a109c902c608380510aa602c437283a50c420e3406d813f0a3605840a58139007251a449e847908ae12741db850b01920eac98088f70662156434590ab0386421c73290d71fc611dc0b28efe827f1b941d2851d027e0fb49d183b729ea495c9ec915323da155c9b082a4827f1884295813e81b7041c02880db0aa5058637283a50c42113409fc2a5069e47b427240db8dca11e41db83bd23be454c2ac40b18902038406f840d09c9014650d80b1020e09e413d8553051e0a2414180db027e0fb40d9850b0dca09d40a58139007211e42a583d9075601441ba81c301921d5c47b868b1cca42b4862903d08ee433c020930c827f0fb428593a30dfa4b0c2a580c9292e04fc1c0868b21bd036e1418289051e142c13d81610c1e11fc06d41618a9611e409f8ac082bf061481d413f8a16370c1c68f87292e0e0473090a920ce3f7c08581d902c1036e7a58a0e817b135c34840b184f6188c1418289051e09e413a8107056e142c05880bd0caa03242a580db0a3623dc37e8b4f0d161c240e48d9e81b7152c064851d0dfa1d5c38481c70396036ca429496817b09e413a82b704f604fc22b83d90f560e74383851b03a64c0c00c9568816309ec311810707de02c432a8dda8163142c13c8275056e09ec31186e505060a24147813f08f202f405880df0d22036c51c949681b7142c1c080db21521cbc77e4107810a1874083808529a2057c30a800b0ec60f2c1198257052a17442eb85d90422548428e853d024e23f437883f110da1f141b88b99131a2e7a083c1070109057e1e58085020e09dc1488084820f187c2a940d9a50e2f5a057c06f1b09021606c82a101b2057c1e580af0dd20e9427e871d1e5a450430c827b080a041c73983cb04220f4c1b18085263205444b841078e3a0f2c10894651e5a1ba41d2827b071a52140ba928324b2228c01081090b6a098428e855d08a2125408389a11dde401c91187a10efe0692083ca6914c629b49b68a6681b3057c1e580af0dd20e9427e871d1e5a450430c827b080a100c06c8347083e0d9c28c810729ea09144d2859c848b138c932410782be101412240d987961c7479686e9074a09ec21a8211054a098444c802100b605d4a7b949711462662057c15f09fa02bc08382a1020e51942c783cb0e3a3cb4202840309ea08443118463019e03941ae88c70206120406c829b048a0bdc8a089572b290bde1e5821129ea1a54209838d2562155403789ad168e26847778fc900d2488c17b90070f46077c3de91ad065e42a425f90a6848b09140ba4107880a100c1e585870e3a3cb4083458f851e0a241e5871d1e5a1014201810789ea084431184630a1202c4083415f89fa1c741e580af08560d242c786e904f6057c74d93990b3a3dbc0ba45a3a0fe132c842458f879610ac2c3c3490c4513f62a980af8a9a0f2c38b858709fa443c0578f2d0c421952057c3cb0dca0e9430d864d228204fc05744fd8dca186c2c3840509fa101437280bc8b0f0f2c2c38479076d161e1e58289085516169a491ed05cd15ce71390051c4e4dfc79842bf8ca616cc12485dc8293151c3298251282e09e413a8da504a2052415f4567a4860b82283cd1f08d635fa231c0e30a0e118c06c40db81b626ca2adc29b0bb9152e9c895450aad0a4630f82908a7b054494180330a79152632594d48a7b0e748ff89dc8a771bac32585af02920f3418784a12991062685b81888a5b2ea410289cc87b311e41dd83d929e914ae3728545074a14a613095351d75127e24f9458888f1ba422343758c9a12841ba82d88a4f168c32d952a8a3316d434280e31292184228bc60f200513f63e38584817b02f42c293770362008425540af87ce0e9405784570296513227ac7030e0e10d2274c3750aad05a61b0816889cb4ea481742bd82960af2057c2d928c64e442c484e308ae0384057845e894f0d8413a912127de46c2241cfc11b2109de38e82111d420cdc13b4479a90a56dc2c244578a3a052c09c92770a750b461b1811908ad090e70b8edb203a40fc1689044828b28146c888ff1a6104d609a814522fa490c98c927e82d3090c93f412582d20492239cfc31b29115e13d8e72815f0adc057444d80b60982223ce73023251a221fc6cf1c690fd63f2922687b70acc16c43d58282553a1e3c09724910e96019836104ea) (ReplayFast.packedGroup 6 0x41fc3a1878f0e7a1dac03f8225210e040c7198065203603fc774810520ea039406580eb098a168c840822f0a3e14cc7dc842709771554804422fa2f6155483d9009082a4baa075c73d0fda1d0404586bb01d641ec839822f0a3e45ec84282451f72063c941422f88de544c21b8467210101fe0818e3300ca03fc774803b0116406c08290750196031c0be8e3f030a0e547a892830232147c29b853320fe168c84281dd097601fc39e87410fda1aec07592c708de41ec839907d086e4ae4117805d007112ee0818e33203638fc065817d030a3d4494185370883146ca154225820638cc07f8ee90076406c072822509be421425d942b088201f4264c17d1c7e061429994fb1ea1110625d907f099a137c842810520ea0bd40818e3300ca03fc774808b2036039439e84411066075c80444bb89be4214112907d020a41d417a81031c66019407f8ee90076406c29784bb223e420426484ad201a402422092d689bf0894082907505ea195c0818e3300ca03fc774803b0116406c07280cb099e077447091ab0e8211d4a1592090977040c06780cb02fa157c71f44759c66406c7ba817d1c7e06147a892830a3e14dc23a907e88831cfc3a5873d044a41f4082907505ea040c719806501fe3ba401d808b2036039422086bb106641ec0ec8fb9023e12ec25683da8977027c0d993d4888313241edc555210108961ed907f099a041483a82f5020638cc03280ff1dd200ec045901b01ca032c220822511c21d04904807b02fa38fc24fd2831ea1089680d80ff020a040c0ee81db03ae0764842907b20123ee49ca89532572063c98994a92a9e08941524441a03611040ee81d9210a14cc7dc444187b641fc266810520ea040c719806501fe3ba480d88e10e8201ec217c51b1ea1100e2f48f5087b7041483a82f5020638cc07f8ee90076022c80d80e50a2a217429b90851c7e133c0ee9208873b38cc84189830916445483e4395a03638cc71f818505ca3d4217dc65b0b1a3ef215ac64d07da0bac94280a707b50a7698c91d485270a04940428987963cb2143c1930c2a0322134cb7f1779090e0dd810d011a01ac26682f50e4d05b621d84ad10f220ec04f414981be14341328f6e827b008c2ca40b5811e4b52041c33d01060f9c2204083827a0f741a48347010602d447b833d260636e2041c3dd068e0d2404180b589aa02d43028510816b502c9674083816a020c1ee82a11c2902d604183dd016a0a8472e813da816052209ac68912a102d605a8083026a0f740be81b3068e0cdc1a4841302da07947df813d0fe61fd43c79171048645b40ed82a11cb107961508e650bce0a24719413d83ea0d2419b834707ba04d405a816d087a020c0be81b308263efc3f987f50f1e45c40f2824322da0764150813d1bd9090e73090df050e0a4c841946d20cd07960be838d03ca45b473090df050e3a4c84141e5871a02fc0ec826f054237b41d88e3282db05b40efd2cd012625420b6d38509c60f9c217868f0e064b2434292cb03de4fdc43393d682930f7419e834709be05b41b3413d8a66079205ac083026a0f7472f4083826a0f740be81b3068e0cdc2098075053a04f40a480830e861e3c0ef820703b6075c05a9011217e025497392cd09be436c29990d10b5607941d89080816b05f41ee829d0292020c3a1878f082606cc0ef80b5040e076c39e87e3230a04f419e82430ac24542121c58b00ea0f7429981e5071a162426f90bd07620ed48f5907f2446426a0efc3dd026a40dc0be83dd053a0524041873f0e9606cc0ef93b5048609a4271836701263b62134c3dd2079090e0d9817d07ba0a740a480830e7e1d2c0ef93b5048640d476c84df01260d9a121c3dd0b560a2480d41e5a58a562a0efc3dd207104f603a83dd067a0d1c0cd813d03be03bc07380f323163b820efc3dd00ea066c14e813502fa06cc1a380830e7e1d2c0f2824303be02540e18367259a0e5426f903704d24ed481c42699dba16ac1448ed483bf090c0f2817d01061cfc3a5873d026a06cc19e833704d237744a8839d05f6077c15a42fba00a4ed475f41df872a01940ef932b05f6543c81493b51dad0e761ee903684d30f7403a819b027a0cf41a3918a848705f404187430f1e0f740d98413040e3ac40eb8f9502fa020c3a1878f0366104c75881e50e7e1d2c1ee807503360a7409a8347012a070c1b392cd09be3f741218ebd1d7216ac1448eac848700ec04f84a91fbd07960be80830e861e3c39f874b07ba01d40cd829d026a06cc1a3833708264cec26f84e304d21e040e181e51d62076c75a8fe9276a3faa0f2c24303ca3ea415acfab276a3aa2121c0750512090a134c3dd066e0a741a3933b09c6137c25d817d01061d0c3c7873f0e961cf43f187ed00ea066c03281350366104c10382b503860e541349041207e410c76d932b087a3efc254866f09310e5682a8ee300764ecc82b426980ca0c04134932b1dbd0ad61ee834700ea066c09e833d28b50a7603a83dd067a0d1c0b6c1ef03e6509ca2d414981de03cc81c413587ce0cf41a3809909b60d9c0f7945e8167314c0598c42824b00a47938135024a041a09ac16d07960522092c16d11e625ac02c81691e4e55941b1803502da25ac19e82511e4e04d40929205053905b627a864b0b5e3c9c1e5861d0c2a0e74201816d048e0d84a6582b5072a))))) (q (q (q (ReplayFast.packedGroup 6 0x40483a82ef20e6030c40a88070e960884840843d0952125a110c07f210608fc456905904420a5a11fc4b308ce111483e40c3843601fc84180e509fe14142548695018642020d3c07f2106130410d80e5017e205c25a84fe817f01d410d807f2106032c8d587411eea05f471f81851ea24a0c28f9145007f146c83e4013a10e004c83a81011c66406c035821b00fe420c065803f034e220440b88130e8202fc4128f750cea0c0c0be8e3f030a147c24f41a7802641d480d81dd020238cc03f90830982199433480bf105215da05fc21b019646ac3a08af122f23dd428f8fb902fa061424f403f9c66406c0ee808b00fe420c260821b01ca032c03891ad0e7a46ac7ba81851ea2146c23a4013811601ac03f908304360bd434b83392035000e006907f00d6421410d807f210603f483a901b000642040488013210e0bd434b83388027420407d8e3300fe420c842821b007e004c83e403f8982010449c4013a102024480d81dd01fa41d407d8e3300d601fc841821b007e41cc177873100260ce201fc059210203ec719807f210602fc01f82d70bb20ba201fce33007e416205fc07f2106130410d80e50e7a1d1c3f6881b244a1414009c5df0d2a18e2001d01b03ba03f483a806b00fe420c260821b01ca000c28289070d2a421c061907305de3a5c00991ab017d030e23387750bf25152009c0fd20ea01ac07280cf002610e48fb907d2376016425740bf843601fc84180fd20ea241c84384c101ca141434a80fb1c66213c2ef86388007406c07d8e3300d601fc84184c10436039440b8813235602fc038800305ba004c0be8e3f201211bc28f9484817f03f483a80cf05ea0bbc84390730c76128c01b8296801b42141ce800d2102112405f8ee901fa030a05fd085073a00348408449017e38cc08080c3a0ea0bd417780c3210d02fe05f821b01ca406c0d38f51030a06f49578f74834f02fc03f90830982086c07280cf034e1cf43a38825103608fa0d3c0750436032c1388f74801b01fc84184c10436032c0068817102a1d04403874b034e41d407e81011dd2406c71984a90bd23dd47a8827182fa38fc29b9282834f01fc84182f505de421c83981a71dd212a4456905904420e3c83e805f04e2100c80d4271819e031c221803908fa44b430193a4834f03ec719908700fe420c0d3827120f9003610d807f2106039427f84a9094a3ba483e80fd20ea0bd4006439d80fe420c84284c100023ba407d80fd20ea0e747198065203601fc84184c104360394409800305ba05f471f90090a6e5212001c065102e204c3a08071000601f21cec21b00fe420c0728505120e1a5484385fb0c71000603f9083210a130410d80e5019e022c0008fb900ce079c419875f102620b411fc4ff096641f42ba851f26510006000901a801b069c8434001811601fc84190850982086c066839d0a3e12ec3f1807100ca00040068e33020241d488f9081095208fc24c82c105920b143129059267241ca25dc21b00fe420c07280cf102613fc259932920f90e7684281dd011601fc84184c101ca43b410d853712950d7e0338fb8845f03ac840421b897601fc84180cf0436069c29c85fb20fa14dc297839d26de3ee4842810101f6420477d88d500ce41d4774901b045e1d243f18071229a0bbc312926720e5086e25d807f21060394067908709d2421427a907d222a110c99485df0bea147c29b8fb900ce079c10d835f20ea03f4774901b1c7e164421781bd2302539a1afc067210a421c03f908301ca032c06680c706321a5c2618ee900b24c6480d8411085641ec4a3835e898701fc84190870d2e0bd484281e700ce130c072808b28ae0d7c415907b0cee18947c6857d20e5086e03f90830986039408080fb20ea3ba480d82f5011646cc10d44f589d2421403f9083098603942458e33020203ec83a8ee920361a5c259822f0b2249ba274c07f2106130c25d80e5019e032c42e8dfb0a5e41f4840847b0916024425280351c66040407d946f203641d47748fb9045e0bd403381d9236512ee03f908301ca260c83f810101f601ac25f848520ea3ba480d907d0116086c3a4874b008a421c17a91f700e2075c0ec9085044b40247dc819112a50116080907500d601fc84184bf203603ec774821b0e921f8c8e68053097601148a89080808b040483a901b01f63ba404586bb20f6137c83980450449137e31d8f8d0be65172022c045011601fc84182ef201a01c4266d0090aaa421225dc07f2106033c2549081095f111423384a308be41cc31285d92736416210dc053045e12a48408445043610ba117c8ad044b0a6c82c421b88be035c2ec90588187119c839407f81fe040c7748e3300fe4b5c03f8225210e040c80d80ff1dd2039406780cd0e7a1f8c061822f099a3d4410d90850882146c83e86a50bf60dfc9b7868d086e420431284ad098e126210dc5970d4a142a075c1b70975030e03f8225210e406c07f8ee901ca08bc2668f5101d6086c84080c30e46421210dc0e501fe3ba480d8225210e01fc11784cd1ea2539407540c3a0360894843822f01ca03fc77481031c6601fc2668f510e861e3c39e80650196030c10d8207036606dc9bb90088437041483a807f020638cc07f8ee9063612bc10d44cd8e861e3c39f874b037a4aac2f4422f83ba076c0ec908520f63ee4299917a81d7) (ReplayFast.packedGroup 6 0x114774807f2106001484284c10006086c07280cb0b220774000907b00e23ee4043907d014615d4414876f29ce10ba051c005210a033c28f8523265241fa043c4b3240e2302000c005210a077403f90830b220114774800301ca032c0008209073605f420a9075020238cc71f812102ea14dc0d3907e8003001484281dd00fe420c2c8808b0982086c07287890f26209440d8577110213fc38586950952421c9ce90810c760be4000883300d641fa022c07f2106001484284c10006086c07280cb01f603f47199075203601942c8804500e241ec20a839b04e21e22038c12103ba214c1d7851f02e615d40be882d0f260822022c07f21060014842901b0b2203ec0728fb91c7e33dc3c6874103310016001821b00fe420c002901b017e01c483e81131c6608fc0e380410e7a1cfc3be874b008a402404388c12392028c774408781d63ba480d8045201206d47a8805500060474038907d022608fc110821b00fe38cc0e3873d0fc6021c84180c7071e4204224932d232e0542022c07120fa086c03f8113047e38cc0e3873d0fc6420c2aa804481d701c483e821b00fe044c11f8e33038e1cf43f1901b210603ac0224113810e406c00180cb01f63ba408981b7261e4022089c07120fa01fc84180fb1dd2021c0018005203602fc46087490efa044c42991df1f724ec480441138202021c10d817a810f01c483e901b043601fc84181b3010e040407d90751dd212cc46087531036458c843813520f610ac20a8cc4810f021c80481b300e241f40018005203602fc10d807f210638cc11f81c7008222ec39e91c91dd21df4051c0fd20ea105483d88530342044c7dc4087836601c483e8003000a406c05f86c7043601fc84180e5019a021c719823f00ca071c45d87411dd203f40529075014615548399081097a3a5a043c1b300e241f40018005203602fc36486c7043601fc84180e50196040407d90751dd2011c25988c1045e1d3c3a887530f1e1f0440d9163210e04d483d841505e60834103832d02fa13bc92c835f236901c60018005203602fc10d807f210603940388e33020203ec83a8ee90116217483f806b097e048c043851b1ea2010c117809d0e9209c4419907b05ea25448434087a03601c471980fb1dd2048c08080050006086c0bd88531f72085c043899a82f741d480d907b085648ca091c1bd085d02fe0ed81d920f6214c7dc4071a03605ec7dc81d900ea08fc032800300fe420c072885d20fe12fc05f80fd20ea01c43a08e9720e608b41218091011a420480481230031090e00180752036217483f80bf01fa41d4032817b1f72076403f9083097e039411f80710e823a5c839822d0196090c83d81b9210e3e34aca812328a20a12121c0752036217483f80bf01fa41d403f9083097e08fc03286bb0e7a06620bdc075047e019480d80050006086c03f908301ca032c429812102f641ec1b082431ea200f442e807d20fe1cf425f80bf01fa006483a908101221aea121c003000a04840c7957c847f001400186c90d8e032c0be92591c7d08be00186c7019a0b04162822e808b0e3c8404005847e0014297907e800b011483e80fb1dd2011c03f90830966147c8a287ef100e1d2c002423f8a3e011483e807f210638cc297907f0082197a022c07f2106011425f885d20fd08be0519072833338cc038c21b241d011628f807f210614bc2998fb9008a38cc038901a808b085c83f821b01ca040483a901b03b2066417a8044842f406c0bf842e80e314bc174907e800b03ec774822f2035000e001807120fe0b7477482ef042e41f403f9083096610e410d823f2012155484092410a3e001211fc07f210612cc80d821b01ca06dc3f5421785de406c080907505ba3ba4045807f210601c483f84bf00d6000c0728217095242042aa90090a36075c7a8819f04861e0c84380c5047e4eea10bc2ef020241d416e8ee900fe420c038907f0436085c82c88ad0ea6206c8b18045808a421a10bc2ef05ba3ba4038907f0006085c002d01b00fe420c25f821b01ca461c2c584ff102a1dfc403874b045e45442f4800521023d442aa80eb032a53ec80488610341085e02985312452085c36543398a3e4512177c00305ba01c483f901b017f3ba4719807f210612fc10d80e5017e030c3c6881705de13fc7e984a906070f6c80442ef80fe164c841422f81ca027c8a8822e85bb000c10d80fb1c66406c061920f00fe420c001807120fe03ec719901b05d203f483a84bf04360394067873d0e8a1d1c3e0881b05ba14142c5887d260241ea174c51f0a66222c7dc42dd800601c480d80fd20ea01fc841907f097e01ac10d86950d2e421c138907b0be64aea138c3f1082a1aec21589348443406c07e907501f638cc03f908320fe12fc035821b01ca033c0668041262e01f42ef873d0e8e1d043f1881b04421a5434b908725761a3483d862503b6560c8a690730c764202110c07f2106406c07e9075097e01ac10d80e5296242042aa9009011a075c35d81b91d2e41ec84384df20e5030e80d84c91c6501c600180cf0a5e234c9c84003800601fc8418013a10a00362c8901a80074214006907f00063ba480d8013011601ac03f90830982086c07280cf03ba030c03891ad23ee204c05f91bb09fe38cc25484b30202420483e907500a612ba061c01300fe420c26081a71c66)) (q (ReplayFast.packedGroup 6 0x30e841800d007e3d44001800100c6406c0c88fb90216030c84084a90405030e0068053088a5312006d083007e3d4402180031c660034051c4b50201003684180031c6622ec83e869501da260c006844310ba420484f9085276a12a43a687530ede206c281858b013a4afc30b8443232e154a04ec03f1ea2000c28f85371e163ee2043c0030a863f1c2a3861d1d92027200bc00d002e420c03dc04d2035005e000801700f638ca00bc0ed010e41fc25f803f1ea2010c28f800300fa1cf43f6846f002e028c7dc8533210a406c01f8f51037a164407340a38006239c894842711f61332043c4e70002260c03dc54700c500366fd908509b2447c000800d1222420a006c51f007e3d4400184c10a6e3ee40068114809b41fc2688001010e01ec719950d0a1e143484280a31dd201348c58265240901ee043907f007e3d44001807501de01ec39e87430f1e030c0d981bd1dd24c9c2aa942b210a09149898fb881871344000850d0006162c2cb820903ba421203dc03f00f63d42043c03f1ea2402408681b503ae3c340438e3301de00fc7a8900903ae06d42688003000208242c5850c810f4024268803f000254342869085010e3ba402688ab015502ee0018309062a41d483d80f524a1028e2c5901b0116132c035803f1ea2000c00081dd01d206f494c820905da1e348cc876f03d63ee42919470810f00fc7a8858b000604340f181bb20363c347e9407f807e3d4400180010176061c77482c1260501c6703921904ed01060148150807f00fc00080871ef638cc0388ee90006028c8418597210a010484084c7087612b4061807f1011030e24b908080ff1d0496b4041810e01fc02040a3808200047bd8e330146130425e90851bf64202038c00100e249ca020c0011ef638cc83f8041210612fc051803e808300fc043901b0b2e42140ee80011ef638cc07785a320fe01ac2c58003090e010403e873d0e861d043f682450f1e4b1c7dc820f0a3e063c1a788b120f646b41fc8a16814701c4043858b0006030c7039219234101c6043858b000600040d980711dd2070c80d900903ae146c83e80fd210603dc104878d0e82381c05140fd8a3641f40388ee92036070c80481d70392021c0d9858b000600043ca8e33008203bc104878d0e8201f4a1592a32795039e07380031eea03f43a190850f1e242a038c071007d01fe2a1911e80e301c407680e721061e547194071810e000403f8fb91ef6011c22881b30b16000c0008e331176420c80d81d919ee24243c687411eea50ac269850f117a01c483a407f88a2021c0d9858b0006000408c818f23fa42147bd8e331176420c80d81dd04121e343a08f75285601fc26983eb0cc504067ba80e725bd03f607b80031eea1cfc3a1874b0f1e4ed47e9830281d700040dc82f3210e4b3483d40c3800212cc9398ee8813b0e04841408da28a011c25983f4810f0234841809d011a420c28d907d0186000c0758547032a38cc0208e070e7e1f9c913845920fe10ec04340eb811a420c28d907d0186000c0008a0d29c238cc0208e070e7a1cfc3b587e7244e116483f80170876420488f8dfb142e147c29b90850ade058c7dc40c38002122c051cf7b1c65027628d84b120f90236000808d27d6155a046c00109a21432038c2c1058a0b2483982f720b1000e001901a80cb00a40838178808b49a43ca851c80774a8c285400581da140404f400380063ee40be817f000a3d42001c0031c6605f401d804521060004031907d290a147c459829b054241fca32905920ea3ba41648406808b00ec04a80031c6605f4000829b2772519415090591ea23ba483a808b01d206f46f0927120f61d24459895324f641fc84285a3210e01ac0ee88b48077000c719817d0002551c8fe8558800b000c719804f00020222001c17d00ea061471f8f510232000c002853725ea05d422380df0901001603a80c30ab201d406185a3000642140ee81851ea238fc08c80ef02fa00040f583831dd25624a42851f28ee07ac83f811900ea00ec0029081008a146c03f907d2a2612b4a4f40458a3e1bac04a907f008a448402d824b26c60de483e942b058222349634005a90a51dc37581eb012a0464a2a8fef000a011697c81b0800b022ca42851f03d60194000851b00fe41f496387ef23561d2c8d688c105da4664841400380ea030c84281dd030a3d4471f811901de01940be80010d8e1b240018ee9011600ec038838d075e0d841ad907b0a3641f403f808d20fe168c02280052012025498981eb290a155c0d983c92332147c04e8fef210626842034005807642140ee80ef036e05b40029080808b03741769259235a147c8d592c6800b41ec01d908500ca011404e907305f2001204ec08b056e0a5c1609087013a0c048d9408d8a6e521480481b702da021e88f908080ff146c83e803b00ea50ac2458537223e420c95390810c1e06cc0b6407180063ba403a80c3030a3d4471f811902fa54ec97a851f20fe168c2208045807e10e4561846e800701d4061908503ba06147a88e3f01de019400181eb0ab1001604681a308021e0ca91400380aa024c36486c7018638fc08c817d072a49641d7836106b60a7428f853720f651440a8843720fe168c804851b07220234a15846f2356560c8d6907306020a5c8434001800a156400081b30006032c9874001a036) (q (ReplayFast.packedGroup 6 0x27b44f3845513c906764fa819113e6063c0ca89f710d6440c43987350d360c64711856904660ad40374195833206544f6419993ca06444f9818f10e61cd44f389f72a3e18544f741918c3a05ec4f68191032b06544f840bb817626c20cac18f10da20dc4f2934d13cd0646324871913da27d405d89b12496271c4fa911102ed02ee94380ba831f27dc8a789f4830f279c2b0854301f905ee05f80fc82f30f44014854500a104568a7865b223a21cc2b1840b0a4a0bcc2b28735022a1a620bace7b052105b636a8398811b121404641658c3a0a1a0b1c64d02c905261f68252810f1b4404341358dce082a098c5af0955048e2da8630824300d44b8407b80f63f5a08fcc7317ca187c7608c7d18f6453c43687c5023e04dc119905b06e1047e30e84630242187408f8c78824331e41f3871d0a920f2c63e86150d1654a208fcc7d18b22cdc19180eb0c2a31d208ec56101f9045607c84c10525044e72280ff02924662088c6f310da21cc3da8735021f43d427090ee8213522c28e41018e023dc207ec0f30c2a03cc64e80fd0c3a328207ec0fd19461b4437888730e6a31c4640951f194903f630f80f3994a03f46518c9b18e2320422a8621194213cc2bd80f281fb00a464d80fd18e21bbc640845517263294367914f1efa3adc015886d10e62cf464f8c9d106e1cd432686e90b9a08cc03791110c3209ec650871f283e0f2c32b94170a8e050a07ecb9318e217045f5832f02ae32041c98455024e00ac64e851d037e16d436587ab06e503ce30d8c9c81d719847d240e78a9e183a062cc9713ea05745fa40c387ca4b0a05fc56113cd02ee01489c6816b156428e8ee71bbd028e0c2821e813b414c20a90e6810f1b5c36e8d7c80ff16c42ee407d83d20ffa03dd53b035101c60fa8410809b00c45cc403f8cb6373200bc0550236070c0a840158ba61472009c6d10f5217b2006c02f012e007c04c82610c9a1912005c037004a0982002d4f31cc9000ea3b8ecf0ab1000680d800b2a6642140059081012200fc7a88003002e41fc03584c5087a00040069083000a260c07b84851dd2027483e946505420a6c0c8907520b23ee4024810b002641ec344908705ea1a5c8c8888f23061b84235852106b208643bd94088027002c840809100fe13e443e86bb0f710036038908480034214000950b000600fc7a89085001a38cc01e80ef00fa1cf43be8741009a005c83f80051dd2016400a8fb903b2004c0f7819f20110056842804d000a3ba402c8093002a31bc00b907f00164204262843d000600fc7a8800d1c6600f4077807d0e7a1fb423886dd0e8201ac048800103e6004c0eb80bf03b6402483d811f272a4b341da90872452178401c82130e42043c08886c3291d004e049800b210213140358091000220cc17680eb01c641d42719087016a4f5c839400d809a000403880051dd2003403880051dd2420c026809d0016420400b907f098a01ac048807b201207bc04384e3210e004c17a869704e9021e04980f700ea002c840843d098a01ac04880030002038c17691f70ebe031494c88070fee1e3c24b8471017613dc0f2827520e901ee0008053007e067499287692315001601f8f51037a0012038c0012a150136000804d09aa01c4286404d8016420400b907f098a10f483e8071009a205439f807b08e201ac04880032106071c07b94b11c66021c8fb809d83ae076411240878d2a177c1768665210e138c3484071a0fa002c840801720fe131401f8f510006162c2cb908301ee129403884ff1c66205440c874b0f1e17a4774920528ca06cc0c88cf71f7101ee0059081002e41fc26287ef2356205c026858b0b2e420c07b84a509fd01360059081000201349f59082809b201c1c74015802e41fc0059081007e3d4428f85332a2600547dc4017807e217428e4015a256539a005c00b007e1472009c2a120e9002e01f8f5100163ba40098005037a406a009c00b1dd2005c88f807a8017016400080ab26063f1c7d1800b210613442cd850c801700049818059015611147e385c1007e3d440058e33007a06cc043911f20fe0b0404c8003091203cc03e873f22e61e5c0988109002a09241209058801700049818087223e018c7e3901b0a9e154430a861d04a201340058145210500360d99324800b420c076803f1ea2010c00180051c66003484093ad276900360028e33001a420c01f8f510086000c00b911f1306028a002c00d210603b401f8f5100060004031901b03223ee4009907f097e0274840800500863762002c099000a420c0768591210a136c2aa9009018613c477240c380ce00fc7a880430002027c80681e105da506483d409d83b212a42c982da8027003480d800100c606447dc81d9210600fc7a8800310ba0274842911f0b22420425482da801b420c01f8f510086000c83e88bb118238cc3a691ab0eca04c401f8f51021604347dc9009032222cca42833920fd001634a908301da00fc7a8804300020034009851f013a41fc002907d00c6005c80d819121023ee425494e7263a027a002c4bf0009027601f8f510086000c2978537210a3ee4471809c80271a5484180ed007e3d4402180c320fe447c84084a9097a027c3a487530fc6206c28180e710ba004a073d11f2102420c1c7907c81871a54841803f1ea2010c25f80c320fa001625984850009) (ReplayFast.packedGroup 6 0x16ea4b860c80ab151428e8543246a4b0c38f861d00aa009422286a30af1015628e812108bd01060dc815712cd00668fd82ea801b015414c86eb001a006402d8055008250fc8908e3105060ef4299855680830154127801927421bac02a854700b648d422f851d00be3fbc9fa804080bf00649d0800d02360d0a02ac54700a90176a35958480ab015428e801900ba4e8402d845f00b248d42a1854503a602ba02ed2350032015402d8545001a188c328834105c61baca1f93ef0b7e48a428e405580b6151402a86510c4609ec02e805b00aa00649d085430a8a3d2c02f943f0ca217cc030804f054608c41688a1280c3142c03081a1053e04cc7c58ac080c30f1c7c580ae80bb016c02a854500b9017e00c805b00aa1514892805d8ca2188a02ac00d246a0174011805480bb016c00c800d0dd650fc02e805f045201e202fc05d00be48d433880390272150c2a280ae80bf018402f86eb00320f04a1f805d246a16e49f7847d05c6038406f81d70819018602f86eb00320f04a1f94f500ba48d42a1805b0a8a00342a081f50e12107438f80ab27de0182055c6190b7d017600c943f00be48d400686eb006e112c2a0870900ba53d41e0841d03ea51ac030d1ed2b09017600c805f287e150c2a2800d246a1c244ad805d2b09017e0b8816f00b6006400686eb23a6052c29986cb2b1e155c2ac8e3128a24fbca17405b8a8648d402d854529220f2c30e871e80b70064a1f85b30ca6003491a825100b6117428e805580aa096202dc019287e16c491a865304a219c4417854302de151c0a78545001a524402d805d83ae06fa02dc65304a20df200cc6c900ba4a4c2a2800d14160d6c02e854306a200341c682c100320e8c1d0839f07960a7c151829900be194428e850b024e0184055805b03b502ae11a8627027626142f291332335018609882350c4e1cb409d89a31e32261202fc3a30dd60e7c1d0805d0a860d841ad86c906a2003491a82e329d6267c0b08e0b0c461adc27581628033151c02e854306c60d841ad86c9001a1bac91a80190ca20d0402f946506fa519491a848f0466490c227806102c2044a02fc3410ca2097c1738233053653ac0b08060803301742a183610d920034375850b0c4609ec308899f0032017c28e8361001a1b24375862304f618444cf854700ba0d8c1ad923502a24fd41c884dd1d1e0cfc17082330536018647b813080bf151c02e836306b6003400f8025049e159c1508061029604ba00cc05d06b61b24006939d25de151c055851d0362005c00c405d86c6017c049828b03c218841a086510a8601741b08451001a48d404085690c32078c65a814708e60c5c65d41e38dee21b441b81e30056526a0f1cd4d287a32c20f0c05d06c20d8c3eb86c90dd6550c02f80a500ba0d841b180930072003414585430886114436486eb0a8a02041e4856904f2188c0f081450dee1ecc4368837178250f46c78fb71ac10786308865703c22f04292814683c3077c30886570dee1ecc4368873106e1cd4a1e86991b4d077e24181d108e6158442b8d5e83b7345c2b081d080bf48d402e851b03a60d841b187d70d921bacaa1405d86c60d84364800d246a25dc2a1805d00be016412f85450a16074c13e806f1e6605142b98eea83a336346ca8d491b2234842938d8283930a64170413198e60d7463d4019876e14cc2ac400d82620d841b18019001a02640e3c4a1007106c637592b903be15020b1c38d0e3e1a540b18c7b00b71bdc8ad805a82c708d44c286270e5a04ec43e885105fa1ef41d589a280b70db45c6400d801a146c00c813106c20d8c32686c90c8a025c01c844f0a5e155a00cc00d00b6015432692350a861c242a28162801b04c41b183610d92193437592350a86003409095430a8a14743848ee70032058e3b989d30e3d048600f9235014e3b9caa781631d210036098836306c21b243269235001a19c428e87d70c8a0ac4090954f26650486098836106c648d4326800d0ce2048401c414fa8ca0b0c044400d82621b24014814f1e4e00320a7c13106c20d8c01c86c9029e048432692350a3a07443eb82d70c89053e098836306c2025401c814f03de400c9ae414f82620d841b186c90c9a48d40d882d90aaa191416b81d28263071c0a7943f0a3a017c09841c7829e50fc2dd85af294a053ca1f851d246a19342a2805903920baa0a7d43f0b7616f401486eb029e071c2a281c9868217da0e3d23523e245f496d814b038d053ea1f92350a8a07840f181c9287e16ec1eb864d130e076c0a741e382de1bac8eb935a83c348d4a7e85f683b750fc31e81390b91075e21283ba839307d42dd85bd0c9a10349a48585254247b40698055007204e4a5641c78c9a47c43078fef287605420dfc3410e3d06e614681fe836f093472b41b585d60abc17041a98c3e35a20d3c56116ad068e28b847a82871ba40a141a1853e23da0cec029173506667fa8e79030641320cac299032506461b68b98831f3cfc5cc418787da4b0a0bdc0bb0a9a05ea05dc19113e627dc05d866113de063c37489f5033227b40ca85b50cae061c365835b138e3df44d8864d07dd063e4fa819913da063c4359103030e27a44fb89d1061a278c0608409115e15a40018557033a067e01483e0833b3f5c291911f217902ee0cf819913da27d44fb86cf2786067405d419f8332)))) (q (q (ReplayFast.packedGroup 6 0x22c047880500f2107c490406180c221b4407883700ce02144af80910116253c74c8455124a12e4279861913210216033805b010a4cda033c92700b6019c042c86f108d019e04289250112019c30a89888113021449289290c262482042c091011e16a431740798116023c1674073801a0212033c05b0122023c4b1914e80c31bdc02d40378c9a06b409181ab006e0cd41ba401b814a029c091863f0c8a0acc00d82d880b7016c2a6892e80b7016c03080fd1266151448a890d1efe186c49240618c4224a202dc97f0ac2259202bd411003101562e080f30ac200b459c85c10dde15ac0ab832f061a0fb40c3864d0dde01540538ee705d61ac438f405582ae1bbc18685c100120cbc1f693f51ebe37dc3d5864d0fae49dc31f865718fe07b46428157065e061c18686ef0c321c7a020c78507da0ad401dc05705b100d619f82b4805b00a406c80291efa056a011c349001600b40188035068a008a01ad3f90c921c6c35b842b0b3a44149664023805a05f428483d30692002c3248619005a18740be86a5006a008c152818b0b2e02d201ac03121f219042de8a1e805b00b40118a2a805b008c0058621005a049438d80c327ce1bac253852900dd00b60be800b004618741a4802d0c321c6c06180350a3a05f4215949703e222dc0b982a5006654d201ac61d069204f4215844d1c7500b646783d28047540c0054021854a08a44c0400b8046186430e83490e3605f49a58f2d08560f9c005813d131611341528e1107660eb4365400b82fa525c01083b1075e0ed4152800b00e500860f881730066008445b88f0804705f430c83490046014ca2540238462444c04480cb019e10ac34983068033025c04c80d301aa3cda004c00d00460024007800d0a86151c020400980120064007802d0a862b047a685431db20034160803509a2142c28681030e2618649b740358a3e00d481c402d80323b64004800f001a147c1609037007640e4254802d006b015481a84070069015681c80ed01160154819889d260e1d247bd85370a5e0a849708fa1207640b48188067261501562218f4a807748d42a1803a806b146c819402d98e6055c68b40098032003c00692350a3e150c2a3819f00823cf476c8009206a015481b8f390082067c019802d004200d43d5892b206612b4046903922d605842079031034a055c56d8a2480ab003400785430a8e067c2fe851d179237dc3eb936100a601bc02d40098a86003491a851f058214dc2978009013238749b78bc907ae1474508837280133e8481d81e71e7a042c76c808b206e131c00492a501ca04149708103205a40c4a4b82f30fe1002681b8fa12076079c79e810b00ce3b640218009207203b491c84a905da02843a6876f28e2059c02a8e01241901561fe83f319c100264518f3d207240ec76c8fff001240da00cc00f240a003400c880d00aa151c28d8543008222742b54055801a008a00cc00d0032008e2a3819e8033150c007800d0a8e481400c80410ad6227438980ff2549006690280930f5637dc9938059264a00e406592e1088605cca4b89e501820f12007c019246a003c0e64019a46a003c433814d027215140068023081209cc00c80550ca64fe4311923f1f9a0d0a011d23500460154381833d08610156007923510ce053409c805500f20cf40304079a7f215b202ac2730a3615149fc8078803309cc007851b246a219c0a681390a8a00343268123281602ac2b5801900c201e200cc51b001e09cc32692350a8e219c00c883500a902ae0a681390a8a48d40078867001a0afc01c8365242a01e2030c00d246a1b9c78183650446525202ac543001e142c47b852f0ab1008e28d8543246a151c0078867003205340938545001a067c01192c30e3e18742b58055238e472c30c8dc525661684436883728721ce202ad0bb1cb2122c35790c08047067c00891c721763964011848b090e430485e81492549008e4f28ccf1a6a3484609849d1775006604480fb039d003e2a28023029a070c09c814b012a151c006800f00aa0064373856d00c24e9c781836504464fbca1786530ad61e9c0558a0b11ed018600c80950046052c09c856d0dce05340e1800d1e060d94111925c8033006404a806100f102ae2a180190a1501e6154862280c3146c01140558a8e00340cf802303860cf40e48547001a067c01181c3067a48d48ec84310e060a644bd400f8032008c0e192350c9a4b0c2a1871f001e10a4898400f804604e404a814b24ee48d4961864d0032070c2a3800d28ee1c7c02a925b0c8a50bc4dd83330aaa003c37191210269015691a92c300321c7c00691d912dd00661a0802302721aac328814d0386052c04a8547001a48d400c82e700724e2c8888715033e018402a8095038d01860118651038648d40a58139012a006417386ab001a444403092770d4618fa030c5470e2a067c9c5814b0272025401c814d00ab00447e6899f238e485446f90c4804701543558022804b022407d81d280471474011845b004a015401385450a86003431185470dc61e9a011c51d0a8a150c2a3800d0046117c30e82510a16194ca3b9235026e053c0a2860d00bf0e2c09f4023801a147422885450a8648d401180a702423b9c22e825f00be0cbca4d405f828a07442b081df1aa50156006923500aa15140088547033e150ca3b81d328ca) (q (ReplayFast.packedGroup 6 0x445cf8c8f294e19340c383ed1b6208cc04c40d3816e00a463586ef003601040ab80550a9e453c43680b7033e1e74008822727f21024069887f0ad2150c2fe85571fae447c85e852318b9034e41b83771716115464785cd2a1208cc326818707da026619f958505d60ac410e4041816e0104630408d9dce0de2020ccaf17da02dc01483f7008202341a9813f1baa0e4c9f9886b10ee05fc88187cd009102361fb8b9312ea37545e685470a5901065f6808d036600a40208b3f172a162c87f891f06a60fdc436886b10ee1f1488187cd0fc202d46de88af02da49f420c86730cea47840f3832101f50106020808d151901065f6800f13f202dc00886f310d621dc88187e10132105c18c8caf2296102c2b486570081026605b91ca80930e4c707804906a61b54aa087e11baa3fc41fb887f27f602d493e913b099e0bd40ee85e304ce03d404c80d31d0902de05b8148827f453c7d840b7827e051418681430e3a009c0a683e71c521e7405b910502a2049c86c81d282a338343e5942d195d0536037818b03f1050e0a28dd7028505160a28149861a526a0a3c619194d05160a19369028a1c741f2830d195220c41328caa828b0c346574143827e0c3403782331c1e2a3209fc027061a2e5209ac8f7003504c622a801a825b13cc00d411f87521472087c06f04662acc6d88a78811b00a41c6815700de08cc7078a7a811335fc0168b6880fb330c65f865b1975016e014810680373b042a6801a809702245c9401b98f6006c0148ec100b631cc37b886d106e043c0c78bbd173250f402586f710da20dc4398735108a01f40468c78821f31ec00d805b18e61bdc439873510da211441b8ec11b6208f463e808d18f231dc03ed43d0cb6098c836405b98f6006c760805b0b8211e408f405b8c3a31e401488ed173201f4539805b177901f60148b990c3a31e403e871d07ce10b203ec02908c62c4c5cc861d18f22e84191911d1779006e7608029171a04b463d807d18e64a1c6d88233003625545a8809f8c9a089c888879d006b166401a401b98f601f4087812d013e558c639864d00320fb463c80131b6208cc37b88730e6a31d4006827b0dd216d419581430d961e74113894306c60cfc00d816a825b31ec03e8a99005215945d9817718e5048ea3294e103a5043e03e8c7b2ac601f4091810f1532158c079410f821e31ea091c12318f601f4087808b013d048e03e809f028200a432483ed07aa123c28e8df70f564f743408ffd074d043e0468c7280fb31ec0148123026201f430e8c7880fb1bdc439873510da1ed403e81370466043c096413182460e342e0811f18f600a42318b12825b04945d041238c3a00a463d8c7902462f94096813704661b5437a841310da21dc3e287e11c9a09a47ea412f8d6a02d2096cc7b00522f9409b823304a2383c589412398f600a45f2812310da1f140968137046639345da412d97ca04dc1198e4d17422ecc2a493da8247305463d412184ae04da042ceef010a30c4778411ba7260e4208bc64b0ab504562b18b928107020c09640b7816e4fe41b340d181a203542c440eb86e22a8c09589ee816b36f445784cf07ee0d4c3f087cb0456105c20c8e4d227603d40ee80b4815f0f7c01140138cc216841c686f7002636ec0758e7f081621cc1ec883f0e6a1e8c4748f9b097e03e4057407f88b601fa089c27b1cda5214701411186a20dba082c6cf0646044488e8b9882072c7458a8421162503fe87d906d176101f603e8136813f2cdc0148c7b18e631f47be8b8c80fb08cc07f87b710b2043c79392870d2a0b0403e82a705960b3c18e8325020a139c04f94c902060b3204fc125046603fc44283cd087e1bcc43687c506d60dc435f83550382010c04f4105824a08cc30a80ff10b2318c7cd8c6a813f04941e6843f0de621cc41f838d0d2e12d404f874d0e921e8c13585ed0c2a341449f916901b2149203ec23301fe1edc42c810f024a3c9c943838d2a0e4adc32b869b0d320c7419284e7020653241e6843f0de621b43e2836b06e20d5403e82cf096a0704021809f0e9a1e8c13585d9020901f611980ff0f6e21640879287256e541c32b869909ce040c34d831d00f9041608f837f05360a0c4c24103871a11242228299053623dc08f407d824a095c2d78f270c4a08cc07f8885071a53241e6843f0de621b443987c5107e0dac35f8355055a1ebc3d887a30fa6488c2f6810322d201f42924103a682341207fc34d21f9016e02d811481f7016c94c40ed80b6350206cc05b0501034e02d81168183016c8c140b580b62322059c05b02a902be02d88dc8157016c39240a580b61d7a050c05b23ed026602d91ac812f016c394409380b6469a048c05b2325023ea4b819b01750236049864926ae023c046823b01224ad403740938c320974435910310da21140148093177a2e642f78bb68127023c0488719047601bc7528b36812308cc047cdb1011b00a45c6408b801a154a044d01f26d50216777872f058e417a03cc2ab016501ce014807280c319044508ff880b7016c030806790da1bda030c061005223aa030c05b00ce23640308db108c62482030c91300ce236402d880f0122022c119813700de24840308451005612e44928619125213cc486406180c2061c02d851d024e052c09c83930ac223e407e81690b320c12033c7b500b6) (ReplayFast.packedGroup 6 0x3bb4a1e40138046061c326803f06b60d4437b88730e6a002434a86ef00321c7c113879d191a2e3c36780131b6245746428233024e0cfc016403f991a00fc0248008807f323400486f700ce162c4368845106e06cc643943d0cb600fc4be92bd09820dea033c86d108a008c1f686ef00121a5438f92c30142321a026c3310d950026644802300121aac62d4009991a453c4368023191200240cb826507d201bc54d8b8f0466153ca5b812b02f500266448619190a49e407e84130b821bbc01180090ac63d7c54d4049802632142da939e805b0fb419582b52a9e0ac42c0900a8047012418686f710da008c01680b700622d0a016c0290046012418686f710da00b4647804c8047012418686f710da20dc79f82332a2e019c1e58023011200b4037921d017e26e2044c06700920d2418683cb0dee21b441b8f3f04660844037406780ce2d1403380891686019c37b88730e6a024434c865b1691028632d897d1e6a4af2048c0890092019c37b886d108a20dc2098b4916863cfc461924f22390226024830d00521bdc43680310122022407e84f70245026627c801a81230124033830d00262d22044c049061a1bdc43987350d32195c033869f05ea00c42e08091034e0222048c049061a0f2c03386f710e61ffc1c684130dd209ec2da80010c2209bc230801b0f461ef419480f10921019e024830d0dee21b40168c8f00ce024401480311732196c5cf40918dee21b4647819c80cf1bdc4368c8f033a0124014830d0dee21cc39a869b0d3203e44368c8f005a211441b841300622e64452818e8093012403392870131012659a806701322d240338db1046e08f437b88770fc221b43e28837023e162c02481b30d9e2d1446b80910e66106c7d2878b07f60fe433380f701b102463778067023e034c37b886d0f8a21ac8818db1046e2d1446b8013168209ec367823d106e0e34193831f0156457c38683fb0cce0244050800100360f3c22980bb018204a478440ab80ce047c2c580490dee21b43e288770fc236c45a2831f064e08dc46b86cf047a20dc0d980ab0816106433381dd01b3028407d812900360db42298357018102ae03386ef023e162c06986f710da1f146d88b45063e0c9c0098b4104f6235c3678237047a21cc39a8837071a0fec385869901b213044098091014200041e780bb02520db435f83570b8a02ac258845309fd04a646b8237047a0da409480ab0a8616944318b3a81a7034c03380990de621ac43b910316922c7c0978b4481a71b3c36a8b32816f00a407e85610245019e0248067106e02dc30c80d3027604c459c40d380ce323c069413ba87a2dba091cb39191e2e3a05bc0b7023f00b4a5540b780361924a618067106e02dc6478b391d3218645a040d3805202de30c8b8f003611540158b96813300a437b8b9b10e61cd400d8b11171628f45c7404980521bdc436883700de08cc024807982621732024c15700de08cc37b886d0f8a20dc2e085c727061afc1b58bc50dd24efa01cc5c1006900de0d680370071005ea68871d05120cf49ba88bf0e3a0a2419e9375220a099400d94d307be104c38e828901a632b41f3833d26ea026405d940b19161154091818d26d20b0437f850f225e53a418584d701c60bb418880171326012200bc0290132146ca7494d307be1c7414480bb001e0f9c19e9375031a005c14c81b48093104c1c4805f1d861ef43d1807d009223d48128f5902fe3f1200bc41301a6006c28e8199002e15746fd813b0e5a08d403c81830d2e39d204cc71d04a9024e878801a80ab2b7c54491b714c1012e11d817480230324008819f07090126725902b03063f3a020c04105360122020c04b009208cc014954d009200d412b8041009600a437785d90ba218542a186ed023d010602480350bb2153c020850b0126151c01a80110092006c02a829911ed024e2a380410a1600d400d83dd11ee18542a5404b80960c4c01a85d90091012e01a80490bb2012a030cf271d8a04e40d681cc8097010401a804b00c2152428585af009200a400d851d0532024a030c035009616bc024804100521bbc00d819f00c2142c2ec851d012704e414d88f700aa14d4111836480c300d402485d9006a012412380350a86012c02a86ef033e024c32585af1e4e012411980410052006c773851d0402049c09c829b0722185414194c9148a23dc37b84e710da21cc0a987c50e6a01841b886570d322e6a049c4630069012e01a80290022024c04c8b990dee21cc39a804b04b614fc2ff404b8dee21cc39a8041005244748368979063239c40254099806a012400883e7046637f4093940d295e21a4a64409380822fcc0208029173611e401a4055937a225a024c1370069010630e80358052010402a854f006a02648a7886b0f9a440c43687c510ee034c5f38b8f2426451ca828048806b006c0208099229e21b441b80b701a6004422a802b2872173435f85a70466024c0ab8055030e1e7411393f90069024e8a7886d01262df46478b1e8127453c43b87e110d61f3488186cf09f649f405a83f71b7a0e5c588817b06420bc426781590125026602080550a8602dc008804102ae0154204879d044e4fe4377819f01a6162c37b800310da0264a23846d06323f5c09f906105363a540bd413f836608cc3bc8e5928ca0af4a408b670c9a0fb40a7409982ae))) (q (ReplayFast.packedGroup 6 0x3f205bc5610059027e85d80b72179024672c808f015602bc06f90bb222a42f2047d0311cb23a540c282e51ed1020e77e901303763dc2002c0730192018414180830009022e2a28543011101c637485b50c964bc418784a126810196250855c802f153c0708071002e019410883cb04da4dd2038c01729d20f9c95140178a9a00a4032856901160f2c007801726ea0fc401c80710f8600bc569801e811701942a68211001d01c6045836c80cb1534032829f066e0d1c007809f0c0a07bc038841080cb150c14f83470692153405d871d0b3a143c7b780d501220a8402d8065117e3a5423b8fe10e1600ba041d0cf016e435a038c71d0106502c1e5821106ce160c02d4017824e153400b800f0a9a150ca5c83e70a9e51940e69485011d005e093851d002e1c742ce80e30e3a049c2a6859d01864b8c03840e39eba155a00bc127002e1472038d4b9001d005e09380e12972016400b871d221e4e248c59375019a0f2c03840e18a9a003a06ecefd21520b2483340d99fbe05fc81c40d3a5c20cec289401b891a006a063c49300350316232801a818311a400d40bf890a006a05cc4ed003502de243801a815f122400d40ab8916006a053c46b003502860749246808306a4020409181be024204fc01707c5026e01480ae8123035405c400f805a1594007406780ce1594016408b86a6007a044c11d0059019e0338196810313c400d4009801232b203ec00900f901e600480c480e7002465a406f80120ae2033c009252101860048d9c80bb00248e3405780124f8a024c009192d01060048d6a807f0024634403b80122d6a01cc009173900de0048b78806b00246d540318012359a017c009198500b60048c8a805700245a34023801232fa00fc00917e90066004893080270024496400f80122aa2006c0091975002e0048b7916ea196c5bd400980121874014800d001605342a7800e8013002c0048767001601bc00782330dee21b43e285430a9e185400d802300260ee4075837106d604ac35f8a9d035e2aaa009c00b005200aa007c00b24610036005806f04a200243b3400b801600342a18012801b002c007800d0082006c09b8f27079a16bc30e828b059a53240ca81170a861124500400b801a006c014801f005a002c23181370b5e192c30a824700c2225c0ca81171489002e006801f005a1efc005800d003e00b43df864d003201040b48187013e166401d402d803e003400483ed005a002c65786190036002438287070dee21cc3ff89231922329c3ce8227069600bc27390f108a214742cb8f14805f186437b886b22061bbc35b86572a4a449a005c00900161bdc4398735003600bc6308b3f147a32aa017c009190500b61f68707001a04dc2d7861d0c2a048412388db13ba225c066918b026e091c0068f27006a115c2aa9154803f003400f870707da004c09b85af0c3a1854090824713ba0374070858905b1007e006801300161bbc30e864b24e90036004800d003e1bdc435910310da21146578ca90bde051a00fc00d003e00b40048cab0dee21cc39a801b001200bc2108c82805f0024654402d8dee21cc39a801b001600246cc8d5516da28f467f401f801a1bdc43687c50052002400f8351005a1474093836d172900b601780a7005900be00f86c90082003400486f7070e3d5c13d86e910d221cc39a801b08be020422185690c221ecc32b8d99283e3552016c3ed0059007e00680410016003c1c3886927f2007c3ab81ab02261b7c9d091ef2692029c2b3401fa7f20104377851d02961b7c311400d90d24fe40148463026e187411982471d8a042400586f710e61cd400d802917362e6400684f301fe040a006c00b00522e6c5d18b15020a2f2a005c00b0012526c020800b003e4fe437b886b220621cc39a800d005204dc092861d0466091c07e802f021221a4762402f80522e6c5cc82fb173d007e918800b808200a42a78543020e502c2a1854f008200c41e5800d0052008c005810700de00a4017801f018e035411882610a1e068c2ec8132801b010401b91b901fa00dc231800d067a00246488caf12ea0fc4a8d403788c600244918072806b048416c8247026d00ae1df8b8e80471bbc05d4013a936002601c802b0012008c00993f900de17042b0809f01e500ae011801300de0fb401580a7005b052c0e9402b80561474093801b0dee21b43e2883700520024a1c934d0d7e0642015c01300de1bdc436883700121704228943d005617142cf802d0a9e05046fb845f0f56400c2b08d8701021ba413d85690f66363a016c0230dde022c37b886d106e002422885c50d7e167c014943d1732008c009806f10e61cd43e293f90b821bbc00d8df708be1eac221836d024e1e7404082650ad215fcaa780e304f2188c37486110f66195ca0f8da68027002411986f710da20dc03c400980461704009830d0dee21b441b87c5005a0f0c0048035006e08cc2e68f3f0e76063c22889610dd204440264037867a0f1c039951b00ba0a5201ac02f0026008c016830d0b8201cc6fb83128013004c011830d02d200b401180130c9a015c18683e500121a542e080730626535c1ea8239006d004e009802d80de08cc0ab86f710da20dc2e684510b8e167c73f85c11dce1474014810f190a039c04d40138b8200d437b886d106e1f1401f835106b6004c5c78c8706da) (q (ReplayFast.packedGroup 6 0x3ca400b4019800a004c30d801108a200342a8854d0c3e0084056801f02562a7c5368a6314ca02642bd4013800a004400680270aa2153404580130dca0e9431092110042006400d817a80332a9c00c81d48043001404580110c364afc28d85511ee23db402d80af0462374200dc0050c3e022c008861b257e146c228800d004e153400f801b0042026454f4021800a187c008851b001a1544045810120ce016c095823b11a1007e00280110a36003401385510a9a022c5c980990042016ca4280831189004e002861f000a004c04d80270116004430d92bf08a200342a6801f0046009453f8bdf17a207ec0539034804b00946218afb0eee35c2012c1b7120204ac5494023972630e40db8d808043001406c8100803f001400986fb004e022c008861b257e146c228800d0a9a006c54f809921a60234833918f014e015453b401b822a04ac7b88f6d120202642838040803304ac08a4013800a1544006808b0022186c95f851b0a9a18841c08077002600640538a188033520c51840139f0a3c140de904e8023001400680270aa2153404587010df6186c008823128ca0a8414d80db00260f9400a8051051e188428e83d30c1e04f49dc804f01962134036914128ce4ddc312855d0c6e021400d8001001e0bfc00c4017802e26d200dc01b002e0e0200dc081025a2daa00cd03920263bf483380a12139005e5928b1516aa2d4c3bb8a5e802b187c0024013800a00441508701135d0046002854d0c42142c002861b0e0200340138551011602c409a400d800a1c5c38085511d420f4c006400fa19e437c05f90d6801b0014310854d0a160014007808b001a1c0430d86fb004e04d4745847e801f00142a8808b2816016a006c00507ce4de4002861b01161bec38083e70a3650342a887171d42016c031800f277a0032007c005011615441f3851b281a016c2ea86fb004e023412787a6801b001438b80208017186c00240098c420016007800901124fe430e8023005a04b42a780bb001200147d183ed0ca6022c1698599291a15640c4948525e24a4c28d802500bd0016014803f001e0024002800b032611442d7864b25e201fc9fc861d002e022c015802d0046012409690fb239e216402e87fd2682024c039400b800a00249fc861d002e022c00581ad0312003438381c500fe177497880890a9e02eca428011292e067c14f861501520e2403992bf00c2032404e80a70091003604493f90012002c0d68189001a001403f85dd0e12004c0e985992606155c06784a28023002400b82a3051e0f4c30a92a1076e0042009c00500124fe400581ad0312126a006c7030a9e00249fc800b035a0624002801303a60054006851b0116521405d80090c3a005c30a816500220184a67847700321e542ce400d802a00249fc800b035a06242a7800d0c3a005c0cf8615299e01cc03085a90032155c2ce849509ce36bc01140198aaa046a00ac0090c3a003415382bb260a16742b4861500e601842d4862b1086221c893802e802700240e185d50a39002e00680090ab215742b484950c2a01cc744802e800b0024009845b295e049c119861d000a065401c83710f921cd4005802d004601f4191812d0d39002e3e48735007600dc005812d0d31001614d808b0012004c22d8005295e071400a87091ebe166c2cc801f026900562eb8008800b002430e855d00ca387414d800908b61854002401380124fe430e80170116004c28e80150bb6006401981ad291a0d0c0e59261231a033406592a1230e27742a780710176067c02e808e803300249fc94c880274fe409c94c90013022400d8067002e004c02e838d018601e400d869500320024015823b0062189430c805900ea323c41e881f0f960dac27294ba8063030c004802b0476006c017861900ae01d200fd11f0aad004e00d800f0a9e02ec01487190d2a00fc00c80090116004c0178049005a00e436c813104ca00ac11d88390fba204442388850832105c06f870f0e2203d40fb831b290a15a42b880a50b3a155c3ec84e70a12125488f84b9058a4cbc00686770f7e128402581c50146147448c83d31c59006e014801b018600fc004802b005a008c098812d1f11006e01f80190012022c01c800f0a9e00c40168023026204b442b857b0036003403987f9100620043269103016a217c03d801e80630fb400c8009011600c40298035026204b400d87fb100220dc42f94c1287a1a64026807280f71a6432b840480f3022c0244075803200240458073010e17aa037c10b233d01660708008807f005c01f4053802e022c02e840900de067c03d404d801a195c06a40198116012400c804d014e01ca00cc00f002e00641f6805d0812014c2a7808880a7005c045819f00f201ea026c00f005e00640618009011200b4026800d02621864011812d10ad0136016808b00921b641f6864d0c3210142a780230cae02ec098812d0d3244f442c85690ffa4d9c2ac80c7024e0b4ca42807500bd006600b800f01860024045802b047600bc0248019014e01cc044854f0176038c374802d0262023407386bf06a2172c36593a1009a20f42da845f06861f2c9ff805300b2521472482d523de044a073c23b049a0daa071c017007e022c00f8079243503869c1807281bf1b649a7871081ab193420240c3805200e205bcf7325063f8200bc0b7002e) (ReplayFast.packedGroup 5 0xa004c0458017002a000c00080290ab202540284003800200a406880508003022c00b80030026008c00b800d008a0064045800b002e003406d946500120a3c150829b0002351c008801b001e001c81690331db24054031801d0c7240f2007c01728ca3f647598fd11f66018c00e86391fc5001e00c84bf0116005c06d946502fe001c8528ef71ed6418c00e8f7b0c72003a003c1d90116005c06d851b00c63d847a480070c724414a7f80ec80373f6c86390350a3605fc7b6401180d202fc7ed90351df2429c83281d90966011c17882c9233a02e48da400d802e022c00d800b292e146c849800d003204d4055939309024f3c7318e65117e1c2c048400d8012022c0058945002e525c28d801b002609fc211800d017a526401284770e16004200dc01f0036002c00980fd004e0814015851f014e008400480fd18aa026400c8945206900ae0098009011603f40158d7a804f004c011c009004d00860ae8fa0803f002c65b401b8036022c011401b8036005c010401b8036007a015c0990055006e005801a8057142c00c401b82ba147c00d80a70a963f6a013c0170a160e0400c4007a8ca001c14d82a1051e3d247b081fd0001009604f8e58801b00340694023801a3172010c00d141100163808004803f0034604401b801a341200cc0050aa20014006800b003e434c2a6808b003640e400c81b30302029c21940198042398481c80ef00323dc401e801b0046404c086919e8047006c04590390032008473080ef1ee200f4a42806f1fbd0086002800b003e434c035854d011600647b8823128ca0a6c1508efd0c3e0a3c83390a92072010c0bc800101ae552410a89410e9a3f7c062810b012d006600280190c36007e9c9936f0aad0066869806b0a36432c09a94650032538414d82a11dfa0a3c81c8fdf01ca419c06e90a9008e00040ec82f11282030425b91b4803740e400d8e6102fa0614a148f710a36046409a91fd0a6e2b9a00dc00502fa006c06c8f71009e4e9c85494651dfa5384072808b1fbe146c86580470c360a3c14d80db0002419c869821512820bc46e78439018202cc135401b800a1514002817d0a9a08c4aa4861f02f1006604592830196538200bc5510009004e2a68004802302dc0af8e62801b00141ef8011001a004ca18800500261c5c1f2937905be10d2009c0050e2e3cb400280130a9a00242854013800a003401385510026005c00c86210042270458d812b14d100660028551003218844e04019800a0034013854d0116026c5978b6516d62c6c3bb8a68802f0014009808b001a009c2a8854d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39976 : (runProg 6 (evenMask 217) (s39976,get4 s39976 0) p39976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h64 h80 h84 h93 h100 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R Z7298 u80 80),(R u1 Z3 1)⟩,⟨Z775,Z4833,Z775,Z775⟩,⟨(R Z1579 u29 29),Z5437,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2649 116),(R Z6769 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z165 u20 20),Z3881,(R Z7591 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),(R Z4951 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1816 u100 100),(R (R (R Z5535 u29 29) u93 93) u102 102),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2854,Z6868,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z366 71),Z4350,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5048,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z5643,Z2053,Z2053⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7001,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z548,(R Z4670 u127 127),Z548,Z548⟩,⟨Z1331,(R Z5316 u102 102),Z1331,Z1331⟩,⟨(R u109 Z2431 109),Z5840,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3445,Z7149,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7416 u80 80),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4855 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R Z5461 u102 102),Z1637,Z1637⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6790 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z270,(R Z3971 u127 127),Z7652,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4973 u29 29) u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u109 Z1914 109),(R (R Z5569 u29 29) u93 93),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u116 Z2905 116),Z6895,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4399 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,Z5209,Z1196,Z1196⟩,⟨Z2204,(R Z5691 u100 100),Z2204,Z2204⟩,⟨Z3317,Z7050,Z3317,Z3317⟩⟩,⟨⟨(R Z621 u45 45),Z4744,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1369,(R Z5340 u100 100),Z1369,Z1369⟩,⟨(R u57 Z2509 57),(R Z5867 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R (R Z7192 u28 28) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R Z7455 u80 80),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z4893 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1675 1),Z5495,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2767 u125 125),Z6817,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4042,(R Z7736 u28 28),(R u7 Z315 7)⟩,⟨Z1076,(R (R Z4991 u100 100) u102 102),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 Z479 106),Z4459,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1221 84),(R (R Z5230 u29 29) u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2241 u105 105),(R Z5732 u102 102),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3353,(R Z7074 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u46 Z670 46),Z4781,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1393,(R Z5366 u102 102),Z1393,Z1393⟩,⟨Z2560,Z6726,Z2560,Z2560⟩,⟨Z3550,Z7222,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3833,(R Z7522 u28 28),Z87⟩,⟨Z915,Z4928,Z915,Z915⟩,⟨Z1765,(R (R Z5515 u29 29) u93 93),Z1765,Z1765⟩,⟨Z2830,(R Z6843 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),Z4230,Z7769,(R u71 Z332 71)⟩,⟨Z1123,Z5024,Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R (R Z5607 u102 102) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R Z6941 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,(R Z4540 u102 102),Z514,Z514⟩,⟨(R u121 Z1276 121),Z5280,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5749 u102 102) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3412,(R Z7118 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R Z4812 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1443,(R Z5411 u127 127),Z1443,Z1443⟩,⟨Z2625,Z6748,Z2625,Z2625⟩,⟨Z3619,(R Z7254 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7322 u28 28),(R u1 Z7 1)⟩,⟨Z780,(R Z4837 u127 127),Z780,Z780⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5442 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2656,Z6774,Z2656,Z2656⟩⟩,⟨⟨(R Z189 u100 100),Z3886,Z7598,(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4957,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,(R (R (R Z5539 u29 29) u93 93) u102 102),Z1825,Z1825⟩,⟨(R Z2872 u127 127),Z6882,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z387,(R Z4366 u127 127),Z387,Z387⟩,⟨(R u71 Z1165 71),Z5052,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,(R Z5651 u127 127),Z2076,Z2076⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7028,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4691 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1339 u122 122),(R Z5326 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2452 u127 127),Z5844,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3469,Z7157,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,(R Z7429 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4870,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1650,Z5476,Z1650,Z1650⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6796 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z3986,(R Z7692 u28 28),Z294⟩,⟨(R Z1044 u29 29),(R (R Z4977 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1928,(R (R Z5573 u29 29) u93 93),Z1928,Z1928⟩,⟨(R u116 Z2916 116),(R Z6902 u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z443,(R (R Z4411 u29 29) u93 93),Z443,Z443⟩,⟨(R Z1203 u20 20),Z5215,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),(R (R Z5701 u100 100) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z7057,Z3321,Z3321⟩⟩,⟨⟨Z626,Z4748,Z626,Z626⟩,⟨Z1374,Z5346,Z1374,Z1374⟩,⟨(R u57 Z2518 57),(R Z5871 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,(R Z7196 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,(R Z7463 u80 80),(R u1 Z43 1)⟩,⟨Z897,(R Z4897 u127 127),Z897,Z897⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2800 126),Z6824,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4078 u102 102),(R Z7742 u28 28),(R u71 Z319 71)⟩,⟨Z1088,(R Z4998 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5593 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6922 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,(R (R Z4472 u100 100) u102 102),Z483,Z483⟩,⟨(R u84 Z1226 84),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2274 108),(R Z5736 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,(R Z7085 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z695,(R Z4788 u102 102),Z695,Z695⟩,⟨Z1424,(R Z5371 u102 102),Z1424,Z1424⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6733 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,(R Z7228 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z7531,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4934,Z935,Z935⟩,⟨Z1771,(R (R Z5519 u29 29) u93 93),Z1771,Z1771⟩,⟨Z2834,Z6849,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4258 u29 29) u93 93),Z7782,(R u7 Z336 7)⟩,⟨Z1127,(R Z5028 u127 127),Z1127,Z1127⟩,⟨Z2031,Z5622,Z2031,Z2031⟩,⟨(R u121 Z3059 121),(R Z6961 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,Z4599,Z522,Z522⟩,⟨Z1296,Z5293,Z1296,Z1296⟩,⟨Z2401,Z5796,Z2401,Z2401⟩,⟨Z3418,(R Z7128 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4817 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),(R (R Z5422 u29 29) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2633,Z6752,Z2633,Z2633⟩,⟨Z3635,Z7259,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R Z7356 u28 28),(R u1 Z13 1)⟩,⟨Z784,(R Z4845 u100 100),Z784,Z784⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5451 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2665,(R Z6781 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3923,Z7613,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),Z4962,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5553 u29 29) u93 93),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2876 u127 127),Z6887,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4378 u29 29) u93 93) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),(R (R Z5194 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u102 102),(R (R Z5658 u100 100) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7041,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4711,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1358,(R (R Z5331 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2463,Z5850,Z2463,Z2463⟩,⟨Z3473,(R Z7173 u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R (R Z7444 u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z859,Z4884,Z859,Z859⟩,⟨(R Z1656 u80 80),(R Z5480 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2746,Z6807,Z2746,Z2746⟩⟩,⟨⟨(R Z298 u102 102),(R Z4003 u100 100),Z7700,(R Z298 u102 102)⟩,⟨Z1053,Z4982,Z1053,Z1053⟩,⟨(R u46 Z1935 46),(R (R Z5577 u29 29) u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u116 Z2922 116),Z6906,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4416 u29 29) u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),Z5220,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2221 108),(R Z5705 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3328,Z7063,Z3328,Z3328⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4770 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1384,(R Z5351 u127 127),Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z6715,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z7204,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R Z7471 u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),Z4901,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,(R Z5505 u127 127),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6831,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4100,(R Z7748 u28 28),(R u71 Z324 71)⟩,⟨Z1103,(R Z5003 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R (R Z5597 u100 100) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6931,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R Z4506 u100 100),Z487,Z487⟩,⟨Z1235,(R (R Z5257 u100 100) u127 127),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5740 u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3378,(R Z7097 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4799 u29 29) u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1429 84),Z5387,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2590 116),(R Z6738 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3608,(R Z7238 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z7549,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z4938 u29 29) u93 93),Z943,Z943⟩,⟨Z1788,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1788,Z1788⟩,⟨Z2840,Z6856,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z340 7),Z4286,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5039,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z5634,Z2041,Z2041⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6982 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z538,Z4611,Z538,Z538⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2418,Z5804,Z2418,Z2418⟩,⟨Z3427,(R Z7132 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4822 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R (R Z5427 u29 29) u93 93),Z1553,Z1553⟩,⟨(R Z2638 u52 52),Z6756,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R Z7406 u80 80),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),(R Z4850 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5457 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6785 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3947,(R Z7644 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z4967 u29 29) u93 93) u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1894,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6891 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4394 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5203,Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3304 126),Z7045,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4737 u29 29) u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1364 u28 28),(R (R Z5336 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2486 108),(R Z5861 u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3491,Z7183,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R (R Z7448 u28 28) u80 80),(R u65 Z34 65)⟩,⟨Z881,Z4889,Z881,Z881⟩,⟨(R u1 Z1663 1),Z5491,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,Z6811,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4026,Z7715,(R u7 Z306 7)⟩,⟨Z1072,Z4987,Z1072,Z1072⟩,⟨(R Z1947 u54 54),(R (R Z5581 u29 29) u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2939 57),Z6910,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4434,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1215 84),(R (R (R Z5224 u29 29) u93 93) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2225 108),(R Z5719 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3339,(R Z7069 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u46 Z656 46),Z4777,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1389,(R Z5360 u100 100),Z1389,Z1389⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R Z7491 u28 28),(R u65 Z68 65)⟩,⟨Z907,Z4922,Z907,Z907⟩,⟨(R Z1734 u42 42),(R (R (R Z5509 u29 29) u93 93) u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2826,(R Z6839 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4199 u29 29) u93 93),(R Z7754 u28 28),(R u71 Z328 71)⟩,⟨Z1110,(R Z5009 u102 102),Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z5603 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z499,(R Z4525 u102 102),Z499,Z499⟩,⟨(R u57 Z1250 57),(R Z5265 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z5744 u102 102),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3385,Z7106,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4807,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),Z5403,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2602 116),Z6742,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3613,(R Z7249 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z7581,Z159⟩,⟨(R u84 Z948 84),Z4945,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1805,(R (R (R Z5529 u29 29) u93 93) u100 100),Z1805,Z1805⟩,⟨Z2849,Z6862,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4315 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z5043,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,Z5638,Z2047,Z2047⟩,⟨(R u108 Z3103 108),(R Z6994 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z544,Z4654,Z544,Z544⟩,⟨Z1320,Z5310,Z1320,Z1320⟩,⟨Z2426,Z5814,Z2426,Z2426⟩,⟨Z3434,Z7140,Z3434,Z3434⟩⟩,⟨⟨Z770,(R Z4826 u100 100),Z770,Z770⟩,⟨Z1562,(R Z5431 u100 100),Z1562,Z1562⟩,⟨(R u116 Z2644 116),Z6761,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3652,Z7275,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3660,(R Z7300 u80 80),(R u1 Z4 1)⟩,⟨Z776,Z4834,Z776,Z776⟩,⟨Z1584,Z5439,Z1584,Z1584⟩,⟨Z2651,Z6770,Z2651,Z2651⟩⟩,⟨⟨(R Z166 u20 20),Z3882,(R Z7592 u28 28),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4952 u29 29) u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1817,(R (R (R Z5536 u29 29) u93 93) u102 102),Z1817,Z1817⟩,⟨Z2855,Z6869,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z367 71),Z4356,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,Z5645,Z2054,Z2054⟩,⟨(R u126 Z3201 126),Z7002,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z551,Z4679,Z551,Z551⟩,⟨(R Z1336 u122 122),Z5318,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2432,Z5841,Z2432,Z2432⟩,⟨Z3446,Z7152,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3742,(R Z7418 u80 80),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4856 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1639,(R Z5462 u102 102),Z1639,Z1639⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6792 u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z271,Z3974,(R Z7688 u28 28),Z271⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4974 u29 29) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1920 u102 102),(R (R Z5570 u29 29) u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2909 116),Z6896,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4400 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5210 u100 100),Z1197,Z1197⟩,⟨Z2207,(R Z5698 u100 100),Z2207,Z2207⟩,⟨Z3318,Z7052,Z3318,Z3318⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4745,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1370,(R Z5341 u102 102),Z1370,Z1370⟩,⟨(R u57 Z2512 57),(R Z5868 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R Z7193 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R Z7456 u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z4894,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),Z5496,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2769 u125 125),Z6818,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4046 u127 127),(R Z7738 u28 28),(R u7 Z316 7)⟩,⟨Z1077,(R Z4993 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6919,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z480,Z4462,Z480,Z480⟩,⟨Z1222,(R (R Z5231 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5733 u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3355,(R Z7075 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z683,Z4782,Z683,Z683⟩,⟨Z1421,(R Z5367 u102 102),Z1421,Z1421⟩,⟨Z2570,Z6728,Z2570,Z2570⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3835,(R Z7523 u28 28),Z88⟩,⟨Z917,Z4931,Z917,Z917⟩,⟨Z1767,(R (R Z5516 u29 29) u93 93),Z1767,Z1767⟩,⟨Z2831,(R Z6845 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z333 71),Z4234,Z7771,(R u71 Z333 71)⟩,⟨Z1124,Z5025,Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z5619,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z6945 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,(R Z4542 u102 102),Z515,Z515⟩,⟨(R u121 Z1277 121),Z5281,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5750 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3413,Z7120,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4813 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),(R (R Z5418 u29 29) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2626,(R Z6749 u80 80),Z2626,Z2626⟩,⟨Z3620,(R Z7256 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,Z7325,(R u1 Z9 1)⟩,⟨Z781,(R (R Z4838 u100 100) u102 102),Z781,Z781⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5443 u100 100) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2657,Z6778,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3895,Z7600,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),Z4959,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,(R (R (R Z5540 u29 29) u93 93) u102 102),Z1831,Z1831⟩,⟨(R Z2873 u127 127),Z6884,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5053 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5652 u127 127),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3231,Z7037,Z3231,Z3231⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4698,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1340 u122 122),(R (R Z5327 u29 29) u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2454,(R Z5846 u127 127),Z2454,Z2454⟩,⟨Z3470,Z7158,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R Z7433 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4872,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1653 u80 80),Z5477,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6798,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z3994 u29 29) u93 93),(R Z7694 u28 28),(R Z295 u102 102)⟩,⟨Z1046,(R (R (R Z4978 u29 29) u93 93) u127 127),Z1046,Z1046⟩,⟨(R u46 Z1929 46),(R (R Z5574 u29 29) u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u116 Z2917 116),Z6903,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z452,(R (R Z4412 u29 29) u93 93),Z452,Z452⟩,⟨(R Z1205 u20 20),Z5216,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u44 44),(R Z5702 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3323,(R Z7058 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u109 Z629 109),Z4749,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1375,Z5347,Z1375,Z1375⟩,⟨(R u57 Z2524 57),(R Z5872 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3517,(R Z7197 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R Z7465 u80 80),(R u1 Z45 1)⟩,⟨Z899,Z4898,Z899,Z899⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2803 126),Z6828,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4086,(R Z7743 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4999 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5594 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z6923,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4477 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1227 84),Z5244,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2275 108),(R (R Z5737 u102 102) u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3373,Z7088,Z3373,Z3373⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4790,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u84 Z1425 84),(R (R Z5372 u102 102) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6734,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3570,Z7229,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,Z7534,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),Z4935,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1773,Z1773⟩,⟨Z2836,Z6851,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4259 u29 29) u93 93),Z7790,(R u7 Z337 7)⟩,⟨Z1128,Z5036,Z1128,Z1128⟩,⟨Z2035,(R Z5624 u127 127),Z2035,Z2035⟩,⟨(R u121 Z3060 121),Z6964,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z523,Z4602,Z523,Z523⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5295,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z5800,Z2407,Z2407⟩,⟨Z3422,(R Z7129 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4819 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),(R (R Z5424 u29 29) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2634 u52 52),Z6753,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3641,Z7260,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R Z7357 u28 28),(R u1 Z14 1)⟩,⟨Z811,(R Z4846 u100 100),Z811,Z811⟩,⟨Z1606,(R Z5452 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2693 116),(R Z6782 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3927 u100 100),Z7615,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),Z4963,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5555 u29 29) u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2877 u127 127),Z6888,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4379 u29 29) u93 93) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5196 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u100 100),(R (R Z5659 u100 100) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7042,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4726 u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1361,(R (R Z5333 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u46 Z2469 46),(R Z5851 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3475,Z7175,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R (R Z7445 u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z864,Z4886,Z864,Z864⟩,⟨(R Z1657 u80 80),Z5488,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2748,(R Z6808 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z303 7),(R Z4006 u102 102),Z7705,(R u7 Z303 7)⟩,⟨Z1056,Z4984,Z1056,Z1056⟩,⟨Z1937,(R (R Z5578 u29 29) u93 93),Z1937,Z1937⟩,⟨(R u116 Z2923 116),(R Z6907 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4419 u29 29) u93 93) u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1210,(R Z5221 u127 127),Z1210,Z1210⟩,⟨(R u108 Z2222 108),(R (R Z5706 u100 100) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,Z7065,Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4772 u100 100),Z652,Z652⟩,⟨Z1385,(R (R Z5352 u100 100) u102 102),Z1385,Z1385⟩,⟨(R u121 Z2542 121),(R Z6716 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7205 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R Z7473 u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z4902 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1715,Z5506,Z1715,Z1715⟩,⟨(R u126 Z2816 126),Z6832,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4102,(R Z7749 u28 28),(R u71 Z325 71)⟩,⟨Z1105,(R Z5006 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R Z5599 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z6932 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R (R Z4510 u100 100) u127 127),Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z5259 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5741 u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3380,Z7099,Z3380,Z3380⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4801 u100 100),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u84 Z1431 84),(R Z5389 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2596,Z6739,Z2596,Z2596⟩,⟨Z3610,Z7241,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R Z7568 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z944 84),(R Z4940 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1789,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1789,Z1789⟩,⟨Z2842,Z6857,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z341 7),Z4306,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z5040,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,Z5635,Z2042,Z2042⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6987,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z540,Z4614,Z540,Z540⟩,⟨Z1315,(R Z5306 u127 127),Z1315,Z1315⟩,⟨Z2420,Z5808,Z2420,Z2420⟩,⟨Z3428,(R Z7134 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4823 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,(R (R Z5428 u29 29) u93 93),Z1558,Z1558⟩,⟨(R u116 Z2640 116),Z6757,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3647,Z7269,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R (R Z7413 u28 28) u80 80),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4852 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5458 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6786 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z247,Z3955,(R Z7645 u28 28),Z247⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z4968 u29 29) u93 93) u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1897 u45 45),(R (R Z5566 u29 29) u93 93),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6892,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4395 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,Z5205,Z1184,Z1184⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5675 u100 100),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3305 126),Z7046,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4739 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1365 u28 28),(R (R Z5337 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2497 108),(R Z5862 u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3493,(R Z7188 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R (R Z7450 u28 28) u80 80),(R u1 Z36 1)⟩,⟨Z882,Z4890,Z882,Z882⟩,⟨(R u1 Z1666 1),Z5492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z6812,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),Z4030,(R Z7733 u28 28),(R u7 Z309 7)⟩,⟨(R Z1073 u93 93),Z4988,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1977,(R (R Z5582 u29 29) u93 93),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6912,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4442,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1217,(R (R Z5226 u29 29) u93 93),Z1217,Z1217⟩,⟨Z2232,(R Z5720 u102 102),Z2232,Z2232⟩,⟨Z3341,(R Z7071 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z657,Z4778,Z657,Z657⟩,⟨Z1390,(R Z5361 u100 100),Z1390,Z1390⟩,⟨(R u121 Z2550 121),(R Z6721 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,Z7218,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,Z7494,(R u65 Z69 65)⟩,⟨Z908,(R (R Z4923 u29 29) u93 93),Z908,Z908⟩,⟨(R u106 Z1746 106),(R (R (R Z5510 u29 29) u93 93) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2827,(R Z6840 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z329 71),(R Z4210 u102 102),(R Z7758 u28 28),(R u71 Z329 71)⟩,⟨Z1112,(R Z5010 u102 102),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R Z5604 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R Z6937 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z500,(R Z4526 u102 102),Z500,Z500⟩,⟨(R u121 Z1265 121),(R Z5266 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z5746 u102 102) u127 127),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3386,Z7107,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z4809,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),Z5405,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2605,Z6743,Z2605,Z2605⟩,⟨Z3615,(R Z7250 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z7588 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z4946,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1813 u100 100),(R (R (R Z5530 u29 29) u93 93) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2850,Z6863,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5044,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,Z5639,Z2048,Z2048⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6995 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z545,Z4662,Z545,Z545⟩,⟨Z1322,(R Z5312 u127 127),Z1322,Z1322⟩,⟨(R Z2427 u45 45),(R Z5815 u127 127),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3437,Z7142,Z3437,Z3437⟩⟩,⟨⟨Z771,Z4829,Z771,Z771⟩,⟨Z1563,(R Z5432 u102 102),Z1563,Z1563⟩,⟨(R u116 Z2645 116),Z6763,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3653,(R Z7293 u80 80),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7302 u80 80),(R u1 Z5 1)⟩,⟨Z777,Z4835,Z777,Z777⟩,⟨Z1585,Z5440,Z1585,Z1585⟩,⟨Z2652,Z6771,Z2652,Z2652⟩⟩,⟨⟨(R u84 Z179 84),Z3883,(R Z7594 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z1001 84),(R Z4954 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,(R (R (R Z5537 u29 29) u93 93) u102 102),Z1819,Z1819⟩,⟨Z2863,Z6875,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),Z4359,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5050 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z5646 u127 127),Z2055,Z2055⟩,⟨(R u126 Z3203 126),Z7017,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z557,Z4683,Z557,Z557⟩,⟨(R Z1337 u122 122),Z5321,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u109 Z2438 109),(R Z5842 u127 127),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3447,Z7153,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R Z7422 u80 80),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4857 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1641,(R (R Z5463 u102 102) u127 127),Z1641,Z1641⟩,⟨Z2719,Z6794,Z2719,Z2719⟩⟩,⟨⟨Z287,Z3976,(R Z7689 u28 28),Z287⟩,⟨(R u84 Z1017 84),(R (R Z4975 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1925,Z1925⟩,⟨(R u116 Z2910 116),Z6898,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4403 u29 29) u93 93),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1198,(R Z5211 u102 102),Z1198,Z1198⟩,⟨Z2209,(R Z5699 u100 100),Z2209,Z2209⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),Z4746,(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨Z1372,Z5343,Z1372,Z1372⟩,⟨(R u57 Z2515 57),Z5869,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,(R Z7194 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R Z7460 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z4895,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),(R Z5498 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2770 u125 125),Z6821,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4060,(R Z7740 u28 28),(R u7 Z317 7)⟩,⟨Z1079,(R Z4995 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R Z5587 u100 100) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4466 u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1223,(R (R Z5232 u29 29) u93 93),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5734 u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3357,(R Z7077 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z684,(R Z4783 u127 127),Z684,Z684⟩,⟨(R u84 Z1422 84),(R Z5368 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6731,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3564,Z7226,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R Z7524 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4932,Z928,Z928⟩,⟨Z1768,(R (R Z5517 u29 29) u93 93),Z1768,Z1768⟩,⟨Z2832,(R Z6847 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z334,Z4245,Z7777,Z334⟩,⟨Z1125,Z5026,Z1125,Z1125⟩,⟨Z2024,Z5620,Z2024,Z2024⟩,⟨(R u121 Z3048 121),(R Z6949 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,(R Z4547 u102 102),Z518,Z518⟩,⟨(R Z1282 u93 93),Z5282,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5751 u102 102) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3415,Z7121,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2629,Z6750,Z2629,Z2629⟩,⟨Z3632,Z7257,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,Z7346,(R u1 Z11 1)⟩,⟨Z782,(R Z4842 u100 100),Z782,Z782⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5449 u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2658,(R Z6779 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3899,Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4960,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2874,Z6885,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5055 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5654 u100 100) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7039,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z575,Z4702,Z575,Z575⟩,⟨Z1341,(R (R (R Z5328 u29 29) u93 93) u100 100),Z1341,Z1341⟩,⟨(R u46 Z2456 46),Z5848,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3471,Z7164,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7434 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4874,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,Z5478,Z1654,Z1654⟩,⟨(R (R Z2743 u54 54) u61 61),Z6799,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z3998,(R Z7696 u28 28),(R Z296 u102 102)⟩,⟨(R Z1049 u29 29),(R Z4979 u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1931,(R (R Z5575 u29 29) u93 93),Z1931,Z1931⟩,⟨Z2920,Z6904,Z2920,Z2920⟩⟩,⟨⟨Z454,(R (R Z4413 u29 29) u93 93),Z454,Z454⟩,⟨Z1206,Z5218,Z1206,Z1206⟩,⟨(R Z2214 u44 44),(R Z5703 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩,⟨⟨(R u109 Z632 109),(R Z4750 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1378,Z5348,Z1378,Z1378⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7199 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3822,(R Z7467 u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z4899,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R Z5502 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),(R Z6829 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4088,(R Z7745 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5000 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5595 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6925,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z485 106),(R Z4486 u100 100),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1228,(R (R Z5247 u100 100) u102 102),Z1228,Z1228⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5738 u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3375,Z7090,Z3375,Z3375⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4793,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1426,Z5384,Z1426,Z1426⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6735,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3572,Z7231,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,Z7541,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),(R Z4936 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1779,(R (R (R (R Z5521 u29 29) u93 93) u100 100) u102 102),Z1779,Z1779⟩,⟨Z2837,Z6853,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R Z4265 u100 100),Z7798,(R u7 Z338 7)⟩,⟨Z1129,Z5037,Z1129,Z1129⟩,⟨Z2036,Z5632,Z2036,Z2036⟩,⟨(R Z3069 u127 127),Z6965,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z525,Z4609,Z525,Z525⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5302 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2409,Z5802,Z2409,Z2409⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4820 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R (R Z5425 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2635 u52 52),(R Z6754 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,Z7262,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R (R Z7401 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4847 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,(R (R Z5453 u100 100) u127 127),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6783 u28 28) u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3931 u102 102),Z7617,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4965 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R (R Z5556 u29 29) u93 93),Z1871,Z1871⟩,⟨Z2878,Z6889,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4387 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),(R Z5197 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5660 u100 100) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u126 Z3301 126),(R Z7043 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4734,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1362 u28 28),(R (R Z5334 u29 29) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5852 u127 127),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3488,(R Z7178 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R (R Z7446 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z869,Z4887,Z869,Z869⟩,⟨(R Z1658 u80 80),Z5489,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2755,Z6809,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),Z4014,Z7707,(R u7 Z304 7)⟩,⟨Z1062,Z4985,Z1062,Z1062⟩,⟨(R u46 Z1939 46),(R (R Z5579 u29 29) u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2924,Z6908,Z2924,Z2924⟩⟩,⟨⟨(R u106 Z470 106),(R Z4423 u100 100),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1212,(R (R Z5222 u29 29) u93 93),Z1212,Z1212⟩,⟨(R u108 Z2223 108),(R (R Z5707 u100 100) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,Z7067,Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4773 u102 102),Z653,Z653⟩,⟨Z1386,(R Z5356 u100 100),Z1386,Z1386⟩,⟨(R u121 Z2544 121),Z6717,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3528,Z7210,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7478 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z4903 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1724,(R Z5507 u127 127),Z1724,Z1724⟩,⟨(R Z2821 u102 102),Z6834,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4118 u127 127),(R Z7751 u28 28),(R u71 Z326 71)⟩,⟨Z1107,(R Z5007 u102 102),Z1107,Z1107⟩,⟨(R u71 Z2012 71),(R Z5601 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6933 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,(R (R Z4512 u100 100) u127 127),Z496,Z496⟩,⟨(R u57 Z1244 57),(R Z5261 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u109 Z2336 109),(R (R Z5742 u102 102) u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3382,Z7100,Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z4802 u102 102),Z705,Z705⟩,⟨Z1432,Z5400,Z1432,Z1432⟩,⟨(R u116 Z2598 116),Z6740,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3611,Z7243,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z7578 u28 28),Z141⟩,⟨(R u84 Z945 84),(R Z4941 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,(R (R (R Z5527 u29 29) u93 93) u100 100),Z1790,Z1790⟩,⟨Z2843,Z6858,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),(R Z4310 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5041 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2043,Z5636,Z2043,Z2043⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6992 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z541,(R Z4618 u127 127),Z541,Z541⟩,⟨Z1317,Z5308,Z1317,Z1317⟩,⟨(R Z2423 u45 45),(R Z5810 u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3430,(R Z7136 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4824 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R (R Z5429 u29 29) u93 93),Z1559,Z1559⟩,⟨(R u116 Z2642 116),Z6758,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,Z7271,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7414 u80 80),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z4853 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,(R Z5459 u102 102),Z1633,Z1633⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6787 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z268,Z3963,(R Z7647 u28 28),Z268⟩,⟨(R u84 Z1013 84),(R (R Z4970 u29 29) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u109 Z1908 109),(R (R Z5567 u29 29) u93 93),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6893,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4396 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1186,(R Z5207 u127 127),Z1186,Z1186⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z5676 u100 100),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z7047,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R Z4740 u102 102),Z599,Z599⟩,⟨(R Z1366 u28 28),(R (R Z5338 u29 29) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5864,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3495,(R Z7189 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,(R (R Z7452 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z884,Z4891,Z884,Z884⟩,⟨(R u1 Z1672 1),(R Z5493 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,Z6813,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z310 7),Z4038,(R Z7734 u28 28),(R u7 Z310 7)⟩,⟨(R Z1074 u93 93),Z4989,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1981 7),(R (R (R Z5583 u29 29) u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6916,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z477,Z4447,Z477,Z477⟩,⟨(R u84 Z1219 84),(R (R Z5228 u29 29) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,(R Z5721 u102 102),Z2233,Z2233⟩,⟨Z3351,(R (R Z7072 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z663,Z4779,Z663,Z663⟩,⟨Z1391,(R (R Z5362 u100 100) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2551 121),Z6723,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,Z7219,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7502 u28 28),(R u65 Z70 65)⟩,⟨Z909,(R Z4925 u100 100),Z909,Z909⟩,⟨(R u106 Z1758 106),(R (R Z5512 u29 29) u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2828,(R Z6841 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z330 71),Z4218,(R Z7760 u28 28),(R u71 Z330 71)⟩,⟨Z1114,(R (R Z5011 u102 102) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z5605 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z6939 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,(R Z4527 u102 102),Z503,Z503⟩,⟨(R u121 Z1270 121),(R (R Z5267 u102 102) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5747 u102 102),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3388,(R Z7108 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z4810,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1437 84),(R Z5407 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2611 u122 122),Z6745,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3616,(R Z7251 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,Z3875,(R Z7589 u28 28),Z163⟩,⟨Z969,Z4947,Z969,Z969⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5531 u29 29) u93 93) u100 100) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2851,Z6864,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z363 71),Z4345,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5046 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2049,Z5640,Z2049,Z2049⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z6996 u28 28),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z546,Z4666,Z546,Z546⟩,⟨Z1326,(R (R Z5313 u29 29) u93 93),Z1326,Z1326⟩,⟨(R u109 Z2428 109),(R Z5816 u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3441,Z7145,Z3441,Z3441⟩⟩,⟨⟨Z773,Z4831,Z773,Z773⟩,⟨Z1571,Z5434,Z1571,Z1571⟩,⟨(R u116 Z2646 116),(R Z6764 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3654,(R Z7294 u80 80),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z7310 u28 28),(R u1 Z6 1)⟩,⟨Z779,Z4836,Z779,Z779⟩,⟨(R Z1600 u93 93),Z5441,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2655,Z6772,Z2655,Z2655⟩⟩,⟨⟨(R u84 Z184 84),Z3884,(R Z7596 u28 28),(R u84 Z184 84)⟩,⟨(R u84 Z1002 84),(R Z4955 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,(R (R (R Z5538 u29 29) u93 93) u102 102),Z1822,Z1822⟩,⟨Z2864,Z6877,Z2864,Z2864⟩⟩,⟨⟨(R Z386 u80 80),Z4362,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1163 71),Z5051,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2064,(R Z5649 u127 127),Z2064,Z2064⟩,⟨(R u126 Z3208 126),Z7019,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4686,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),Z5324,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u109 Z2440 109),Z5843,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3449,Z7155,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R Z7427 u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4869,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1643,Z5475,Z1643,Z1643⟩,⟨Z2735,Z6795,Z2735,Z2735⟩⟩,⟨⟨Z290,Z3982,(R Z7690 u28 28),Z290⟩,⟨Z1023,(R (R Z4976 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u46 Z1926 46),(R (R Z5572 u29 29) u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u116 Z2911 116),Z6900,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z440,(R (R Z4407 u29 29) u93 93),Z440,Z440⟩,⟨Z1202,Z5213,Z1202,Z1202⟩,⟨(R Z2210 u44 44),(R Z5700 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3320,Z7055,Z3320,Z3320⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4747,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1373,Z5345,Z1373,Z1373⟩,⟨(R u57 Z2516 57),(R Z5870 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3505,(R Z7195 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R Z7461 u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z4896,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),Z5499,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2771 u125 125),Z6822,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4065 u29 29) u93 93),(R Z7741 u28 28),(R u71 Z318 71)⟩,⟨Z1082,(R Z4997 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5591 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6921,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4467 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1225 84),(R (R Z5233 u29 29) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5735 u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3359,(R Z7079 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z686,(R (R Z4785 u29 29) u93 93),Z686,Z686⟩,⟨Z1423,(R Z5370 u102 102),Z1423,Z1423⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6732,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3566,Z7227,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R Z7526 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z4933,Z932,Z932⟩,⟨Z1770,(R (R Z5518 u29 29) u93 93),Z1770,Z1770⟩,⟨Z2833,Z6848,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z335 7),Z4246,Z7781,(R u7 Z335 7)⟩,⟨Z1126,Z5027,Z1126,Z1126⟩,⟨Z2030,Z5621,Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6954,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨Z1288,(R Z5284 u127 127),Z1288,Z1288⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),(R (R Z5752 u102 102) u127 127),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,⟨Z3417,Z7123,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4815 u29 29) u93 93) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3633,Z7258,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7355 u28 28),(R u1 Z12 1)⟩,⟨Z783,(R Z4844 u100 100),Z783,Z783⟩,⟨(R Z1604 u127 127),(R Z5450 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2659,(R Z6780 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,Z7607,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4961,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5552 u29 29) u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2875 u127 127),(R Z6886 u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4376 u29 29) u93 93) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1171 71),(R Z5056 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5656 u100 100) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7040,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4706 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1355,(R (R (R Z5329 u29 29) u93 93) u102 102),Z1355,Z1355⟩,⟨(R u46 Z2458 46),(R Z5849 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3472,Z7166,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z7437 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4883,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1655 u80 80),Z5479,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6801,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4002 u100 100),Z7698,(R Z297 u102 102)⟩,⟨Z1050,(R Z4980 u102 102),Z1050,Z1050⟩,⟨(R u46 Z1933 46),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u116 Z2921 116),Z6905,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z461,(R (R Z4415 u29 29) u93 93),Z461,Z461⟩,⟨(R Z1207 u20 20),Z5219,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2220 108),(R (R Z5704 u100 100) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3327,Z7061,Z3327,Z3327⟩⟩,⟨⟨(R u109 Z638 109),Z4769,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1379,Z5349,Z1379,Z1379⟩,⟨(R u121 Z2538 121),Z6714,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7203,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z7469 u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4900 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1706 u105 105),Z5503,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u126 Z2809 126),Z6830,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4094,(R Z7747 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5001 u100 100) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5596 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z6927,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4499 u100 100),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1232,(R Z5251 u100 100),Z1232,Z1232⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5739 u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3376,Z7096,Z3376,Z3376⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4796,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u84 Z1428 84),Z5385,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2589 116),Z6737,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3579,Z7237,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,Z7547,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z4937,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R (R (R Z5523 u29 29) u93 93) u100 100),Z1787,Z1787⟩,⟨Z2838,Z6855,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z339 7),(R Z4269 u102 102),Z7826,(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5038,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z5633,Z2038,Z2038⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z535,Z4610,Z535,Z535⟩,⟨(R (R Z1312 u28 28) u58 58),Z5303,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2411,Z5803,Z2411,Z2411⟩,⟨Z3425,(R Z7131 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4821 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1547 u93 93),(R (R Z5426 u29 29) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2637 u52 52),Z6755,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3644,Z7265,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R Z7402 u80 80),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z4848 u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5455 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2697 116),(R Z6784 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3939,(R Z7633 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z4966 u29 29) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1893 u45 45),(R (R Z5557 u29 29) u93 93),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2888,Z6890,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4393 u29 29) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1177,Z5201,Z1177,Z1177⟩,⟨(R u57 Z2097 57),(R (R Z5661 u100 100) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),Z7044,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4735,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1363 u28 28),(R (R Z5335 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2485 108),Z5857,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3489,Z7179,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R (R Z7447 u28 28) u80 80),(R u65 Z33 65)⟩,⟨Z873,(R Z4888 u127 127),Z873,Z873⟩,⟨Z1659,Z5490,Z1659,Z1659⟩,⟨Z2757,Z6810,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),Z4022,Z7713,(R u7 Z305 7)⟩,⟨(R Z1070 u93 93),Z4986,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z1942 46),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2928,Z6909,Z2928,Z2928⟩⟩,⟨⟨Z472,(R Z4426 u102 102),Z472,Z472⟩,⟨(R u84 Z1213 84),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2224 108),(R Z5718 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,(R Z7068 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z654,Z4775,Z654,Z654⟩,⟨Z1388,(R Z5358 u100 100),Z1388,Z1388⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z7212,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R Z7482 u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4921,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1728,(R Z5508 u127 127),Z1728,Z1728⟩,⟨Z2825,Z6836,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4197 u29 29) u93 93),(R Z7753 u28 28),(R u71 Z327 71)⟩,⟨Z1108,(R Z5008 u102 102),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R Z5602 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R Z6934 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z497,(R Z4518 u102 102),Z497,Z497⟩,⟨(R u57 Z1245 57),(R Z5263 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z5743 u102 102),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3384,Z7102,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4806,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,(R Z5402 u127 127),Z1433,Z1433⟩,⟨(R u116 Z2599 116),Z6741,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3612,(R Z7248 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z156,Z3864,Z7579,Z156⟩,⟨(R u84 Z947 84),Z4943,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R (R (R Z5528 u29 29) u93 93) u100 100),Z1791,Z1791⟩,⟨Z2848,Z6860,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4313 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5042,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R Z5637 u127 127),Z2044,Z2044⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6993 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z543,Z4650,Z543,Z543⟩,⟨Z1319,(R Z5309 u127 127),Z1319,Z1319⟩,⟨(R Z2425 u45 45),Z5811,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3433,Z7138,Z3433,Z3433⟩⟩,⟨⟨Z764,(R (R (R Z4825 u29 29) u93 93) u127 127),Z764,Z764⟩,⟨Z1560,(R (R (R Z5430 u29 29) u93 93) u127 127),Z1560,Z1560⟩,⟨(R u116 Z2643 116),Z6759,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,Z7273,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7415 u80 80),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R Z4854 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,(R Z5460 u102 102),Z1634,Z1634⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6788 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z269,Z3967,(R Z7651 u28 28),Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4972 u29 29) u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u109 Z1911 109),(R (R Z5568 u29 29) u93 93),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4397 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R (R Z5208 u29 29) u93 93),Z1191,Z1191⟩,⟨Z2189,(R Z5687 u100 100),Z2189,Z2189⟩,⟨(R Z3315 u127 127),Z7048,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z620 u29 29),Z4742,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1368,(R (R (R Z5339 u29 29) u93 93) u127 127),Z1368,Z1368⟩,⟨Z2507,Z5866,Z2507,Z2507⟩,⟨Z3498,(R Z7191 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R Z7454 u80 80),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4892,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1674 1),Z5494,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2766 u125 125),Z6815,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4039,(R Z7735 u28 28),(R u7 Z314 7)⟩,⟨(R Z1075 u93 93),(R Z4990 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1984 7),(R (R Z5584 u29 29) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6917 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z478,Z4449,Z478,Z478⟩,⟨(R u84 Z1220 84),(R (R Z5229 u29 29) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2234,(R (R Z5724 u102 102) u127 127),Z2234,Z2234⟩,⟨Z3352,(R Z7073 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u46 Z667 46),Z4780,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1392,(R Z5364 u102 102),Z1392,Z1392⟩,⟨Z2556,Z6724,Z2556,Z2556⟩,⟨Z3548,Z7220,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R Z7512 u28 28),(R u65 Z71 65)⟩,⟨Z910,(R Z4926 u102 102),Z910,Z910⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5514 u29 29) u93 93),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2829,(R Z6842 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z331 71),Z4226,(R Z7762 u28 28),(R u71 Z331 71)⟩,⟨Z1118,Z5023,Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z5606 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z6940 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z509,(R Z4539 u102 102),Z509,Z509⟩,⟨(R u121 Z1271 121),Z5279,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5748 u102 102),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3390,Z7111,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4811,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),Z5409,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2613,Z6747,Z2613,Z2613⟩,⟨Z3617,(R Z7252 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z7590 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),Z4949,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1815 u100 100),(R (R (R Z5533 u29 29) u93 93) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2852,Z6866,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z364 71),Z4347,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5047,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5642 u127 127),Z2052,Z2052⟩,⟨(R u108 Z3116 108),(R Z7000 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z547,Z4667,Z547,Z547⟩,⟨Z1328,(R Z5315 u100 100),Z1328,Z1328⟩,⟨(R u109 Z2429 109),Z5838,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3443,Z7147,Z3443,Z3443⟩⟩,⟨⟨Z774,Z4832,Z774,Z774⟩,⟨(R Z1574 u29 29),Z5436,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2647 116),Z6766,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3656,(R (R Z7297 u28 28) u80 80),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39976 ok39976)
