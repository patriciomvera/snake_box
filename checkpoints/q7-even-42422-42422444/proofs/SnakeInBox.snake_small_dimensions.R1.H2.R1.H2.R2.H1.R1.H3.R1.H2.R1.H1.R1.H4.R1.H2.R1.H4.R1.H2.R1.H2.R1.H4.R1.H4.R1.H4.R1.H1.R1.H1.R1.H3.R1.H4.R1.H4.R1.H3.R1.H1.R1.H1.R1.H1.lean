import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s36546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 1053947873035026456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 981886979791339578) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164155175485482) (lf 7305604289999667413014) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 106507) (lf 105562176487448) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 1053942375476805660) (lf 129205167038635) (lf 129205167038635)) (node (lf 13960298636) (lf 8412697199984778100822) (lf 13960298636) (lf 13960298636)) (node (lf 9445818464107209818288) (lf 8781559988681230073878) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1204243) (lf 98965375418420) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 7379535393577343860780) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 7674539163777948139528) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3252619) (lf 936836690403262496) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 1026940568519524363) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 8855419039062914973748) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 675616914483101708) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 7453376415266868084784) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 1035947767908483096) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 7896107289032050409536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 6272631657866327261206) (lf 1941733) (lf 1941733))) (node (node (lf 774698310208405636) (lf 100064618266652) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351104630041640972) (lf 1035933474257109020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 1080983764853325914) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 7453277323980437848090) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 15944596496403) (lf 1026920777309929483) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170915) (lf 963864884700430380) (lf 12148170915) (lf 12148170915)) (node (lf 1761481) (lf 7305658325498614562824) (lf 1761481) (lf 1761481)) (node (lf 3178765) (lf 891802893152731172) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 131948912312331) (lf 6375596055) (lf 6375596055)) (node (lf 103366643826842) (lf 9150422830154240180278) (lf 103366643826842) (lf 103366643826842)) (node (lf 15839568098) (lf 7305649320498383061004) (lf 15839568098) (lf 15839568098)) (node (lf 3522869) (lf 1071967774337515594) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 810742494416699420) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 9150566950839874437184) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090831) (lf 765694404588814358) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 125353386082332) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1053959967663112220) (lf 4228259887) (lf 4228259887)) (node (lf 14027448521) (lf 1080992560946430048) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 828753601639006240) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 1080966174479351866) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 9150611975841031946284) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244826) (lf 1071931485487398920) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 6442680344) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638576148527) (lf 9150548930943806783542) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941383) (lf 7453376395475658784780) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375425) (lf 111057654333508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 963869282075574300) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175328513094792527882) (lf 8412679177889687191624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856913457) (lf 101165136936982) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 981879282806915083) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 1080989262411497500) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728659) (lf 828743704423596040) (lf 1728659) (lf 1728659)) (node (lf 16577847519) (lf 101165807730720) (lf 16577847519) (lf 16577847519))) (node (node (lf 1261025489527685128) (lf 981894678989979720) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107957927) (lf 7379562419573154644020) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070935) (lf 6493920523659648335884) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 936842186350641194) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 100062001020952) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 8855473083357955145782) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642341) (lf 7305631310497920057364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 8781587038866296668234) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 109957605818392) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 9150566947541339553850) (lf 55530236715075) (lf 55530236715075)) (node (lf 129207851638955) (lf 6125039690877872898070) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 6442647559) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 963872580610506780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1035945568885276758) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1071939182069088278) (lf 974931) (lf 974931))) (node (node (lf 5570256915) (lf 1080962875676033076) (lf 5570256915) (lf 5570256915)) (node (lf 16174686353) (lf 9150422824656682041388) (lf 16174686353) (lf 16174686353)) (node (lf 16577716439) (lf 720650711330979848) (lf 16577716439) (lf 16577716439)) (node (lf 3350935) (lf 765702103586127908) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1080983764853276683) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 1053941275965521972) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 675616916899020812) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 7674755358550294872112) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 128649974775832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 8486403099391829803072) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 7453223278585886048278) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 105562176487452) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 963880277192015900) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 84669375217690) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029701) (lf 1080963975456096310) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388627) (lf 8412697176895033917484) (lf 12282388627) (lf 12282388627)) (node (lf 16644751560) (lf 792708305771692040) (lf 16644751560) (lf 16644751560)) (node (lf 3293453) (lf 7305676356389798494246) (lf 3293453) (lf 3293453))) (node (node (lf 14966595743) (lf 1053967664244621323) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 8633941017687197483062) (lf 12953559227) (lf 12953559227)) (node (lf 15839568036) (lf 828755799320117260) (lf 15839568036) (lf 15839568036)) (node (lf 3473719) (lf 114354578554942) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 900814488306286620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1080969471202164800) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194319) (lf 765694407004733462) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302663) (lf 126450682527755) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 1026940568519524380) (lf 7449468971) (lf 7449468971)) (node (lf 14027399313) (lf 9150621013826612281444) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161192) (lf 7674593220167616217120) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118209782145171) (lf 981890280943468608) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163571364) (lf 9150666019036560490540) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794653) (lf 7674755336560062316552) (lf 794653) (lf 794653)) (node (lf 3326231) (lf 7453376409769309945894) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293657) (lf 131948911755288) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732412989545260630046) (lf 8634058111277509328950) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108016365720846534) (lf 909804097522712588) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3522881) (lf 130849266532420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 100064618266635) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 1035926877187244060) (lf 101166882259080) (lf 101166882259080)) (node (lf 15772278987) (lf 1026930672914923592) (lf 15772278987) (lf 15772278987)) (node (lf 1657386792662138928) (lf 909809593067536406) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436219409) (lf 1053936877918584843) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1117019159478976540) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 5903633718300100444168) (lf 14698569923) (lf 14698569923)) (node (lf 17181819102) (lf 891800691847708704) (lf 17181819102) (lf 17181819102))) (node (node (lf 50031738740763) (lf 1026930672914726923) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802102669463) (lf 8855301945472603127860) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 7305577262904345001996) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 8781541985277836836906) (lf 3309861) (lf 3309861))) (node (node (lf 2886000675) (lf 900822184887795736) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620096901280) (lf 8043645209526441345082) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 13282196226605860044900) (lf 7305676346494193844244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260747)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 1117002666804314136) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 1080966172667281466) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062978719843958954) (lf 720658407912374294) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1155085) (lf 125353386082328) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 1053944574500093980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 8486529212276024311894) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 828752501724708890) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 864791193073483830) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8486367059599694495788) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 8191075019440519381000) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 125351037239307) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 8855464075059188760628) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 7305604284502109274124) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 108863999754308) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1053967664244621336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 963875879816708160) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076833839) (lf 6494001593950499291158) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385031) (lf 117656804573212) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 1035937872303685660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 9150666044325327929434) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 936833391868379162) (lf 2040055) (lf 2040055))) (node (node (lf 98966046916740) (lf 981886979388424203) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482805) (lf 9150566939844758159404) (lf 1482805) (lf 1482805)) (node (lf 6107521051) (lf 936849886690279432) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 7674638259462424887334) (lf 3244303) (lf 3244303))) (node (node (lf 999887088878043286) (lf 94560953008152) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953559213) (lf 8486403093894271664182) (lf 12953559213) (lf 12953559213)) (node (lf 57731273252903) (lf 792710507210866700) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 1071965570347876414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 1026915279751708700) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 8855464081656258527296) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411994799) (lf 7453277321781414592534) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695919) (lf 131948911755275) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1117012562409111580) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 140754200477880) (lf 765699902146953248) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 963870386419851398) (lf 1035933474257108999) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 846777897163456660) (lf 8486322028001467220020) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690034719) (lf 999873891047030792) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162395) (lf 936839988938145830) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972919820304) (lf 94564442800152) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926223028256) (lf 1035927976699232310) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 6272568606372032331796) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227973) (lf 8781560015069509140550) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523915) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 837769590141796380) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 1117002666804510792) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419363537) (lf 7453376400973216923670) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940557) (lf 837768495797583924) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 810742497369554988) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 2105537) (lf 999887084515262496) (lf 2105537) (lf 2105537))) (node (node (lf 85232590957989897410068490) (lf 1026938371845161046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986675685277846) (lf 8855337974269622157364) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510223393) (lf 666609717644263436) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 909828291610361904) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 1053944574500093976) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8043681238323460374586) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028488) (lf 7453376399873705295892) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 1035945568885194776) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 8634112156672061128762) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 7674566193072293806102) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605194) (lf 136348502523928) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 963875879145439260) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9150666042126304673878) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 828755800259641370) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 981884780365135883) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 8043681230626878980140) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 828752500516749320) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 936838887815807012) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 128651921014880) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648939) (lf 9150666023434607001652) (lf 103916399648939) (lf 103916399648939)) (node (lf 57731139018789) (lf 720652910756888588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 936857586492899398) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1080990361923141656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 981890278326222912) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503521126143398363182) (lf 7453232285785140805654) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187979) (lf 9060483100) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488437388) (lf 981902372551442460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843385361) (lf 1117018059967332448) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023655) (lf 7305649331493499338784) (lf 2023655) (lf 2023655))) (node (node (lf 47830836387863) (lf 102263910301754) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 1080958476085887020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 909801896486141960) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 909828290939273254) (lf 3178773) (lf 3178773))) (node (node (lf 53328528793625) (lf 105557411463192) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356244527) (lf 963870382258569270) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798886) (lf 891789696731430924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 999907975236206660) (lf 3244351) (lf 3244351)))) (node (node (node (lf 738671712145571973) (lf 3506553) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11879620745) (lf 819754091852234780) (lf 11879620745) (lf 11879620745)) (node (lf 14027399305) (lf 9150620994035402981440) (lf 14027399305) (lf 14027399305)) (node (lf 16040911023) (lf 101165136642070) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 810742494416699403) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 131948912312348) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 6124949611188743929864) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17181802684) (lf 792721499911225376) (lf 17181802684) (lf 17181802684))) (node (node (lf 18143619768329) (lf 1116998268757737479) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 8043618184630142189620) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 5903624713299868942348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 891813892698193962) (lf 3293467) (lf 3293467))) (node (node (lf 12886220958) (lf 1116987273641295896) (lf 12886220958) (lf 12886220958)) (node (lf 106115557171361) (lf 8486529194683838267446) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498697) (lf 8191029990041315360788) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211591) (lf 8781650087062056714310) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490004101) (lf 98965106622488) (lf 13490004101) (lf 13490004101)) (node (lf 90068884532267569981440010) (lf 981884780365135900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027415693) (lf 8855473093253559795784) (lf 14027415693) (lf 14027415693)) (node (lf 141303419117745) (lf 8781541974282720559126) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879587985) (lf 900818886352863243) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 8043600165833586163756) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 6125012661583527231496) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 1117010364392734806) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288719541) (lf 9150548929844295155764) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181475939) (lf 6124994649384040972300) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 936845484885524528) (lf 3195179) (lf 3195179))) (node (node (lf 12013854883) (lf 981890277923356696) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 8855337977568157040698) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 7674755343157132083220) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3277139))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1080969471201902616) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 7453178242589612261398) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 109960223064088) (lf 221195) (lf 221195)) (node (lf 102816082649251) (lf 1080963973643681820) (lf 102816082649251) (lf 102816082649251)) (node (lf 129756332376204) (lf 8486484176279750525014) (lf 129756332376204) (lf 129756332376204)) (node (lf 1153054011731607728) (lf 936831192845123606) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1543675923) (lf 1026919680147488820) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 8043618180232095678508) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134471) (lf 693629116385280008) (lf 14430134471) (lf 14430134471)) (node (lf 3260675) (lf 8781587015776552484896) (lf 3260675) (lf 3260675))) (node (node (lf 2214830107) (lf 1026940571136852058) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 9150566944242804670516) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 7305586270103599759372) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 7674737344151785357360) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 1080983764853276696) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 8043681241621995257920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 6493992586751244533782) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 100059182235659) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 1053947873035026460) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1117012562409160794) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 891813891624452122) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029715) (lf 1035927978913873974) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 8486466138791496826924) (lf 12148170899) (lf 12148170899)) (node (lf 2040023) (lf 7674593206973476683784) (lf 2040023) (lf 2040023)) (node (lf 3195149) (lf 8781541981979301953572) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 136348502524000) (lf 6375858207) (lf 6375858207)) (node (lf 103366643761306) (lf 7379562420672666271798) (lf 103366643761306) (lf 103366643761306)) (node (lf 129757741858980) (lf 738667311682322444) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359031) (lf 114361558171728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 819749693805658140) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1026926274868412480) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 7305676347593705472022) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 125351036682251) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 1080981565829988380) (lf 7449485359) (lf 7449485359)) (node (lf 16174948559) (lf 1117021358502264928) (lf 16174948559) (lf 16174948559)) (node (lf 16577650871) (lf 747685503234785312) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 1116994971229945914) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 8855473077860397006892) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410617757850) (lf 7674737322161552801800) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 936839987327385638) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 125351036682264) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 981884780768084022) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805726941351) (lf 7674737324360576057356) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408193) (lf 999913472794427460) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 981883680853491740) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385788735498) (lf 981894676372734024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856716849) (lf 1071957876451164182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 94564442800135) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 1117018059967332380) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698602707) (lf 7305577260705321746440) (lf 14698602707) (lf 14698602707)) (node (lf 140753999085790) (lf 891813892027105312) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1261025489527668744) (lf 981894679258415176) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107957911) (lf 8043645206227906461748) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070927) (lf 828743704692031500) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 936842186350690346) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1026920777309929496) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 9150620988537844842550) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454227529) (lf 8191075026037589147668) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162443) (lf 999913473465630800) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 55528894275589) (lf 1026930672914726936) (lf 55528894275589) (lf 55528894275589)) (node (lf 1459221259681833026) (lf 1026922976333529146) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1071986469458690250) (lf 6272613643467817746454) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269899) (lf 9060483096) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 981886979388424220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1053959967663194198) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 6125039693076896153626) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1080962874132037643) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 7379562415175108132908) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038103) (lf 720650711733633032) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 7305703376888051138596) (lf 3449251) (lf 3449251))) (node (node (lf 2214830101) (lf 1117012563684425818) (lf 2214830101) (lf 2214830101)) (node (lf 1116998273120780468) (lf 1080962874132398132) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15504007363) (lf 8781325796003048243212) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 936845486496284720) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 131948912312344) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 8855337980866691924032) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929871) (lf 7674584207470803320854) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253963) (lf 105557411463179) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 981894675969933340) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8634112174264247173210) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 7453376403172240179226) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182728842672787832836) (lf 1116992772206690358) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824099) (lf 8486484153190006341676) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 792708308187611144) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 7674611237864660615206) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 1080989262411497483) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 8043681236124437119030) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 7305676342096147333132) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 6979878974) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 963864884028997660) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 1116998268757999680) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194287) (lf 8781415873493153955862) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695879) (lf 126453166161948) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1035947767908483100) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 8855491123045232099428) (lf 16174948497) (lf 16174948497)) (node (lf 25233924214) (lf 8191102054232423186464) (lf 25233924214) (lf 25233924214))) (node (node (lf 819742003734659206) (lf 105562176749632) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846777897163571348) (lf 7896026217641687826484) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 191321466421276) (lf 909801898499457032) (lf 191321466421276) (lf 191321466421276)) (node (lf 3408153) (lf 7674737338654227218470) (lf 3408153) (lf 3408153))) (node (node (lf 53330676293649) (lf 136347495137304) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581121) (lf 8855419040162426601526) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 936825695286984716) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 7674755370644922777670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 102263641554955) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1053941275965161500) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1035937872303882312) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792259289136) (lf 936831191234412566) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 9731940489) (lf 1080958476085461003) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1080992560946429980) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 16510730462) (lf 87967910051872) (lf 16510730462) (lf 16510730462))) (node (node (lf 85231410240267290920763402) (lf 1035937874518523976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 8043681235024925491252) (lf 100617327796375) (lf 100617327796375)) (node (lf 1004422578034032798) (lf 7453151215494289850380) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162407) (lf 909820590197129258) (lf 3162407) (lf 3162407))) (node (node (lf 3422871587) (lf 102261024309272) (lf 3422871587) (lf 3422871587)) (node (lf 1153027620096835744) (lf 864793389479493690) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 13282160193960349040712) (lf 891813891221798932) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 981902372551442456) (lf 12148056227) (lf 12148056227)) (node (lf 1459221259681832964) (lf 1116994970223116346) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16175177963) (lf 720658408315027478) (lf 16175177963) (lf 16175177963))) (node (node (lf 80999653353768227677749252) (lf 126452897726488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1080966172666970140) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9150611998930776129622) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 738675008263716890) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 900819990092513334) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8633941012189639344172) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 720650714149552136) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 101166076461092) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 125353654517856) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629418) (lf 9150611980239078457396) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8634112179769926238370) (lf 7453178237092054122508) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 114361557975108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 1080989262411497496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7896134315035445444742) (lf 8486466149786613104704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13503521126143666995246) (lf 828753600967917590) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 647199) (lf 117653515763723) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 1053952271081603100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1035953265466703968) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 8781587012478017601562) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 102261024309255) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 1026915279752134700) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 101164197412872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 101166210334758) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 98959536390168) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 8855337975369133785142) (lf 12685058221) (lf 12685058221)) (node (lf 56631493189671) (lf 891813890684928012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473723) (lf 936859778536783934) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 1053936877918584860) (lf 11879637129) (lf 11879637129)) (node (lf 14027399367) (lf 9150611986836148224064) (lf 14027399367) (lf 14027399367)) (node (lf 16040943823) (lf 7674638250666331865110) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842271574581133446) (lf 131950724382748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 125351037239324) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 7305676353091263610912) (lf 2105581) (lf 2105581))) (node (node (lf 7896026205551422750854) (lf 1035933476472012864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 53332690001999) (lf 1071931485487693832) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 7305703380186586021930) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919787536) (lf 1026915279751708696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1441187619047604256) (lf 1053942375477149750) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 6493929535256949604372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293509) (lf 936857581124190278) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 9059926040) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831861283) (lf 864791188308672540) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 8486529204579442917448) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419363505) (lf 7674737329858134196246) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715081) (lf 837768490630152203) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 8486313016404165951532) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 7674521149379438624776) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018097) (lf 87967910101024) (lf 17249018097) (lf 17249018097))) (node (node (lf 120409073901723) (lf 1026938369496236043) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 8043744285419708792884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457250336) (lf 8781316788803793485836) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309863) (lf 936849889374634032) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 1116994970222805016) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 900822186498523194) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 7674737328758622568468) (lf 1925227) (lf 1925227)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1117010363385823256) (lf 11611185285) (lf 11611185285)) (node (lf 56630687883331) (lf 8855473085556978401338) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177957) (lf 8191075027137100775446) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940485) (lf 94560953008135) (lf 9731940485) (lf 9731940485)) (node (lf 26941055082509) (lf 981890277923356700) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1026940568519573594) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7674611231267590848538) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 100064618610742) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 900814489917128748) (lf 3691405331) (lf 3691405331)) (node (lf 122609976533143) (lf 738665112659066888) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 90166933356580) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 128649974775819) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 7379535399074901999670) (lf 103916399583387) (lf 103916399583387)) (node (lf 1603338648727339076) (lf 7305631306099873546252) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424565) (lf 108864000032838) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 1117019159478976536) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489704943750) (lf 8412697187890150195264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503516619794991923246) (lf 7674593214670058078230) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 6442680331) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 117654187327516) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1053968763756265568) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023639) (lf 7674584212968361459744) (lf 2023639) (lf 2023639))) (node (node (lf 47832447000599) (lf 1026922976333217803) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 1116987273641721900) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 936823494653018120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 936849888703545382) (lf 3227925) (lf 3227925))) (node (node (lf 18143888220177) (lf 109955994845208) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356244511) (lf 8412679167994082541622) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407143526599) (lf 891789696731480076) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 108858631045188) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 837768490630152220) (lf 12416491657) (lf 12416491657)) (node (lf 114362699792520) (lf 9150666030031676768320) (lf 114362699792520) (lf 114362699792520)) (node (lf 8855513644349823500462) (lf 891813891356016662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473613) (lf 819749693805658123) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 136347495694364) (lf 16040452263) (lf 16040452263)) (node (lf 1761491) (lf 6272523563778688778248) (lf 1761491) (lf 1761491)) (node (lf 17249001711) (lf 7305703374689027883040) (lf 17249001711) (lf 17249001711))) (node (node (lf 18143619751945) (lf 1116998269764829248) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 837768493180338228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 6051198665889813790732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 936849888971980842) (lf 3391773) (lf 3391773))) (node (node (lf 105563922088080) (lf 864790088797028376) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115557105825) (lf 8634103147273783115830) (lf 106115557105825) (lf 106115557105825)) (node (lf 66528037642343) (lf 675621314945531924) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227975) (lf 1071965570348154950) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13490069641) (lf 100064618266648) (lf 13490069641) (lf 13490069641)) (node (lf 102816082665643) (lf 100062001020956) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906463885) (lf 9150620998433449492552) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837136) (lf 7674755344256643710998) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14027071633) (lf 963869285364187188) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 819749696624312364) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 693629113969360904) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 891800694129475616) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621706) (lf 119853210615815) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416639157) (lf 981883681256456244) (lf 12416639157) (lf 12416639157)) (node (lf 6778806339) (lf 6272568601973985820684) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 891809487940780080) (lf 3244331) (lf 3244331))) (node (node (lf 15235080355) (lf 105559559241752) (lf 15235080355) (lf 15235080355)) (node (lf 6644359235) (lf 9150485882748046737466) (lf 6644359235) (lf 6644359235)) (node (lf 1630363545429098538) (lf 8781587009179482718228) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3342675))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 1116998268757737496) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 8634058113476532584506) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 8781343815899115896854) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 117656804573208) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 1116992771199516700) (lf 129205167055019) (lf 129205167055019)) (node (lf 15839346828) (lf 8855419057754612645974) (lf 15839346828) (lf 15839346828)) (node (lf 1153054011597390000) (lf 8781587010278994346006) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1812111379) (lf 1026919677798285323) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 837764095133827116) (lf 12953460881) (lf 12953460881)) (node (lf 14430134423) (lf 6125039683181291503624) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1035947770391609434) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 1026919677798645812) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789635) (lf 7453160222693544607756) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 891809490222497840) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 125351037239320) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 900825485033406528) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 828752501456273430) (lf 1941677) (lf 1941677))) (node (node (lf 253969) (lf 100064886702108) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 1080969471201902620) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 8486529214475047567450) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 101165405372442) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 1053942375476805643) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 9150548925446248644652) (lf 12550856883) (lf 12550856883)) (node (lf 16711868617) (lf 747672311913824264) (lf 16711868617) (lf 16711868617)) (node (lf 3244301) (lf 936838889426518052) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 136347495694347) (lf 10805829787) (lf 10805829787)) (node (lf 846779546229620890) (lf 8043645207327418089526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369781412) (lf 828753600296828940) (lf 15369781412) (lf 15369781412)) (node (lf 3408183) (lf 1071971072872398928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 837764092583575580) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 1035933474257371200) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194343) (lf 7453250300183650320406) (lf 16175194343) (lf 16175194343))) (node (node (lf 1433739) (lf 125353654517788) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1117010363385823260) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 1117024657037197408) (lf 132505178595529) (lf 132505178595529)) (node (lf 2039929) (lf 747685503637438496) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 900825487650652224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 9150620983040286703660) (lf 101716973625493) (lf 101716973625493)) (node (lf 794715) (lf 891787499989942280) (lf 794715) (lf 794715)) (node (lf 3277079) (lf 936839987327434790) (lf 3277079) (lf 3277079))) (node (node (lf 35736342700049) (lf 126450682527768) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893935505438) (lf 8412697182392592056374) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407143297191) (lf 891789699013197836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 114356189265988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 9059893259) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 98962489376796) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893198019) (lf 8486484168583169130568) (lf 13893198019) (lf 13893198019)) (node (lf 62129454063665) (lf 82470351912982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 94564442800139) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1053968763756265500) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 8191020976244990836744) (lf 14430134467) (lf 14430134467)) (node (lf 17181884654) (lf 909828290536620064) (lf 17181884654) (lf 17181884654))) (node (node (lf 1269787) (lf 109960223260744) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 864790090944610356) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070879) (lf 666609714825691148) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 7453376411968333201450) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1080963973643681816) (lf 2885984291) (lf 2885984291)) (node (lf 869298094524989600) (lf 9150666024534118629430) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500738633) (lf 720657311219318804) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195211) (lf 1071971067906293840) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 1035937872303685656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459205866317692932) (lf 1035930175722487866) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071986469458690218) (lf 6493974572352735019030) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1400971) (lf 6442647563) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 102261024309276) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 1080981565830070358) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 720660606935629850) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 864785692898099244) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577650887) (lf 7305631303900850290696) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 792723701350400036) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 125351037239303) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1531963) (lf 1116991671688233012) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 111063023042622) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3441003) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 136347495694360) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023060679) (lf 9150485886046581620800) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856897071) (lf 738672809240461334) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385035) (lf 109960223064092) (lf 385035) (lf 385035)) (node (lf 103915728511117) (lf 109957605818396) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 8855473103149164445786) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 7674737332057157451802) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 864793392096739386) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 8634058105779951190060) (lf 12550824083) (lf 12550824083)) (node (lf 6107586635) (lf 101164197117960) (lf 6107586635) (lf 6107586635)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1053968765970890854) (lf 14966579355) (lf 14966579355)) (node (lf 12685107373) (lf 900819987475267638) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616135) (lf 765688909446594572) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 909835981346619454) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 981879282806915100) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 8486529200181396406336) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 792716002353086486) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 128649974218763) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1053962166686400540) (lf 7449468967) (lf 7449468967)) (node (lf 132505178546321) (lf 9150639028225121796196) (lf 132505178546321) (lf 132505178546321)) (node (lf 25233924200) (lf 747685506053357600) (lf 25233924200) (lf 25233924200))) (node (node (lf 963857191810515078) (lf 105559559241739) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 828761849185206420) (lf 8043600170231632674868) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 8781541983078813581350) (lf 3424537) (lf 3424537))) (node (node (lf 87045020344130017658339344) (lf 864785690750451736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356162593) (lf 9150566945342316298294) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 5903633724897170210836) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178821) (lf 8191264204709729747014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 9060483083) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 1080962874132037660) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772246211) (lf 1053952271081799752) (lf 15772246211) (lf 15772246211)) (node (lf 132507192107217) (lf 82470351962134) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805715085) (lf 819754097288069172) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1117021358502264860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728661) (lf 828744803935240200) (lf 1728661) (lf 1728661)) (node (lf 2105593) (lf 891800691847757856) (lf 2105593) (lf 2105593))) (node (node (lf 85232590831888008332066826) (lf 1117002667811340360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 828762948696850582) (lf 900818887963639860) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510338081) (lf 7674512144379207122956) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 936842187961401386) (lf 3211559) (lf 3211559))) (node (node (lf 6644097059) (lf 1026922976333217816) (lf 6644097059) (lf 6644097059)) (node (lf 1153027619828400288) (lf 8412580091001303466042) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13282196222757368004680) (lf 101165002719252) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 117654187327512) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 8855464078357723643962) (lf 1630279) (lf 1630279)) (node (lf 15906726117) (lf 7305631311597431685142) (lf 15906726117) (lf 15906726117))) (node (node (lf 9887580933094851559428) (lf 131950455947288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 1116994970222805020) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8634112172065223917654) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 963870384875814966) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 8855301941074556616748) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631447) (lf 6272631650169745866760) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 891802890870964260) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 126452897726560) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 8855473082258443518004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 8781343810401557757964) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 12348883012) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1117018059967332376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 8634040102376557953088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110620845065368920025317422) (lf 747680006079299606) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 119852807454731) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 1080973869248479260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434569) (lf 1053967664244621408) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130775) (lf 828752502127362080) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238247673875) (lf 102263641866298) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856932) (lf 1035922479141093420) (lf 169328347856932) (lf 169328347856932)) (node (lf 12765570287405265141786) (lf 1071957875511640072) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 101166210383910) (lf 3293455) (lf 3293455))) (node (node (lf 18144022470681) (lf 100059182235672) (lf 18144022470681) (lf 18144022470681)) (node (lf 864795044787683500) (lf 9150485880549023481910) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162431) (lf 114356189265982) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 1080958476085461020) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 8634112159970596012096) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943791) (lf 792716004769005590) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 136348502523932) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 126450683084828) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 5903588682303826657288) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 7674611234566125731872) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768341) (lf 1080969472745799744) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680295) (lf 9150404814656219037748) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690001951) (lf 5534689831825006821388) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 7674638261661448142890) (lf 3244315) (lf 3244315))) (node (node (lf 105563922088080) (lf 1053936877918584856) (lf 105563922088080) (lf 105563922088080)) (node (lf 175926222913568) (lf 1080963973644025910) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129454243941) (lf 828744804740546580) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 8781587036667273412678) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143286557491204) (lf 1879244811) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90067113590792198824411146) (lf 900819985864507420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 8855464086054305038408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 8191246163922941165590) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456905) (lf 864790093561856052) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 9150395803058917769260) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 8191029983444245594120) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 7453376406470775062560) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073868947) (lf 1035945571099918422) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107986675685179542) (lf 963869282746941492) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1859683) (lf 5903633720499123699724) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 1071957878195994672) (lf 3326247) (lf 3326247))) (node (node (lf 15235063971) (lf 900825483422728216) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 8412616119798322495546) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 891794097059708948) (lf 61030076604459) (lf 61030076604459)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 119853210615832) (lf 15369347237) (lf 15369347237)) (node (lf 56630687948871) (lf 9150620990736868098106) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974509) (lf 720658410730946582) (lf 1974509) (lf 1974509))) (node (node (lf 11611021453) (lf 94560953008139) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510458404) (lf 105559559241756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1035947767908532314) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 765696606027989018) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 100062001020939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8486403088396713525292) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 828753600028393480) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 7453376408669798318116) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 128652189450336) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 837769592691966006) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603338648727339044) (lf 7674566187574735667212) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473717) (lf 1071965575314260038) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1117021358502264856) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 8486484164185122619456) (lf 1646665) (lf 1646665)) (node (lf 132507192090855) (lf 8781397859094644441110) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302673) (lf 9328918556) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1026938369496236060) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540187664) (lf 1080990361923141728) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023607) (lf 738678306798600224) (lf 2023607) (lf 2023607))) (node (node (lf 47832447049751) (lf 1053944574500093963) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740181) (lf 8486529189186280128556) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 999873890375729160) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 999900283486847014) (lf 3277077) (lf 3277077))) (node (node (lf 35736342732825) (lf 117653515763736) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211759) (lf 8486466144289054965814) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526567) (lf 936825693676273676) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309887) (lf 1071965570347876420) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 864790088797028380) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 8043744296414825070664) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 909828289865531414) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1035953265466703900) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 6493884492663606050824) (lf 1794259) (lf 1794259)) (node (lf 17249001695) (lf 7674638256163890004000) (lf 17249001695) (lf 17249001695))) (node (node (lf 1261025489527685140) (lf 963880277192015879) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512784544503578646) (lf 8855274923874838855732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393488019486) (lf 6124985642184786214924) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440925) (lf 101166479114282) (lf 3440925) (lf 3440925))) (node (node (lf 105563922088080) (lf 98962489376792) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115288670369) (lf 8855464076158700388406) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243913) (lf 8781325800401094754324) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260743) (lf 8191291228506517274698) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900799099506311300) (lf 100059182202891) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 1026920777309929500) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906513037) (lf 9150666034429723279432) (lf 15906513037) (lf 15906513037)) (node (lf 1153054011731837104) (lf 8191264178321450680342) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14027202705) (lf 981883680853491723) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 8633895976193365557292) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672326) (lf 7305604282303086018568) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 8781541979780278698016) (lf 3195139) (lf 3195139))) (node (node (lf 981886983751221386) (lf 119856096346202) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526455) (lf 8412697181293080428596) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 6493929530858903093260) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 936845484885573680) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 1026926274868150296) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 963872581281824826) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 5903651740395191353366) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 981894675969933336) (lf 55528894275619) (lf 55528894275619)) (node (lf 1017928978064261315) (lf 8855419042361449857082) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407411765419) (lf 6051252714582900473878) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 119855827861528) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 900822184887795740) (lf 129205167022243) (lf 129205167022243)) (node (lf 15839395980) (lf 1026938369496318038) (lf 15839395980) (lf 15839395980)) (node (lf 974947) (lf 999881587628425238) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 8486340038001930223660) (lf 16174817457) (lf 16174817457)) (node (lf 14967038151) (lf 828750301493461000) (lf 14967038151) (lf 14967038151)) (node (lf 3326211) (lf 7305676355290286866468) (lf 3326211) (lf 3326211))) (node (node (lf 1946378261) (lf 1053962168901124186) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 1035926877187604532) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 7674521151578461880332) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 8781541988576371720240) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 126450683084824) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 8412616123096857378880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7305649325995941199894) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 102258473926667) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1116998268757737500) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 8855464095949909688410) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 936833390257668122) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 1080963973643681803) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 981879283209945132) (lf 12282388643) (lf 12282388643)) (node (lf 2040009) (lf 6494019600652427411464) (lf 2040009) (lf 2040009)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 136348770959456) (lf 10805829783) (lf 10805829783)) (node (lf 102816283967642) (lf 864791190456238134) (lf 102816283967642) (lf 102816283967642)) (node (lf 129757741858980) (lf 7305658327697637818380) (lf 129757741858980) (lf 129757741858980)) (node (lf 3424567) (lf 130854232637544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 864785690750451740) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1053947873035288640) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 7674611229068567592982) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695883) (lf 126452897726492) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 119853210615836) (lf 4228243499) (lf 4228243499)) (node (lf 16174948553) (lf 8855473108646722584676) (lf 16174948553) (lf 16174948553)) (node (lf 206716307161192) (lf 7305658338692754096160) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615985488019) (lf 963875882433953856) (lf 100615985488019) (lf 100615985488019)) (node (lf 103915996881045) (lf 9150638997438796218412) (lf 103915996881045) (lf 103915996881045)) (node (lf 745501) (lf 8781541966586139164680) (lf 745501) (lf 745501)) (node (lf 3293463) (lf 91266444984358) (lf 3293463) (lf 3293463))) (node (node (lf 53328528744465) (lf 128649974218776) (lf 53328528744465) (lf 53328528744465)) (node (lf 11732417495893667069982) (lf 8486484158687564480566) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805189808295) (lf 8781541968785162420236) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 122052770775108) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 98965106622475) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 1026919677798285340) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698537163) (lf 9150566955237920948296) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662138960) (lf 891795194289618966) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436088337) (lf 1026915279751708683) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 1080990361923141660) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 666607518621007880) (lf 14430134419) (lf 14430134419)) (node (lf 17181884638) (lf 101165808025632) (lf 17181884638) (lf 17181884638))) (node (node (lf 50031738724379) (lf 1026930675263766600) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 8412580087702768582708) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038159) (lf 666609715228344332) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 7674737340853250474026) (lf 3195173) (lf 3195173))) (node (node (lf 3422855203) (lf 1116992771199516696) (lf 3422855203) (lf 3422855203)) (node (lf 1153027620096901296) (lf 7379562422871689527354) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66528037642313) (lf 828753600833699860) (lf 66528037642313) (lf 66528037642313)) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 1080973869248479256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940559313576148996) (lf 1053944574500405306) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071986469458493610) (lf 828750302432985110) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1663115) (lf 9328918552) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 1026922976333217820) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 1117010363385905238) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 7453205266386399789082) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 837769590141796363) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8412580083304722071596) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 7674566185375712411656) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 891813892295540772) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 125353386082400) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 8486529193584326639668) (lf 34638576115755) (lf 34638576115755)) (node (lf 15772442819) (lf 828747003226963980) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 12348883006) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1035953265466703896) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 8043744292016778559552) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076833871) (lf 8781388851895389683734) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647179) (lf 109955994845195) (lf 647179) (lf 647179)) (node (lf 6936768500368374268044) (lf 1026930672914726940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 9150639022727563657306) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 8781541976481743814682) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925125) (lf 900822189115768890) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 8855419034664868462636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586587) (lf 891813890416492552) (lf 6107586587) (lf 6107586587)) (node (lf 3211535) (lf 7305703377987562766374) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 1080992560946429963) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 8412616117599299239990) (lf 12953559221) (lf 12953559221)) (node (lf 61029942616103) (lf 7305703363693911605260) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 936857579513495614) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 94564442800156) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 8634103152771341254720) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994831) (lf 7305703369191469744150) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695903) (lf 131950455947292) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1080983764853276700) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360086160) (lf 9150666049822886068324) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130745) (lf 828755800662294560) (lf 16712130745) (lf 16712130745))) (node (node (lf 963870385950048390) (lf 1026926277217255488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846776247694688404) (lf 819754094670823476) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690034775) (lf 936823496263729160) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 7674755353052736733222) (lf 3490073) (lf 3490073))) (node (node (lf 87046200935750735069642768) (lf 981879282806915096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926223028272) (lf 1026920777310273590) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 6051207677487115059220) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195205) (lf 909835983359918150) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9739988966106397196292) (lf 126452897726475) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747488291) (lf 1116991671687872540) (lf 32438747488291) (lf 32438747488291)) (node (lf 15772377291) (lf 1080973869248675912) (lf 15772377291) (lf 15772377291)) (node (lf 132507192107185) (lf 1071939182068793366) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456909) (lf 819754091852234763) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 1117024657037197340) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1720468) (lf 675614715459846152) (lf 1720468) (lf 1720468)) (node (lf 2105585) (lf 936836688792551456) (lf 2105585) (lf 2105585))) (node (node (lf 85232590957989897477251082) (lf 117656804655190) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107986675685277862) (lf 8486403092794760036404) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332689952801) (lf 8191020978444014092300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 891813893100847152) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 1035930175722176536) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 7896107285733515526202) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13282196226605860044872) (lf 891794094777991188) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1026938369496236056) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 9150611983537613340730) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941739) (lf 7453205264187376533526) (lf 1941739) (lf 1941739))) (node (node (lf 9887652990688889487364) (lf 131950724382744) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 900825483422728220) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7674593216869081333786) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 963870381587218443) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 9150449846254446313516) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 6493992579054663139336) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 891802890871013412) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 126450683084811) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 9150620987438333214772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 55531981545509) (lf 828750301761896460) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375413) (lf 909835988728627270) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1053968763756265496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466154191170060422) (lf 8855401031261475225664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503521126143666798638) (lf 7305658333195195957270) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81605370723245044590002182) (lf 119856096296988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 1117002666804314140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 1080989262411497568) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 738678304382681120) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830433718291) (lf 102261024309259) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856916) (lf 1053936877919010860) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066955) (lf 891787497708224520) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 891813892429758502) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749209) (lf 102258473926680) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356244535) (lf 8043744286519220420662) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 101164465848332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211583) (lf 936857579513495620) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 1116987273641295900) (lf 12416589989) (lf 12416589989)) (node (lf 13490512009) (lf 8855473088855513284672) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 8781442895090918227990) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 136347495137291) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 128649974775836) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 6051162634893771505672) (lf 5839151123) (lf 5839151123)) (node (lf 1941693) (lf 765699904562872352) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 1080969473014235200) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680279) (lf 7379535397975390371892) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909938767) (lf 5682263784414951669772) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 792726999885283370) (lf 3277083) (lf 3277083))) (node (node (lf 10805821584) (lf 1080958476085461016) (lf 10805821584) (lf 10805821584)) (node (lf 106115557171377) (lf 1116992771199860790) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 7453160227091591118868) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 999907975907491910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205143287027277830) (lf 94567060045848) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 963870381587218460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513099) (lf 9150611991234194735176) (lf 15906513099) (lf 15906513099)) (node (lf 132507057660081) (lf 891795196571336726) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940553) (lf 900818890580885556) (lf 14026940553) (lf 14026940553)) (node (lf 16174686383) (lf 7896026213243641315372) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907527) (lf 675614717875765256) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248952513) (lf 7674737335355692335136) (lf 17248952513) (lf 17248952513))) (node (node (lf 837756402512576650) (lf 1080981567373705302) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1107986125593821334) (lf 8486466143189543338036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6913040483) (lf 6051207673089068548108) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 891809487940730928) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 963875879145439256) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 8633977048683239768122) (lf 5570601027) (lf 5570601027)) (node (lf 58830516477995) (lf 8781541973183208931348) (lf 58830516477995) (lf 58830516477995)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1026940568519524376) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 9150666026733141884986) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177901) (lf 8781370837496880168982) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988677) (lf 98959536390155) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 1026926274868150300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 1053962166686449754) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7305703371390492999706) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 100064887046198) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 8043744281021662281772) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 747672309497905160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 7674737337554715590692) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 131950455947360) (lf 4228112407) (lf 4228112407)) (node (lf 103366643826858) (lf 8412553067204515938358) (lf 103366643826858) (lf 103366643826858)) (node (lf 13134550210374361710628) (lf 720652913172807692) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506485) (lf 936859785516154954) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 1117024657037197336) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 8855419045659984740416) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 6494019608349008805910) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433745) (lf 125351036682247) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1035945568885194780) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 1117019159478976608) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 6272640670563140157472) (lf 16577781975) (lf 16577781975))) (node (node (lf 84022336846697872777953286) (lf 1080966172666970123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995733) (lf 8855464070661142249516) (lf 103915996995733) (lf 103915996995733)) (node (lf 122060489244874) (lf 74773770567688) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162391) (lf 101166210678822) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 119852807454744) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356211743) (lf 8855401025763917086774) (lf 35738356211743) (lf 35738356211743)) (node (lf 127008828350631) (lf 76972793823244) (lf 127008828350631) (lf 127008828350631)) (node (lf 3350935) (lf 936859778536783940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 900818886352863260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175256455500754599946) (lf 963880277863219272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856913489) (lf 936849887629803542) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731785) (lf 900814488306286603) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 1053967664244621340) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 7305541231908302716936) (lf 1728707) (lf 1728707)) (node (lf 17248936159) (lf 792721502327144480) (lf 17248936159) (lf 17248936159))) (node (node (lf 1261021641035644936) (lf 963880280480464968) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512780695877238806) (lf 9150422829054728552500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 6272559594774731063308) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 891806189405847594) (lf 3178785) (lf 3178785))) (node (node (lf 12886220944) (lf 864791188308672536) (lf 12886220944) (lf 12886220944)) (node (lf 141300197695665) (lf 9150611981338590085174) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755017) (lf 828750302298767380) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293511) (lf 936859780147445834) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 102263641554968) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 1035927976698888220) (lf 129204227498147) (lf 129204227498147)) (node (lf 15839396042) (lf 981902372954128470) (lf 15839396042) (lf 15839396042)) (node (lf 1085498367919390896) (lf 909809595080851478) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7674638256168252833928) (lf 98965106982964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 9150404810258172526636) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 7453178234893030866952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 7674755349754201849888) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 1026940568519524359) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 8486484157588052852788) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459523) (lf 828744804203675660) (lf 7181459523) (lf 7181459523)) (node (lf 3309867) (lf 96764003123248) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 1035933474257109016) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 9150548933142830039098) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 693636810148102166) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p36546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20242ad423380c208ca05bc733016d459633284bca2c701841ac90b0a2c303f425080d2a2bf03f48aec4a301a5456e17a80d2a2b30bdc069473d906e1cf28abc447227d449604290da8e5b02dc892872ca2ab1f5c38a5153908a1f2c3e483d4a2a316dc8a7c849104142ce1fc90b28e5f02dc3f2872ea16702dc859872ea29b02240478482a24f0fe489350b1a16202da8a5c2c521151f9642f87e4a293023416880d2a28f017405b872d10ba1c54039800721190c0e18180d2a167217c3f2845e8fb702dc85981408e6302dc396873110ba213438a87db00e2002420f513d816e1cb4398885d109a1c543ed913d083d11d60478474a28b1fb425d514380d20b4c0695141889a12ea89bc19b010644da89fc663097944f60048072a27713c486d513986b2425289bc10706b2436a89ac039012d44ce0708493224144be245805d07f244ba898c05d225f111c210512d81c212642d891208e6f1cdc05b512b816e1cb442e871500e544a602e81590281449e2fa8462a24b21743f684bca2471c643f8512188921c0602e8700a23f1cb405b511d888e12ea846d08d0465442688480b6909321844248692a02f015c80b511580ba445288dc3910785446638c878ea22f037c03bc05d00ed445601e806ea227056406f82bf2129444602e90a8a21f017401f844f00e144361e682eca21715bc25f509580ba42f440587730462004c0039094a17b017438e8747217942c68588236a2131ccc3ddc8370f75426605b909903a51dfe405877ea20f0344267510580ce06bc285814c8fa321343e847e18f7e1f823acc80b0eb142b685680b6a2071cbc05b509f872202dc84f816aa01302dc80484baa20302dc25f9009a0121cb287fd06b07a943f686f81cca1f71c6439250f9820e04fa13ac39104e943de04282748f5f21843d7477d906e1df2866c7f70f7e1caa394c77f10161ca2155c08901de0aac866506b90a61f123ffc8610ffd214e42a88528e6b1cd405b503186260cda3bbc77720620ba23d6c3cf20d61eb287ac24b06dd43ce3fe8334a1e30c4c19a50ef8bae3ff2876c3ef21d703b485550e98f5a218c42786c8a1cf1294069470981d61c22841c0bd0186420a84ec0b7213a1de2872c85d0eed438e0f485b504714386426876ea1bf1d8c38cc84d0e3143760bf81cca1b7017c05b90b3028943663c582eca1af218c3d650d581f60772869c0810536025a868c7fd0d91433e0279024a0eb41d4364472390be1c8a843d08705d5433602a80a0a183021403081e9218209dc3b690cb90be1de2858d0b10edd432603090c0a15b1cb442e87208ed7036c14d82ea8e13022402680a08e0b1f8405b87090e6d1bee3b587730df61c1438a87df2159431e39880b68e0302dc39687310df61c0438a87db215b42b403950c5909a1f6a861c77310161f7a860c1e9046542fe1fc84f9084d42f60378005027d42ee391878d90be1e3285cc08f216f127c06950b5a16602da857d0af016d1d0e4268742a1671d0c858c84d0e6142be3999021027d1e4e3828792a15b002421050ab8112420a39fc85d0e7d42a60379085816e421438a50a7906e1d5a819d03305d14246848876aa14b066409f50a390ba1daa3a9c85f0ea51f5e42e87d6a14302dc84fc753213b217c397509b8ebe073a84cd0850ebd05ee045817aa12f042c0a547458e8a20dc3b85095827e01bc849c73f2123217438a5019811e4062847c7050ee520ae430882aa11b1dcc05b87050e69422e0f48230a1130ba4843c0b70f16421642e872ca107014c050484187021b42386c70d10814206259847ea0ff088481b47ab8dde191437247118e221eaa831d0630f5941f60fc81fb0d4141ee35285df0d8d417682e87aca0f30c4c83bc6cb20eb0cdc3fec8510f3321843cc470b90a61c2c3e283ce8e271ff4389884f0d9541ce18e834aa0e3047c19b506f8de61b42836c1f5006941ae38987c0a0d307241e8506787a20d74832c7c10f47218c3d1479b8f360f4438587c4a0c7218c3cb506186220cda82fc13b06b93b0e26586809d7f1ac43724e8b82321a823a7cec31d160e4475f470f8e1e1d3a82ec863109d416e43187fca0b30e841d1832b0515415e82986a0a0ab21543cd5053805e00c42c9505183fe0b64145504f8d5e04ec27f504d85ce07141ea504b85ae0a2a824c62108fd411e20680190f9a217437c50458c2e410e237847ea0831bb4368503b895a40ea289c51b0a26047281fc341207b043c098503b8a0e404281cc08f094e0ff423a5037870640d61d78348a0671dac818c85d0f1540be25681af0a3615aa3dac85d0f6940b6378902b87621b62814c0c1019e075a813c06b086a1afc219502580ca03cc03e50238fba408641b8744a03f0eac18f8348a03b031c065803483eb07cc0fa86a0a03701ac2538432a03312a423a5017868a04c280ac06501f6116403e5013894640460d4856aa01f069c0eb480790ba201a0efc0bb0192076a0ecc1df017a0762806c4a3099d402e25d87d7201321743f65007844216a2802c1a903ad115603284a108aa10d2801c4a108aa10ca800c2d905193ffe0fb82889ffb1b242ce8ffb90a2205e43088169ff3189436c4ff78b8a3fa27fac6a70d953fce08d81789fe31aa43654fef89be138401a4fed85ca19aa7f5c319076e0e4a7f4c1f705ae09227f3c2e50539) (ReplayFast.packedGroup 6 0x1b2a14fc2e5053d48d63129233875a1b62918c789054148be140860ca45b0a041cf522b86260e5a914c1f10515489e0438085244123262a488c8a44b214c416522385f20f9a910c5790bfd487e35d86eaa43b01843ef90c5211e431c0078232a437021c24b8812a433022407680d2a42f1b5c23f514fa29e16e290ac3910791484e1fc8449242310848aa8072a2bb06a407d915c908f017c27c884720460512907c2c1079a0f0a906c03f01c2482e2278072a4131624305520785820f3439a87730785481601f84430842480e8aa8070a4030b5433a84a50cb5157e2af91ff89c614fa8fec1ab022605da8fdc625090947e629c8ff28c6b197c2d68634a3ef067c1ac813ea34718548d151f58e2a01ca8f9c50f08a6053c8f4919ca2f300f40394fdd8b2245e27e5cfdd091e12647e54fdd9fba12347e651f18062043c088843b23df16ec2e086a0a3db13742a151eb8a1e114c8d551e986c60da4200c40107fe1a828f3c7e1083d427e04282c7213d427604282c70722427287cd091046511f61ac90f90e8a08c21f1c47d03b20f6e1f183db0db147962508434a3c70ab438451e18c921b8a8efc0f903b94776287814ea3b7424411850c3a18608d28ecc31d0691475e22b807ca3ab12b421d51d3891e204a8e4c03923914746287919ca39f0f5c36c51cd8072113488f8070a39706bc0a551c9830202528e3c61d0ce61b628e2c6170c21470e2c185a0a383184c8dfc63f0c1d46f617c8708a2cf019c8b351bb819a07528dcc6790cee1b628dbc52b02e146d637886e4a36718748d8c6ef0db146be30e86d8a35b0fcc20f46418c82034a8d5c14d006210ca8d4c3f30df943f601c818121f9469e119801708414696256851b0871468e2c18610a187430c21251a18c2618428cfc4ad086546762508432a3370cd43cc87c3079d46660a090210e05465e3e78410a32b13e40a2509b9026426a31bc8090c6d464e2858150a32313c42d5843aa31f0e340b541f583ea08a28c6c073231742448a551898e3201ca8c3c7f90f2d46162d8916b87e610828b0c6bb0dc5455e30c82b0856712bc06942af85661b5c1575141898e1a1289bc6170db144d60178115069608a2899c19102fe00ec87e51318c320ad2896c73b02551dde042829503ca1dda894c19d1025449e03790932149447e38b87230129444e085901686eb0564852436d86da1a641ba510d846e442e8618420a1c71dc43dd83c6a06701848194777857a1dda846c061211942c603090b0a18303a48ab50bf810e44ca431c2bf22591bee03186fa8edf01843b74275810a09d2430c0e32281217e247910a90bb0b048864855810e449a426c2cb226d212e03190e2908f125485f4843832645aa41dc06b22c120e60c99128906f064c8894833891a44c2417c081226920a616290c080e70174039406f80ba01ba03ac05d00e901c602e807082d7020c0b5423180c208c204bc081012d09de042827682db020c0b64171810605c2211c063084510860318420812702040494461810e118220fc063083d109e0318426884b018c212416f810605ba11ac061046908e60308238846f018411b414580be05120a0c05f0281050e02f8142827f017c09f445f810e117a04ac08101290266040809884f3021413c4463810e118a3d3c8550f4d1d3642a874c9033215440c478390c21e0a3adc8610eb51bfe42686fe8e77213439d481390ba447a37cc85d0df11f8e42e88328f9721743f147c98f961f223d0c7cb0f411e263e587889023204c4084827908620ba411c8431045206e421881a8ff3218c3fc481f90c620a23dfc863103d13663df84d8904b1efc41d480d8f7e209a405c7bf10191fde3df87f68fab1efc3ea4809901620e2402c80b10491da640587688e0f20dc38347fb906e20223b2c8370ec91bf642f86fc8f9f217c3e7476790be1d9a349c84b0d251fe642386928a9720142a544d98ff61362383c7f909b1006638380188e071c0c00c46ff8dfe006237ec6fd00311be637c8018a1fb037c02e90fca3070e440cd82c70785460602e819101c2056c01d817f21f9452e030914aa14b041c02f90a4a2f706448bd5051811a4142825c08d209540fe02b903ea00701ac801517f81f640327fbc0691fed09260348248852302341484289811a0a22145c08d05150a36046828c9fff02347ff428f811a0a3a21ac06b0869052e033814a82a3019c0a8415380ce054a03ec06500f9028604480a0829f019c0a7414d80ce05327f9c08b1fe505e6045817882ef022c0bb417d811605f221bc06b086d10e60358438886701ac219501b87fa406a7f4c0691fd11dde3bb8276a2fb188436c50fda1fa01ba84bc067212d45ee041810502fe05aa8bcc58f006945de150879d0f0f210c3c3517580ce069c0a5517387661894158478d858203941e682e88ef31e343bc517187623fe28b7c62508fd43e60cd806106b243e2884c55722120f2221dc06b0875446e22984cea17b0eb41d1508b8daa1b9a3bec6ef0dd11d5e3be87568f7b42f43b9c80b0f790fb616580610336446c1f6908a8eb31d643b9476f8596066c1c8908b07920fb63b7884d0f710f961f686d507c91fae3df87eaa2db131c23f475190ba1d42819d08b04da40ca8b5c10302aa04fa8b4c08b035a457a8b3c1a701a5427684e8278a00302348004733906e)) (q (ReplayFast.packedGroup 6 0x4d9c06480bb111607749b293530a464d0c03583810ae24d742288efaa6df149c441536d8c3616829b5c03f00e2103c3e787169bbf019c0328ddea6d3111c2268f908deb1c543eb841e86ff1adc1bf86f4a6cf1ac49755365911612dc44a519b8622466a902c3f324094d8e92a926aa6b744641754ddf9baa377c670806700ca4d460aa8cec9bbf019c6ea80651a0d37566ef815902b637526efcddf02ae383a944c2390e8a0512684d28902d933ce06480bb03ad339606580bb0c3a133a4bac06700ca33d4688815519c925562a28886928f1ac49758d09128e4d6a4a7c01b004e18843128228928f34244ba934707021ac49759361128e072435880cb017601ac03380650a46149c4b78965027633cc67884cf08324d4c4ca49478d624d1c97583811a124d844ba894f12a601ac03380650a46149c4a3894502764d424a7d3470d624bac1c08d0926c24d049a9894f12aa032c05d80670a46149c4a38945099e04ec2f18e82a6c3246c0e489109a1325d406480bb0d624d1c97581dd0702032c035806900ca34146898d0f1a1a16c4684892326a6149c2674d098d62032405d92eb03ba25d403280691a0a019c6848ce8a6bb01940348d0500ce33a443d8d0986b234229abc799066d4d5616e82629dd7259444181c9128938661ac8eea92eb032405d86b1268e4bac0ee8381019601ac03385230a4e3864267935326aa4d5c4ca889312a6248c4ba81c9027638742248e14a6af4d5405d80c903ba01ac033935726ba387473b841926864d7e4b781c9128d4d769aa80c9017607749ae806b1df6110c7795357819202ec0ee806b0892113c9ab8eed26bb05649adc88b26b322040e18872a6af113c224806b00ce399a9aac0c901760774035806900ce259444189451226257c4b581c90276382470e85b11c294d4e03580690c8a174270cc0c901760774033935526a6259444189451226257c0e4813b1c314d5603480671ea23a0c780815910f60d647da535380d611242278fb6a6a31064678534fa68222429a6c3ab0db14d2e1d483eaa69301a4033832506ed4d1e3589040a68b01ac03380651cb634bc0ac8ee2a687224c441841911094d060358069267f16042e7533d80d2019c1b6520f832a483a99dc2bf21194ce637d8232a0cf06640cd9066a0cb41941e853378d361a7c1005335864a4cce1d683a0a66306ac997c50f02994cb60f1932b859a08ca994c4bb264f46243f85325809a03ac03e532389164c8622f840d263f1f443f3531d895e10d28f0c6ef23c14c6e06780c103b94c6635e86e4a62f14cc0b853158332041c0a2531381da0282988c4e5261f10143504683858a08e233fc67f0da61a0a28bc1170a2e054a986c19f0289157e233855ea617015c2d3530983924c1e91c86cca60b209c2fc5303875249b2980c067029a00a406952ff90a2205c2cd52fd87521b6297dc64525f31ae437152f78d4a1b1a97ac4db25e71b0c35052f18af2166a977c6bd25814bb6271853f216a147a975c3890de94ba62378484a5cf16042d048198af220642fc52e5864604b41a752e38af2205440f85f8a5c318a42be85f8a5bf347479a84431e6d4b7635986f58dea1b4296dc5790b3a495692a881ca5b308641a850f9a1f201ca3d5c6b90f5543f60c890fca5af1acc36848bda5ae22f42a392d7134e25f28dfc613237d4b5e2a489a70a8a22da96ac3070d094b4e11085a2a5a321443cc9030a59f1674966c81b0f394b2e1888127066d4b2624b863910121cd286cd21b21b14b1e82a90f0a58b21443cc90f0a58715e42ce505f8d5e417a4d3c08f011647b24c5c08f0116269c2a291ed13154b0637886e6a57f0ecc95f47b384da0e5c2fd88270f65484e2499212a37f023c04691bea57f086415b52bb8d524aea95ec7af0f494aee1ae87118d961c4442d52b9899e120a93ec03924fa01c295bd10f256b424c09f52b383fa07fc35052b1810a0af439a52af80c2078c37c52ad820e1f6a955d26308e94aa6043849510254a9e16581a3218d4a9607c92a38352034a950c4af08714a7e16882a3253b07c4144529b80a201f263cc5e50bc231e263ac5db0bbe175c63a52999ff61b2294bc21904c5489691285faa52b19a4949c70d10ad4a4691c8ff0a407480c20f528f81f603b46b6528d8a66117a945c5c504914a268538727012905ae0cc810702d542ee02190baa25b44b43925287a24612f2942c6210b414a0e30b860ca503040c0838d56a4ff1bf438b527d8e2e1c8c41747db80be1f6a93dc58b24f31b0435042ff85fe0ec4312809d05691de615e82e90ef243da93bc2bd03ca0a5413b5275893616b421050bb8536025c85d82eaa4e706ac0898152a4e3141c92dc4ad087142d6253925a8287064c85a8142a4df41543e2526d864a0e7a935c5770b3949a63df8814a4cf08641a452658dea1b62931c4e30a8149860868176a4bf1bcc8d7525d8c261b6292dc3fd086920662cd88191059496637986d8a4af186c34252558f420cd2929c31f0749494626e84eea49f1b0c28f524d8dee0c1c33e524b875e1b62924c31d06991e0640f8780a48f11bc2a152458f624154818524388de14fa920c30f066d48fe3e787eea47b214436549978b0e161401a48c989ba14fa2fec8c9132d0c0e04380850bf90bce1798302a477192c0695239a0d60f4291bc82d10a6) (q (ReplayFast.packedGroup 6 0x150423a506b8eda08ca820c52b0ad53e4629d81789bdf064c07287da9a8f43dc3bf92b09a83068427c81409a5f41ac3664d2985ca0f52692cf91089a113c7e94d2180d6019c73b47138d4e1c4c27e4ce583123392677c08503d21bf2672c0d90129338e30e85a292a71cec3aa489380820364820486f8b42219634d84ee8cf3215c36343438df614a20a1c43d019602ec0358065028621946f784cf19ca34bc4378ce300ca01ac6798d0d1a8a01a46908679068619c46a385af00d601a42e6867d132a224c37b89528cf319e41a1c3430db121be21e8ce5019602ec267806b00d2019c032849910de347c6778d3f19e6068427c85b11a16349469486750b9a35049ca89949a4b16c415f80e5243a109c0088017267521be21e8499019602ec67284cf00d2019c032802500360fcc2208ce719ee13e467981a11a2634949c6806b00d201942e68d4100b60b342da8995112621bc21390c5038e431a697c86500d601949a78d2e9bdf219403580651bde34dc6a1844b1a8937be6918d3f087e353a691c445272521966f7844f10ca01ac9c79399087a4d246f7844f10ca01ac6fa80cb0176133c03580671cee05644458d2326b14e666f7844f089a21949cc539786b220da9c3c71500dd4d266f7844f089a219421e806b19ca3f4a7c8cfb708a23eea6f7c06b10ca3e446f780671cce4d240ac9386a69301ac7dd802500364d2444c838702614d262ef85e70bca224c44a88911f93186c9734d5390ae1b32432c8650892110c6a94f4782b239b2432c1430886111c22493a109f2068424c93a31f8a2194035806900b63d1c9cb8f7f0cea17349a48fc8a747110c2238449019602ec21e84cf1f894e860338e6ca73f0d4c85851cf87be473a9cec1e304614e6e1368feaa72f038415f88130fb61c54002806ea72307a484650c9858a43229c5c64d24114dee06f8039224d4d262da8892882f1aa4868906083db1af49a4414382861bec9c58417132a07b422189a30bbe222c6a9c0671cda05646798ef283db050c9c58417132a1bec4d185df03da10f406580bb00d201946998d251a7e16d421f93911aa5105e0a181ed2716105c37d89a3087a032c05d806b00d201942e6934f0a524dec69f843f2723353c9c884cea69f4d3c6994417888e105a9c5c1430df6268c9c5939708a2177c20b8994a72f4e2c0a19396a73301ac7e95397911601ac0338e7702b24e3e6798efaa717050c37d89a3087a01ac03285291a8a4dee2ef85e5132a4dec4c7480f90a21e6483041ed8df6203a0f5c1ed03d61fe29c4c5b30d8e4dc63fc884e82871bec0a1880e9faf1f748629021218e00340a0480f887a1c169be852882871bec0a19371087a032c05d806b00d20194382880f1a8634bc2678ce51a463f5c9c785cd1126254e0e489528687009400d83429faf019403580cb017610f46a184cf19ca01a403580651a4235149c785af1a8d348e012801b0dee492c098470582864dc421e86fb019602ec40793891fae348c2678ce5272a4e2c2da8704a72b189c03580690b5a173444981c9249a254a691d37102864e247eb806900ca348c2da93930e093f5e21e80cb017601949ca84cf1fad4e5621e80651a824e447eb5393888234ea9c8cce5271d35066a984411a814e3e012801b271b19c436c8343868604c29c5c06900ca3492382c2cd0936189c37d93710286203c21e806b00d2019c032805b19ee17340c98529112621bc69f84f1038e0fcc382538982860194699806502864d3e2208d2c901f15cc40788530e9a058c44c86cb20f61b3435188930bca4d3a89cc5810b453f5e69d84411a9d3ee63f2876c8ba30b2c89c45098a9223520a1d3710286105e284843d019602ec2e88443082e3f122e8c06b019602ec20b8fd28a1301ac21e86fb00ce113c22493890a523ee4733850902b24d042e84417a6a6133a0a1c143082e113c7eb938980d64e1e6798eec9faf113c37d806b00ce399c0ac88990bbe224a20bc43d082d3eae37b92fc882f01ac0338e771fae1bec2948cf31df605642a28561110d050e21e86fb00d2019c02d8443089239b47a3852909e233cc77980df02b2224c432841702863eaa9c2c549118d4e0e3cc833a8ba322642f288908b9b174434a85cca703110c7c9537f8022109a9bbcf59052e3dba820c18920814dc69bb844d26e201ac033887319e6399c0ac8eeca6fb136c277537b8d7e4d029bcc46f0c1521ce2a4887282870d641658142a6ef01ac9b88065019202ec2b881d71a191c163828426a6eb15c40b1537383c64cea9b8c06526df1114223843f1a7d4d9621e8528a6c3187433d53538d724d4a859c08721654d761fc845ea55b066495652d18f320cd2896d2d10d99410689680949dd74da4697479b8f3640c237dc52326864d7482086fa928f0e049a346fba6c24d740649367017607744a38eeb01c601ac03480671c3a3854704848d0b621bec90893650465484600b800724214d961658e10a6c34d74064936701760774033806526c23bac6745361a6ba4d0c820d04102764d7e293895ea0834d7435890410702149c4894eeb8a4e3baa9aec0c926ce02ec9a181dd128e1ac4820936526ba4d7c9b7813b07024d829b7c06b00ce019467b844519e14d96035806708a2111c73b81591df54d7603580651a2611146865343a68e251c9b786b1087a) (ReplayFast.packedGroup 6 0x1e6441594bf244217e4103820904160b2444d8a4921ee17943bd92f1081213bc37f811f062e0cdaa61c4dd0a82511c55794c520f6530aa62c45d10a220aca5a857d29874bec56e47818a9213742a093db2966511c1c6845d0f02530a471c6bf0d411e063c088e3041252fc42886cd28e2179497d8c6aa97f1374a5f48e38af213744718b1b0bca1b3442888170f3220ac2ce859b244217e4103820b08120b2427790f7023e1dec19b83170dfd530e26e8541288e1524a61857d2989530e634845d2986177ca62d2fb1965530e36694c190a220aca5a54bf8f3252f6a34833aa9771b04a5cc24306ed52ce26e8541288e52cc5338a5f0af252de37792fb0efa29a431394990d4a526c53054b38a9252cc5c254b58bf2189c3be54b389ba1504a23857916da1bbc97d877d170e189ca4c86a529362dd2a23c61d288e131c2778053090d51a608f84eea8bb2e342a48a6ea7b713742a0946908ce11ac30f83ad02e6137404794b327b65174195839ea967006ca2354b194ba15245b254af89ba52b602b84eea957186ca1854a987120c1c13054a7a0aa520296ac6f725a91c2e38586c8a94b0c941d35299a5324bc2a3ac61b28e9528e2a28acca47b0c44424923ca8ef090ca3b5475a86251d423a54a1900a1f7aa4dc4190bbe526aa4fc1730a821a5c373549ba9361b2aa4ec7bf109d526e42b88230b6d526635d86e6a92f15dc35290eea92b0c4435687f8a60b4c148305493860e0f9aa48d2cd067551be360946ea91f0824879d0f31fe1523637986b6a2b30c248ac548b838606f44ee5489898e19ea35bc6b71081521e35886e2a90b082435690eea60b4c143ce5483841252061888334a61f100c987547f8c4e1722a3ec4ab01a551ee1d49479864a0e82a3bc6c1277151d624f84ab0cf551ce16e82b0a8e3175c97b546f8486173aa36c4050b2551ae24f84ab0d0151a627581750a81519e34c93d0a8cb1af4373546385fa1a12a30c6bf0b914f069e086e6a8bf050c4b250f3862243caa2ec2f3006a027c15a501d8806046c80e8474a8b7137423a54598d761a82a2bc49f099d2e7e818833706222e7aa2ac1c3037a2892a29c545143d500e1d89402a8a34e0c36547fd8ffa1b32a27c475093e121a9f7d3ef153d51360e189c6a8970df41b6526587624992a24c10d0261511ea03810d09dd51160e19443876e4a42a20c6ed27bd50fe0a1896c928b050c4a25407826213ba9edc17504fa0eb426e93db006a027424384ef01fa501aa1ec11f206150ee26480d2a873139401a50ffa1fe1b2aa1bc6a90d9150d62028474a8671af4375542f89560b64a1745d38d72174aa18c4050b4150be148803308e948de352923725c150b62ed92f6a8570dc4a14c1ab284f044c0bc542581f6133aa11d0f30d9950862f08668a83f20b4a0ec8530d994c469888474a83720ac41e8666a8331acc2e45417905a415419d54159a5e0f529c1d38310a1504e01a832d2823139c350524f89ce0524927540fa0c2503693783d4a81703a439654098bc23ff29f1c6f127c5501e02b82b8a45748ac83190f0a80b10642db540385f20ae2a00c4c9090d203e4078ff0844f089c2d353ff898e116a9fec1a501a54fee2ef8cb2a7f31ebc7f548f7828623da9fbc21d0b514fd655b85e115694fce10e85a2a7e3214436353ef837e27f29f6c2d90cfd4fae0a188aca7d307244d953e785b219f29f2c1f705ae0a429f1c6e90dce1ae499c53e188a617329efc6b10dcd4f7617d82b8a7b709ec0b980d2a6c717549b1532981c64ca284fc19b213d42760cd909ca26b042c89a52ff8bae4bfa991c3f526454a9e03092a6908f06844235215858e485231ac49b0c6911f6165847ca3e312bc8f850c189224302508c4b314214cae30c932aa1a7010c8694cef80c233ba691c4491a454c5e0ce931698f3175c63c53d981ba02528a0c61d2281473606e91cca267056c8994275858e09d242fc0e710bd2176072885c90ab124c42a484b8592212a9c6c48b27194f5e0d68f9099cb010467253d5834e0532998c11326614f4e2ea926aa5170b6c945484380be210a417c0d7105d4f461d483a0a79b1bc498c5203863e480a97dc6ef25f547e60d691f8a0a318148284ebf8dda3afa7ffc2d71ffd1e069e68081010a23944c88781133548c60408085119a227491888c2a79f015411453cd91ca08244c853cba78a24ea9e4c25d0cfd4f1e2da9210a78b020c042922aa78712c416c80d2a7831a641cf53bf84120a829ded3bd11ce185447453bd8c4618644d453bb8da2172c12685a4a463489c104923110611e061508781244d4ee6192836ea4070eac1cf47318e62000c0089202a76f1aec8da53b58d3a173a9d9c5830c2a168a9d8c1590ba14ebe33593ada5261b329d5c0e124214ea68498070a74f0c7c1d583a0a74b0a543c6533989560b64303865aa423484499c468383d21a0a9d1c56124c533262f185dd0bce3322508c4471a49283650885db141931ee2ea85e30bc231ea63acc7718ea31ca9d0c45926494e660f182cb04614e5626e8540a72706b4930538f8b1a00d29c6c3f508bd412e0fb904aa6b3012c2258599081d4d3e30b858f08da182a9a4c1ef04914cae14082b0a2030b040748665220148fe206923f09754bfe352857725fe1b221a1c5b52655050e0a1843d06864cee08f937ca563)))) (q (q (ReplayFast.packedGroup 6 0x48eaaeec4670a7d576e16a92a4a5a7160496955d98112023c24255d78116023c2a155d5a16a479423f55d38daa1a12ae8c371049a0ddaae7c3b7079d573634b86990239572e2c285a0ab93186ca8955c784a20dda2d1c36d0496168cae2c69d0d2a0dc2ae1c23b040157063a98716ab7f170c35053518d82173a10bc587042e168a272c4e5080d37561b486a0853b09b414e4ce19baa341c9a88ce0ab7b18f430654118d7e5042ac8cfff2b210e96045808d074956ee36a867cab231734ac8901aab730b4414652f389c64bcaa86d5912a190e4e1368392ab6f06ac0a653d9808a4f62adac31f069556ce0d58113029556c60818140ab5f12547e54bb997722f0aad6c46b08fd56ae360959f0d4156a608b86a0ab4f1b0ca0855a586420c8c01a559f864e567aad1c3630d41568628885050d41567e1948034ab3b1b0c27383290d41566e34f836eab330cbc350473180c61cc2acbc10f02221a82acac32906dd564e1898311173942760f4909ca81317842bc820928121a2c96d447788ee1b62ac8c6bf0b9530d66108ba3027627d25d4cba9140204ec61a558f8bae17845ca558d8af217e2ac5c26725360982668c5d919a1562616e9140ab0f55a41a455858bc619aaa02c6292809560e5a48209173156063f287eeaaff192c37254f1a9e20e7aabec665210d495692a859caaf7137ca6f55798d7e1a849c7c58b271d45b630e916caaef137c277555daaba1672a49c37d29254b5630e84c725a9524e37b9492aaeb0b947f6857107a9461e1048311230d55ce35e94c2aae30724ab7c13b1c1d55b67f784eeaad71aec29455698426087c01a55678d82090c2c584290b9d559630e8486aac71e0c3e15561a19a12eaa44c6ef0c3a5222aafc7cb0e41557640d8d52aab70a54aa35553aaa61b326a3c2bd1a8d556630e8484a47b1aa491e555784d6189c2fd54898c8a5222aaac6c72aa73fec9615551a0b6213aa61c32529864ee2aa7c52716d9461e357918729014f7e37693df2a6e15aaa53c209294d54c61049530a5bb0e2496e554d8aee2122aa5c11f02b955260259322aa8f15e42fd5545a9c22122aa1d481259a4b0aaa0c3112a7f082496d553d85ca454e8a9866aaa7715f459e526fa0d249bc19b55398f321d2aa9bc6ed1d7e12c49ef5535895215aaa99c4ab261e11d2a1dc4c128750ace03582b2aa630c449b1552f870e4d1aa96c68504b2116aa95c40108754eee38687c6900716049dd48019002200c42988270d921a1c2fd5529896215aaa93c117029d54962729458a1031174840552388ba11faa90c4d30a9e413aa8fc2e50cd154760f894f4aa3716042d255198c3616a2a8bc1c907a9545635d92c0a4f3160493c5513844616a2912d2250d914dc6352857d26e250b2a88c46708fd4ae6044808f0172031c95c48838286220aa87d4fd073d543621985ccaa1712a42559446aa1315f431485fa96971aa43538b4aaa0f0fa412b83ea96df179c5b7550587420e8c04694fcaa07022c04683a2aa0312c480854ff818215aaa7ec32b065a00d2a79c3a30742023434c94f2a8cf519c96054fb896e3fb2a27d44f090953e624280f1099d53de17283cea9eb0b441454bb989a62ee2a79c6f120b20e8ca78c2d90dc953be35386a9177153b636986e4a9d70e7ca74d0510d41539e30d91b0a9cb0cac2c386a0a9c71b0412185810b955386268869120e1537e2e785cb29bb12bc21954db8c424b9a838d07109dd536631085a8a9af09ac93654a385ca12dc2f393aea90f1c2422d54478dda521a9f1c3a927c61bc49e047fd8ffa0cea968cffd10a21a3c96852558d1649525edc6210de24bf244dc78310a10b26164889b15fb2bf45c4c54929452bf664f854715ad275657e92cb13a928c65ed92cb146129ae53585491711226e44d9446a9ab187c9195447a7061aec26e8541288e14a2540c5491501534e2a48aeca9a311d401880230806501a164c2c911371ac49c142c98592226ca6454cf8d8253362c686a0a997014c07780a0a993531c651854715b5531e2a294c58a922b4244dc89b059252d2a61d04b073d52d6a5a8a650a8e2deaa5ac545290b15245315475979e15145e2489ba90a0b2430e94750af21bbc97d9233296a1514526889b159552d6527889b15a951d616494850dde51d4a5a54c1823e5142a5fca9b0a8a2a72a5ec32525e952d6564854515a5521630e94b50af20b2437792fb28ca48cc2a38549164e2f0ca428c9ca96f1c2424354b58592151c2a486ef28ea326aa0bc61d1f554c1682a94690671226e352889aa1df047c830489b841243ba164c89b28ba226c98282c8a7b7312c2a48aa6a60b1374277811f08ba4f6c7e4854915d215f4377877d28ca189c9828a84a7b71374277811f1f9211749ed9417197e15f4a5a53db8c3652da44dc2c927b6186c26e84ef023e226c9c154b7840616a29edc4dd1f921504a23845d27b6152452f8a690afa52da9edcb8727b615f4a6054b38b0e08542d153db970e41ec5b653838dde1b9a44dc6950d46169c365820327050b269ed82c928ba1e04a59845d09ba295c1048579113552ce9ed82c928ba1e042a48b3b041215e426e845d11371dec41694b48f032b8c2a48cb88ef74154a5e42c9a7b652cc3c0923109ba1504a23838d08ba530c164885128e21b342f292fb15610b262bc84dd102e) (ReplayFast.packedGroup 6 0x79c45c873d0aaa21c42a9814300b621ac83487c50f821d340f5815d0252048c05180730e2a428c1188235015a106c93f40a380ce07ac0328ce900d6385402d80a7014603841188e0d0eda095c37e8e0707f60ccc3fc486b80ca019c05d80c903ba33a40358e1502860b2ca20886b2422038487f891a90d716c470e48678e1e41da2aac5530aaa050c035806900ce019443388ed11ea07b40e488f110e2220470a8ce910d613dc27983d107aa0ee443180e128820ddc908890d061e4e22440c1c910ce154c2aa814300d6019402d84f91a1a21ac1e883d50772038477690c7007e4622438c06b00d2019c70484f91d8d21ae47b87c510a63fd4293890c90871a9c83c473d83ce21ec0f6887f09ae153c44388792686226439cc6a709f741e427ac11f24a1135e0a181e7019202ec03380650df613d444c887910f61a9c7fa92ef03da214442781dd110221fc3cc905b039641e4878854909ae011c09587390e7a1cfc38d80711a22210c67a44f58df6050c0f380c9017601ac034806700ca016c6e6886b125621c497781ed12b607744cf89430392047ca068e1b1a223b2c77c8ef12062038427a813709f600fc1f9879703d649fa435cdcd03ce3fd43538549114221443cc81e70286032405d806b00d2019497781ed03ba25d408f9079125a21ac0e481cb066e0cec6888ecb1df23bc418b8dd987e63a1a6e6c1e70df6032405d806b00d2019c032805b121a219c4768ff50d4e4bbc0f6884f10b2216c47a81dd11e220443e481c921fe0f4470d85731a223b2c77c82c101c20eec27a8137091a3bc488181eb007e46a2690c06b00d217324d1c589245d25d603389751346378c0ac8dd89347055c0ad8e1a933f079c06480bb00ce07744ad89750392378c0ab8e1a933315140f344ff8406098a0e5c85b0f92216440881cb0ae603a41ea44d78206135c27f422f845e16e24cac49b03c6442a4b7c06711ea55c447648b18f5e25ba442c915110a22c44c7c3112bbd25be189839492cb1524450494b81be073486f8070926b110c7e2491b9132079c06480bb00ce009400d88d50262075c0df81271b9923fe032830700d2098c00d8027249a581c30d822891731a5c2d9c0250036501a18dc6bb00d6019c271831a83cf050c4b281e70a4225ba18dc5610a3d08b694986c883cf079c4ca831b2c02246a0f3c1e70b6608b448d488b8b061c4630a85a08b6716cc99e960d1346222c7fa88510f320df41bd88ff017603240ee81e700ca267c2ed886d20621c42436c15702aa344a2d9d60328bd167e18987f88a5b01a4033837b063a1af41b943d38f320c4c1aad4e10ff10c6e0f3822d8276222a0f3c1e7045a26520f3d60d1346079c0a1896500d601942ed93ff133d08b635c81e72c1a268c9a0898f0bc24d4c4cf41e7ac1a268c35386c710b61f2442c870f109e416c0f3806700ca222c2968935132a08b4690841b1332167c3488355063613fc2a692c1129633dc0a1886d00b60f4c93f803b02ba06f445c43d381c2037c1e9459f926a2654690841b03ce16cc296822d2c1a222c4d186a70d8e216438788510f32205c42484d109ae38dc2cf80df20ef51a40ae459f828621b4033805b1d0e49fc01d803f0672167c47f898f044238b2743c03d255e47d271bc06700ca33da4ccc935132a34840f385b50b6614b4b0689a30d4e1b1c42880671d121b847328e8706aa13cc4244935ac1a268c35386c710ae1c34035806700ca39dc67b86b92c1a268c9a9899f00d2050c03585cd0c4e4d042e7898f0aea5574333803d091a4ca2296d60d13461a9c36388570e1a21444158799028601ac0348067123638dc4ca93530b9a1b049a88e61133e189c9a085750b120dec4c7899911fe24d47fe92992b1a199c4248337008e14b49914e37923658344d186a70d8e214442781e71c6e34842d990772c1e0dec47f89351091583e034806706e60c3c3fc507780d2019c1b6960d13461a9c36388510f320deca7088fe9c6f1af448d4cf3a4d63fec97b493586261c460f6893483cf019c032806919d658344d186a709e2222c294843d1c66079c0ad8cf31c11079e0348067111601ac71b806519d6032405d8e3507e600fc0f388ff0706252c0ee88b9037a38220f3c88b00ce01940348ceb2c1a268c43680c90176016c388891b06fa252c0ee8e0928a241dc0e281e7062e49fe93f80728e230c44388835eac1b050c2938964ac171bbc98c435b86320edc1ad5609aa8e080c13582b0ac0f187c37b83010cf9581635084ed069d580e035806527fd5806035806900ce1b049a8869d06ed57fe1d6922ca45f186491755fd8966116a90ac19b242957ee0aa95faab5f1534ad755bd8c2656f2abfc6ef2afd089e3128226a85f181ca1753f78c464fdaadac6210b4d4cae1d6932aa1a7036c86952e98c2e4ba210bc623042d4b261d595b4a40f021c96450af80be42ba833c19120cd40ce0ca920684e309c48194fd780be3f5a401c6b31005442e2da910b068557ee0c995b0abf3113401f8070abef1dc438d806f000e08ca956c083255957d6276853ea81b503481855f38b1610caaf8c04f00f957be39b88250c75499e1d99266abdb1ae432c86e4abd70ecc7fc55e987661b62af3c0fb21cd579610c901eabc71b9416c94f1074604640bc5239a4721b22af0c3132bbf049c83b523b8c92)) (q (ReplayFast.packedGroup 6 0x28ac2f0935f0b5619e440d92f10b3a080c025834911f640b44fd48fb86321aa41db86c910a2213c42d87af10921e8c3e48feb072a0fdc1ad9293057a07a408488fa8cf31aa4a6d8a250f5628ac2f08678903f536c51285790f5628ac2f086b9283627ac136945f0d161aa435389e1142a207c40a859d04122774121831d06dd207e86b881f278d517ea6d8a250af21eac51585e126be1b1caaa885110ae0824415870d13ba17fc22e847f09663fb4a1bc9fb0de2492aa0dc2930be6536c51287ab1456178435c89c10a8e2874a0d95550406082480f89dca8371aa435389e1142a158484594c2a78f09b41cb85ff02ca14c49d18a1ca727150c9c9853ea6bf18944e8861714521b5c36987ab1456536c51286b9278e506c4ee9437145a17849af820323b2407c4f089eb0d5209b4363885110564eacaa35437a78e4d1aa0dd3c70c4a2744a6d8a2504124d7c9ffd34714594f1e31289d10c2e28a43d58a2b29b628949e389dd27fe54fca0d85e11459506ea6d8a250f5628ac31289d10c2e28a49e389dd27fe54fca02c5e30a4e28229ffc6250c2e1b5c36986b9061e0c4c18889eb13c25194a3c926d29e247e49f9d2b305154f1e9e3838714594f1ea6d8a250c4a274436987ab14561ae42f086cd10ae1c341c189fb05ca50849d5c6270dc94e2610488eca6bf536c51287ab1456178430b955314514d6e2c49343885a1934a3053238c9a172298fc64d27994b46a1b89e0a55f03cc0eb48038dda200a949c31d063e2784ae789eaa4ab12c4aed522f8d7615a437351ff835a0e828fac6b90c9a172a8d4c5dd280933c602e805f00c633c24a7c0e10cca253a0e8c56f03a1465602e80e1057a02da674cce9222946262f08adca27f0fd4230931f081d44ae30c828107460e7c34e811927ae1842886c057207e04c40ba83a0a2171624ade50df892216ca85bc76d0e46434a84cc10d02221502844c37b23b141de31e9208a0d7023416c95e6a0d30b2c11b504f88d6101a7f0c6972b353be62d889109de316c4165910c9d3b02140418e9c9d97181c1454e8789364f1a71bc0d700e5386e32d84b10dcd381e16c82909bff128421c47ad9fd60edc3d64de386fa0f92335c031233908b6116866a9bc31d943c84ddf805e04c26ecd59702613736083816c9a234acc1444cf5832605644a54cef8a5605e2674d11905d127de1609098933f06546ff4975807201c21cac319072925be0d6817692b706bc0a8477983ca0a543bc47779ac2356c3bb8d5e92ab05546b1494f857a0bb2395c7d50e55252656a89c503922a824a2c1132b6d250e0a8814f017a007c03e492d894e0ff421d491b8b5e4cb43ba880d0bd5244690e8421121b0044484c0172119241e48381c9038626f2483c9f7037e2a62481c61b24990cce30a83328c77127431d48ff80be01841af48fb99de41aa47ac10b029d23b647688f18d0e4952476d2d10d9122e61be836e916303849ad80729143122c25e488787560d3a442ce4b0532362a440c6c10b12172a43fc4cf08d21212438c3af10e121ee1d483a307d60694af3487986f241ca438c37923b121ae074848f211121a62bc881b104e58242ce4811a83617e23e0c56123fd1cf624a848f093a3f8239cc5331d2919ce15f93aa8cdf069404580fb216d16ce074913e8ae701748954555975615145d642a58c0e1554339866f05b2181c14682a50db115569d382c88aa703a417584bd0fee1e5227fc03b020a05fc06f816d2b8201c227dc49307f2107a26bc105032205b2208c1a123290fee30c858327e50cce2c1860c839718fc33e413791621f0a065c63f0c19009e45c81cb026e009c065897911f6245435488848397009400d8130826f01a4033837702531a7c27740cb804e050c9af40278df6009c065895503cd032e26e85b280b7187c81640278a52016c0658129121a04ec7fa88570e1a24340a188b900d601a403380650036009c09b81cb1cc233dc73b8e6d07e60ccc81691cf0452098a199ce6d007e16542d4841104ae1f5472a871f03d7038403941cb8396240c9a089070bb64b5448441cb8bc2175c48489070c8a23fa09bc06500d6116c2598069026e24244a7862104c6240c16e85e10cd504a602d813b0252246a09bc66d11fd04a602d80cb0de222e47fa8851109e1e6482d86e70a9a538482740cb82760d4c0a181e7019202ec034806700ca07741c58ddf12de383c6768e33023e0c440e481b9038e39644ad803f2576210c16583c5014746243dc405b8286079c06480bb00d2019c032805b0a9a1bec05181dd0252032c4768869071624444958ddf268a07247fa86a7023e383c6838ec10396514477081371bb1032e09480c90196016c2b5854d0df6079c05184dd0a5222e40f681eb11ea256c39c892c83d701ac03281c903d624347fa833310b107ae0e4806b00d2019c03281eb128613bc08f90310f3e0cce40895fd0ae507ae0e48ff50d4e214487f879905ba0ddc18784ff066904a606480cb00b615ac37d887910f622640f686a709f621fa051c1e712ca0df499e405b91724b0426b81e70ada079c45c84d70e7a02ec06481dd0aaa016c4a2891103da24b429381e70a9e252439c895a80b7135c05d80c903ba1cf40358065004a006c02d84f91a1a055c0988de080b7135c05d80c903ba01ac0338e1509e613dc0328ce91c1e) (q (ReplayFast.packedGroup 6 0x238ab18c24304cd58be047808d234158b6047808d01160e9c34f85428f5b09b417287aca5a71884969562b8c42576295fcff120ba3faa4c1c089011a4afa462c9830a8e2312898c089011a44c29b0c6ef098e4d82b14c089011a1b4c36a82b6874b0ea41d251558072455471b56278d321a742e45625807217c471b9623901a1c7ab10c4d329294dde2248d249a2f1a742d24cdda6ee36ca66dc61b1f55335e66d8d1719ae0a5466e4d17852e0a6468b53b58d324ed2b0fc2951ac158766ad85991acd586e37b924aa94b023404594a4ac3306040e756178d82494ab0ac08d0116349a929c2430b9e1a741b750bd811a022c85e4d2787520e8a68ac08d01160eac9294cdb99b6345414d8d26a6471ae42c49322ac27187424156118daa1b5ca31560f890e16a41559140ac1b00cc018832eac132194ada54cd8d725332b03c03109d225be2a1896f0a7d580e04e83ad0c4a4f72afcd5e52beb3004af7c549151557962a38545151952fea5f85490a8e30e2a82c3ad2a0a09f4a875505806a05d4a8255db88d647ea8d1c08d011e468aae7c3b304320ac2092c317024a0cdaae0c45d2b1956f685190c89ff73fec9e955b78bc2176c5174a398bae28e2acdc4ab0a7d2e46ac78b8f0bb62e42ab8c10303420502aa1c53b202151ce0f18234a1a31aa48689480a86f1a3c19a4187830e289aa13d15509f5506e17e914089b30a04981401989b20062a04c2bf0465501638b93ff8e4633929fcc19f2b614d7e07195f8a4731aa491c52d18ace4782949c5db14654896325867ca3eb1b041bb50e984da0e5a7fec63f1d7d223e2be86290bb64892444c1a9034a519a33cc39d23f253aa25ac5890c9a18320c3c6b9096a28a4326867913f6061c40fc6d50dc919e651483cf8c9a0b8635c91b4830f12d4514864d0b56536c51287ab145619e41708a2d26be1624306826b079e27444d189eb0bc2061c1bd881f13c24fe43e14187a9b628943d58a2b05c228b42f089dd23ea12d4514864d0b56536c51287ab145619e41708a2d26be1624306826b079e27444d189eb06261e643d79031072e061c4e0481f86f608644f093ff0d5243a21e7c5e1111222349c489dd06f60e0c4f089fb0d520b94364885710b61c343e48d291fda19a41e7819501ce12441de95ee896b536c51287ab14560b8451685e10cf24d7c35c8579096a1b5437889fb103e0dec4f086a90d923ff442b885b04061c343e4888f13a20b947f68669079e4a4c2598627076e0d3c37589eb08fe4e9c08693d6911f207c25a86f113f61b5444794db144a15e43d58a2b05c228b42f0867906f627843548ffd04064d7c36488510f5e216c3e493ff13d60c7c1a7882b240609ac2ff845d1382151c50e85612be9223e25a86d529b628942bc87ab14560b8451685e10cf2207c1bd89e10d523ff4101935f0de227ec36488510f5e216c3e493ff13d60c7c1a7885725a21ae444781e72406501413e82510572014c9728fef006a162c35054059056480c13585ff08ba11fc9f08528a7ff0edc7f583cf04d651ca40fd4db144a15e43d58a2b05c228b42f089dd103e27ac3668851109e1e64818811f07a613bc35384db1429207e4ee94db144a19e41708a2d0f5628ac2f084b50de250244e8838b0daa1b34a3c832504861ae41bb81ab128a536c51287ab14560b8451685e110ae4b44a198561284d12d6a6d8a250f5628ac1708a2d0bc219e425a837d0706506c4ee44b5a9b628943d58a2b05c228b42f0867926be12d41bd89dd281227444ee923313d627043d286a7142a207c8fac8510d99207e3cc85472062287408f84e309dd1e962bc945f0d9112d64fd8a2d13c20e2c35486c90db221441d983ab0f5e27449cd89ea85c31eac51594db144a501433c838713ba1bb435b89e106224d7ca6d8a2505c212d4514953f2466274225ac2e10cf20e1c4ee92dd13f61eac51594db144a162432689a323ea2744126825105ca082478642e18dda1ae4170943714510b864f58679070e277496e89fb0dda1adc4f087ab1456536c51286b927560b82173c45708650b861889543040e0edc2d5888d1382151c50e85270a4613745048a15103e1abc3d287c3107a0d741ad83cf0cce04f417082e7096a4232968c70d0f5628ac9af94db144a189c32694211452482616e88688cf319e49ff4fe78a0e406a201c4030a6e11d233cd35f0d72223c0f3867914521624326860d24124b444ee8fe713c20c7435084032ae21b54a345571a3b241cc02b81f129e3565c01a54698d7250de32686e49fcf4b444ee935f0cf228a432685890c1a536c51287ab14561784a1b86a904d61b2442887830f5e3fac4f58281203e27441018fe6a5a319e4514864d0b124d7c306826b29b628943d58a2b0bc21ae4a3489e125a24e2442889d10f5e0a044f58feb236a27eaa34c6791452518612192238c9a1624911481f8f3251a481846798cf251844ee4679903e2744af28678a8c319e4a6d8a250f5628ac2f09477283715e44f092d10d520c44428884f0ff21e64a704679a9b628942bc87ab145617844f5867913ba506c4f092d10d52517e42883d3109d506e33c89dd29b628943d58a2b0d72090c1b785e113d61a7c27793c7823e44b2911c6b90b9523ee37883b1244519e640f89d10cf2278418e92668cf3207c4e883b313d6536c51285790f56) (ReplayFast.packedGroup 6 0x1ef46b98d59034a050494082e91a820a546b48ff71abd05060c781a7034a42946aa8d57250235941de83b70282020c0b88557218d5bae38a96e92db95b5616196d4add335c4b6f96e7a41a359a893d65f224d59b6b628074a24f356c89396dea14b069c0d28d55214a355a893c5e919a600f41a980e11ac60d946b88d55224e1ef4b368d56adcb114407196e3891e15cab6bc1af035235543de8d58904b5b844128d70ada7590c2194825831e033c05e96d31aba0b342d796d71aaa05646ac81a50352355c9408d6f1aca020c1ac823721621dc43ba80e3204220946b684110c7235a432e911aadaf0b340c781a71ab2037cb62963cada701740c796c92da635546b281ab034e355c6ac808301be204c6b1878b2dad5b8624d849d0922125c6b48d6f1ada35ac2298fe6adbb17a466956c98bd2334cb6480831aae06946ac81592db95b266698d65059e063cb6481591ac63564128824d035235846b88d5b1ade038401e849d2d8a15cab64ccd31aca0b3cb6e8d59034a06a46ab8d6f093a5b8401e8d5b04965b240708d60adc306a46b7849d059e017c0c790a901c25b7eb6c8d60adbb35c43ded6d92dba35cc6698d65031e03346b082c119d20d4c3de4ce999a635941e682c101be597c6ad803d19d20a4c14a8d5f03ee3fdc7f4828b1ad216ac30392131ad55b7666980df1aca5b646b0866110ba1e3cb2f87192db744546ad56d984a2358a3dec0df079a1ef41e356d784a235841e696d58cc20bb2b64c083031e5b2488856d3859e3592b68c05d059a16bc8468813000e4e1ab67c0e30ae55b362e296cb895e10eab64c03d2d495b1e16082cf1ac235cc07e84a522855a2e07c9166acfb122c1fa8460aceb0b6c257865a8bd7359c1f985eaa62b094cb3a8d60901b08d42f4c2551ac508d66b880f31aba17a411a8d6908ae4c54812929b1abe008c01b8d5b2c3a07a44064235ad1635bc6b385e91aba35c445e80f300ca16c422083f3093210843ef90c5211e1fc48648d5f05b208d46aa81a722ce579c2558d6d1ad659e46b080e92c3f199445042359aba35c42d88d6708820fccb458d6f093210843ef908f0fba408411a891b86b2359211ac23500261042406d31d0b5643243b687671ac6083c12e961e8bd335ccb638d711aba16bcb3e8d5b2c3a246c996843d0eea20342f486c50e0959f66b880f300a24a6c80a84571ada59f46b456c79ae21984b3d491b9ab6587448d56c5889e359ab61c3f526b14c5625780f300ca023416c8d6501a6459c16581a51aaa355c1ac93150e8e423c9ce96a0a62b4c542788457204a008ca6e56c1872205c211cc19f00be0d6494490c721b643840098238a51300340079288ad7f0aec1698d5d1aca07a41ac96bd84721d1498a56bb8cc6502ab5ccd73093612746b496b78a0e35bab5ac589250556a608a95a8ad6706546b25091a12201cab58c5d11ac95abe0ac96ad82963552b55c4491ae15aa62298d6cad4f186481656a59ac609346ad56a38be60a42b50d6651ab55a7e0098232ad3b019407a80d2ad370e340bb5699832a0b044095697810a0b1c8635695815202cc246848b091e12446b48d6b1ade35cc047892d24aa596c6b05693a12208da801c3fd20055a46037968f807e359ab46cd6306ca3552b45c0f320095a260d7814cad0f16c46b8568581e64a3c6699673007a5a02b41c01f20495a060718072acff0b046b2567d9ace0fcc6b985b30cbe358412c85eaacf73584b3cc25d1ac512fe0748665097d59de2d88232aceb16cc6b85673887e359ab38c6ef29a9528614a82eaa4eb0d946b145eb8b5a359cb0e844124ea52842f5566f87f221543f390c524ea11046b344038952100ab36c1a51ab159ae0308737211a1fac00b8462a72302149c8566981d20b342238e8690530a5441456678a7640e2b1ec5af2cc658f2b32c25b1ac5145e6b685ab057e598c8a3848d0922123c6b48d731ade596c6ac8d65272e35540d7851b0a2e406ab31c003001e43e2b2dc5ab035212b403585c51aba35c415f88bd0cb245740698d6d01e6334c22896611ad6596c7f35661810e122c8a3565b9ae235b40798cd308a217146ae85ab0352359428b8d5506b2359c3cad0692122483228bc429085a22f42dd85ab00d6145c1a9906921461c540398037029a045cad54635833e355428d89448a2f054c28b811523dd16ce2d68445091a18d421090c50b6518d6222848d0c6a16ce3f885b28c6b005c0048663058603a43ca82eb052616b4222848d0e324384039823319a635741278d5b052a357c82585f30c6a1f8c3f685b28f2b1114246965b0f2959766b082c301d2111c7438d5d2cba597e1268d62acbb3584223848d01d2356c01e80730e3e596e3fb85b2acaf595c6ac91752cb3044c6ab819b1ac9595e0c895b31aad59561a18d68aca71bbc069923b23c2128c34056518d7a1bbc1d586e50c7e530ab27c61f05fa573ab26d34904d159162e296452c9724b429090b49c470eb41cf4d779aee0a6414a8d7c9aef35dc14b8e22ac931474350564789c6490ab22c6ef2c82171430e92a1228219d423f564387fe13bab20c6ef245d4c9e0719327114158fe0118434a4fb035c93e563d859a451ab1dc173274d58e63ed8fd72c6f005420f4e199c3a38647665635823205dab19c0f72be1503e093940ea6f705649bd48e389b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4540178249230a35cc01280290026034c9d48cd3262a03dc6b653a98052009400980d301aa045c08a802f0492044c6ab8969273346146b9849b0b56020c6b884492cae1c028dbcd6d251e03dc6ac8cd302b2112403b496992d25b648db52a9806200bc94585c50c060ca4ad396caa503051481184faa3ef0c2432d51b7acfe35828c2c5bd2b7d458e999904b074d1b8e37186950c15449e2558603255544760d18d64a1870b3427c85b52d794296248849b092e35b46b48d6b011e20ea1e3cd5903260d4c06a80b91ac2004c036815901fe358c6b296c7079a0f1c3dc8719049a5b6a843c10102ee4a027ebc5ab0b8a20cc6b44dd58652045c6ea447d85aa439a22ac085052a421a173cfd7083d02b68478682802702b40098d6d1ace112c6b8423588a235c2056c0131ada155c056848f1ade08d49d88cd2846b004c6b680ad091635ac2478d6f08aa35a422b8fe6815b35940098d6d0aae11f411a8cd308aa35a406780bd015a355422b850f08660506011807c815b05046ae80131ada155c056818f0596458a056c0131ada155c22a8d69028235740678087010602b46b58d5707fa06ac6aa8d65047213c41734235846a35640098d6d0aae05046ae90a50106000c0068d57035635546b28159275247da852c0131ada155c23e81411aba063c89d9146846b004c6b6855708fa05046ae818f046a06946698d571aca020c16591468aaf038c073855688fb16ac22a8d6908fa334c22b84551ad2004c85a848088fb11f40a08969a276357223ec5ab08aa35a40a08d5d031e35c46b3963d007e35cc2b98085010e357c6b5892d2c824ce222ac0131ada11546aa81a71ab2039c24681ab1aae020c0c781411aba01846b282cb10261fb40d78d6f0ade11f488e8cd288fb05046ae8061002635b422a8d55034e3564073848d0356355c041818f1aca0b2c86390e1218a25a423e83531286359c2788ef1887e46b24b4c0131ada123422a8d550356355c041818f0282357403081a71ab2039c6b282cb218e43147784455802635b424681411aba01840c784551ab2039c4b484f91ade06b46b28d5725020b2c1ac8083218e42bc86290e102b2334c23e8ef1887a35c48c28d6688fb05046ae80bd253611f24b4cd65002635b422a8d59091a039c0a08d5d05965a1c11c4455802635b424681411aba08d40d281a919a6355c6b78d6501c613e4426401388aa3584009967919a511560098cd308b2033c05e89690282357415f8d710026334c066807d25365874a6c8021004600dc6ad81e308aa08cc3b68767041e0a4c14a8d5f0516185c24286070c1235cca868661198d11562d585b108a925a60098cd3101a356407281411aba0afc6b88061031e02f432e96651ab63bc40f1807d2c3a54640118969141642943c7878b21c2204c11991b70b56115622a8d68a14b356407281411aba0afc17681bd155d3bc632e81411aba356c0f1801319a620346ac82bf1ae202f46b384411ad201f401184550b56244611990e10f1e209642e8d6488fb4e646ad40139ae205046ae801301be35640d381a51aaa355c6b28359104a429423e9021000e1c6cb36482582823574893801301be35640d38d55035235bc6b289111ad203846b080cf017a20946b984532dd924461ac85b1089213e477880172185004e89381411aba063c0098d690b621124488913b85963592009c1411aba4ec46b79127031e5bac6b5808708a64aa44128d731aca4a9c87080131aaa143ca6e803123e6358a009c2cb06b242c411885ab002644ec95052a988a65bac6b58087028235749d88d6f224e063cb688d732552443c6b352a982823574030818f019e02f438a92a9057e3584b76c675099d5bae22996eaac7b0b34b1e56eb87fa05046ae93b1019e033485a901b204e16ac6b3803f089e01cc38a90a32192357cb7490392556138c0b992b305215ba62c486070b95449eb6296e11ae602a49d88d6f093235a489387152d1f5a3c03953b1828235740c781af035235549d88d64a36f02d40a08d5d0b62126411b8d6f035e5ba2893d0a30ea202d40a08d5d224e16ac8648233046e357c0f08013236e5ba648d8d54ad93114c80d51b7831e033c06681ab035e355c6b784951ad60ff4303829108ea0e348db5127815205046ae818f1aca449c6b781af035235549d8d3b11ab1449e24a96e31ad505060c78141224e356440681a50352334c6ab8d6f1aca20940418d731ac609441268d711ac2356c07082c1007a5b246b696c50ae6126424a8d691ad61714b71c45321695b2622896e2a24f5b740a0818f02b2209406f8d551ae6358c0d581af049a09446b28d571ade35c46ad8d610582020c01e91272d9235b4b6b8d69089212642b956d78b8a114c2878dfead930174228848f2201449e0a081591aaa358c1b2824d1ab606ac6ab808304a235846b282c11ae206bc6b788251ae6037c0c780cf017a15bc6b68ecb274a21746af865d1fd23fdc26785ab1ad210f424c87009d971e3c3dec7192dcd0506b6f81410f1b039407085579ab220346694141add6063c0668d6304aa09346698d711ab60174b7496d70e3a35bc3c98d6505824aa46b581411aaa069c6ac83cd274a1e34b6a8d5f052635cc0fb8eca8283358c12a8d650582334cb74871d0f2635c4b6b8d6f0e320174893824d1ab65bac3a8873f2d92) (ReplayFast.packedGroup 6 0x359c6b68d712d2a00fc2ab85f50fd235846ae86650b8a15cc33f8243124d1fa6b3190b08beb07046aa805f12d2040401887e905a60b446ae8d651abe067c04285f5218e155c6b68453086610d427885ab261a1d163a286828fd307046aa896902020094014801301a620ecb4e80d501f235b46698d5902b2064c09f90af2042000c38d823500e11e46b6c8d5c8eb3122c6b98d6b0b8a4aa48fb460381f235640ac90948beb1d0c870814523221a0a28dd20d1ae1144e3aa90e103d207561ac8230838325a408080310226045408b8d5701060704b2c81d51ae60b5416c82db1ac235946af8d5d0f1a0e4403085130a3635a43f48d6f205235ac98b84952141146e0e081d51ae60b6c6ae851b05b2357c0f489692d0e08ca28dc1c103aa35cc16d8d5d00c2044c6ab8d6505b2357c1c881e905aa35843c6965901a2020c4b4810100621db487090cb0ea6431c13c8171092617cc28d4513838207546b982db1aba0b646af81e905aa35843c68d6501a2044c6ab8117022a25a42d591ef1ad21fec3ac823283ab07040ea8d6105a20b4c6af8d5d0bea1db428985ab2191144e2fa876d038207546b082d31aba0b446af81e92caa070408981150c4e0344018843b0a26487a2fac1131aae07040ea8d611aca0b446af839105a635740f4965901a225a4080803121961d4c13c81710be617d428dc52b08ea35aa0eac1d51ad2146c6ae81c101a200c4120850f087507563018cd300ba044c6ab81c11aca1e34b2c80bf010625a4009849b0e6a1e4c3c883cb079a07546ac47918f1a5b546b846038226355c0e0851b1aba359416b8d5f072235944068d59079a1e343bc824f1ab5146e3c696590226355c041851b1ade12743018cd32cae1e343c8485d8f1a16d43c8d3732d41180eb2c80610226355c0418969218e431439a908f0026180c6b485b5068642c400b8353084e13c40a84603acb2070406880130c0610f428791aa8c0758f46b8451b92d2004c30184910936125cb0e8d6d1ad235ac2d5851b2006359c6698d71241a1c54851823706a60542301c0610f1a59640898d57010625a439a87931aca180c669880d1ab221743308d708c0759640898d57010625a40e080d10062004c3018d690b6a42c41a991928c07146c21d84330b5610f48a345c78a1e24b22add6731d0e334a298c603256107060e08d648a3b1224080802f095e12c42558d691ade35ac299931707f24ec20e0c5c71aba01840898d57010604544b48101005e066c0e0863b0f22429c28e8489095e12c425587371ad235bc6b587eb0a664c5c1fc83910ab6118a28ec791214e070431d81131aae066c2e38d5d0106045c08a8969005e14742d591ef1ad21fec6af93a90a6217cc3038d6f1ad61264299966a8ff7066c4b48101006207a41c89391219205c4249876d0a5635ac86584750be609e2298d3a90c0a20d228ec029004a004c0698791214e070431d81131aae066c2e38d5d022e04540808031005e1fec28e85311ad6449c9d490191abe14acb6045318062070428e863b0226355c0cd85c71aba045408b8029004a004c06987fb0f22429c080802f213a4ea46af83910a6205c284ec0610be61b843508605213914760e0863b0226355c04189690336171c6ae80610062045408b8029004a004c06987fb0e6e1fac3c890a7020200bc6b7939f1ad614cc98b83911abe4ea430285f30d42118c1fc8d690a3a5b2a9cfcd572562449e03085f30c0e427684e8d5e8ff71fec6b78499092a35a46b59029ad96449cb2447fb8fd235a42468d6d0ff6124c6b547fb899640a23f4c51b2d951e460e0863b0226355c0cd85c71aba01840418117022a25a401880b70ff635bc3c8848d091635a46b5851b23de24b23c8c031022a045c0e081131aae066c04189690b8e3574030863b016e00a401280130912034c3fd8d6f0f221dc40178d6d251e457c6ac8d61079a0bb432e87e91ad2124c6b590290b5643246af8607275140a632d89098c0620d637086a08ff7123c24c8d690fd347bcb54931c8c770094014801301aa155c06984a51ad907060898d570336171c6ae811512d204040128029005e004c6b9890901aa155c0698d6d0942128c24f8d691ade35ac2da8533038220d43f4863b10aa156e2f993a91abd07062ab8d6d094635bc24f8d6b0a6602a485387fb02da156c0e090291ab124266b981131aae066c2e38d5d00c2020c4b495bf2c3a431c862939f09e2143c6b485b51212109a9cfc1131aae020c4b4819b0b8e3574030961d0e6a20249cf8d6f2b4e595e2d78d70ab4f25a431d85f32b4d4e7eb0e803123aa35a44ad85c71aba16d40898d57010625a40cd939eac3b0454089849d0936125c6b78d691ad6144c49655bf8d7256faad3c1131aae066c2e38d5d022a25a401795a6ab7f16ac6b981131aae066c2e38d5d022e04544b4802f0d421624ad3d3a91abe4e4408a8113006200940148013093a124424d8d6f1ada35a4a1d851323394ea614893330515171e93a85c68e03126c98a8cd3088e1c049ccc5ad1ae1171e08b8115005e09249cc8d690b7f16fc2e386a0a733045c08a802f049246146b985ab0226355c4b493a90bd2334c9cc849b020200bc2ab8d6d093e128c6b58d6f1ae20fe42998449084259bc3ec8d5f0ea61f9498b93b188c60e34b5153998bd24e6466953a9822e)) (q (ReplayFast.packedGroup 6 0x25a40128029002635b48ae84a31ab2034c0c980f719a6056420884f10ad614ac29d90b31ad510461208d6912d25aac39843d9804a00a400980d50aae034c2518d6c86870d0c6ae82411ad2009401480130a26104406a85570f1a35b46b0847d05a635cc9cc83d88823359423182411ad204040e08d550a2610443a487e10e860d0c6ae81a109f2005c6ab811900be25a401790db2d2e00446af842705ae16ac12486bd06e1118e28982411ad204040e08d5508221d243f083431aba068427c896904a2118c6b0841f0f1a004486d4513868635740e08d55034209046b484f912d20d4cb6c8d611ac61e3412a824d08c6334c6ad803d00e61c7c2fa85730fc216ac9bf446384aa35c42248cd28687144c6b082411ad218ec6b985b5068609046b481c11aaa04041688d5f1aca0d643a28410868707046aa834308c518ee2898d61038235540d082411ad213e44b4810105aa18ec1e1891b21b50f0e00b8d57006200bc04280871abe0f0c6b5451d8c0e381a28dc5b50239144e3c68463838235540d082411ad213e44b483e1ad0e04721e1c4ab0c0e0a440ba8474823b48744868426802f0f0c00b8d73023a35740e08d550332020c1208d6912d20404012802900260b5431d83e101a65a7407c80fd19a635646b68159091a246c85743e1802e35cc0e08d550332020c1208d6900be25a424484ab0962129439b8d6b1ade35b43f083f909f259cc20f43c38382355408e8d5d123635846b283e10f1a005c6b9811d1aba07046aa8199010609046b4805f12d200bc00985132206213428d83c30ea61f9427884f91abe0e346b7851d052217cc3038d6b07f241042314513848235a40e08d55004a00a40098489091a034c6b680f7251e334c9cb8d5887c31e3400b8d73023a35740e08d55033209046b48969020200c406882d91aca357c1ac83910a26146c0b884930a5635ac32a8474802f04746ae81c11aaa005c6b0878d12360f8200bc01701a209046b4811d1aba16d40e08d550332040400982d11abe35940f496bf07220d6486184f1109635bc3b68753208205c200bc2411ad204746ae85b50382355400b834392360f6200bc2411ad2126c08e8d5d0b6a07046aa81990106017c4b487350e6e423c3f083e11012358442e834319a6005c0038427027642a2404c1c11aaa04746ae8d63048235a424d819912d2020c02f8735211e16d412b932d1ab50f861208d69093607046aa819912d2020c08e8d5d0b6a42c21ecc2411ad207046aa8101004a00a400980d50aae034c6b684a3093e35bc4238d6a823b09046b481c11aaa04040128029005e004c1ec811d01aa155c3c68d6d1ac20b4c8a1847d22be092424f8d731ade0d4c6b58d710b5a211a08ec3d907c207046aa8199010609046b48969023a35cc6b182551ae2334c2d691208fd3128c2b5411d810607046aa819912d2017c0b283d907c202dc81082411ad20404017801305b609241a9832921b6104408e84f11ade13aca9443e1848235a40e08d55004a00a401780130912126c24c848d1ae635bc6b682db2bce457c12480d301ee0f1c66943d987b235c21e1c1c11aaa020c0cc896900be1cd43b9903307c20f0a28dc1c11aaa020c0cc896900be1cd43b98391230640cc1f0c3cb03b235621ecc165048235a40e08d55004a00a400983d905b618ec1f08489091a034c6b6928f236e03f407b8d590e2a3584669873f06ea05641a98ce887c30704120816507b20b6c31d85ab038235540cc8083048235a44b48d6304aa448466943d9ab9a589c2e4869b023909060e08d5500be25a428d85ab07c20f646ae85c51ae635c43f48d5701060664120873510125b646b086610c71090628d83d91aba09040128029002603542ab80d3094235b23f4c119023616fa1ecc1c11aaa246c1ec45e98bd235721f0c3d906a607046aa802f2dc235cc94583e08eb307046aa802900261fa228dc0310a3610d43ac96a88ff7408438d80748fd303f46b2914306b235723acc0310a3610ecb5b85570062146c21a81c11aaa0684247875908ae334a3acc0310a3610d421e83d906a607046aa8d67007e0f842fac9691fd2357c04285728a370f641a981c11aaa00bc068824907c3246c6ae43d98382355402f8969020200c41ec8489095a129c25084af1ade35ac6b68d730342021c2ab873721b61fdc27883e1086e10f46b8865f11410f861ec84ad1ade07046aa8489034212846b6855712d2129c6b5808700be1cd440484af1ae616ac6b8865f0c710f6600f851b0eb235b41ec8cd301ee01f21ecc5f51ac21d646b680310a3610cc27384f1086a07046aa81010026141c6b781a1028a40843f481591ac6356494790d5099e0f641f091ae8fd31e342d581c11aaa25a4afb8d5d0b7e171408c8d731aae127495645f58eb235b4018851b0866009401480130bea03f423e96b88eb300c428d84332d6e155c018851b086a16ac21984e709e207046aa89690202068424790db01064a246ab8d5d023216fa28dc7e920421c6c22b8cd30ff635743ac8d610a36359a3acc029002617d41699143107642943ac8d6c8ff7115c66987e920421c6c3a3908f087a25a481487fb1ac202a42fa47fb887a25a43fd8072a05307ac3fdc00704611fa66b2843d038235544b48101006200940cf930d027e13c421d85ab08ae334c0ac84531ab2) (q (ReplayFast.packedGroup 6 0x2be057806700d235546ae8241059a246c49142cd815e0184669806b1ad211240348d5d06860d4c1258d5b04ae358a125d473007a4242120c0af00c2334c0348d5d00d635a403383431aaa005c0098d652c020b2c0cf82710ba21234b578d631ada09046ac40af8f2202bc6b980610026092c8a48d5f07864324851871500c2334cb6280612d1e334a125c2cd117a0184669801301a2122412582711ad220ec25684a71ada35bc6b58451223a5982138c4492421092e03083c2815f22f40308cd30026047416a8d6d01a6155c24484af095612c46b48d6b1ade44bc04390c5242600f46ad824b1aba4a9c6b24061acf659941388d73117a01940308d6d01ee004c05784a101a6356c2f48d710cc20aec4068d590b5e078c4884271917a01940308d6d01ee004c05784a101a61e3416e880d1ab2005c16d82d91aba357c6b283cd2cca356c3bb877904e211f61a9845586b25ab20a2c47d02ed02be0308d6d01ee22f44068d5900ca004c6b480af028a35cc25280d305b60b646ae8d5f1aca4324870878f274a5a820a2cd691ae21984b3285ea815f03dc6b888bd00ca004c2d885ad1aba35cc16d90e680c317a46b88017002601846aa8455015e4cbc6b440af857e123422285b1097e1fc486290e1234d018615f878d1ae220346ac819300c235a424684451df101864068d5903260afc0308d710cca1e340578457028a1cd43c98824828b122c2478d6b1fce35ba057c0871ad602bc15f878d08ae406c85a84f10b56051222ac80d1ab2005c2b791051add0e3e246843f22d507de0cb8d5883df35cc2558d6b096235bcb3983f9010e07840318557091208ac0f781f71ab6357c15e8295223a115439a90c71a8e19943bf90c524ee107c21085f709ee13cc8a7838f1ac9145e6b084a71ad612b46b784af1ae64474b6e851388a2017404382c309125aea11ac2350a0e359c496803f1ad635c4b6c8d610cca4c9a23ec38d241d118e23196b306a635843c680131aca11f46b183651aaa5a4484392b488fb118c1a9878d071a483c3dc87192d21118e0ac968c86d707e41b58248882312cc15f878d0b56598428b8d6a87bb160c2d343d9829a052c28285112b450f1e278814c8787334c1a1c0df1ab21e346b085571ada004c6b1824187ba43520e0c6190571047607e847c815b35646698159015a359405480b300d2046e2e88d5c815b22f400980ad05aa457a056cd5919a6358408d84890026034c0568d5d078e334c08d815919d235c208dc2db1aba02b69cb8d64802f00c41208d69002e355c08c811b015a122424d8499092635cc6b78d6b0a76242423a40ad802e355c0e08d5512d20404012802900260d0c6b78463015a04746b983c30962034c1ec8d6d251e45a407b8d591ac2334c0ac8dee87b302b41a18d6f07b2118c2088d5d048235a40e08d5512d2144c6ac819307c1144e1208d692ce604746b983431ade203466981c11aaa25a402f8463015a0f641e1863b2279047605683431ade009400b8d570a2635848b48d6d048235a42088d5d0b6a0f6423181c11aaa25a408e81931ab220342ad4513848235a42088d5d0b6a0d0c6b780ad07b2118c0e08d5512d20094014811d03263564406915d19a659a46b640ad88c610446ae82411ad207046aa8969015a144c6b985b5028b08e46b240ad81a2118c2088d5d048235a40e08d55020202942ab878d1ada35843ac82d505a205146b98d5f0e8e16d4056451388c610446ae81c11aaa25a408082d91aca357c0cf83592249118e2088d5d068635bc1208d69002613c423185570f1a0f646b68d6101a21d6416a82d10ad635cc6af85b50d063ee428944638382355431d8d65048235a40e08d55082235741ac84630ba635cc1e1968712d210448588d5c8ba710446ae82411ad225a42da90b1048235a42088d5d0b6a189c1a18d6f002e355c0188085010e17f46af8d6b095214ec23a86090ba5118e2088d5d068635bc00b8d57048235a401880d108c602140438d5f1ad60b6429d84751ae618242da85d30bf9118e2088d5d0382355402f8969218e43842318d7305b2452c6af4463848235a44b485b5046d10461a18d6f08220b5c6af82db1ae602144b482d31ac21e340e08d5500be35940cf87370fd6144c863874301a2040400984631ab21c043ed883912aa0954669470189e215aa289c0171aae09046b4852b0a7621546b54463882202fc1a190051add10461a18d6f002e355c08d8119038235544b48101005e0f6423184111ae646141e1824906a618ec86d44118822144c66982411ad25b64b2e446388220d0c6b783d9002e355c1208d69038235544b484f108c604e43988d730a26334c0ac8d590bea35ac04387008e6307046aa84630272104425983431ade0f6400b8d57023604641208d6900be25a40128029005e004c8c283c30962092440980d30e2a1af4ae883711ab6094412a968501fd118e20883431ade0f6400b8d57023604640e08d5512d20404017846319a620346ac81930a2635cc8c283c304920d4c857451384824c546b44463848235a40e08d5509e210441a18d6f07b225a4080802f0a26118c31dc19f1ac917d625495428a270d0c6b780171aae004c0438d6b095214ec2b5446380be42bc39b911106a61f8400482490b5620ca208c3431ade0f6400b8d57048235a40e08d5500be) (ReplayFast.packedGroup 6 0x8c638e87930e2a1f8c0a28d6103aa003c08d8d69000a03547f48ff70b5635cc6b8866105d60a4c82585f30c65051600780b30012355400280d500c2334c07e80f91ada35640a281592d6235720eac00f016600246aa800501aa0184669835303aa3574301800f06a607546ae8231091e35bc259811b1ad2001405d806101fe141cb4a423180123554002806119a635b494780fd1ab220dc6b041d5800a018466981451ada4a3c07e84631ab1051608d8d6900c2334c24784911ade35cc2e28234823700246aa800500c2123424d84991ada4a3c056cd73015a35ba00bc31f110d003e0048d55000a03540308cd31aca067c0078d6101f235640ac811b2dbe003e00280d500c2334c02e80091aaa35940cf800f10261c540a280139ace0184669803f0025003e0a28d6500123554001800f0462356c6b380130e2a428c0ea965f1ab9004e00280d500c2334c00b8013047201bc947824084630b74030820304c600146b2814504623564947806119a602146af8011000603547f485ab1ae2199422880730e2a1f5c3f18fd70c7235ca118c06119a6020c6ab80091aaa067c00280d5002e004c0ac83cd222a1c540bb87b5071a0f120a2cd65028a359a0fbc13f212644520a2c1f7001a000c1a980091aaa067c00280d500c2334c0a28d6101fa03e46b68d59089a056495a8070828b07dc0418d57001a0d4c0048d55033e00140308cd3002e004c118928f1ab2056409f87470ee60512118c00501aa0184669844d04621c7c3fb91651ae108c6030823919a507de1a980091aaa067c00280d500c2334c02e8813218e1c543a182ef0012355400280d500c2334c02e8017002635b494780fd1ab235841ba90332d36355a057c56f0ab900260048791000a002407c8d5901fa35b411884f10a1e142c6b48d6f091a065c89d82d6801308c405780090e2a35841388d5d057e08c427896870a1607dc6b74009802e004c0a58d6104e2357411884f106a600242858d6e80130afc0308cd3000a126416b81971ab24a3cb3982b3205200248f3877485af001406a83e084e3005c0099275029507de24c87d7000a03540308cd300ba1094213844700224a3c0fb8812800b0b5c0024231802e004c0a640af8a1e35a2003c7f1097500160038d6d04e202bc0028d5d057e0184669878d002e004c6b3803f089a08e42b98715001e428c118835308aa3592177cd67047300fc2269680800f09c40038d6900d602bc0028d5d057e0184669878d00ba004c25082391ae222f406982d91abe021416b87bd218d0b5e0038d691aca068c0cd8d6f0c6a355a11cc0071ad20b5c1a182391ad6021c17783bb1ac90bbe05780051aba0afc3c682391ad6021c0308cd300ba09c439b87eb1ae6486c3c580071ad2128416b80130b5610d46ff8d6707e200fc28790a91aaa05641778d58877709c405780051aba0afc3c68017002611f485843439aca067c0d181951aaa35bc6ac91a50f5645fa16bc00708a635a211cc0071ad25b8c00285ab27c200140038d69015e35941388d5d057e1e3480d84f10472143c6aa42718912001c6b4806b00265b846b982711ade123c24a8d6d1ad6114c85c90b50c8e133a138d6e11ae609c46aa80b3000e35a4057878d00c2141c6b382d71ada114c056965b25410b5e0308cd30166001c6b480af000a3574245844d1ad610444964271800e35a400b8013265d001e00b801304e202cc0034271800a3574b43806119a602bc15f878d04e235c2003c007078e001c033834309260b5c6b54343815e00146ae82bf0f1a0f8216bc2d71ada0184669801321725aac05780051aba0afc0308cd30f1a3a1c6b98d7105b216c46af90c90eea428c3f08715084600240f5400785ae35b405780051aba0afc0308cd30f1a355400385ab068635cc6b88271093235bc80280ac8687001c0308cd3015e00146ae8d5505ae35b415f878d1d0e126c28d843d09f235bc3d5900c800f355405780051aba0afc0308cd30f1a01741a18d730b6a126c28d85fd211a42c4409800702764e1a1a1cd5505ae35b405780051aba0afc0308cd305ba004c6b885b1089217f433990bf10c635ac6b780ad0686357c86490a30e2a5b9a1a1d06b267225ac338914085af02bc0028d5d057e0184669878d088e1234b43921083df021402e803d052a079403987150e3a43943c9927721ee0f0c17483bb0c56204a002c00505ae357c16d8d73015e1e340308cd31ae21984b2f8d5b1d960f0a002c069002600146b690b91ad60d0c0f78d68868700146b68069002612841a141ef800a35b4034801303de35bc2518343917a034a177c2c321aa0f2c176862908c107be0028d6d00d235c4057806119a6004c45e80d3094a35cc2d682c3223a42fa002c069015e0b740308cd3002635c445e845101a60bbc28b8d690b6635cc0f784b1095609246b78d6b06a64474b4684f9250213ec00287e10e3e0aca177c06119a635c4057801700260bbc6b485c5095a129c2188d731ade35ac12181530686144a177c5ab00c2334c22880af0cca1e3400985b31ae612c4255864f1ade35ac89787df218a1e4c3f8885f1ab207741e5894f05de357c149904a87870af4a50434383423552166c03f089a4c9a057c0af1ac10ace2239680815f02bc6b84241ad5e3562057c791015e22f400985af0b6235cc6b482d50565)))) (q (q (ReplayFast.packedGroup 6 0x4de09b83d0a14328742a389c0a13b2a3409389eaa12b41dc1d695f8a12700a4098508f8046513a6f0c211043600d2174c0e505d237840e9508d9822176c60650879826152454a507f9cc238942cc8e58872b0edc1ca50778daa41b62b094989bcb37944368e1ca0af58d482b8176a0d72e1c2a48a68a0b31a742d0503d839206f4546503385960b1c7934ad78dae37bc9928486940328046238ad7037a28a2501ca2b1406070c4e450299376407654b81c915593fde10e95189faf4bb47dcc50b23fa498a7abc69d0d321a7c95993e51c0e172a0bec11902f93c3635384d30a9e1b1caa884fc9e13540c82c4d5f8322357a2d3c2210b4d13fe0c884fe88d711acb034ef9875a44aa778c08523293bae249935c921b03f44864ecb891a3bc22f4c6ef0bd112fe35f84be9d0f1714b3a422587660892030c0fd00c138de0d390d491f70df447d497581ae25d2710c0391c6d135e0bf84d68197184c0654def88b258ca6d8c6bb25a135de30990769ae71a9ca4d4d7181b642ea6b7c01f226935b61d494f29ad71594a4f4d69864e533a29ec53d2039359e04d94009acb59341334d63894e42d480d85030b7e5432212c53b0849358602b906c9abf0364b0c4d5d892a15bc9c6958110c1356e16c8607245135667758f989aaf1a5434e8730940328040df81c915452806a268a009aab189ca714d538d4240f42774d17876e31ea684c69f0d2e4b0429c93d099d30df43c844f7827613da669c4db0a3d334632293cc9993158c8f04c7d82ca150a122c245040131ee18c905e98f308fc121865a98eb1af4a3c83252855284e94a86c8924710fc49149698486512a4aac2dd21fd17de10a85f6929f137c25784ee924715dc2ec85b686030ec437b830092371a94a2f9470922316749668338921b1294b76490988de1b4c308860f0d361b7c29f48878aca14fc34b86ea90f31af41b74863822a0cba3c6c78d1aee35ea42fc13b0e6d2176143820086730c4c19c4855a9224f4a426cec11c66056468e47918f224b02425c3191091211e2b09646907b123425e472b808a103439580949077082440b8799286e167241bc3750d36491a419c05f00ba0582118c2310b9520967ee91a0901b142c4a245c38486170c8c2907d065d202601994de8fd7064c0e744ff82b613fa3f1c44f0b3258923dec50b12b51ee6257859320a6008409846938aee1aac34947b589ba11bc1eed39309dd0bbe2c183750c420f7497481f100aa0aa41774793ac8248ea3c8c6f107d20f9c92a86e48f1b02446bb8e21053638fa3c5c40108651de605f91ba8eef18fc9e647758d721b9a37ac49525190ace159848d0de91d66136950882230444a1c47578b42470c2c2944e8e8b04340d281788e6f049c0ae953920c11cc620084368e0318fc343c6bb0ce71bbc37240098012332431d85e50bbe331a31dccc90c76333a320c61726f118ee2ca8cc919a118e60198289051e0b649a746358b220dd2319c04501b206046844603a0725ba488545f7932e16922f5c61905020eb415b45e98c7e1b922e9c37d06e117461db81bd24710bde37782f7244917262d09513132d16ce32186408b4f345c83f455d8b4a16a434e86d7069d156e1d7887100ae21e22abc1bd024e503217fc6a718fe1aa45e186a5193a0bfc3d58ca129c6326c2f093190daa1a2c34386cd2aba2144101879921122dec99d83368a2706f498344f78d9a0574279c70f10b112fe2c5842f0b910bfe31384bf09e613dc3228ca1193e0bfc36986d50de230e42898d5285ff12fc27984f70c8a328464f86a91786189c34382ff0aae19a441e882b0bf609ac9018c0104da57ac59345578d46145c593851b05ca30e228bc3b30432422217fc4f70cb212fc2798645194225f40f386570d4e31fc91780d3193e189c3458b7b05fe30e49d686670cd212cc16e82e5164e02740ea8c9b0a2e189415782b9075a50bc24142ff8d4e31fc91786a917860bfc6a9451b875e0c74438837921ea0f9a17fc97d03ce034c34388270bf609ac9818c0104da0bfc593451784064b6a289c70d0cd20b741728b2710d2075464d45098dae121a27bc6a5193913ce35284f31942191464e44f38d4e1a9435486a30bc2179c64e8c6318fe2f0c64d842d04864cfa25fc6a50c9a3272257c031004604c224dc08f00d20b6ca3e447d811e12a495140ad815a36c46d182951b59118e36986d707cd11560d292ae8863284c2a28a14884b06b4a9a44238d2e1a7c1b8430186020f9a208c6290bba199a1f0c1e3007a43e21e3c75702d90f0e2358429080d0eee09794af002d0dd623791c4844b0894097834e868714240f342ef814202fc078904505150bae36982d788fe09c6242824181e2028211ac10d02f108c634e869506dd0756311821d2271051624781a31025046e02791d6815b02b47ab82991e1902b614d82971e11018616a86750619004e07391d2801f0ebc43c400998ea31e463d8c7c800b00146ae96d900123582002d13b00090026b3f8005800a02ec007811b1ad200249479695091e5ada004c00f00c2051400280ff015a35ac6ac811b1ad200246aa8cd30462357400987150e7e428c229901b216a13c42d5969f107102b60048d5500c2125c24a80ac802707540094231ad4a00246aa806119a605640a28d61000a035488a871d0f2608c46af93a51ac9) (q (ReplayFast.packedGroup 6 0x4862615c01b22b9034e00d80d2806b006c01a4bf980363fba410c82b10412ed609d8e1c9347163ca924999928a0dc24bcd063290525dea46952f175a461c5b648cf8c7e233c32049718d763f5a3cdc1bd024e1e6a4b6c165274524ae96e8c6a8a971894816416d8d7a24aa083c319072a0edc95d906707a2041c0c1816d0ea2152a4b5c6272b81120e07784828d271e8434949678d3217a24b2ce070dc92586377913a92bf18949324955876e466a497c54918c524ae00d8ce8922b2fd42f08bf88a371af428d46698e1a48243344913976617845da49099856178461648f78a0e173246ac6130c7e182c467c6950bd1231e17e81ca91831ae432694ed271522b67e38fc10a663aa204dc09b090522a602984ee9133047c00b489594be082455748838c320a04484923290e71bec3504729865a0c7c09846fb80363f722fbc64d134514b600d958684eb006c10995690b1e13aa0fbcd292776547a0f3c61725f9072e30981ca83bf193497c4143803617da05dc0e103ed01ae021829903ca024c394827480d303f48a1406782160532032d5a90299006e37d801a804f15f48d4401b8036079c290914e804b17849c4401b804e14b400d8025070602ec0ef82f9014201ac0338065028601a444c8979125604ec72d8ced1afe00e471087170f9e39642d3c3f3081901a648a86cb10ae1c34034896481930fcc4ca4069804a0e0c05d80c900d2019c03281e703ae21349a285a70a92077c012830705ba233c46094210c4e16d469088c683bf21cc44181de91231bdc92b4883804a01a4032838304cd21de30b924a90e721cca1f8143004a0df448986a911060e0c47b898f115921ce034806504cd04a6094834e8a5f1874b0d43558c52547a1a1c621200d07ae851871503d50c6e2ed916883db00e499441dd810e020c701402590ee079c9c280250a4e0d0c352802503be079c0ee82030442525c89041dd83ce21cc45481e700d201940e4852e804b07740a188a90192009444181ed06f60e1c489896d27d606f494883b7125e4e9c0bc831b0a5107b643b81dd028625ac47b91470716224408f814312da1a94365884f10a21e640f6892f21e20c4c10196090d4a050c4b3857706a922460ee814310ee25ac8a3838b12da1a9436588510f3223dc81881ed125d21de0ee8877112250fc1c391469123079c290887703ba009c2a4838711a921de43b935302861ae49a0889112ce14844b84891912a01a403585cd0c4e224429089769123178436688570e1a224244ac14312be0c6c4cc8960912301ac03285e12bfa199a43bc06900d61ae42e7869b26824d4c2e6862703ba22a47fa88570e1a1b1403296010716255444a889128420b9416e929710ed25560ee86c5071622a4353806900ca079c0e484ef068a14be4aa826282131b142944019821214bc00c51698d4a18a450951658c4e547a8afc11f2c110296052807083bb07744b2c87303cd077e290802683bb032405d81dd03be4d1c454806900ce14840f381c91c1e25944bc813b06da24aa4b2c06703ce0724707806500d221348af836d12c9077e9a388a900d2019c0328143287e077c9f58883037a2134707933d1226457e1ac9290a29f15249f551478a46009a89ec4b3045944ee30f95e8a26b18a433348a983ce1524454512f8c821a6c921512b8aee17542cd512989ba3fca893c6a1073a3442892c3a92a061e4248ac6a70d522452890c5491181284663885e3198924d65088d4f126a3f4a508ca1126de3512866c31906262d3a401c64d10053a363de94408f4f1e9c1ad486f8c4221ba3c9d4e528251a1e3c986869cfb0abc83c81c127c939d665a826d181539c68b787089ccb022c9fe42e7987e31242a78c36802358e400882e69b2702040438d929c1b122c25d90cd012d35f670e8e65079a39526bad1970fb11ede3db8e0d01b635d23dbc0e501b235f23a9c7531ce2125473a47538932124c73e416f833648541c887b70ea605ba275c6a109d613a401a4e118dae1b4c93695570dc9223e352888e9bfb049c89642c598562ad40e18c6e84ef07a41628276933f267c0cc8193033e3a324cfc99f0322066c708499f933e37f288ec3b325b144567ff836ea1f303a4225961ea1ef02349e150f5810644a2873c0bd019e133a872d2c50d8d436e1d4839e9e530b244644da780ca013ca784b499b4e3cbc14b8f28968b2d145a485d51681432e37292550dcd05f6b1a817d019211acad250c38076037c0ad806ea17f021415e90c6a16303f426741cb8dde072a854c27f0b22570a576c27f040120c69fb94c907622a9c1d68a95215220c457186d509ba42c41db8a850d7a4c6437386270aca1ed4576958d08ba150c8fe96352972415a09bc165026d42c61d684dd15b60ecc5378a9506260ec455384ef023e49bc4e550a98f422b6c1d68a950766531c26e84ef287a29ba852c547170142562a48b86a0f341e483b8523299141ee0d6817aa0f341dc99d90a9212a41ec2a490790a8e0bfa83dd0a92676425481887a110b642c483d90a50d9941ee854933b212a40c43d0885b216241dc366907b0bce151456587ab159d42c683b90b10a92148485dc545155542ce5698547193542c683b8521215f2ab42a38c628d170f5487f87c30d164d5a854d077076652d2853d59f006a164497a50a58bca177c56981d515a9) (ReplayFast.packedGroup 6 0x58c41328de1061922562a28ca48d1722545568cb71492176c6598b5714121a2a5abc37d28ed1a2e5c28c4315a6289409381bd0bb632cc12183250d160b9459991f5266614844a24aad955a2c6e2a48ae0828b0b040a24a0986f6282213ac6bd04ea31d2556c8950a92179c55785db15ba51dc1be8a9f1386072436083250a8a14845648abd09ba1a9c7fa86a121fe21442ba858905ca19844158adf14a217ec1358e229413407c10f851707560c9445e86c104860dcc6b7852d229210049a8489594122ab45708a8f15a62b7c2f385db155e2b743608b1b153e225418e837b0a2e294488a826d03b2270c0e48ece912b2b4c53385451592148426e8abd112a13ba58dcaad15c2176c56e85e7150e2aba556caad0a9232dc2ed8cb2955b2c042f382c5155a1b0450485491816310c58d8b85063a0dec28b8b33222a39d40ec8a25037a3b3a58dc3130a42321c35395df14492c2eab382430d8201e472c836e9603152465b4aad950e15245244a8786fa2a1a505c31d001e282c54bc10b06e52a1eab382430d8222f437892ef279a05b4af6896906de12c436b81af1cb2359c06943398406047c19c4a4998d2179c65b4a0994122b4c2a387b51935282e6bf8870941315242a287b5159104461c192c9063e40dc109821f022204b48a34a0788da0baa4fac31f0706499a4f4c63d249924560c192388c9f193c32880d2858b245435892eb05891556959828e858b2454162948d0aa9242619281af035a458c1bb4867a8520dda2aac2c50dde155448a89090d6233246b589a710cd242648a952f0a4624244bb8c5f175a2824556915d16d91cde0de873692ef152485d4909974627d454b455592120b1448a86b1291a148c5058555134e33244978867a29e1a4e30e8a488aab5234a978ffd0a46219c3d585551842308c5b08c2917462c2c26983130d26520a2aac523291a25dc2a2855518ba41945034977963631ac6318c5f0aee134c4bb486797ce2d5c5f98b9b17de2fdc4f48b010af2072409d9483230e1e7c268886692130b1448a8909134e1ac4664892f14eb0bcc30f8a498d621bbc17b8a490d0924be2b2944092135234a978523150e24242a3892e93eb30845b08c2510be27d2484ca97121229d2543ca8716ae2fcc5cd8bef10be27a233cc3a90d7a4bbc33c93cc86170c2c76146798cf24c0a636c54916d92926265913a923715dc48d49bb93761524504495f843e084c8a14915922a0b1437785490a8e318c30e86d920ee14a2495c63f0cf5245616286ef155a1514555906d0a51244e1369546912b047c42142c5912a152463788950a920b1448a8c6d12260e145b6895f06222c6c104936312552256162891518da244c1c28ab514be0c444af8a49112a4d8c96e8ab0870b1ac41c28c71875e22f43c8485f837e217a636c2c5122a0dfc907496b92d62ad2630c5792a8930d670d86e4984f04b4559c4db228d0b1616291e692db13b40968ab284eb09d4a6142c5858a244c48a81d90a46309c4b586b10dda152450481bd0a8e48d46318b1b09ba31846948b6d0f860eac18f882b226e1b643508c6d074215d44a28e11070e25b2613c9150dda244c1628ab5155a40a42a292351556292426e8c612a5e297a5d7c1bd1a512ade35c8ab3a2921a82162c915058a4d1a4b6ca0918be2eb40de956e858b0b141c089158a52245448993f512da17844b5c54918dd2456489896b122a25b62a48c70922b1b34428882b0a8e152463188470ac2232448a8c6c92d72adc55686cd0a8a2144555882b108e15844648ab3122b25ac90f4913955e152463442c5858a148c4898a9713ea30945d18c35037e1cdca978b609227482490783b712121524504879b070e2db2484caad1376419455442c592da24541628c77184e2abc6349445175d0b16489890921ee0edc162496d8a5243dc4b691e7952e1524612496da41e482436688510f5e479c4b68394a41f29d42a48baca4132a1c2a48bf2a3cf1b3442887af2bf215541db839523ce4c1a8fbc26d244143de87b8c7092e315844b851e7830640a2162d2910bc20b128ebc2f105f6034a8e9d53308fd470e35c864d0dd546ee0d38150a36f1af470845678ace034a865c6f1219546a615e8f269d17414c74551a78dce540437251a5aa7205728d0c4652161466ea70923c98c308245facd290ef61f12505cbf5184e31a45d78c61141641961db81c920ca31ea460c46f1181465e11e9336a32b554c535519384ca2fec13051918cb61baa5fdc0f500f9245648a8bfaa2ff58343c54d099a124f8c29f516bac2a3fbe1828feea2d347e40bc832d29d545760de885e98fb117463e515b8dde49728acc20324d543de2a48ab68037006c87b4e6580363992275c01b09d5449600d91248f27006c3c950a78036429a6b0c01b1ac1432e00d90ca9bc3006c6f0479180361e428a7c01b22b1209600d882488fb006c23e4111803604428a4c01b271d451e00d95788b67006c2d9468780361a1a85cc01b2171047600d811ca287006cab6513b8036594a890c01b2a09419e00d95aa932f006c4cb50638036504a7f7c01b22b53f7600d950e8cdf006c3374fd7803648ea7e3c01b24a9172600d85c890f7006c43d4ea98036569272cc01b2b3d380e00d943a9aff006cab44d21803653f2676c01b229133a600d92a485e7006c1794c2d8036))) (q (ReplayFast.packedGroup 6 0x28e618c90e885631b4c36a82b087770eec1e1c34317dd0eee50683c314722a945068ae702c22a0c4e48bef117a2b640e494430a8a2a4c56783ab063e0e841dd86b924a204348a48e7498a331442eb8c56947328340b0906b0d520f0c50684f30a42458436588590e1e15246248c8d037a04ec0ae8547023e494465043c3941a058451c8a8313922b9c5708bef070613cc45e8ad90a8a14845678ac324a2137409d812f11ea04b41e1907e947328349458549197528ce51c8a3293eb0e0c1d7821905f227d49338f5705614a2e5f7918987060ebc45e86b90f214586506854914550f0e6bf9149078541ae5ea854915052bae5418aeb14aa2a949cd8a9295cf2b9c2ed918898db31b45fc46598cb2172a660c319072d32f63788774997732dc2eb8cbc97df32ec50684f302c233042ed85e114fa2fbca6d906a97df14840b094db14922fba660d16119822e2c59c82030412536465b4ae795ce175c5704be182c22f742eb8be0998333048b090f317154a262a48b84998345845ea4cbba7ee13cc0b08cc10bc229f62908a7d170a2f3c56994ef131e289253ec5450a922b245338cbb14f9330650684f30a4205845df8cc0a4ef2b642a38ca0998328340b086cb10a21e6458d916117aa33045c58c61862231828b0c5450a922b3c5418a6d1977494408f880e96372c6c65b4c738d4e1aa45dd4bbf8d4e1aa45df4c6d84fa465a506ca0d0c3e0bf463686ef0d0931b626384f2977b04c48a14bb3835e1b9a5d8c56922c12dbe35486a517b12c7611a83a0942f175c50b4ab58aca2322558c61b098e583a524c6a51561283627987ab13c318742638521197645b2231c30704d2099c9a482db08c516860de89e089e713cc52486c500120d0c50644f3941a168427982c495631a9c3548bbc89e7177c2f28a0d149213cc2d0c61d10de546409685a0941b2ad45248b1d15622dbc5d986a90d8a263c5064b1d963a2ad452fcc6d14bd2c7658e8ff717612c765d88b1d0d4a2fba5d8cab505892c760b08a49156a2c749408bb0963b2c745d8948f18e52ad65248ab50bbe41aa55acab5149249dc940c6a917dd49de2ef8161182b29fc2a48bd0956b29242f285df09e72b742a484f295632ac42ed8ab4976705845d885db17652926a6d8a4905892cfe6658bdd167e305491e8c50a2d306b48b44a49a9b61eac2f385e51636292293ad32504c5348e9bb8d231a6e112c6a1526f8716313e992826897db2c3c627826d17d949ae2a48c42a4cb29f42a48bcea4c732d42a48adea47b09b495f43739afe005a127c24f04b60dca0b0c8bd02c248f410a822317f21af4931869d132e574408584eea4c74a140b0525d82165a2292ac4d30e25494e2c29284941f2514ae84a0d941a283a926cc2b07c9492e2b092eca47b53640b04b958c96582a5b8c54917152dbe5b885db16dd2dc65b885df17292fbea6c8bef10dd289e2a48a26a47713845045225925a11fa504c223042a00d22c3c5850b0e2f9a2d0d5cb117a168434d8695141148762c1959ca4230a2c16893eca41325240de81c3144d451e2a48c4498df132c26180d298d70c1c4484abda0a6565a279c5e527f50586279816118de1bbc55e8cb30bbe0b146359115898e18748b6941b197724b4a43848698d713cc6378abd18d632ca55ec4f302c2486c637854915ba2b7c2ef857d058a32ec55e8ff510a220ac614cc2926c132ee2798c6f0a922b74635c5df243913ce35e914718de05842eb921b241232ec6228ad5144e07640de84f3170e0dec18e8517166a594488a8c6b181913ce2eb8c6f228e48246228ad50bca0b140b08a270a4232247fa84f3242148260b085e5058a175c377914718de4824912854912922afc353958921fd48962f2921d8a420b12904c5d7228e31bc904521b8d7a17a290cc4a30cf548562a48abca42715245335211837a049c0b184c722da01b4496845aa413152455051e784123ad28c3c3a92925457603c845aa28f058485dc37d060e0f9485d80fb03ae06a4977513b8c3a1a126ecc7b91bb1118e37b84630cf942ee37b8e1107cd40de26e9392a0532fe43504ec38d820dbc1b88247028e4c0273ac4dd0d41384636b95d2899b2fe483344c5898a13340694d6f8dae56ea6b3c053057131de83c82b697cf04bc5f34999864a4ee44cc916298eb17342e584ad2be531be3d5816098d709b47674c698a8e31fa62ec549137930a631385f9184311748b64aad89ba2ab25fbcc430a922a7a345c4a10f15058634585e5058a14840b04a878a8e32b20b0c68b0bc2175c0b08cbd0a921a2c2eb85e102c22b9a505d2ef09624f32216c4b105aa034a0b0c68b0bca0b1434585e102c21b0445e82432ace2a1c6468a2b0d4e10b41be8b5714163044af08b8a885b1a9c2f08a2b0bca31247fa81bd10b2216c87f870f0f920f44160842d06f62e2c093945102c6082c10488b0950f15240b0c68b150e178456c89c91586090c5528545159e13740b08a6d063a0dec43c41618d4e05842778bef84065302585cb0b04c92f9e0968034975b151c6534ba3953e151c61d42318d820b541184b9b928a0dda5b0c6590cae034a556d4af03e928266b084ee82c33fd442c870f0d4e559c12188bd039243fc16e826300da01e40b08e59026647d2216c24306da1b041b7959524a622f4ab3842d1cb2053403c80cd017a) (q (ReplayFast.packedGroup 6 0x213ca709494808f43cc023880e8b0f56d4b1585872c112bae1dd8c95146e315468b81bd11323062171c1bd0a260f5441983bf077a0b8c14a9221240e551a56fca69097e2b7256ccaa503922b62491c1c91535188e31185a88b2f43cc2cb919a91a7234ca2a93ef1885226644c84f6882318a44918410956f047c094496d8d3e25b2185c61d061508c616982308223345408840af891e02ba298c69b0a61074607381d095471bc428d4a938106364a518c3fd1ac5283602e927e90f7585443d41ef857a07ba4efc0cd2bc50ace22382b28eaf18843ab498f8d52263a4eac0e52d31004e0cb8012815f065c0574531880a14c20e8c19703a1255e85e91208af7540c7ee40278d56009a091c8f5029e13842774047808e1e8c18888ff02451026204857b0b35234e54f89c303922b4a44bc0c507760424362838b03b23b9ca6d8a0107761b7c404ca7d097e1f4e2d089df14e606fc5d345a18fa615242d047d394f607244da46dfa9621746a4593e914c912fe36688510f3215e48cd449b87761b34428879909364e245188ade8937275452944299f2a3e6c21f8fa2878734cc13284430b7e3e6a04ec625013a4f72178c023013e513a0bec625013e0ae424382dd22790316062821902fa005c18f8d1507664b940978c6d156d0a4615c82b705e20a4217dc69f152505f6062821902fa075436282c5077618944c182fb223a499c0978f571d52464c8b982530a5210bc25f890d12690bee31289830766086497282fb0d7204a4097833d22922acc40481b085f708649f2825122e506c635c88d282fb03141e180c50766086497285170d7214840a795eb025258a409781d92292174434f8f571d5205f48b9842905f6589c2e7840709361b7c0d845d18766086497295eb2c5204a409791490d725812062d2d3018908f634f84e109be35fc1a640c58f561f4c0624201829a00bc014801f0216450a062c6b90a3e03142e88bbf0d720eec3638851109e1ebc3d18201112e345418f92c9047a407a469d149205108062e886b9077603145df86c710a220ac40b88d31a2a0eac18f8957002e4b9409791491cea264c1008afc92af084c10f8941868a450a469c3bb177e1b1c42787a310a21ebc44bc8970a922baa44bca2b191a31245ea8d17182117465068521018a136c44b901f11a60eec366905d07761744575896d0a92151c2358ca091a70d245f786d72571225e26d8a0d018a0eec101821f112e2cfc469834109dd24a65e5854517a9234e47185752ab9225e68a831f184e4b222e8c89712ae234c4948d150ba22502296c12d0a5927d65518549188d26762a389ce932742cc2a285491591083659b854914a50316062820d0211206642b870d2756547a062d1890189147e1c18c7083172f9c6bf8350818b136c0628d15063e27d2063ca430a922bea062c20d058a0eec506818b003a02e406280c7099e0c3403e8fa304d212dc10189932aa626720c5c4db0d72062c57e85611f72147c90f842f12da47ba0c5c6b909b615541dd818b0d3a2f4c2bc896d085e12fc272862708ba204440c843f1f3525b6190896c97a707641dd8a830dfa3d747738bed04da0724599418b83b2136c47194cd17de15d42c5820317ce0d2c83b95f91eba37b4773955d04da062c5284a8195022f4a5f7c4db11c653341a6858b17cd283626d88bd141a2a4e19e84ee941b136c4fac8e3299a162c4b6cbe709dd247e6238c8b1a2e303a452c24306dd08368c4820c8ff311ac754423d843e25b2106c20d047a0eac68a956706f641cc844812d1afd08f6106831f0a42345411e84dd24a213a42bfd4cd17cd08f61dd8afd0d9a214440b882b047a51d435c8200847b1ae435486c910a2216440b882b0e1e15fc100c31f0756345496185790406005c972812f22921a845fc823d0402555c2e5420d841a1f4e360831d04860dec1b74769825a13ba106c7690dae08344d3925108d604bc0968be71d5235fc8a4823d040256e4800826308ae1732106c52107761b3442c870f109e1e8c428882b0f5e205c19894bf15fa57e43fc818328ea4b0c10192e5025204bc3e99149041a0c8411e82010cb20a32106cbf904191f4e4528549123d0836025843d2292083401a47698776148436688590e1e214440b95d913ea1da426e925108d604bc5f38ea929991da61dd85210d9a213c3d188510f5e205ca5f8afd2bf2060ca3a92c304061da401983210b1a08f4100944f2b721c24131476987761b3442888172586012caec88570e1a20ac21e8331141a04bc09684ed17ce4524106c3f10852101c206845d0fa648843b4826d04e60832506d5d909de450c03c8a0d08b640e423f4a0d8d361a5c259845328fe199a0c1d23d072a0edca218183149631ec4d849f5abb23e543fc84dd24a211ac5f3833d29991fe657e92f128ea15fe54784f3941a2a0a1e1c62513e90eee1e183bb09e617840b0926489e713cc5f7412382461352279c4f30a4215fc1dd85e107862a3c54188bd1fe221643878a0d0d721fe2547d215190d2a0e51285491385283609d8a8315a62a7c2a281c9141a2b22541c5490a8e310c64d9455141b552c92847f9875e0e0c3c846fd951e1524605457f87860eec2ed85e1141a32cc2a48ae689ab1e8c09d905f06be078c16582330eda1bf42bf84d50ff113a62c5842909d2413a32cc6b90cb1) (ReplayFast.packedGroup 6 0x6dc20480192bf20eac18f83a1038e05e406680cf23fe08be32d921e80333fc442787a310a21ebc3548319072a4afc139884b11fe00620e3c31f2c822c720bec0c5008e14845fb86a907761b1c428881710ae208c38692f102fa46cc16281c71542104455241c7a28e15242088c48836f1aec92595b3274505f683b94be826b05f4362838b008e06dc09a822f07761aa4363885b0f9221443cc88d328862a0c37e92cb1326294469485611e522b8209ac4db07761aa436388590e1e21444158799102e13c42bc922725e24b0c2cb84ef0ba20764a5a811f260e14ac09a81bb93ba15244d94135809605740b18833026604d41ac835700da2134424904b07ee1c1c76781e50e0506de1dd86a90d8e21443cc81b7037627f20dbc3bb0d521b1c42887992962520c83089cd024e291a0bec3bb0d8a0e2c0be81b7038d08be9448a66838f0eec0ec88d31dcd06de35486c710a21e6440b86c507164bc42cb85d103b23b9a0bec3bb0d521b1c4288799008e14840be89db18c227f20bec4db20f21aa436388510f32205c362838b03764bc49618203038e06dc162937d013a08bc0be813100fa043c1e142d38ad2159a117caa5131e2da20e3c851102e4bc4362838b0c4a4df425782c52baa10a47cd81c5ac66110c69941bb96ce4b2c54f41b785fa187c93782b8836b1de4616412985a60922083c4c50d09011e09486c50776011c0c181d90b42041a094c0471502011c93281b7036a011c0848897077629243638851102e4b0c42d87c910ae1c344158c150252031c2d0835507aa0a54910845d22da41aa094c3b3052629243638851102e4bc4961804b040610f442d87c910b21c3c41588570b4204a431283d507a2047c16e82c122e621a41358629244222c422e816322da27920dbc04702120eec0db81b994b215245a741b783b21b141c588091dcd06d6023818394e615245d341218afa5252023c109112e0eec02381210306076436294bf24a2188408f9007101e0e2c0dd418394921b1c0c181b50afa07643628b3f06860e2c2e88ee6836b076436292091dce0e2c1108a370ab9060e9fb86c710ae1c34428882b135a15f40c18549167e0d0c5ba41838afa292c1aa8c29158504861dd80470d8a076450081079dce0d0c1c540478212225c52483bb0d8e216438780470242041c25f84f30d8e215c411862f045e10f442c870f109e416c428882b102e4b0c97892270096060c0e386c710ae208c317822f10b21c3c0da811f24a252fa0c1c1b91371041e0908107008e042444b8a4907761b1c42c870f030613cc52486c710ae208c317822f087a2164387884f0f461c34428882b0f32205c96192f1244e080c0258597036e0b8c2a489d106aa278451541b7836e071408f925129690b8e4d8835513921bbc88a41838d8e215c38681830a922c841aa89e11919060e525835513c22b0a090d26313ea225c52481070242126c535804707761b1c42888171402510c0c182e3023e494457e4183877645640c1410789ee0eec44b8109008e13540838a7c89ef1b141dd88970212011c26a81070716292436388510f32205c978859703b206ee36f8ee6820f041c25f8bf704320ecc21e8a490d8e2144415881725864bc4913804b037626e40e3c54913f506ee3638857104618bc11788590e1e213c82d81b9156e06d609d84f702be06d40dd8572837304ec54e95211536494408f84f702be071c0dc8572897f2a642a48c30820f08641d98631020e2a0c972814f027607644698e1c820f29243638857104618bc10c822f0afa10f442d87c910b21c3c42787a310a220ac3d7881725864bc4913804b038a12fc2a48547020e27ac901826b2a1230a451544bf843215f461489c9111e0c6c13582dd22e5071668b84bf036f04ec27b815f036e07142b9462f8afa18bc20e85b68c63086421e8a49151e0ecc3638857104608bc149885b0f922164387885110561ebc40b92c325e2012c31885490a8e04a450a8107023e06f45fe816324060f541359509116118c63638851102e4b0c978804b10ae208c42d87c910b21c3c4de8abb120e510c5448017023e057448f8162845f15f4318822e923f15f498483d5077a0d6445886290b71135626a889987761b141c581d914023b9a26ac3bb07660864972814f09aa2ea40ec8a011c39135644b8219024229241dd86c7109e416c3d18a012886060c26a811f05c5135600b89f1123e54849288c0485c70eec27b85491451060e1dd89c711322a42090cac10a92322a023c89714920eec363884f0f4621443cc8941008e04840c191471541060e3638851102e20ac42c870f10b61f24171818315ba152465941838d8e213c3d188510f5e205c96182030306289c25fc11f002e4944afc42e3964630cc55f8a19192206f49618d2905c5011e52486c7109e13540238adf097e425226acabf16ee263c50c4121912e29241dd86c710a2205c3cc884f0f4625042fe83b3043226b45728aa113fe254462692c325e2012c5e9811f02420d3c18784d497a713dc575c1bf18892b961dd8897135a08641d98129146f047c513d20909ee289c4e249ad957e1524644494187762b9462a89ad192a28dc5e992cb037a29ac27b8aeb023e084c10f8941259128bea408bbf20c1011e2fe8a2f008e2e3a5e9cc95146e345c60c4bbf8406457a59fc8510f32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ce5ee85db17b125b61ca8aa71fd50dce62885e10bb6313211ec11100320dcc55b823c87ef4d3c4b6423d82220064362837315fa27040ec83f70d76136c29080091dce234c08881d91dce006430b94bf2412525c101823d146604a483e826495fb044400c83730f690e1626e8385134e1ae42c48e7506422f9c92849c182220dec00c89c1237e1b145ea84db15f92f5631f93610a5129ee290897093830dec4e0811106e600624e0c11106f600645ea8ab70f6a0fde52486cb10b61f2442787a310ae1c34a5f95f9138215242a383f7143a345c5e149c195ce27042a28a4d2aea2b3a4e0c3f714f6345c4e04bd58032185c29084db25722bf617d89a328b216445f3937c956f1ae43268ab687cf0eac68a812f07ce2f9a1b9c31f07560e841cf82871a2a0dcc57e801686e70eac0868617025e0dca1f3c61707cd1b6e36d934e97a706f45274bad93a215244d8437387ce0dca5d4c1c9037a2b6a5d3cb0913b241945924b77946a2f7c60b906519252a9e1358165106d238e4718aa703922b6a5b3c39f03fe0e84591823496831bec73a4aa7940a238c5534b3f8c3a131c2434b23819a0a2c1cf4b1da4a25322585c54919892ade2c492831ffe172a4e5c6192b9d0d661ac8afe88cb11944e5486d956e21b467343739a2a2f9c1b9423dabb208f2522c45714892bf610f914295cb1164243427184e2485a11ec23d09dd2b7e01892b09587305c1368b4095831b5c243848521ce03dc85c4aa3a6365092544d457090928ce3849633090d21fe36b887f090d28b62bb85b724d2167231cc5d50cd10d462c7863906a1281e16a830c84d30a141a8412984d204a413249ffa38a183430549dd958a04ec542496f8c2e121a471c1bf037a312a43bc5d5147d147e2f08a328a370064a644465945a070c50244639396152451643e9a21616246bb863d2b210f9e50386d8870b00c41c243af819a02f41864383ab660e821a5d20913fd0446378851b02210aae64b813b17c5044645e83af07060444109821f13ba0e0c28f83af0d320d2c35c8111043221dc10f88bd018a0f9c2318a8905ea0c141f480cf08ca0aaa1f4c6f101a625041f481a90dd121de378887687cf1bc412c83e68c9f151c597458b8d3a0d44754452fa9ea412c133442f8c9e17321f7c58f06a10e16239896e86a311b48e242ab85d6380c1558480868311aca6443238a8a273a088c383206a1a6463840c587060314088825900a20ebc81283ee822303141d78351219e0fbc06283af06a2013c5fd40c5870a148c55180c5070a136c1c183af117a1434382812d02220c8c6b0834108010c8e1c18a8905ea238a088c42f064503162978383070a22f4382812d018a04441108d7f15120bd41828a7d21ce40340a590b919a61a542724111870622f41c284db206a161c34e896d058a101c54491a1126903161c188bd075e0e1426d81110646162c235840708da0314a6448e3a06a099419082488647162c47183230642062a1f7c6f107dd2afe2998d4a956f37940ad81591bb52a3e5478cf6954b184c3424aa19b0e391c14b8e52953b16244714a919de63d1c69f486d90da33da547ce83089a39b2544ca4b1ac92a0630b848494fb24d416242ab855643b21c2c3850a51292e51383e493bb3aa44ee4a4584a64ed251bd6cf0ae6035c6da45af946e16bc2d88f9c946f3cdc2d68f408c1b0b6414442ed8c1a183c04786fa80df0afc07082ed223201ba513c0bf019a075a151c2a32a3927ee25090b093eb4b8c96141d381be074a49acd23126927c612694de933b35644ce93811a6127960f190b72811162e34e858b0b1a27765f3834a93b7496c9509446937b286c64781bf158926ce09d8bd6933b4da421f8d2c92a3023c240494185aa196a48fd4d319851b4627686a0870f1acc1c386d0918b52743644217ac1258ac3109577289e01548a18217014203040788475209122c641595232b1922664d388c4912f0c942358e5890d749ec8a4906690d34884aa383f5092e4c82425c6a50d4e30ca419c6bd270520261218b0a8fa71af41218779a5f6191463a470784060a82381c2db0dc918c653d8547178518be10196088c47152453642b7811a022415b45a1903229442a38b288b2f2eb45704569a14a29b209ec3bf027a0d722b3c3b7072a05fc91c455d8d5213de36388510f3228ba279c32b04fa388a26ac20329b1126e4ce89b087ef31a455d43c3837e2c321abc9a10a9223420c1c1bd15b1011e80c82c880330064540835706860eec00c83c303061b3442d87c90fa6011c0638d2920d5011e1ab83c30032011c1dd81830d9a214442d881710561f4c3e49265018e187496184db07aa0a542779221025e1174242847f099602821e8c2190c450f0e1ab8219018a011c83c80190776060c366885b0f92168431283d505ba573c15c8fe90a4249d21abc3bb00321b141c581d90306168477342e3823e21ba139c2c110d504d62a48b368033006413982e31402510c0ec80c5026a0eec9d392032b663fa470c42e380322262159c3f3056509ce00c89f482fb414ca2c413595221524607401980320d0c00c804729b60eec35486c710a21e6429081b7296a4cec8304019808e04d4062817d003214840db8992838f1524522401987761aa494c84db09de04b4290955500963fc4428882b244e15e440b84f1058a) (ReplayFast.packedGroup 6 0x51a122c58d048909a62c7826886171bdc1854531895614c22c5ce7523a5161e1948ec28aff005c2e1455f8a4244520fac01703e9145e1e592088a2b19e4a3d41438056050a26cc1910c6507be07081ee87674bbc9e686bd07621bc426c9303064a51ec13d91f91c36461420083b3068913ce1408ef92781139e1368b5a88d758349874401864a2e6c1d043f781ba38321f3ca7b0ac23ca21e8c23b10b90916193824486db5654b44836c8767158497743878d7a1e421c2cc070a8a30421c1c5612a290dee35d9515276e15848b4434f82ce2e02174c2c1079a0ba21a4c1ad01a50d1e14d8db2868b219c9994343a7660eea0a3c6bd028d0d0649a833f88b60b1219ece03090d0c866378e10863f1af41a3837685f71af40668c34845f468c1174147828e0dda155c0bd29fd0a1685a931d0c1d09d621293e284e30a14069422f8caa194c0694225a5662592110c6f12bd9087e08f82128433134caa64217842e2f043558be2842f1ab43578c968427494410b41b19d7a38b40ac8d1a831718fc30991c10c161a544e0412f8dde2ac2096c88b0775042652785451499005e00b81091a2a0c7c0c5812f025a06c427694cc831709c4084c01702121bb41c341098212139c4d3821304320ecc93392e5064211ac0c5421389ce494427384dd002e1ae410f8555134e04b409787f90425087e2738385002d084e00b91490d7206c43508213232d0426084821f067a2c7210fc01709ce11ac26e9251134e15fa0bec0bf099d044693b85490a8a2b3a00bd52f0442005c1d59089043e0dec28b831f0d7a51e413a811306e1005e11083ab2366005a04ecc6f0d09005e088834304420c7c1d58d15002e086404e8383245a1aec26d945909e60e7c2c9827b08020b4c669401782221aec1a18221063e0eac29084db28b208940be83a12b66492c5b38179002e084c59142258212211ca6441118222139c110831f044a14a43128d152406255cb1d827b1c0656b2088c11102124f6c084822104e2047c117891f240609ac2318ba905d61da41558d2885d7295c2a48b3a85571f0c3e2882b0e9a5424155815c845f08841d5831f04e248b411742719a2a257c00b422f87560c7c1f38287073d088611782210dde187413882190766499cb2782fd0d321a7419089650a2a0ae2138c22105f61aec30e86ef235e29ec26d8341025a04bc19f827128b20bac11e4341a6fa0bee37d8221845e088488e926706420424312898306822f9a110c3450442084c17d86bd063a139c3da8984868b042417d822f1316232a17dc2fb0212268a17dc11102120d0c2c541c59f363e540e28428845f0d144b082fb0d760f4427388470abe138c9d1856120ae033411742fb868a0f44088810906f60fdc1a486810c4a0ecc10c82fb069e532426e939308de4f6c23186db0a9232fc6478c1317ae330c3148d170cd21ea21e8c3d1068b04242c383451639270637785e90b2d161e0848587134729eca6442eba37e164417545878b0e1bee4f085288b0f161c088837b0212162e1fb868129921ed42c593db0df62ea436d81f70a92330c3148cbe92cf008405048a5933a0b1244cc419145920965618ccc89cf0424a64417d89ce05f23d6cbb1229d1da65858aee8e071c0c12446fb95fe2e9c59d46db950a2b1454a906515b51b461db8b088d030d242ea8c1d18b232fc64b8be320ca28ea2d0d1cb0dcd165e80086e48b1727cc51f89d913ce28143d68a3c86930d2462945158c7e1bbc34084790c150fde60f8a3f18b62f9464c906519890d265bb8cb8868f145437342ed92b61b9a13fc17b025306b437341098222042428b82190766006430c89830252193413f83f7069104a608483b3043209fc1a483210d3a1a6488e81110a2e006430c898305da04a40278da70b1611b4153848485db0bb413fc1090222145c00c86190766260c10c92e505f6089437d827f04a22bb41a3427f8212044428b80190c32260c17d82250432272c13f834787663fe497282fb0df600d436d960485db04440848517003208641308fe9139508f6a2780530482028423f80c1286904261a1823d0f560bb408489c12ca208f2084c34705da0c7411e81090b2e00ac016859325e9165e361831d172a1bbc6d8964114f646bc9888c6f242d042611e89e1021111ce553962e869b00d42398824868f08f490d82ed8222006411e86ef05da087c10991bf17f246bc1a384ee85db08f408880190c2618fc4e0901f12ce0d34097812d05da3ffc9b0919285d71bec01a930f13fd08f611e831d13820bac36088a48a5b07245e942eb847a0c744e082eb1a2a0eac80f92c9134614b2175c23d0d7a058418e81110ed21b441018213043e261444c8bf90d4215d4a36955d1746165c17585a10d9922660b08898930b137473a925128da4e4a368c23d0d7a270418e876924922614015802d0b261b424c2c9c1047a232e924812f21121af418e827117ce08ec43c42718dae4c3c1384769941e2fb4101823d02c21da444cc89919e6232c2a389848ed308f45f6821f0426270418e8b4117f21da2507cbed043e08f435e831d141e04b49284bed847a270418e9249211204bc09686d72bb22d0635e86fb0d420dbc11d8bf8941f269c5a049a38d7a55cca3c89a3141d2f5689a9081246d09d680f83ab1a2a0c7413a4afd89664112553c69b2bad)) (q (ReplayFast.packedGroup 6 0x1e41be86bd072a2ef411d832902160dc211dc079228608ec7f084ee860b0df435e92ef0c16282c9e688fb06fe0d4c1c38307060a432c7f78941035a06bc21184ef2156167c0b08e611dce34cc752937b1b6d167e1be86bd224a167a1c3c37d0d7a4bbc1b6823f070e1b5c50583e5035230ac616848691970df435e93cd25de282c162836d0c1610e44658253121a2672465c37d0d7a4bbc1b6823f0c16282c21c82c507ca06a461592af1339226679b84991e79224622e89f4910f1a6c1138bf8904324b46ff847e8b471b1c42b870d17a913ae35e8387279a282c36b85c90b464164a59801f2b2a13ac2c18c788bf720842fd4829972a0c1c977924d1121168e50592ef0bd640440d785a307c90ce69be83392a351eb61a88a0927651d66415875914d51e9e14c8f528c83160c320479b837a2aea334d4ad04510dbe360836e87630ec41c34655895e590a327c167170517ae505856b25dd084619382108b3f1ed4a6445678412159a2b4c4b308ba45ba2b3c5d91131147e5cc85d5172d134e2bb8910896b0154120449b864a57fa108c21121510f4602b8228876f0c941e842b5811a022415a4395864e08ec1b7437386e614a21c2c6ef125501de891807686e71bbc552863f1b6246fc3d6435b88da00d21a7d0fb1c41086626e821885cf2fe443942198ac6577209ec0d31c06544209ad34f25060a1c01a41099ff64bda063c017018e165410c81350bc204242eb8019069e04f42fb82e6827b0d6c09e80c704321784a478a55131e275a1adc1350032031c0848219069e17842b4434f8c2e1654237888327161952173ca8715cd09c627382c48213042409e86a9018e17942ca82c50bc204d400c8617043209c425a938b0b12488c991934304d611bc115841505ce0e147f592bd06b50b9e61b8c3f05ce4952138c5d70bc216541b98ae718360edc3cd851e843304d406385e50b2a0b140dcc4e7003104f606385e50b2a0b142f081350032139c5f0864d0b1219044944109818e17942ca82c50bae178409a8019021204f435484e72b1e2da45ae81b924461ec411587a6827b00645a98b510c7a162432094b4821300642738a6c818f04d400c8109018e04f410c834f0d521b2420b938921a2049c10183c7072a126c42b870d04e10e5609a8019043204f406390d104060f1c20b811f271204241a792510c9d0d3e35486c92712434442b82030e1a0f1c52a82710f51086609e80c70d5204d400c85f30d924344428884f0f5e1e8c3da82192bf20edc1ad8feb123620a43854219826a52fa09ec0c70d5204d408486c9003204f410c94b510ae1c345b8827188de185c82292e92bb212cc07886670c4e44bc443860f0ac609c210cc13d018e1aa409a81090d92215c386801914ba52d4536888314822bf47f6413d826a031c00c813d0d521b2442887af0432151c5ac8b63076e24541ca42198d521b2442887af0a922d6c4b68b6483732da45ae896d069e0e5209ec0c70d5204d400c8a5d14b61b2442887af12da52d2063c13503724e2400c813d043223b410180c7078e151c57c43c7875a0a042f5809f04ef0fbc2bd40c7a71204d400c8883018d086609a80191486220c318413d8c6204d40dc813d0032185c237938b0a922e7448d8bd0827b29c431881350032185c237938b123629fa084c13500320424377813d075a13ca09ec1350032233c08482930be623c43d58a490432159c36488510f3219a4269831120c21524364884f0f4621443d7854515162ae47f5839506b604f413b8105078d134e09a8019119e1eac52485670d92213c2a48a7114ee29e453f84d30b3d19a609a8019119e52fa2b3ca49026a564ca5f86c920ea214442787af1196255c2b38c0117fa19a46064957958e2b543348aba91972e745e88bb90b3f15dc2cf4219826a0064467810911e21eac52488cb0d9221442a4821891e341e48ad48cb96f62d3c5328b6516b61aa40b386c920ba0e52433d0d10c611fe62f595ff013e34823e2c5771ae5042609a80190f56219c38081090f8a1b22084c1350032232c380884f026a006446787f90a920422465ca410a922bc2433c1350032233c9c494b48f8b1f145a547a58de23fe209ac1350776185c2f285e10b2a1bc416284e725fa1ed408844e78c7e4d8209ac01702690dee82292e9099242aa09ac54b09ce1e941d481350be635b41bd86c52712219c3d447a589ce4e243d286a9018d1e9609a84e727121e940e3c1c71609139e09a85f30d8a139c1d48d6d06f652d4433d41704ea0ea437884dd1ad634240ba92510ac614a4a038053090213240eb916b07d5139e27386a90371139e09a84e70d9252d442884dd105613bc910845d2725139e433854909ce2bc2433ca5b04da29023e2c6a70d521f1457b46ada5aa0b1209ac54b10ce232c9c481350d59232e9c486f10c2e4bf43da87a890cf29ac30b86f125fa21763da94b48433296c52c8a6314d2298418c82188ff32cd457d8b210cd22c9a3e2c20911e11ab6535938914a518c631885490d591ea63c885450a8e293a3c8cb270a92293236dcb390a922952356c54514f11a0601881788cf31bbc55245c38656170a2c9c2430b2519a62bb96208cab175c2f08b9117c2523c5a1463382c228ca305c37d048625a4aca968885eb0c1417a88bd01a5170e2c8885c828700840a141478652) (q (ReplayFast.packedGroup 6 0x1f943918234856713c479a80f71e7634742838f37007e0aca395d1271e4d14de68e8ad5222d0b365618de6846b03ac6d280f31d8233946f380d5017a025416681810a56024611a8e94800703dc79d80911e6e018c24680031b4a14dc79980f31d8203d4796808115aa03dc79d80d505820654574872c8cff27d4207466383021caa29bc0031b4a024479b8d1d01ee3cec2468ad501aa14dc710463789e23b2a29bc0390e2e1c7c39187f7012a117e2a484ba859b035405e8ce5012a3bac56c400380062b5407580ed1a3a3b0407f911701ee3cec0488f37091a2b5406a871f0fee12f40778f2d01ee2ba479d41ed81da3b040778f2d01d6347407b8f3b1e6e12340318ad501aa030405f803f240a01c42d587150e3e1c643e587f703da19743318f410cb63ccc2f981952d2e59f479386071e7107b607b8f3b0fae3b2c27880ed1d8203bc796848d00c62b5406a88a11e72109474a808313aa3cca07fcec115623472048c09103da3692048c0c100063cfc2838ad501ee3cec06a80ff1e5a03e407a8d1d059a0b0c7a080910dc254aa161c49114a5024607b8091000647bc1618480859b3b043f887ef0e321c8c4ae8aa4858725bc20140ff80063cd407b8f3b0122030479f850715aa0b74332845f08ae347407f82c320220b342488f391e8224b429b91ee88bf496c3c5896b0b8219fa001c0f71e76030405e80bf1e7a123c001856f1d8203cc61680f91a3a369479682c395aa03dc79d80d51e7e38843329286800f3cf40038f39017a02fc06080f71e7615bc7608c2d1b4a03cc68e80f91e5a123c22f829305360a5c7828f271ab648a47a085f30586198c86086370fe9117e05e80bf018203dc79d856f1d8230b46d280f31a3a0d3e56a834f105d001e07b8f3b0ade3b0407c8f2d017a02fc0608c2d1b4a03cc68e848f15aa0fe4003882f0e4a1c8486287cb09f6153c22f400795aa02fc149829b052e3c1479392290be6118456d87e680073cf40018f3703da36940038ec107ef03cc1fb40078102018c07b8f3b091e2b5406a8aeb000e347407a800b1e59001e07b8f3b091e2b5406a800700da06cc56a80f71e7602f4862871912ea21340ad8de700ce13c47658f3495d7004c8a24ae98cca3cfa0f6c0ef01d6099a001cf3d03da000a56dc7191c4125760368ad5017a25744ba41ed81ee3cec2478ad5017a07b43f887ef0e321c8c0058f2d01de03e407a8da51d82347467289751bce2576426850f00cd002e1608f32800703dc79d8f3d091e002c6d280eb01da07b468e805d1d8203dc79d848f15aa03543f6800321ea21349988e9483db2b5407b8f3b01aa12ea001c05d0fe21fb438c8013000601c2005c0f71e763cf42478ad501aa02040058e3300be0684804400b81ee3cec79e848f15aa002c76080f303da34721fbcd1d007203dc79d848f15aa4ca2005c08101ee3cec79e848f15aa02fc4ae84f115b61f2c009805d0002002c68e80f51e5a2ba479c83f708c20a4c14d82970be63c149148f2695d3017468e807b20352b6e56a80f71e7603548a2495d9e7a065c04080f71e76123c56a80d520122b5402e8d1d00f6143c4ae4ad99bce2b0c79c4ad581ee3cec79f844b1e692b162278f3e9587060474a810d1f2103de07e80f704cd2aee0ca8f32956321340ad850b24ba379a554c719241a3cfa553ce95101a38ca552cce51bcd2a5e7608d1d109a056c84b8de6940b28148794a95853a4b1c3c24a8f82c24e22543d3af0ae25052501c2030685145e9298a0929b10c868a783208307060c501434b8a2e0d2a53fc0f7099d08be117865a8d0f40c45df90f0869b05d41a6430b8d0e18fc1854a77875245f2538cae90a9232fa536c48f092a3f7a534c3f50dea557c04a4a6186a6250e09d88cf887a250c46784371bfe00c40a78a8e928739dc8dd88f512863bec6fa815b1a8929665b28b8b05ca2bc228fc51f172526560108dde8b5b38b472482951ca9094e20a85ad04a609642d78f131e7e26547d345ad9a6a16b46994a558be61182529c65f0979265e4cb92848f5b0fec8d18017074a0c1490e87ac874b0ea419283a502d9293e445863893471bdc4d14a4397aa29aa51fc61525f927c62c086b313e113ce1d684f3186928f62918a3a90530df4414487b8c361bc4183890324ae52cc17b81cb051621ea51dcaa90a92317a519c1bd281d28b600c94d7111d283e10193b2940b080ca8d49ff8b1235dc80d941893eb165416249e7903e49b24ecc6950d3a571cae248639a420e9a0f9c1f310c519f694f867c93af018c0438493218d252615f939c8a2f252428b8aea83072b640df8183189127262a489c8939723b48ca49c182c2031a4d1c6130cf924ae4958441089e343231cc1f1002e08a213bc6290c71089e1d685830502089c13b498b8412262a2b4c6670ad217e24ced17f0865262e00b8b54930b41e415c91b9216121862458860907b10fc41e49838f964e324b2c73f0fae13e424c96371a81258601f807126be037c764495f835251024abc907142924ae77684491a1524a633a8ebe922b439c3f486e6922340740df81bd1849233e21c843701820502465c655086d182e1e8825e8b3f243475f44eb895e04c472c8a96884752342944387936e15244f5437fa68e14a21b8c05305ad0c1611d830525aa0df4275430586fe14a211dc8cb060a) (ReplayFast.packedGroup 6 0x3cfc035894509e256cc0d5808b0006347400081612662203405c8f371e6a226479d8441235a11643ef929b2b162014782811d0b3216bc2f640b981ce25142789331101a3cdc79a8f3d11321104765856f201501ae0018d1d00d6026604c811709dd026679a8e951bce04140bf81910106441479e8099087a116422b8f3b1e7e3cdc44c80e70ade22f403181ed1b4a005c290814d029e0c147999101213e3cb479382a710660eba04cd1051e7a379c0008f3500923a540bf929b264a01f46d2802301b229a479c8f3f1e0a441479a8599013205340a7901b019e3f8479b92b108824ecc5574099809213c42878f3711320fcc2208d75235901ae0018d1d0002013c085807d00d61484b44406b9e7a042c0018d1d009e000400b807d023e04cc290814f0a4e3cfc22c816102be3cec3a5856f10f21e649208b8c800706cc036815b109a379c08580ff1e7a000c035850f23ba05344a2836f019e3a5449684391e6a3ce422985331aba3cea049c6631b4901ae0368f3525be3cdc01f80df000e1c5c03940078f9e169a001c06d036603fc79e819702b6379c42680df00ba1a7c34c869d00063694040803901720d4c1928327063a3ccc79a80d500d63cdc44c8093000e47f474a400780723cf40cb80df030229a40038f388127033415d8065218e13c486291ac800f3ccc01c8f3d00ba02640498f272066001a049c081051214741498f4101260b3c856406b8216143c0a6894501863a540c08a691e720ff44968d610b963c1428e806b1e4d035679a806d087a4b7c226850f1e7612bc8ce40b98006369403681b301fe056c6f3884d021623d48ee84f11e6e226496f80999e6a02461f99155083d004e38f8e2080071a7403681b302b6379c426810b000623d48ee903f2b6a148496f82c48007014c0858002800f0e44041910902dd000e18e8130800302e405e80030d32001c76080011b4a03ac68e801302b62a5c6f3831d00a613aa009c0011b4a03ac68e80ef1e5a043c79e80071d82065c07b8f3b0ade2b5406a80911e4e004c14982e91e65024602e8197091e42fc38c9116802700046d280eb1a3a01740778f2d021e3cf40038ec1032e03dc79d856f091e000c34e86990d3e035405f91271d2a3ccc04183cd13ed00060878f3d000e3b0407b8f3b0ade123c56a80d5010212ec3f787ed0fe61c8c3b2809103a2025400080430072004c7828d1d04b23cb416f8098812303cc6f380071d8203b405e8181012103ce07b8f3b021e3cf40038ec10ade123c56a80d500820624ab08094800f043c79e8003018202f405f8c2d01f2369479681191bce001c3aa80f305260a5c3958f271d2a06740fe8289030a04148c740f3800e1c9405e80bf018230b46d280f31a3a00e406a8096800f04646f380bd017e03046168da501e634740878f3d00062b5438c897502ae38cc1a78f37000e0fda08cc0ed021e3cf43a28e95033a02f405f80c1185a369404080f31a3a00e407c8f2d01ee3cec0878f3d091e2b540058a3681db043c001869f0a56150407b8f3b021e3cf42478003017a04640bb8f33073a0c940d18f27028a369407580ef01da34747968ec11de215bc1e68765152e074a0a2c003028a046405e8177073a3c9c0428f332066043c79e81a3039a34740798ec103120db46f341cd81ee3cec0878f3d091e2b5401c96ce828b03dc79d810f1e7a000c56a80d5039a369404082351d8203cc07c8d1d1e5a017401c82b3000e3cdc166834f1c6614dc6e68e950e56024c79981450e4114de56d8754869f045428793d4859b043c79e81a31e650ace11a8ec1039a369408783f71e7908d60e68da501ee3cec0878f3d091e2b5406a856f1e6a07b6ab093d8839b03dc79d810f1e7a123c06a80eb01de03b468e8f2d1d8201742b78197039a3ccc1e682c103a21d7c40390f50ab23a542788944839b03dc79d810f1e7a03b4760856f01d60354719884d0fd61d8c38c8536821f2b5407b8f3b069e3b0455d8f35039a34743968961007e1c5c391810f27b2252c4ae8da4821f08d415582cd1b4a0d3c76082b31d2a05fc6f380530006043c79a81cd0e5a07b456a80f71a3a258438a87cb1e7602e4295938d1e720ff4754813085673cd456a80f7069e07343968d1d12c21c543e580031e7602f408c817927ae0aca166cf3515aa03dc1a781cd0e5a34744b087150f963b040018f3b017a06041668e951e7204640bc83e58a564e320e6c34f1d82000c05e80eb1b4a07340c081891d2a379cb1a836d809e1ca20e6c0f71e7603ac6d28f3527b21c9c3b280f51e5a000c11a834f1d822aec34e869901aa02f479983e5079a2a640e6806506da38cc09d8a7292bb03bc79683cd1e650b360c482cc8feb13fc74a472d869e08d4001869d0d3202f4032884c869f3cd405c80c1017e33a479680bd185a36940798d1d00061a6434f8ad501ee3cec06a872d1d2a0d3c8e6927d030a0a4c14d8de71e0a043c02b8d6103ea0fc42ca936a869f02f405f80c1185a36940798d1d017233a4796823500061a7434c80651c66055c6f3834f053640fc782472d817a02fc0608c2d1b4a03dc79d80b919d23cb40798d1d046a1cac41787210f960aac21282b38a560aca395c0030d3a1a6434f80bf05260a5c39542b3a71a3ce211ac2b3046a141c79b42359e6a03ac6d2804501ee3cec2788ecb0fb2)))) (q (q (ReplayFast.packedGroup 6 0x13403e843d08ae3cdc79f83f3091a03ac0e684210b5e03a4799873f01263cb433282c10aa60a4c3844093811e000c00080931f8e38cc6a08f3c81d30fcc0038de700921f343f69359081e3c142ea8259107a03a479640f39e6a000c07c871526be03cc68e40f989e23cd43eb873f1d963cdc283819d1e7903ce27880511b4a3cd499284571e6e3cfc0758eca80a3001c9be805080bf4b7c07c4051800e379c000805f1d2a0614020805101e610f480d92de81e700040038de700be3a540c2804100a2347479a80490365014680a845900a203ca02fcf35000e379c00181ed1c66040c2fa8f3d00be5b2479b88991a8213e43a487e1235a03162208f3e80bf07b471985f51e7a06840038de70206017c0408f350092000c0008f3b01ba08c42478f37094e406c732843d08ae0aec84280c4846310fc24681f19a8213e43a487e1235907b608993d483a7001c6f381a703561fd476041d1a84e01c2020cf3b000e379c02080031e6a4f6439290c50e7604ac0e6c0071bce040c0828e331d2a4cc44a286371e6d06ce00180f8833b001c6f3800309e2143cab88e3282ef1bcc96b416f800e379cafd93ff0e8105ae0038de708f2055479a8da50e4a1c9c391808101b21d0c3b2816f1d2a05ac99890031c6613c4afd416f800e379c00181051abe151426c416b800e379c0b581ad0a761fa4278850b2bf638ca0b5cf3700c6001c6f3800300023cf444c8197028a440cad882bb1c6606ac85c4157800e430c6f34155800e379c23c8ce51b49051627884f9128a38ca08dc23104cd04669af912310c1043e49692232ccd03fe00b813081f325d406b911e81c3128c01f88bd00be000c00080df032633d488787150ea2204c15d8f3301a60ee40d6816b1d29031668e800300e901de073800300ed02462568425035a3ce41f2856a80d739c42404007800e3cec001800109da3cd404885210a4e01ac68e811b1e6e3cfc07080eb071e16bc062956501f209848f191c681f300040038f3b09da3cd4048852100d6347408d8f3f1e6e03ac1c780030a4e0384062861d0dde54b2075c3f30fb243143e787f126b23c1412c8f2d01d2199441e40c5818a4a4c51a40e18c424fdca5b40c58bae21da035c06b0006038c01f935f0e2e1c7c3e787f70b4e10342098f3707e20fd479c8f3f011e24b416185991e823c148f885c11ac102460038f3b1e6a01ac00180012be2347401f935f0e2e1f3c4fa841280d7000421f844d1e6e046c68e4007800600046f78d1d1e6a00fc003806b1e6e4b7c2d387d50e3e25d40388da501c20f8c796406b89da114c25094250c3a075c51381d9200a0694062941706024e544a790eb204e4794a278d112215001e79a8def1a3a001c76040159432285c50d4007958a037c003803f000601c438a87170e7e1f3c2d3840d1e6e0fc400a84a1086613c428788391c65001e01f8003087a114c0388f37000e1c5a001c0eb1b4a03e468e806b1e76000c760800103ae40140d38f3d1c6603fc21e84531e6e226479a84f9012103fe07c8d1d00063b04000806b1e76075c0ec8a2701d63694873861d06020f6c7d58f2d01fe20bc86982971e0a4a7479340ff80063b04000806b1e76075c0ec80f91a3a439c30e83db1e5a3cd4554872481f301ac79d800301ef3b0400084591bde4a6c079c1d703b2439ca54870481d7000c760800103ae03ac68e805d00d63cec79a80031d82063c0d281a91d2a3cf4799808307c63cb423c80e105823ce41fa84950e5e1bd2075c06b27423cea035c0eb1e6e018c03580031d8200040eb81d9031e06940d483cb1d2a3cf4799808301e61c248de829304e63cb2079c0031d8200040eb81a71c6607640358d1d02ae379c2a590ea81d701ac0758457264903ae0018ec10002403c03580031d8203ac6f390eb0526347479a803f01c601740008e33200a3cf479f848f0342075c0d28e951e66020c0798f2d058255f2079c2a701db40ccb7240eb9a3a3cd422680e300063b040ab8e330a1e4f544a280311d2a3cfc07591d5125a5b2c79e8f391e8214cc9c69581058503ae0018ec11a3a055c71981a70a1e054479a834f27aa00c407580010856161a075c1511fc2113421b9279058903560d3800103ad024e16a84ab22cd01ae79a806b08963cfa035cda5096601ac04989511a3a01140018ec1012e08e499487170e4615249ec40138faa004a049c06b1a3a3cb46d28adb0e4a1f9c3f8882f21a6437c14982971e0a3d0479381f11ab60b641458f390be659f2035cda500d601440278f051bce3cfc2cc80450126000c760872527b2061422a8e9481734f54719406b80063b0479f88bd00d6025c6d282591e0a1664022809301ba1c943f8845f27b1025e248848f1e823f1c79e40938fa2104a035cf3f1b4a3cb4130866501ba000c760800100d643e425e8f39091e3cf4513847c80d7011406e87f10fde1f44391809705260a5c79386390b2a104a001c001000634740358e3302aa379c08d804f1bde3cdc79a8f3b07e610fc00b80e728923a54049806b1c6605546f380031a3a013c0008f351bde3cec08d8f37087e005ca248e95010612340c9805f01aa02e438440d580d638cc0aa8de7000634740008f351bde3cec08d8f3707e610fc0738f3f091a096478293590fa21fc42b884ba81733cfc79682610cca502c15491a880d7) (ReplayFast.packedGroup 6 0x1c6f380031e6a0124005805d087a11642298d1d1e6e037c038871913ad01760038de71e6a012402680111e72000c02f8e95020a05fc299805d0255017e00580111e723cd41fa80071bce01240268495032e021c000805f099e128479b806300ee431c88187d10e46103467292df2742369203bc0d901be36949d08d1c80bf001c6f3800300be06ac71981031126369403b80df01ca347479682fd0e1101de0038de70206002c0088f39009a12540cb808700061f6c27884f9012d017e003912909dd01764a984d68017002c68e805f08b20004278805d1e6e05048ce405d809a001c0a284f900b9002e05380071bce3cd402480111e72013424a8003012610f4038871508a63cdc90289651c66002c03b8f3f1e5a22f408e85ae81273cd4562805f09e2001c79a804d0126025e79b95772339024e00180071bce012405380710e2a0aec0088f39092a000420a920512ca16ac719800b1e5a01dc04884a50cea08bc16240918b5e3cfa03bc0111e7206ac39c81d280bf029c0038de71e6a01240088f390006017c71980771a3a02440498f3725be0742049c50f158a28ea048c0071bce3cd402480111e72013424a8003087a01c438a87d7235a114c79b407788b2002c796890d1e820b3c799405f81620aec0088f391e6a0fd40038de70092013424a8197010e000c08195fb23321d043f2805f1a3a05bc6d280771e5a0af4793826105521c2203bc1e100223ce412c8f0503ca3c9c1538a550515017e810871b02ad013602f8f3d009a3cdc0628f3480bf017c79e4041800e379c0c4804080bf017c0088f39009a3cdc1fc84931e6a024c210809700ee037c0728f2d121a094a03bc0970946004479c804d1e6e124c1fc805f00ee3cd404887610e82001c6f38063010e000c00080af22060aec05c8e33020604fc070808901a606b47998e95077a4372070c001012e128c008805f2ab2133a05cc1af2601025e0088f39009a3cdc24983f900be3cd404887ef0126108403180871e76039c4508097220602be0c88193154d025e32e85ab000e379c02480111e720aec3168f410962196c2f982c50b2a44fa049c05f00223ce40268f3707f21f64048c7cf000e379c024867e80ef013479b80111e72001c03b8de680bf013479b80111e72001c6f3843d00be01de278850b09f6025c719405f887a004479c804d1e6e124c0318087000e379c00180011e6a017c25184591a3a3cfc06f910f117a1c5455d88130576034c0d681af1d2a38cc0bf80e080bf013479a80111e723cec073843d1e6e3cfc22d805f1d2a06b403b883d0fe21fbc86287e5071e4e342d7852b2a5101de45e80010cca197c796842d1e81017e0088f391e76039c0038de700920fe42498063010e000c082817f0082369403b90f90586017c7968f411e0a0b54b6185991e661f3489f909f0df217cc79381e1054e0a2a03bc17f0322039c3f987650ae2073a02fc0111e7243e412c8f2c809b004479c8087000e379c00185071e6a01241fa804d1e76039c245805f087a115c68e8f3f26be4dac38a871f0b321d443e587f71e0a118404890f90be63a5479682a3020a06448bd9111141a09bc793405f8a0e12b4028c43307fe001c277404d8a0e12b422996d28023001c6f3804d1d8200446d281890082017c22980511fce3cf202fc0111b4a013476080071bce06240208f350092000c0b5805f1a3901460268ec1002236940038de703120104b64819d0e821c8c0aa401188f23cec0268ec101263cf40088f3700a213c40ce8749101602ba028c4791e76013476080931e7a15bc24780111e6e039c028901b0976115c03b8d1c8127004479b804d1d82001c6f38fe70a0e024c21e8457125a3a5468e84ff0a56488c81c40938a0e043a008c04d1d8211e479d80071bce000c0088e95010606440bf809300020aec79982cf20660b047a08f2d0c0e0a9c4b3828a8133181c8004093891a018c073857121350046049809908f23cec79a843f091a013476080e7011e000c00081ad01a60aec21284f10a1638cc0c98010812711e479d8f35087e12340268ec101ce001c6f380031e7a024c0cb856f039e12ec0bf87f11d2a43140a28eca813311e479d8f35087e12340268ec101ce001c6f380030952119c79e8093032e15bc0e784bb02fe1fb474a8965285238ca04bd0232bf5024e79a80030ec61d7c38c80f926be34740498f3708ae406a049c75f01f201440018f350ec61c649af8d1d218a3cf40268ec1000e3b2c0a2896500bb026471940519e6a10f421f901b1e6d01360288da508f23cd4047800300023cec079804d1a3a0174071935f0e2a1d4404980b91e6e129c1fe892d1e7e03a4719809701a611f4732818f1e7a3a5495b8f33091e43d4167903307823d04303817101d714ac23a40978002000c0478f3b01e6013405c8f37094e24b40748e331e6a34749af8719019a3cec68e80e300ba0004799819f04ce025c67696971e4d03a60d381510236459a05cc0031e6a013468e935f0e3e1fdc38a87d70e32038c02e80f3071e02e471981ed034e3a5404180e903363cca074c48d1e6a023c00090c70576034c2558f410c5a20f205cc48d01e6024c0018f35009a34749af87150e7e1c64071805d0002350479e842508fa3a5415d80830332431a049c0071bce040408180b8809b01446d28f350002)) (q (ReplayFast.packedGroup 6 0x304c5f985e516b6065c5f586cd10a2205c47684090416081c366885b0f92216438788510f321d6c4998937151a40f409381250a260f540ae86ff033e151c392875521a605c40c641978326304c5f980171816031c2f28b5b27122c14312837d05f223b41018c4f2805064e0c3818f8702148c1bf4187831e061a0c8d0791ff1061e4f581870322149c2918192830f27ac0c38c0b181a148c2938bf30bb2064e5fe8c0d173a2fcc20c8942830f148c0c389ea83233034608908d0bba304c2938bf2831f4b744f58b9d17d6148c5fe801702762d6c39b8a8c830f2ff42938bf30c361bcca4695cb173a061c6068419002e2d6c0c7879725962a320c7cbfd173a04ec357905b0a021534a204187a5ae27c489c418595fe1b4458b417f8bb6177c4b5416f97fe27cc09d8ba082d700e401f8dbe82af0eec53841559df63bcc2218d12828b244c65741418a4e532209fc9b3191d029e0538afe8257209c8fb4119802a149c231410986f6494200ac0150212272408c811b825a0eec21e827082330464a8c820326da005c0dd87fd023e219208cca83018e042490d916d002e06ec4a780470232494408f912d0235011e04d8046823315140874109802a28ac084916d08de4282084c015145604240978a248213061c51483bb0a42285435386c710a2031c415801514563084ac692210c4e09ac00b86bd13ce06ec48d89ea802b148400a8a151fea214442b870d02120eec5148187002e18a42be9237226a06ec02684b30456046451280c71076246c35e89d113d60eb4200411988ba4122084c0150a42222c51281870bc228547fa88510212080c00b81bb1076246c4e883c713d500562908527023204ac09f888b002e0054428885710b61e6438687c92b6e06ec87888ed13da43444f1849b074a274caba89fc827f149c09581190a42080c9d9813f002b1b347fa8014827f080c09f81192766005c07b9452827f080c00b8119037604ac2908141028a28644f788430a8a04fa0a2c119002e05040dd891b01ee57e20a0c5e1002e06ec428883b01e605041e389cc8283178400b81bb10a220ec0a080f7064505062f0932b05ba2a1a095c12b0232005c99181bb082a3fd4428879923861534a7087128257046429088c108610486259845926aa4eba08cc1190a42317208cc11907761a9c36388570e1a005c0dd85450a92271c4288799109e04aca7081410242046c4e2851513620d544dc4121938a04844da4141862653844219371027f047c9288a20825718942d189c482331484a6d81190a92271a08cc01703760eec35386c7109e214408c811b10860f4c2a2811f0af2494450f411b8a9226da08cc01703760eec363885102322eb42a4883b1385046635c854b075a00641218400821f15244df410589ba150492894af2891040e31e89fe81f3232c0ec85d11df503de97484dd24a2014492340f3874a031a076c0ed092a12747e840ed9f9a125c7ec40e986c6053a070c41914c1036677e83cd1f6103561928344818b52ac80c40b98afa17ec2db40b181360ed2057c6130cfa0cca052c0cf017a03340d48e652561026e37780918122029430e846f08e620dc31a860f069a05cc32185b318de026a052c61d014a0bdc6b580af134e31ba057c61d08fd029e4c58bde814b18749a682c908ce023c36c80978c3a159417b832081231874b38809108de024c14181ff03fa023404b84030c3a159463788350cf5025e9a682c881270a2ca7a93e68123187436c839b23d901de1d682b90562027c13e803480eb005c164407185b609240fd81f91069018e06c80db1dbd017e1dd929880bb188c5c5405180a65122026c6a5118a16e2024cb910a3d006e10193628023345c95e939a801756cc4ad95270a81001e7128d1902b23ad2001d18b1c410006024843d000e379c00d8d1d007600040058ec100223ce4043800308a63cec79f8f3501c64d7c08c83f526d61c5438f85990f961fdc782967d271a43e42f9852b1e5a0a8c81d8f3d1e66154407640498036347479a8ac5009a3cf402480071bce006c68e803b0002000c3fd819c809b01242838000809300040288f350036347400080111e72000c25084ad1e763cf4226935f023228ec38a854f1305006e00d80010022115c99284808037002c07b400180163b0406a8f3700163b040008e33003613e48028f3c8037012471980111e723cdc02e84fb009a1d043f28eeb0a56006c79e85331d2a002c76081a5087a5a0c0bc401b9e6e004479c8e33009a1d043f28eeb0a561d1c3b9800b1d8200040d4806300363c9c02f8f3300e23a540bc907b003e00c41d4857a80e30b1c1e5819907220f12031cf3700223ce41fc84931c660174048842680bf002c76081a90002076a026ce33000e379c001804c80bb001c6f380030fba4084026d3f91e6501260038de71a3a00ec719810300223ce479b849300163b040018f3525be07c40248f3d09e2013479d90130a563bac3f3871900e901360058ec10352004479c849300064d7c07187150e3e48143e587f72cfa4e3445086290a5654a47a04049809246b43ee87e120421c7c05295b08017002c79a40418a1e5372005c05d001601046d2804d1e7615bc0088f39000604649928d1c80bb01340058f3b0ade039c0088f39092a001c6f3843d1e6a01241fa923e801701340cb80111e72) (q (ReplayFast.packedGroup 6 0x59c8ec94770f71059e361836502ce0352158c329064e0c9418e808d03260aa6098937c832741e426d8625013e13bc02b8290811b005c0c9869d064e0ca49be82a90c320ac4308808d095e00d2158c08f06b50aa69be861900ae014c2908485090e11a44c24193a6fa4bd400b8193054f1864098805700a631dc30491fa8327005c54e92f50292276436184db20f20a9c0a4869d2ba2455c30282a903250a9e30c9131095e35846b3813083271a740c986c30bd1064e83c91311116148c29086c300120b1437581930a160ddcae88255047e0a9c1a080f105a50aa628386ea854f41e415c8e7d0c321ee4a5e428991c61192141c58509c909de1be961684e7549c07486a084df02fc8834259822a5042129c5490021093615f8d70847319542194235855e4f941314231802e0172117d0310249085e4a7823c840f005c00841fb912a32ca0fcc2d51d7d038e07189b1139a070c4e840e38a5a0f0c52340dd83f2038c06e8cd483f3343c06b8d9c83ef1bcc30f946283e313b46b041eda1e204920f5c88b0031076e53583bb2585074eb228e86834b4c6c0d241d1802e0e2a0e7c1610d99073682a88532902280c36441c5813606d64a78213008e08f498582d683671af42b084e312e21f04a32832528664ce436a8e2329d506a644582c482ab24ac0aa41a5834a06d20d1d1bf061506862c883b681d30454074419f8d7a279a0cec613070906665248216828700bc0a14197a2d241ea0c9c43d0389063eaec833c81f31a7c18f40b1807a07ac4a440af85ca2a1a04bc0af27650046013854b0021009e04b80b11716009c5c3801103aa2e142f18b6d0bc2063a04bc0f9012e251c5c64097816203e4366885b0f92215c386885110562e2c04b8b85004e2e1c35c8b6500222404a5a88c114d6272c2bc820324a215a43138167206e11742e8922107aa09ac16e82b10dc9059e10c83ad266a49b40b9827b2c06034a07cc097170a03e40638b8c81f32d945a7852316ea06ec2e881d91d1a2ed2058c0270f562e1a04bc19d004f009c0088097171a176c1dd88c71715025e013801127ee2e142ec954e804f02c40138b8b012e52d2058cb8d004e2e2c377801101622e142bb80c728e21af4428882b235e0eb42f48a6b296a494481b845d0bf2189cb0540b19fee0042013c01102ce064c0588b6d16ca03e440a881b21ae1efc42b802725ee2e32013c1250a4652d45ba8947004e2d3c4b68a6a81f3064c0588b6d16ca16ac0cb852316ea106407c4197a2562e34352947110ae208c386841110ba29aa0c9c011075a065c5358ff90dda064a0cbc011110652d20c9ca2d171902c600880b102cf4fdc5c240b1802202c42938b8d28e2525c42b8203075a18941e3827714d502c62938b8d002202c4a3888570e1a1894a5a87b5148502c65c293f7002302c45c6954f032602c45c686b10dda21040b38b8716ea10640dd8011171617745308b4e831f149c5c6401181622e347fe801082cf02c45c680110c9a3afa008c01117162bc40588b8d032e2e140c78b4f02ce1acc9a381bb0332189ca2387bd0a4e148c5b68b7518ea178c09d824d209609442d6419981622e340b38af100222e2c0cb8b8525ba2d942e881f70bc6553a0c7c0b1171a149c058818f1719065ea6d8166832702c42918b8c82cf02c45c68b8702ce1ad49758b6500222e2c535862901622e3457885250ba22db42ee81f682cf2e1c0588b8d00222e2c5ba816707022d3c0dd813b0326553a0b3c0b1268e2e32008c01103460492008ca6b01622e34578948d169e4d9c5b281bb0022148c5ba40b195e206845c380b1170a059c535819f03462e2c447831b052a525a0b3c0b1170a031c35e8af103422e1c2eb86a50d8a059c5c581970d922d9452c8819045a52d436984b32085059e0588b852436031a058c0b105de52d2058c1a1170e1a945788a6b0776059c5b286c9296a215c3868355171602c4a7341678c4206640b38b8a83331bc45788a6b03422e1c447826d25fa04920b3c3bb14d629940d08b870d4a2bc443d93f110561ebc2be86a5024a0664866826d072e21242ff816502ce134422e854316f50686a6d8b85018e51843d581a08347026ca5a41a19716058457881a116ca17446978d288343536c5ab819fa96a2e14535857915e2049413684dd033e20b42ff845d07b9067e1dd941c833b536c5c3419b8f5a29aa0ccc12511f61a940b08af103322e2c36488510f5a1d620ccc9011051065ea5a8b8d01e61ed204bc6ed0d62240492f8cc9012e1b9a0c9c5dd0832233a0c3d3ab122504960c981251116061c6054125824a06640cb8c0a8333064c0c3c0c7030e304a0cbc19703262e7400b8b5b0d520eec27b41978a4e304a0c9c12502e2064c377855e83271eac0b8c1711826149c09241719822005c5ad8125087a24cc49b816102e22fac0c9852117fa1a9c364907510a2213c42d868f0d220c5418b88170f3220ac82d87c90676080ca6c8c0b2712082c2cd904707e60fd454695f90f6a151c60789eb2b1a21a4289903d209a13f431581a31a8e43fa0c9c017213a2d6a0b8c125002e24e42908304824b064c609812517e6005c5ad8171173a1aa40cb8c0d0bbe13da0cbc017140a2d6a0b8c12529b6049460681931826058435286c710a21e64a6c8203002e2d6c171833a824b27ac00b8c0b0326) (ReplayFast.packedGroup 6 0x3d5c093800f0796006419483bb00fe021c042809306c2546c50493b507fa3daa049c127077602147ae405b832221444158127001e0f2c00c86bd010e021426e8e7524f215d42ff89a8801f016c00782030125003e0c6812705c6003c4d580c7002e242c041808524560e9449f4093831a049c171800f1356031c00b890b0d7a1bc4079808306fa23ec89288eb04fe0824748400f831a003c09380930d9a005c485812702c20d0c4938203043a0ae44754093824e04b4171890318d6129430d94b30dee4fdc0798087010a494c0cd847501263daa15cc081010a0ae20c6c18d024e03cc1718083010e021434486a90d4a17f416082f102c2005c47e93cd25de4c7c313854d05f229aa178c01711dd0b0609386a50bfa1a9c354868901e60b8c0418087010a0b0448c8917197a15349db85350c4e19341dd880112490b0616081270d4a17f41718b5705c60bc409381610d1203cc0418087010a24c449e93cd25de189c2a682f9900214d2178c1270d4a4c7c2fe42c1824e003c0e782c085c3153429a42c1a78a1ec482a81270d4a17f435386a9018e245c19c892081e7049c079805b0582249c0078ff08583049c00782c1285a17f2160c2e30706049c07980c7001e536c150cff512e5063600782e3024e1b241dd85db079e17f2079c127001e073a02dc0f305c6016c30d86f7010e020404293f718d652cc0c6819b012636b423c8f6a83370b8c18381ca831b04b4093405b824e0b8c063818d001e0b1449086a900b60eec2ef861313d217f20c6d2d505c503ce0938161001e0b8c66892f70bf9016e3648126801f0b8c42887af0336063407980170f5e016c15087af024e031c084800e8543505c118d3cb120903ce09389ab01e624fc9e28230831b005c0c6885110561e643c182a119b6242c517892685431eb48c389af05420ecc47542a1810e020404285ff054215f4101951b0bf9063642882c1031a24fc03f8828831b005c0c642d38afa18020c6c8510f5e4f140c642c18f5e1e640418085002e0b049e28cc111dd0b0600b88f3145e243a0cdc85105c6049c0cd80c705820b4c3788293277a40aa169c82b010a0b4a160c8511056021416082d3aa120c0c2fe862705c10b0609380c710a21e643c18081010a0b0449289a911d2005c5359061177e0a82160c127018e0b0447385832b6a0b4c174c8e10a8a2392169c5830c820dd416c929d03cf1bc40f342c185a6005c16042d3824e031c428878301020214150820305a60ba44288783010a02041508203024e031c3cc93b3124213d483042e9a7662602169c54527662642160c127018e21443c18081010a241438393b28337049c171819b02120b8c1be82e310a21ebc0cd800f00fe0ec2007c595024e020c040808501e623749e288d90ab60de4438800f0c7236a474c908324c1066e00b885105820b4c0cd885105821ebc9e282e90f5a24f2174c07f075205b2169c82b024e021444783031aaa17f2160c7af002e24149e283a51275081e06381268323049c1dd86cc824f0bc40938191040e15244724127840e0b0409385491119049e00b8127031b0aa40084127840e06f416980830102049c0c6875d20aa4b2c2a489a1291a2472160c2070102021414f87870f8e15245d7888c857345dca40420785d20b4c37682c1116a081c45588bb0662064444e8081010a0ae436c8527076a22bc04d88d105ca0a7c25b8789108a53ecac285dd1186536c2fe42c18a8a22ea0c8c2c10a920b4c3768191246a0492160c19105a6229c376923483230bc416088bb05a60644459887520ca251c45142c18a92005c00882c1002e0044093888c85e3081c171c2e312990ba600b889e85c7152445542df919a15244cd42d391ae15244d242cd9f1a3b941e68f70859316d46c842c38102021416142c7a8b64ac2161c29f2ac634a2160d2452789081e10393670a92235a15cc6210c2e48c2103d3671349042615c89c1056e1b3442d87c910ae1c340848017040e2974a5a8293002e55d402e809b03b70ed48d94109818e058436680c7279a005c31382b702c24e24428881710560b0402e88570e1a50840ed85950cce12dc1628207052615140848a6283b729acaad81da8583031c0b09389279a189c00b82070eee29ac36688511056551c489826b2606296a15cc9c127110ade0638017151e0042103c0c702c24e242a48206856b289c9a541a3834614a2159d63309dd0ac600e90928553152444f422f837640c41c3421b845e004207fc08d0a4203fc0c882a911e20ac410d86bb002e136c6a942b18b06162400482a783a207647738289018e234a10dc21b01fe005c04684db0042007c1979459054e13ba154d6a701fd086e07f828120f2136c1e383ef295a15ea07fc0ff03231bb40c840ff811a41e407f87a50031064e2bd8681074503fe07f8193002e0aa4086937c8327148426d8021043618940c9809f090e52b4b018a88843741e430f91b082cf193c5af40ffa7465322046c5210119039606f80e51a55023607f93f70562023426d92f5002e1ee427740ff81fe086c12181670d860ac40a4837682cf41e431282b11566453415a91b9257103fe26d84ef0c4a4fdc158808d0d86136c97a816701fe41f42c940ff81fe1b0c158837682cf005c25740ff829202340b38fb905e203fa0b3c2b125ea41e415b93f7011a))))) (q (q (q (ReplayFast.packedGroup 6 0x126424780b5091215340a88055034e3e64ad78f83040e141428881a50d4207fc10e41a587960a4c82885311ece0a5c7d78dc3079a069477b41a78b8e069a0ffc363022a45d20d3c22b1f3d015605480b500aa3e247e5850f0b8216ec0328fb3034e0f3477f4055811e0a4c0ff8f991f06081c11890510a6210142c68f67022600d414b82951b86015478f423184b20f640d3821d9f5e0f3477b4207928a14c47d783cd1dee46ec6ea93d483ff16ac036850f0b8a17042dd901b087a07fc01f80730e2a1c748518805040e09cc133420786a6081c11b82e51e61081e1a982371ea205842f741ff9efa01947d481a7079a3bba0a8c3cb0526394c72f8e7b1ce60b9474181510b56171471d81e121461c549068e6a83c308cc86481e31c8e356c71541dda41a113c38e896b100a08720a8ce831ca60a4c85a892d1cd610f4292850d0a0648340e8871d02c220142f885950b3238ac6ad81f500aa2a82077c3cb092a126424780a9016a0a4c03080ef1cbe39ec73981dd03c242d41288e6b087a149471d803f03a20544039835323b507860308e830b56171471d81e103d3113c735415183d205420f0c25707c238aa0eec3fd2d9a406c4968e6b1c7610f42d5803f00e61c548518233219205460f18e471c56181c15140ef8526018403684950932123c05480b501de3e647cf850f07fa406c49696cd087a16ac7c98001007e01cc38a90a3046643240f08f5b0c0e14ba077c29300c2125424c848f015212242a6825104ae0544077850f03ba0ebc0ff822b040e10f4227901b1f7d081e1039623043908ae287843b006247a48ee421d8cba16ac31e83bb0bdd081e0399179007e3c620ffc945091e02a42a68a6d1ea23c9480d892d0a6210f42d585c104e60d4c12541dd8a1e0a4c03091ab03ba056c08c40ef85aa0a4c0308499091e12242a695af117a3f4c78f81ff01a603bc6e182991ece181c07241ff8526018403683af035614c46719377067d054616a829300c2054477b88bd2d15054612b80610a1e25140748151034e0ebc7808eff1d763bbca6c82a5125a14c42cc83a71daa170431e82730776251c412415181d205440a68369022e47bca9541dd80ce25140a8814d1bf214c46ea41a187fa114c8e8419b80d238f48f58f4c8323143c80d418da80a430a0bdd5b3128a0d8c9794135822606ac1ec41279e5e393c74f80f386ca56ca05dc02f03fe07f405d40e5817a02fc145828d005e0cac0ff80bbab420532055ca4f245101e629480792285025e04b8f750cca3e9204bc65f0cc23dca049c5632b361ba2043c4a30691021628c90628107125424c8e81216a39e2040c17b02f2007c0c9407f8c7e1bbc04b4063944e30aa02dc0e500c6367a013c6210b524a144459253020a08f2007d3130482028490b80ef07d50036093800d10a2073c0138127001e003442886a90d92176c2fe85e70bc2016c03f82c526b60a8203fc88b00b5003e02d820712420fec46d891d004e003c16181c910f9009e0138927001a214402d81271fea1c0448b4027824e003442886a90d92016c01385fd0bbe0204138805b07f6016c041807f09ce237a041c05b002e067426388f880ff049c00688510d521b2403f83428103049c0068851004e17f4a38805b002e26ac02e83fb276623ac03fc2030571009e3d58356801b003400783cb002e0aa4013400d801a016c3d793c50f6a5794498400d8f320034101833b023e55dc03f809309de49442708a090101003602d8093001a4ecc043846f01031e0c04080850105021e02d878301020214540805324a2020e04193bf05d1020e4c085471185003603f879901e6016c30b800d006600c426f934f08da163c20382e708fe170428684531041003603f879901e6024c02d818d026a0a1c8a1807f00b603cc09a8287006a0c4400680ab0106021c08f810d02160cec0cd90eb0e12532c0c88e8f03ba33fc75081590175064602d86092b6a565c35e8190833701fc02d8287006a043400783cb024e1b1404180811526363c303860903a236542669597297a17f41b3892d0592363209ac3110d1e066c02d807f2766064409a8035021a0e9a0c8c191024d066e188868f024e01fcb049143026a06460638920826b049c0b0805b00fe00bc2e18591048a04d411585fd0c4e01320c6c0930f321e0c02d807f066e047cb04818d0d362fe414381a100b6003c0938081010a031c473829f019626aa0c6c79920e103e66ea81d081e71a7c187907081271e6402d807f05020fbc3fc805b075a0a041018335061e0e7a02dc05b024e0eec16f941f244d016e02d85fd032221444158127010a024c44782de8127024c0438085135e15f42ff4093824e003c1e580192c16189c16f8087010a0b4a02dc19110a220ac3ff87af024e003c1e580190d7a005c0418087010a024c4d48231064a0c0c31385ff00b61bac34682e11301024e093800f07960064049832524f203cc0cd818d064a1af4a3c916327521b541bb80f9005e5a243ba419b824e003c1e58019064a49e40c684d100fe1eac3ff87830106021c04080850336153429c853513120a7c470827d110d066e093800f0796006441594330c4e0c0c16f418d864a49b41d386d523f21dd2049c1270776003c1e58019010e0214049927929c6546c11182151c0e3dac29e8e9c81e7160412386588127) (ReplayFast.packedGroup 6 0x38141968d612302377203ac4791b160a6c4fd8e56800b019424a8489052615340028e5d0ea6114c03a8e510166091c14984890a9a1d4c22980b5092a397403a8e510156446c32e823103ba3612055c495052639742a6875300ea394407d80f11c2e36140c682971bae391402b80aa816b194421a826906a102ce149845300ea394405980b5017e0b6472282971b0a077432e84ce816b0a4c22980751ca202cc73f88bd2452391414b8d8501e207740698e690cba074c906865b1c721c542d595bc8167114c149824680eb01841ef83d704ae44dc90085bb0489001603284990526001472d80751c9e0184051c3df016501d61498134800b0194b7185c50b820194244854d08a6406c2818005284a191c301866f0a8100161498065000a17142e085ab00ea028c70e40758076019414980a31c1202d403a8e0a816b02a486490a30e2a01cc2278e128147430c0c68715214611e46bc90c900ea35ea002c45301460012059c3d708ed00164868dd3016611e400240b385260a5c14d8dd11ab6373a051c4532036140c2dd85c107fa023c14984792b2e3584486878d00eb0b6406c406580aa125424c848f093a02a405a829300ca39ec7428e732c9601d401f8e6a80eb3a0c2d585c51c760784851871503d201ca032c495091e1224149806500ea143c0c8843908661cf47cf85c10b76069203ac29300ca1264247849d015202cc05a84890a9a3e647ea95af014656cc29880750a0a1444ad081150296033406c85231f3256cc03681d1002e349cb0681f325564ecc53e40d98c0e4fca051c35306ca0d8c1b48f4b1f5e4c3c06c81a7128a028c7b38607058d069e1a9808f0526141492795a110d6414401b8f671a4a463206ccfaf1e960d4c0d38f6721c6452a051c94507da3ab2032c065014501d64a280751d59028e036845a80eb23d48dd8df322663bda032c075087a125424780a9016a143c0328f9f1f260ff4496803f2d9a16ac00080730e2a428c11990c903c63d6c6ad8f1080cb143c21e8495091e02a405a8489045616ac2e085bb0b8a01947df8f4f04e600fc1a9969300e501962878945087a1534032939520710196244848f045617142dd85c10b56143c07489450152181c31e865101b2549c0328353040e3d147a18f2b1d2e00fc0519182840f0d4c1038ea71d3600fc8488682840f02f41a988b9061a081c7aa8f611eda1e547b142078d061dc485187bb0e2a460c7bc8fb5241a3ea206cc50f01d212248f7822a80eb1264247849d091215347d2873d1faa08ac28783fd128a03a406c8eb3256216fc44088f5237637ec8998f0280ab1264247849d091215341e5805500ea3a147d2873d1faa08ac28783fd128a03a406c92b10b7e1624440820681b31a5c34d952706ca172a03ac05500ea0f2c24c849d015202d42a68e37046e10f42298f9d1dfa03b47de803f00e61c5485180d91f0e09f41288f4d050e0d4c9ce828d84ae3c8a143c8f50a4a0742140c4990a9a03b424e810b04fb11e46fb818d1b8d08de24a8499093a153411b8fa101da097e287866b23e508de24c849d032208dc12cc4791b8d08de24e849903223e741e58e37024e036412b8f86824f0a4c791829b05323e1c7b480fd05a20c3433b8fbd1fb616a411b407580aa125424c849d1d0239e422990b500ea3a24737951b046d01d624c849d1cf2125474084532036140c1fe8489204e42d4731807501df095c72b4075852611e46c5808f07960a5c72580750c7216043c9959080eb015c6ee818d03b2387a02ac49509321534077805500ea02a414981271ca2393c22990b50b56171472a8e3104b2356c71f90c921461c54726803f241509667278e51216a17140368262824f122414982e5024e1d4c22982311b0a0774123ce29052a391482882459cd2169473f8237889e0b120eece6908a639fc0ee84350066494c00b93ce8463114c149829b052e38a47228e7f05b239a405581dd2c7d049e1498127026b04d47218d5b08f2389c14d8d82826b0a5c23c8d82824f114c1fe91e50b8a0b94036829308f2098c6ad812703ba392414b8d88824f360414b8e4080eb0154077806d092a126403a81350526049c3038d5b2096097a09ac3cb1c6e0b32093c47919ba0ff4020c453008101d602a80ef0796125424c854d1c6e01d409a812702a107fe227800282a30a4c8288ed31dea07fc76d4127826a0a4c82882310a6211e40b295b306a605447a98f7b1b5e049c001844f1f0908c60a88f80826b114c2dd850f1aad01d603a8135043b114c2878dff01d217043454135879638dc24c854d1db60b9409a821d2b420d8ca2081d0843b38dc24c84951dea153410381a71da607fe14b84791b3504d609a820706ca4d4209ace372b420d8c0e885251df6077477640758796125424c80a90912153409a81ff02a23e0410e85052b4209641b183d903a202f429284cf276a18f403a857e843b3ddc10389451d3e16ac1a983651e5e41a423c876d1b5e1c8c8e44151879a05447d641ff88a6170428794dd034b47a41394135826a114c28792a0826b125424c81351f020f347d64135879612640a88135034a56840ff820784e61b3c0e841ff89323a7c7bb854d06a60d9479781a70ede3d4a0d3c833267106961b180e90a4607420a8c3cd02a211e46dc415185260a6c14b8f151ab63d7a02ac0ef092a)) (q (ReplayFast.packedGroup 6 0x10632e8963058a01041dd817f068618542c18c65042a088c35c864d27164c8c3759431010a406a020cc2305ca2a1c631403f85ca00fc509403b805a00c401d8041166232a46048c4104120c4c1728955152a4d8c5e68caf28c229c201dc02d006200ec0208055004a30ec172805718762a1c64d40578776176c55b8ca480ab2ca45818055018e246ca308b2a80ab178459685790a422c7c36686a728bd0106a6c820300822cc46048c4105ca2a544458cae8083080c02a80411605015602a888b17d20b941dd8a87024901561018041a1e21e8442d812d0d9900ee58c8c2300762fc201fca8705fd00ee01882e51556155c4dd4001806200b400b800118ce0b1401d8bf1007e080cada86212c12253c2c1823c807f0c4c55583350f42152442d82ff025a1b2201dcbdb0589000601d800102820e941d486f129b2080c10a82232a0e22240c9826b00820eec14590d1044200fc4478bc680831bc451f403f9792261c0b64001828200eca6c8203025a1bc432e90d110ce1af450593cd06fa1eb413f85971f1e3d7463c8ea50ede000201dc03b007b2b242a48c9a807700ec0638bcd06222cc410486f129064d8c3ce8a71104e1ae41e78caf030e30241d492c11ada1b940d686272a8e09ac040403b917a4f34313837d0d7a449401d8b311812082418990f126c61e745388827263e051201dc5e111da4e241018b03101200e648d8b2a8063005ca5a402d805a149c00b8b6b0dda2aac35b8bab1376217c631402d8a4e28f200fc29705363c1a002c06d092a126424482930a9a015403280050062007c00b802d00723e5c02080330046494c11496d704c900e607e82d5002e023c0d090b92d1606ac7718ea3226637ac08584791b6612bc098939500ae11d4787860705323d62016c29300c20df496086970075007e24c854d0912125400f81a1005a00e401e92c108de52fa01ec69706d200ee28888f509dd00e624c854d0912125400f81a1005a00e434b83690a2256cc56f814e807312642a68489092a007c0d08293005a00e401d82db01e60d9429882730a0a568408a836b0afe0f641d186d5245d00ee2a684890932125400f81a1005a00ec2e7803d0ce220cc13995a1022a168201ec65b019a510496080f907b100ee24c854d0912125400f81a1052600e423c8b49015214c4ad98353007a00ec7a98f8503fe3dea01ecdc51b5636ec01f844f231900ee2a684890932125400f85310356044c202869b03420a4c01c808f05360a5c7838d611bd206340a880fb03ad00e682882d90c0e0264145803303fa11d404d9339015639d2016c2931ede00b46ad8479068e3c3a016c47919b9007e036801f1f2e5b5c133401f843a3e04016801f022a045c089810b1d5637c401c83690a2246ec8998ef480730a4c35090511eca0a5c1208dc0805b08747c0802d043a0a4c01c85050a221484291803b1eca414416c8d1107b252f4873941703a100ee14b82951b823c740448d6126f900e67d6894501d24f540a78eab1dea0d4c1b283691e9246041f68df11eca13b4a74402d806600b40118bf9007203a40a6814f019a0da443588731066196a01cc02d004600cc5fc821d0526144401c8f6520a2139201cc02305260a5478e828303e900c6002806500aa125424c849d0a9a02cc0188039093212740d08f9d1f0e00ec01e8e371dfa0a0403481d10296053c29290e680d3127424c81a11f3a38dc77e8f870502023c1b18369261e096424e8499031a0a6c6fb81f11e4500f6034849d034212647ce8efd06fa56cc7579133007a37da034c0fb201d00ee0d08f870cba00f46fb89a3007638dc77e815b00de3d3407991331d5d00f623c8dc70536444c7914039893a126403280050a9a1254059808f00aa122401c8f9d007a19747ed83071c6e3bf40348df708f2371c12b8f23024e3ef43f18161050d01a68998eaf0356453a01ec005093a126401c8f9d00ca00c42a6849501660a4c051849d09323e7407e854d092a02cc04780a909120ebc86a8ced00d2066c12b8efd06663da42178fdb1e460a0401e814b06a605841c0863b231900e624e849900ca00142a68495034202ca018c49d09320194002854d092a02cc0d08065000a00c42a6849d0932125405984791f3a371c7b4829705320a347c340318a9a127424c849501661224149803900ea3e740188475013601cc05d828e80eb0a4c82590390b8e026c05580830aa900e62a68489093a126424a80b300ea0a4c2e38f9d01ca00c401c84ce80e711d40d59394806300cc0188405051603341ec4039893a126423c8dc7007202a421e80730e2e1c8c7ce80e5091211d404a900f1dfa0a040c681811bee3abc80b81ab02f6536405d946c81673e84076845304bd01d6149807501571a5c35f86c124e64ac40198031051603340a940758526412c03a80838d36172a03ad2b305260a2c05f904b27c2133a002c065092a126424e8489052600147408e631cf2114c1fe901b204e140c03a8479207202ac04192b302fa0a2a041c0831b1502ae6c5829301361554041ce4b110a0a5c0778e2e80eb126424e80051cf21254740806508a612240418e6300aa0a4c2c48a3100ea187488583e9064a0e647d5925903a101d622985891462406c28183fd204e023c14984791b1601d471782571cae0a5c725911b017e03ec8938d111c3e) (q (ReplayFast.packedGroup 6 0xb5445e92ef0d7a036404886f101ca00840178033064e0c1c61a80e1214e17aa072c8bd01b20e9407290bb1416008c21a93cd05aa243435e86f1186a185c073870901ea21fc0b640e7a39e2292072d3cd05aa243445e92ef14161af406c86f10c1a42ec61a861706a20a1472c80e12d3a0d02070c1af0ba5036604880b701224bbc4b4902f04ed02ee04880b7818e264a049c01708d611d2048c4f5134e024c2b08091016e005c11d80c718e61b2c428879904362e7c90940938de21b9c04986972485024e2a586f1272a024c31386e88127024c97d92ef0122031c05b816507762dbc363885110561ebc26e853f24ca498c37e845d01b1024e04892ef018e02dc1dd86f109ba15040b2853f08ba02ec3138093044241b452486c710a2499493186fd0f5e20ac06cca392a7617e205dc6f10dd1024e37887750dce196c34b809281231bc405d80911a1102ee05d81e71ada0314b1686f10ac614ec7f7934b056a30b46158480818b15940b9946681771bc41d48ff8816f536400b80b70752443492840b7a4a2222c096811f0406137437880172726117494285750d2a1b94366862710a21e64415833b0bf229aa05accfd0302337a059c1ed002102be2b288328157047c26a833a81534fdc04c40a3835a0e9a04ec6ef0c9248648f040998132222c377861b002e46bc0e283b48133222c04c8017025e3f241f392850a521a5497540998132186c44586ef0dce031410983710909026634a936c812b090c4a291f4810b0c9482591f48107065424880e7079201be3b9806e81031884243400d801a15ca03ac00d016d01ce006910280df003439a406985120196071810911a5015ea6d8ff70df501561d694e6807f148c000843d004a00fc02a89db0d6241bc12e8929126901560bb82510c8a4bec47b8054807f009445e8693004a000437680170f565234917803f0bb22dfc5e38a211906327442f8aca807f00943d58ffd291a015c00b803f16fe32ac5959541178d00fe01287ab291a3afc31386ed245e015c000801700ca00fc5a68bb70d56159a01fc00100ae00943d5948d0dda48bc0328577002e00fc02f81ba807f000402b80250f565234376922f00ca15dca2081af12be4d9c00b803f1afa017c09d8b7280cb273c57c80e1163d017e10492cf2901015e35892eb004a1ac42f4802500be015c4af87ab000210f40328acb158e2a6c2ec80ff13b62ae420c8efb039226fa032c065013e009402f805712be02f43d58001087a03fc4ed807d02aa01a40df81bd187101a64fc81c314390196012805f00ae033c30f801729a21212030c1ad2881017e4be8549116d015e0128a75098607da02ac6b10ef1010630e809c805b047475f4025804a043c50e402580624d1c1c48523004a00042f186ed0d6201048d3802c808300041c080250bc6010402a813b0c61015600084b70dda1ac4176843d1d062a8c70e81bf124501061c08c39178604ec39b8ac6807f30bc5d280e1187900b637685230d62000421e8c7f185e12dc0e489151e0100964a38a230a4632145e580171702328442f8ace80030004012802d1962149c4b5402d8002009401f814105890096012805500821ab4a6c801716d61ab43d58c650d4a080c5558057175605843bb802c80af0c44aef89ba80830154012812f0d590096012801700ae0b14020861d098e00e45be87ab03722dfc35e947110a217a453588b10c4e4d8201cc11b098e14848b680391876300c6408c9b1fea017c42d82dd0f92545c08c40398c3a131c08487ab0dde1b648b68b3f023657d402f82ad0071017e30e86ef0cf251ac23a912d023e55da020c0170082005c5c08c07062603fc64286a7159e577c08c4057804a005c01f8b81180e0c4ca6d8cad025a1a9483a86c9023e21443cc862f21e1009602b93f700ae0b1408884e7004a006202bc01700ae0b1402086ef09ce006435e94a52c1620cc3248909229e4502020cca71382010202bc03f00ab2b3c2a48ca0807f04bc01f404197022cbc9c48ca6804b0eb4936827b294a0c94377861f2c1620cc32491ff05e6041a000c00127ee009201fcc630a922aaa016c6c910a21e6410f833a804b00040128993018e00b401f85e12bf2126c02086cd10a2205c9788b88808300c42f088ed0416031c01f86cd10a220acafc83ad24da09ac4348b88807f178401882ff024a1b241d6849b24da21444768c9f04d620ac105886900bd00b606385e1006200b417f86c910a2213c48d8c9d28c2327c01dc57907a500b601882c500761b4c2f088ed0406031c35e912d0a92047c48d8acb09de090ca30802c807717844768203018e1af4312912d0a92047c48d8acb09de090ca34802d8d361a7c2e581210b150096016814118cd00060168001298a328a000c001007600c43c880250082015431380611876015c0b0803e80af009461d8019178a17cc32680570bb63292030d4d903d61af419295d100c250a41d3406185b2222c914405580aa1af4a52832526321b4c36a947900c253642e481132ba101860b08025187602bc64d4055804a00642f981eb18762f1417280570bb632949ad8c812d6a09ac02a829f11363fd202ac6a9101e015487f4057801a1aa4172802512fe0e34868870b082e1b24509822d040a0b3c1df885110b612443c187c91a52039c39a877f04f20a7c02ac1891591) (ReplayFast.packedGroup 6 0x13630b83bb0c4a1874310800f00d5012e106843d0a42188431286170c3a073c42b870d00de213c428882b0dae012c4d68b3d15e61a9c2bc83d3236e2c1a025c04b16661524528404b8096004459c891b145a0492025c57d2aba4bfc02581cf10b61f2442c870f10a220ac1a9843d0a8a000443492510232047c0e495172612058c05881ef009901be588884b16262c3c5868b150aee4a64aae8545246e552489a406b82122fdc08481cf10b61f2442b870d00d601bc0779575198d01be1aa8b1a80d704240e7885b0f92215c3868ccb2aea32d202ec25b028200f601e925109de55dc22c806b080611d42559432807b005c35e852100da073c42c870f10a21e640b0843d023e095402e806f080208bc01f845908ae00f2037c6bd103d017600b825500f6013ca6c86bd00ba1b5caec84ed280e37640a38b6080bb013c08f801729b21af4290806d039e216438788510f321004117815f0266376400b9567212639648fa40558a8a086a01fd375043500f67e98f511f8a3f940648f24807700f400b803b0d8a03844a7962b0b06088c10a8a09228655acacb403d80764ecc070403b818e49940078008807352b40fa40258bba02aa00dc2430d821002000c01b000202a401f8992800300046518025003602a40738019039e213c4288c9f05fe005c008801b193600542bc83d3024900960008ca30036222c31f960b00790006a64800100720094afc40399116000400b801b0072186caf78055036900e600095ef004b039c00a801a8003005ca42801b0002080ca6490f10f42216c1c680e7039e006403f803c800353240128549007a0e3400d80e715920424526808d1572000401c87d32c162b2c31387c48037006c088402586864f1cb04401b81ce52fc00b94b5003600942a48a8b0626000425b805d15a2179c366912d2846214442b884f023e080c3868fed2c12293456480ff018e246c55c8acb0d4e518401d8acc80bb006c012854915161bb435b89bf14f241942918ab8804b006c00b8011158e049402e8c9b00de009465181611bfa2872037c05d1936031c0128ca280bb006c6508a1d01ce30e400b8011158e04942ab82e527ee2c9a00dc0e7002e025400d805d00de30e40088ca101aa326c35886ed143a28cc1728b27075a07544ef84f281ab00fc00d406f8a92025202ec06f0c61006e00d80e700de146a00dc017012a01bc00d8bcb1962017435483112bbe288a00dc0e7002e006c5b18c41174a4a04004401b8c6200040738031062203540048ca91946178c0e184b722a60b741728b310bee4cac00d8a7081ab000407c80d50f861e64507948081f3179c2ae40d59946070c1fd8d291661025603780e7002e298c54d8a79158e2b3c04a8ad10032002435481cd107e0fec52680010bce53ea04ac095002e00943768ac9246a21bc942894f0c4208f204ac0e715362b3c5638001004a12dc564880307f626fc5658a4d03921774a9e406f80de251ca64406f80de0eb499a849b011a044404a80e700de126c08886bd01aa0eb464f8a2d0486327204ac0e7064a2e242a48a2d012a2b2a037c38d0002073c42d87c910ae1c340b0835301ce52fc08887a91fda547c69494f729f6124425c82cf032a0f244bd806e81eb4b54055403d818e00f2073d367001e532200ac0150d7a486c4198909294a582c5ca83250dde187404d86d918de54cc90b40158012031c00c80f5018e026c5e287010f56139c5dd8bd9015610647868bce80131b141a9801900120a9c00b85ab0d8a177c055827100920054573400986a6006430b80f906a60064004932301ce141c8e140e7a7160d4c99180c7203610f40738ad30a8a11bc00040e7a036005c2a48015002100261a980c70012039c31f86730396067434a80fd093e032c676877d0aca07ea004c353018e005c5c78add0d8a002400ac98f002903e61a986c5054d03d607a87ab04e2177c5ec40f597ba18cc2f388c1000203ce2a28bce81df32cc0848b3481db16c40ab40e9802e0c12055c0ab26ce02ac4a38017241e26ec05582c5122203b4291886f05de28ec08f80e902764692076c977215d02ae0d482c521ee03b40e788510f3203bc055821281df005c52f40ed8352038487b40e994be43bc10940e791aa0eea070c00f003103662bb857d199902ee5e08c99164a54c464940b7999e017460f958309a5024621d8340801f003c9fb800f017603840488a0b25de4f3404c8c790a16512a048c0e7001e038406c80910176188405b93b708fe024e255809281cf003c04894d9096a1d5a070c0bb001e024407080e70b0a188411e821281c3003ca6d80e081cf003c06c80bb016e005cada8213042a565c276959881c302ec00780910de2026407040e58c4256d410b960881c30bec2f540d9817602dc04886f107524b046b681970dc902ee00787ad001e1bc453b800f0b0656d4007821506a2003c8d1923b001e160c05b80170d420cbcacb84ee816f003c34a871107761a540078091002e02dcada811f04061ff4a5a40b78d2e13ba017c6e709621b92007c0bb001e00bc30b80170a42576411d402f812202dc06c802f14164f344a086f10d7a30d41be8a4a805f4b54007c6f122e2024405b92ef117a00bc00780631bc5003e0b086f101ca008c07083fd001e1202072c0d91416058421a80e1858a0df4214402fa79a)))) (q (q (ReplayFast.packedGroup 6 0x40fc6d38053001a004c00e81d1051207640138e0f16f204ec5aa401da91200f44d385211ada031413a82211c061202009cb9317be32e4649885f15c5001e00b9251000a006c4ca81190d7200f400180e109d2536c290800b09ba269c00e80351ac2013c029800d0052001c0e8828903b22f7cab78c92801b00f400180e10c4a40b40e8828903b20032003c0e10052074414481d91dc2004c0034029a1b60884145402783a207640268006803b001400d803d29b6000c0708119002e1ae4290800b24a204349e881d105120764707801d027e15245568a5715c6479c537401b807a000c070800529b6005c928811f206e117400e945d210e006c818401d807a000c07081190a42002c312902d03a20a240ec8e0f027e15244ee40138b320a9a006c6250039001600293f7001a1c24014400d800a188401e93f729b2088c16b845d24a2269c2e4810d0202005c013856500964a1434a81430b2a000c0708a7104320464290800b09ba14ac21e808115ca063c0318cf1057600dc37892fd05ea1c0c11286e5133e004c4de803f083a106c0068a9100b6102c3e78072807f00fc7338d8309b2380201fc159027602d4542400d81da107400681591a3e33e426c8cd8801b1edc6758d791c6a011400640138026387470480ed1c29004e01f816f0e9e01240768a910026367a024c15106b23ba201fcd131a1a03b46824037800607440244005807a000c07084dd006e001431291fb2bb640b424381d1007e0126144801c807f029486a4005807a000c0708037167e29c408c80170a420664928811f0a56015402c813b007e01245a2831120c21e5c3cf87a320b61c3c1af835d11fe05740af82cb01da065406f8501000a01d42b68732807f04642908003007a005c0708a71006e2cfc02a9251023e016409d800b087a00fc22e848108b2114c6c48e771cda33dc009c16b002501660538be517be21545aa403f8a42000c01e8017023203845388037167e0154928811f001613744d3843d007e120446485431cfe37247e084c908b2114c0438139008a352c7e782bb01ae1074006403f81c229c4496803f054e09d46b6403f81b202dc01f8a6b199a2d1c1048854807f18a49708811105a12cc82a874d068201b401f405581762de2026c20905d500de26e803d002e4944028854308f6148449693950aca00dc00189a7068201ec09e82f701c2137400b80510a8611ec9ca856500a608644d38dd921561b8436e902d23ae3fe40e882a71062025c585403d802e03da01bc4dd24a211e42a1801700a100a6928805309ba269c31089970096043422d84790a85006e3ce82eb123e04ac3c0400380ba047c00d81cf10a21e6400b8037000601440148001266a0152014c003006e01640144003806e005c4a785210006576402c944f00d6378435e803d246601dc4cc83ad04a2100201bc05d002e253c00195d90a4200dc02680530e12420c120845b040252ec02540378a42000caec801b02c203a40ec805d023e073c42c870f0a4e005c21e84870232114c03585c9026201a401b81631de6367c0098efa80d7000c00b894f00b2513c02e83290216426435e856506ee08fc0c7405d89de138434d86970006016429095d90036058407481d9023201ac02e84c108b2114c436946f029a06bc066919080bb13bc34b85210006576402c92510a4e11fc81c845b00ba0e5403c406b80b2000caec84c722da01fc928806b2072457203fc017098e265403f9611236501fe290852700ae2cfc00b89e10e12532c1e8824304c501ae92884ef228640e434b869f072a116ca9993c880b3006c0e788510f32000caec8527002e03dc03580010422126c2a280170a42086c059811f0406450c03c809f00b101ae00d888b002e03dc035406f823e0152035c0010a8a264c15b87a8809b1a7c4548e588037005c00d80f70281012e290845324490076770843d090e365c22c8453008a341c77180138026169a00dc01b0006576429380170a420c141448141007a0ed48d98527002e007201ec01724a2265435e8003005200f4082908b052100f60018029090e1324572821924a21af4aec85210aca497409e91d7047e08d481f837680534fdc92886bd0006576400b852100a2014c9ca88971bb24974a5d401b802e1484192802927ee0eb40a086bd24a239d400d87b88053149ca648527002e148400195d9060a026c144801da8ba149c928811f09ba0bac3b48527005200743e18d2927b500762938799067613543c04003802e149c31086250c3a000c00e85210f02517400b89a7060a1374034876905d600a61048bf527b500760a080038c42185c30e83bb039e215c386804b0d82090c00e804d0212000c92884ef00021a6c2a285cb196e45946214003809a04243108993023e007402582430d82073c42c870f0c2e0eec312861d0c42005c1a9843d09ba2ab401481191ad200f413183af29ea477c03294cb02c63b5c76680031b3d013631287a924a2047c01485210c42189430b861d0096073c00e82430d8216ac42c870f07760d4c21e811909da00e401e8263075e477c10081b100ca1b6ca6581631d9a048406e824a807b185c01e40298096090c36086250c42005c1ca8fe10cd209941308a4506dd007602582430a42188400b837d04763f8400e8029280d012e31286170776005c026800f0095) (q (ReplayFast.packedGroup 6 0x1c0c195802b0252458a015c7ab0dde1c0c0158c6e803b00543d58fe90d320074013c6d7073d007600a807f0d62005c3d588bd05ee0924019804718de2ad40324015ace2005400e8027007619b401e94410aca072c00b894f04c612d4a27403d802a1bbc6b580648077072c05e80cd01861df46b780871e11009e00a867512521df42b28064803b007433a86730d2e37bc277401d802a02f40e5870900f23afca2084590cda1594847807c8037033478481ad2781005600a80d10c9655fc35d877d013615aa00ac8bd18dd002e0bc8ff31d1500160028523002a001435886ef234e0014358906f002e007400287ab0d62149c05586ef002a00f49ef8bb31d7e024c31389db0152002c3368485007e4c9401384d102aa234c1a585d910da00ea005c0ab03ee24d400d825d04b64c94005403f8d6202a43d580170c3a13bc0138484807b3ff4002400b8016038a01dc38703760c4c4698a010696255c2bc84190bb21aac8a8402780a6376200ed3670009006683e8702802b269c00a84cb000a00644978fd6803300143588672802b18743778685000a18748a686b1199224bc8a74005800a004427381a3000a00442738373002a0014008818b0dde005c1da8476802b00144638010800b020c00b8015003a016402b8319000a1bbc01386bb0dce158400b80590f5601bc2be91b50032189c03a87b2804f14a496a8004802b020c00a803b00b6015437780770a8e217c000906d004d005604180990012020400287ab00de54fc2ec80f4801f0824878879d104e061a002c0050096152400a4005800a00fc01e80830cba017c02a804d00e6003a02fc00900be018c00480850002529c02f820904da0c4c3c287b1105a4efc14e8a390726551c8fb80db02d20f0486c408584120c4c26e93050f6220b451c8c7d23ed017e4bc939a807f005c036403d81060262002c083002e1eac0378059007e001404c8008800b00f42be805f0bb20012041c6ef05fa020c8a080aa810703fc9b2408186260c4401e407f8f563fa437780cb0d2a1644381407b9e0e368414b8f0a80f3026c032400980121e0203bc00908c501d6004816680e700240c2406f801229c2036c00928b901ae00482ea80d30024508406580125322031c00912b101760048aee80b7002452b405980122d7a02bc00916a901560048b3a809b002458b404b80122f5a01fc009161100f60048ba08077002457f402780122c9200ec00915e900660048a6e802b002454240138bb202aa008c009123d003e00980090a8a000423193a3039204da004c00929b2003c008803d002e0052004c00f004e00640049265004e00641018011007a005c0b081cf10a21e644c9809b155a02cc37e86a30a9243945334019803a073c42887990022186cae595c90406003c00b86c5000658aca6d80570a2e21bcaea80ab1cb21b0c0a481d9023e093c0aa833b0dbd004600c94db0006007401e80170d8a00449d980e5036614a2008c019003a1af40088621296658ac19280170446574401f8bf90216501a00ec00f03d5006600e800f004e00441c6803d00322a7c45f8a5100962b8200cc00f004e00ec935802700322c0201dc03d004e15245994019803a000c0558011071a009ca51898d0095004600e86c500060064a6d801114f614a2008c0010a8a00640e788510f32005c0b88687002100660138993000602ac02686c500760062026c03d001e009c2a48a9f14a2528c570402989ba000200cc00f0032073c4288799002e00a2025c35302c2073c42b885b0e1a1f24a8f8fed1a5253dc1678082809302bc0694045a4a2000201fd5d92285009e013803d8d8a00de07f8012804f003c01340358a7e0002013c109006a009c0e34035818e058400b8035006e00042a49251023e44b4520403b8006211c29440378a8a00d606381cf10a21e644278017004e004410d891b023e2cd4a308b370af20f4c9be86a7164100a627a821a804f0424013803d0f51009e084820d02121ea42ca8003002e2eb4055809b0db61b1403280c7039e216438788570e1a214440b816125e2494408f852902ba058ca5e8133089a1ee433380850c4e067a00ec0030075005600a81da8027000c294400b803a002c225843f1b8a3c8414d8f848017002c00984451b7e0a6c78d401d803a009c2208f7d1e320a6c6de40279f163c9414d8dca803b370c7c1829b1e3d006e00d8ef71e021104777401b80363bcc2228eec8037112c21f8efa80273c5c14d8dba801b33ec2998d3880173dfc2228f7a800f1ac400b86b71339001605580038a4e000c29080050002002c0038017001a536c09681990d8e21443cc801300de084a009c88b001b046400580050002000c2908007001e031c63986cb109e1e8c2a281251886321c68b8bce801700140008003000e003c06380e10016089c00480f28017000c00380e10c2e00343778013090e000c07080c7001e114c44582a72646002a009c00d0daa000c00380e10c2e576400780170a421c2408c8123129e07440ec8ce100a6014469083a0801b000c00380e1001e005c00285210232048c0e881d9001a1c2467089952156532c05f82ab03be0924445860a801b000c07080c7001e2cfc44582a728d2002e0048632800f5324002c0030a42269c928800b023200f400294db09d2005c07086b900362654003869d1a42) (ReplayFast.packedGroup 6 0x42ac006849f0909003e003800f065a0e82007c073000e1b6402d8003002e265402180650262013c029800f047201a400a801104de42c491a8617011e0a2c005401180e6001c36c80010cda589c1d0400f80b6005c098804f019e0034018803e801b000403180688003000c000800f00f60032007c02905650036000800300d64c9402d800d0872001c0398011003e0244355800f00463c846e28f850536023c01581c1055e5354042826b010218a405c40118002000c035932500b6003421c80430026006475d8edd1dee367403f801080330004001806b264a016c0068439008601046cd8eb91db6199403f824d1d8d004e001805b001a10e40218f011df6012477940119d920afc0f180212ced003e0128013010202a4041400d8006000401480c100790006003805b0002000c036800f0e6237fc80d927108720cb400680cf19dd003e03480050006000402d90e7006a01e2000c07900b600a40088001125a001c00783ad07560164036894f00325364942822300350066001802900e601b402e80190072098c02a80268023001c00783ad0dae00a402c801127ae017403b807100da001400185170072098c02a84830111003e0399137005201cc036805d0032001c91a917d0072098c049800e805f17440194029805e00a2018c035007500be018802f00064c94002869f000e03340308ac1074100a634b802900b60132018c69700061a7c02d808700c61e2a017c69700b600140018029004e439c026401b800e01cc43190510dc9001e00b800700e6006c03a917c80374fdc003c01b00060014036807300b600c4003834121ce00bc0258029008a01dc2bf85bd2b2d012e00280030062006c0038341008600540369223009617343138657121a133c13180f1040600e48fd800901062244042400780e6016c03180068063006c02185ab00060014036807300f64c94035807f2446012c112807d0062017c53f407d855e02b40478d9f1d9a3b7c4f28ebc806301b4039801b00fe488c001804b044a01ac992807b008616ac002808b001200c47648d9d1dba3aec03e8ed4811701b4001801b00fe488c035932500f6010c2d5800500e608940048ec51da23adc76c8d9900fb432415e81e50041006e02d8003010e006c013932500ba005c0368481090e11ac03e861701d600a4022804f157a501a00dc00500da01cc02d805f21ce09bc00d865b00ed019680b806480ff0954032407b84ba0192035c25b00c901a622d80268017002c05640638cae12b403d404d80e600ba013c037004d00ee252807a803f01ac045807f0f35006e017800500e6185c00f801a8067094c03440278066009c01d40339a763f140198fb6805700ac031400980560132003c0070011024e0fc8008812300ac1a5406180c20022016c02d0011023e01580e2811b040c004408b8056255a044c02b140d021e4ed8008810b00ac50040838056234a040c02b030501fe015890680fb542c004407ba88e002203cd441001101de75f800880eb00ac1da40738dda0022037c6b3001101b6358800880d700ac25f406980562972021c02b03b10086021829b0eda43843b3878f041e00843b5403f819e030406884a3007d017ea9b80088037006ca7c405d928e002202ac59f001100fe85c801c807b57c4277402ba6ce0022013c0270056350a01bc03d006e00c40208d36807b00f469f80491a8900ee7e9803f1a9d003601d8055001a017c013805d1a01017e7df85331d4d003601b80310019015602a8037006234f202acd4d004e3f0a01dc055115a00ec02f403d807600f47dd4065a68e0022031c3ad01c500be01786e680b3022c02c402f805e410202fceb11fc614cc7ef405d9a9214cc6a6405b8a46002202cc08f0001015e0868cee80ab354455f8d028017335c019800a809b234c010818280971a6c26d957a806b128c820401d805200d200dc653003a006c3714049887e02aa020c445015500fe22180aa807b111c055403b889a02aa01bc451015500ce22480aa8063112c055402b888202aa013c44f0155008e20c80aa8043178c05540018a86000200fc46f0001007623880008037158c000401182ea0002007c0051869002e03d800b1b560a546d7400b803e1e9a004c00300ca00242948005036606da004d4db001200dc03580651182004400b806d000a15e4104800b0b3a20743d084f50675002e00180ab00d2178c2a4805c800b002c002948d001d00560aa80aa801f0054000800b2bca1bbc00580050d7a006c00880a90012020c00e80150002003c2a28054803b0054018401b8016486c00240158016001435e8cc9134e005405e914f0dde002c00289a7002a02f45ca8040802b1af46648b950091002eb38861d0016067400a86b1002e1bbc33d86e11e52019200ac00b033a1bbcabf80150656484430e809d0d0a007438488bd00365a7200ec6ef0016187404e8685061219ec00a832d0f56007404480a11fae145c011964101210076005819d0c3a1bbc34283090cf600541959211117a3f5c00dc50900350056005819d002a4844013800b033a005490886ef013a1a148a6914f01464e0a00ac00b0dde44ec18480210016067405080170066011cb09400b8f561bbc00a9671003a1af45ca8099294a0c9490d946522c6242400584c520da108a00ec0150f561bbc03f801d2afe))) (q (ReplayFast.packedGroup 2 0x26002805b0006005c257901b0866467c00e80cf00ad0016001800f15ae0004037800300b6005c0068239001e1b5c973800700520eb401c804300d2005401b808300560044104877b107e0014a7c90e70012020423c80671a3606c47498fed21fa368a008c017005d003600786d7000e0eb400180c12be2) (q (ReplayFast.packedGroup 1 0x540348029295a01441588007005a4c8c13192352096002c047400d80b600040018017000a5124027800900d20144257800721ce187404680470909) (ReplayFast.packedGroup 0 0xa4277800d008601cc0008003002e0014a24804f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36546 : (runProg 6 (evenMask 217) (s36546,get4 s36546 0) p36546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h78 h84 h95 h98 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,(R Z4834 u76 76),Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5559 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2745 u61 61),Z7181,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3998 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z4962 u78 78),Z1058,Z1058⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z5790,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨Z2928,Z7282,Z2928,Z2928⟩⟩,⟨⟨Z387,(R Z4288 u112 112),Z387,Z387⟩,⟨Z1223,Z5223,Z1223,Z1223⟩,⟨(R Z2214 u44 44),Z6774,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3322,(R Z7481 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z654,Z4627,Z654,Z654⟩,⟨(R u84 Z1429 84),Z5394,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2535 121),(R Z6909 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z7712,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z4878 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,Z5589,Z1788,Z1788⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7203,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4062 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4986 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5820 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7347,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z441,Z4347,Z441,Z441⟩,⟨(R u121 Z1270 121),(R Z5278 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6811,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3372,(R Z7550 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),(R Z4663 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5429,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R (R Z2607 u98 98) u116 116) u122 122),Z6952,(R (R (R Z2607 u98 98) u116 116) u122 122),(R (R (R Z2607 u98 98) u116 116) u122 122)⟩,⟨Z3570,(R Z7758 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z4921 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1821,Z5630,Z1821,Z1821⟩,⟨Z2854,(R Z7230 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),(R Z4098 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5025 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2057 102),(R Z5847 u112 112),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z3059 121),(R Z7413 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,Z4412,Z515,Z515⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6862 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z773,(R (R (R Z4744 u76 76) u78 78) u112 112),Z773,Z773⟩,⟨Z1564,Z5479,Z1564,Z1564⟩,⟨Z2656,Z7016,Z2656,Z2656⟩,⟨Z3614,(R (R Z7806 u98 98) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4943 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1894 u38 38),Z5674,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2885,(R (R Z7255 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),Z4223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R Z5044 u78 78),Z1191,Z1191⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6738 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 Z3254 127),(R (R Z7445 u28 28) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4482,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1369,Z5340,Z1369,Z1369⟩,⟨(R u127 Z2439 127),Z6890,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3470,(R Z7655 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z811,(R (R Z4806 u76 76) u112 112),Z811,Z811⟩,⟨Z1651,Z5500,Z1651,Z1651⟩,⟨Z2677,Z7075,Z2677,Z2677⟩,⟨Z3651,Z7836,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R Z4842 u76 76) u112 112),Z882,Z882⟩,⟨Z1715,Z5564,Z1715,Z1715⟩,⟨Z2764,Z7189,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4021 u76 76) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z4970 u78 78),Z1070,Z1070⟩,⟨Z1977,(R Z5797 u112 112),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7292 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4302,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1227 84),Z5233,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2221 108),(R Z6784 u95 95),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3328,(R Z7510 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z663,Z4639,Z663,Z663⟩,⟨(R u84 Z1438 84),(R Z5399 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2544 121),(R Z6915 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z7718,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R (R Z4885 u76 76) u112 112),Z915,Z915⟩,⟨Z1794,Z5593,Z1794,Z1794⟩,⟨Z2826,Z7209,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R Z4070 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z4993 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7375 u98 98) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z454,Z4360,Z454,Z454⟩,⟨(R u121 Z1277 121),Z5286,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R Z6831 u98 98),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3378,Z7571,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z740 71),Z4679,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),Z5439,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2612 u98 98) u116 116) u122 122),(R Z6972 u28 28),(R (R (R Z2612 u98 98) u116 116) u122 122),(R (R (R Z2612 u98 98) u116 116) u122 122)⟩,⟨Z3577,(R (R Z7771 u95 95) u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z4925 u78 78),Z969,Z969⟩,⟨Z1828,(R Z5635 u112 112),Z1828,Z1828⟩,⟨(R u127 Z2859 127),(R Z7236 u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4103 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5030 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2069 102),Z5855,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7418,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z535,Z4438,Z535,Z535⟩,⟨(R Z1336 u122 122),Z5310,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6869,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3430,Z7612,Z3430,Z3430⟩⟩,⟨⟨Z777,(R (R Z4748 u76 76) u78 78),Z777,Z777⟩,⟨(R Z1579 u63 63),Z5484,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2660 u116 116),(R Z7025 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3619,(R (R Z7817 u98 98) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4947 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1900 102),(R Z5687 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7266 u98 98),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4239,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R Z5049 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R Z7454 u95 95),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨Z615,Z4491,Z615,Z615⟩,⟨Z1377,Z5349,Z1377,Z1377⟩,⟨(R u127 Z2446 127),Z6894,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3495,Z7672,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z823 1),(R Z4814 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1655 u95 95),Z5513,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2688 u20 20),Z7111,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R Z4847 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1736 u42 42),(R Z5569 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2770 u125 125),(R Z7193 u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z247,(R Z4026 u76 76),Z247,Z247⟩,⟨Z1075,(R Z4975 u78 78),Z1075,Z1075⟩,⟨(R u7 Z1987 7),Z5802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7310 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4318,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5242,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2225 108),Z6790,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3339,(R Z7526 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z4651 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z5405,Z1461,Z1461⟩,⟨(R u121 Z2551 121),Z6925,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,(R (R Z7741 u28 28) u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R Z4890 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1808,(R Z5618 u112 112),Z1808,Z1808⟩,⟨Z2838,Z7216,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z312 7),(R Z4086 u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1124,(R Z4997 u78 78),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z5835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7390 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4391,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1288,Z5290,Z1288,Z1288⟩,⟨(R u46 Z2304 46),(R Z6843 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3385,Z7583,Z3385,Z3385⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4734 u76 76) u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u126 Z1541 126),Z5449,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2623,(R Z6990 u116 116),Z2623,Z2623⟩,⟨Z3593,(R Z7781 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R Z4931 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,Z5640,Z1837,Z1837⟩,⟨Z2864,Z7242,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z332 71),(R Z4111 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5034 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7426 u98 98),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z544 u76 76),Z4449,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1340 u122 122),Z5322,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2405,(R Z6881 u116 116),Z2405,Z2405⟩,⟨Z3441,(R Z7625 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z782,(R (R Z4777 u76 76) u112 112),Z782,Z782⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5489 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z7041,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3635,Z7822,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z163,Z3967,Z163,Z163⟩,⟨Z1038,(R Z4952 u78 78),Z1038,Z1038⟩,⟨Z1911,(R Z5691 u112 112),Z1911,Z1911⟩,⟨Z2912,Z7272,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z364 71),Z4258,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),(R Z5201 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7465 u98 98),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z625,Z4598,Z625,Z625⟩,⟨(R Z1390 u95 95),Z5360,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u46 Z2469 46),(R Z6899 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3503,(R Z7691 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R Z4822 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5524,Z1659,Z1659⟩,⟨(R Z2692 u20 20),Z7152,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z4871 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1773,Z5577,Z1773,Z1773⟩,⟨(R u126 Z2807 126),Z7197,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4042 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1082,(R Z4982 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7333 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4339,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5250,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,(R Z6796 u28 28),Z2232,Z2232⟩,⟨Z3353,(R Z7541 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4658 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1478,Z5415,Z1478,Z1478⟩,⟨Z2576,(R Z6938 u98 98),Z2576,Z2576⟩,⟨Z3564,(R Z7749 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z4895 u76 76),Z943,Z943⟩,⟨Z1816,(R Z5625 u112 112),Z1816,Z1816⟩,⟨(R Z2850 u63 63),Z7221,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4094 u78 78) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1128,(R Z5021 u78 78),Z1128,Z1128⟩,⟨Z2049,(R Z5841 u112 112),Z2049,Z2049⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7404,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z500,(R Z4396 u112 112),Z500,Z500⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5295 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,(R Z6857 u98 98),Z2334,Z2334⟩,⟨Z3412,(R Z7591 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z765,(R (R Z4738 u76 76) u78 78),Z765,Z765⟩,⟨Z1555,(R Z5474 u112 112),Z1555,Z1555⟩,⟨Z2635,(R Z7002 u95 95),Z2635,Z2635⟩,⟨Z3609,(R Z7800 u98 98),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3863,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z1008 84),(R Z4937 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1862 108),Z5645,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2869 127),(R (R Z7249 u28 28) u98 98),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4191,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5039 u78 78) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2105 u42 42),Z6718,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7436 u98 98),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z551,Z4461,Z551,Z551⟩,⟨Z1358,Z5332,Z1358,Z1358⟩,⟨Z2423,Z6886,Z2423,Z2423⟩,⟨Z3447,(R Z7645 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R Z4782 u76 76),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1644,Z5494,Z1644,Z1644⟩,⟨Z2669,Z7050,Z2669,Z2669⟩,⟨Z3644,Z7831,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3986 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1049,(R Z4958 u78 78),Z1049,Z1049⟩,⟨(R u102 Z1954 102),Z5699,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2924,Z7277,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z368 71),Z4267,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),Z5214,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,Z6766,Z2207,Z2207⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨(R Z647 u78 78),Z4614,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1421,Z5388,Z1421,Z1421⟩,⟨(R u57 Z2512 57),Z6904,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R Z7700 u95 95),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z851 65),(R Z4830 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z5529,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7158,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z4835 u76 76),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z7182,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R Z4963 u78 78),Z1060,Z1060⟩,⟨(R (R u102 Z1974 102) u110 110),Z5791,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R Z2929 u116 116),(R Z7285 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4290,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z5227,Z1224,Z1224⟩,⟨(R u108 Z2217 108),(R Z6777 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3323,Z7482,Z3323,Z3323⟩⟩,⟨⟨(R u46 Z656 46),Z4628,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1431 84),Z5395,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2538 121),Z6910,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,Z7713,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z4880 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1789,Z5590,Z1789,Z1789⟩,⟨(R u126 Z2816 126),Z7204,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4063 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R Z4987 u78 78),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5821 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7355 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z443,Z4350,Z443,Z443⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6813,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3373,Z7551,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R Z4666 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5431,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6957 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3572,(R (R Z7761 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z4922 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,(R Z5632 u112 112),Z1822,Z1822⟩,⟨Z2855,Z7231,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),(R Z4099 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5026 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2059 102),(R Z5848 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z3060 121),(R Z7414 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z518,Z4414,Z518,Z518⟩,⟨Z1326,Z5304,Z1326,Z1326⟩,⟨(R (R Z2346 u110 110) u125 125),Z6864,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,(R Z7600 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z774,(R (R Z4745 u76 76) u78 78),Z774,Z774⟩,⟨Z1574,(R Z5481 u112 112),Z1574,Z1574⟩,⟨Z2657,Z7017,Z2657,Z2657⟩,⟨Z3615,(R Z7809 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4944 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1897,(R Z5680 u112 112),Z1897,Z1897⟩,⟨Z2888,(R Z7256 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R Z4225 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5045 u78 78),Z1196,Z1196⟩,⟨(R u121 Z2121 121),Z6741,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7446 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4484,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1370,Z5344,Z1370,Z1370⟩,⟨(R u127 Z2441 127),(R Z6891 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3471,(R Z7662 u98 98),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R Z4807 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1652,Z5501,Z1652,Z1652⟩,⟨Z2678,Z7079,Z2678,Z2678⟩,⟨Z3661,(R Z7846 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,(R Z4843 u76 76),Z884,Z884⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5566 u112 112),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2766 u125 125),Z7190,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4022 u76 76) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z4971 u78 78),Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R Z5798 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7294,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4303,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,Z5235,Z1228,Z1228⟩,⟨(R u108 Z2222 108),(R Z6785 u98 98),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,Z7515,Z3333,Z3333⟩⟩,⟨⟨(R u46 Z665 46),Z4644,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1443 u76 76),(R Z5400 u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2547 121),Z6916,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R Z7725 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4886 u76 76) u112 112),Z917,Z917⟩,⟨Z1797,Z5595,Z1797,Z1797⟩,⟨Z2828,Z7210,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z308 7),(R Z4071 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R Z4994 u78 78),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z7377,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4362,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1279 121),Z5287,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6837 u116 116),Z2295,Z2295⟩,⟨Z3380,Z7573,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),Z4683,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),Z5446,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2613,Z6975,Z2613,Z2613⟩,⟨Z3579,(R (R (R Z7774 u95 95) u98 98) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z4928 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1830,(R Z5636 u112 112),Z1830,Z1830⟩,⟨(R u127 Z2860 127),Z7237,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4104 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5031 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2072 102),Z5857,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7420,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4442 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1337 u122 122),Z5318,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6872 u116 116),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3433,Z7613,Z3433,Z3433⟩⟩,⟨⟨Z778,(R (R Z4749 u76 76) u78 78),Z778,Z778⟩,⟨Z1606,Z5485,Z1606,Z1606⟩,⟨(R Z2661 u116 116),(R Z7029 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4948 u78 78),Z1023,Z1023⟩,⟨(R u102 Z1902 102),(R Z5688 u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7267 u98 98),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4243,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5051 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R (R Z7459 u95 95) u116 116),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z620,Z4494,Z620,Z620⟩,⟨Z1381,Z5355,Z1381,Z1381⟩,⟨(R Z2449 u112 112),Z6895,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3498,(R Z7676 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4819 u76 76) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1656 u95 95),(R Z5514 u112 112),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R Z2689 u20 20),(R Z7130 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z4868 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5570 u112 112),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u126 Z2800 126),(R Z7194 u98 98),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z268,(R Z4030 u76 76),Z268,Z268⟩,⟨Z1076,(R Z4976 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7318 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5243,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z6791 u116 116),Z2226,Z2226⟩,⟨Z3341,(R (R Z7529 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R Z4652 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5406,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2556,Z6926,Z2556,Z2556⟩,⟨Z3550,(R (R Z7743 u28 28) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R Z4891 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1813,Z5620,Z1813,Z1813⟩,⟨(R Z2847 u63 63),(R Z7217 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4087 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,(R Z4998 u78 78),Z1125,Z1125⟩,⟨Z2030,(R Z5838 u112 112),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z7391,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R Z4393 u112 112),Z493,Z493⟩,⟨Z1296,(R Z5292 u112 112),Z1296,Z1296⟩,⟨Z2310,(R (R Z6846 u28 28) u116 116),Z2310,Z2310⟩,⟨Z3386,(R (R Z7588 u28 28) u95 95),Z3386,Z3386⟩⟩,⟨⟨Z758,(R (R Z4735 u76 76) u78 78),Z758,Z758⟩,⟨(R u126 Z1544 126),Z5451,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2629,(R Z6994 u28 28),Z2629,Z2629⟩,⟨Z3594,(R Z7782 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z4933 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1849 108),Z5641,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u127 Z2865 127),Z7243,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4112 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z5036 u78 78) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),Z7427,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨Z2406,(R Z6883 u116 116),Z2406,Z2406⟩,⟨Z3443,Z7636,Z3443,Z3443⟩⟩,⟨⟨Z783,(R Z4778 u76 76),Z783,Z783⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5490 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2665,Z7042,Z2665,Z2665⟩,⟨Z3639,(R Z7825 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3974 u76 76) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1041,(R Z4953 u78 78),Z1041,Z1041⟩,⟨Z1914,Z5693,Z1914,Z1914⟩,⟨Z2913,Z7273,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z365 71),Z4259,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,Z5203,Z1212,Z1212⟩,⟨Z2200,Z6759,Z2200,Z2200⟩,⟨(R u126 Z3301 126),(R (R Z7466 u98 98) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z641,Z4599,Z641,Z641⟩,⟨Z1391,Z5382,Z1391,Z1391⟩,⟨(R (R Z2479 u44 44) u64 64),Z6900,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3505,(R Z7692 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R Z4824 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5525 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,Z7153,Z2719,Z2719⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z4874 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1779,Z5578,Z1779,Z1779⟩,⟨(R u126 Z2809 126),Z7199,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4053 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1088,(R Z4983 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5817 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7338,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4342 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R Z5251 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2233,(R Z6804 u116 116),Z2233,Z2233⟩,⟨Z3355,(R (R Z7544 u98 98) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R Z4659 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1481,Z5419,Z1481,Z1481⟩,⟨(R (R Z2581 u54 54) u58 58),Z6939,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3566,(R (R Z7752 u28 28) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z4896 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1817,Z5626,Z1817,Z1817⟩,⟨(R Z2851 u63 63),Z7222,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4095 u78 78) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R (R Z5022 u78 78) u112 112),Z1129,Z1129⟩,⟨(R Z2052 u38 38),(R Z5843 u112 112),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7406,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z503,Z4399,Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5296 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6858 u98 98),Z2336,Z2336⟩,⟨Z3415,(R Z7592 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z769,(R (R Z4739 u76 76) u78 78),Z769,Z769⟩,⟨Z1556,Z5475,Z1556,Z1556⟩,⟨Z2651,(R Z7009 u98 98),Z2651,Z2651⟩,⟨Z3610,(R (R Z7801 u98 98) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R u84 Z1010 84),(R Z4938 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5650,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2874,(R Z7250 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z337 7),Z4195,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5040 u78 78) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6719,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u127 Z3242 127),Z7437,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R Z1363 u28 28),(R Z5333 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2425 u63 63),Z6887,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3452,(R Z7647 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z4786 u76 76),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1646,Z5495,Z1646,Z1646⟩,⟨Z2671,(R Z7051 u116 116),Z2671,Z2671⟩,⟨Z3645,(R Z7832 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3990 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1051,(R (R Z4959 u78 78) u112 112),Z1051,Z1051⟩,⟨(R u102 Z1960 102),Z5700,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2925 u116 116),Z7278,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4278,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R Z5215 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2209,(R Z6771 u98 98),Z2209,Z2209⟩,⟨Z3318,(R Z7472 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z649 u78 78),(R Z4621 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1422 84),(R Z5390 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2515 57),Z6905,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R Z7705 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4831 u76 76) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1675 1),Z5530,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7166,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,(R Z4836 u76 76),Z869,Z869⟩,⟨(R u65 Z1704 65),Z5562,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z7187,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4014 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R Z4964 u78 78),Z1064,Z1064⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z5793,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R Z2930 u116 116),Z7286,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4291,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R Z5228 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2219 108),Z6780,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z657,Z4632,Z657,Z657⟩,⟨Z1433,(R Z5397 u112 112),Z1433,Z1433⟩,⟨(R u121 Z2541 121),Z6911,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,(R Z7716 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R Z4883 u76 76) u112 112),Z907,Z907⟩,⟨Z1790,(R Z5591 u112 112),Z1790,Z1790⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7205 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4064 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,(R Z4988 u78 78),Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z5823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,Z4355,Z446,Z446⟩,⟨(R u121 Z1274 121),Z5283,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2276 108),(R Z6816 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3375,(R Z7559 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),(R Z4667 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1498 u125 125),Z5435,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z6961 u28 28),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨Z3574,(R Z7762 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z4923 u78 78),Z958,Z958⟩,⟨Z1824,(R Z5633 u112 112),Z1824,Z1824⟩,⟨(R u127 Z2856 127),Z7232,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4100 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5027 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,(R Z5850 u112 112),Z2062,Z2062⟩,⟨Z3071,(R Z7415 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z519,Z4422,Z519,Z519⟩,⟨Z1328,Z5305,Z1328,Z1328⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6867 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3427,(R Z7607 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z775,(R (R Z4746 u76 76) u78 78),Z775,Z775⟩,⟨(R Z1577 u63 63),Z5482,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2658,(R Z7020 u116 116),Z2658,Z2658⟩,⟨Z3616,(R (R Z7810 u98 98) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3895 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4945 u78 78) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1898 102),Z5682,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2897,(R (R Z7263 u95 95) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z342 7),(R Z4227 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5047 u78 78),Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z6745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),(R Z7447 u28 28),(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z599,(R Z4486 u112 112),Z599,Z599⟩,⟨Z1375,(R Z5345 u112 112),Z1375,Z1375⟩,⟨(R u127 Z2443 127),(R Z6892 u95 95),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3472,Z7667,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R Z4810 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1653 u95 95),Z5506,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2680,(R Z7080 u116 116),Z2680,Z2680⟩,⟨Z3663,(R Z7848 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R Z4844 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5567 u112 112),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2767 u125 125),Z7191,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4023 u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R (R Z4972 u78 78) u112 112),Z1073,Z1073⟩,⟨(R u7 Z1984 7),(R Z5799 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z7298 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,(R Z5240 u112 112),Z1232,Z1232⟩,⟨(R u108 Z2223 108),Z6786,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,(R Z7520 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z673 u30 30),(R Z4649 u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1447,(R Z5401 u112 112),Z1447,Z1447⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,(R (R Z7735 u28 28) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z4887 u76 76) u112 112),Z932,Z932⟩,⟨Z1799,Z5596,Z1799,Z1799⟩,⟨Z2832,(R Z7213 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z309 7),(R Z4074 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1116,(R (R Z4995 u78 78) u112 112),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5829,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z7378,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4370,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1280 121),Z5288,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2300 46),(R (R Z6840 u28 28) u98 98),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4696,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1535 126),(R Z5447 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2619,(R Z6980 u116 116),Z2619,Z2619⟩,⟨Z3589,(R Z7776 u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z4929 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,Z5638,Z1831,Z1831⟩,⟨(R u127 Z2862 127),(R Z7240 u98 98),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4107 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5032 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2075,Z5858,Z2075,Z2075⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7421 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4443 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1338 u122 122),Z5319,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3434,Z7617,Z3434,Z3434⟩⟩,⟨⟨Z779,(R Z4771 u76 76),Z779,Z779⟩,⟨Z1614,Z5486,Z1614,Z1614⟩,⟨(R Z2662 u116 116),Z7038,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3632,Z7820,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(R Z3947 u112 112),Z141,Z141⟩,⟨Z1032,(R Z4949 u78 78),Z1032,Z1032⟩,⟨(R u102 Z1903 102),(R Z5689 u112 112),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2907,(R (R Z7270 u98 98) u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z362 71),Z4254,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5052 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6754 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7461 u98 98),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z621,Z4506,Z621,Z621⟩,⟨(R Z1388 u95 95),(R Z5356 u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u46 Z2458 46),Z6896,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3500,(R Z7680 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z827 1),(R Z4820 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1657 u95 95),Z5515,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R Z2690 u20 20),(R (R Z7135 u28 28) u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R (R Z4869 u76 76) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,Z5574,Z1765,Z1765⟩,⟨(R u126 Z2803 126),Z7195,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4038 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1077,(R Z4977 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5807,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4334,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z5244,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2228,Z6794,Z2228,Z2228⟩,⟨Z3351,(R Z7532 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4654 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5409,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,Z6931,Z2560,Z2560⟩,⟨Z3551,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R Z4892 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1814,Z5621,Z1814,Z1814⟩,⟨Z2848,(R Z7219 u98 98),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R Z4091 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,(R Z4999 u78 78),Z1126,Z1126⟩,⟨Z2036,(R Z5839 u112 112),Z2036,Z2036⟩,⟨(R u121 Z3047 121),(R Z7401 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z496,(R Z4394 u112 112),Z496,Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5293 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R Z6847 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,(R (R Z7589 u28 28) u98 98),Z3388,Z3388⟩⟩,⟨⟨Z759,(R (R Z4736 u76 76) u78 78),Z759,Z759⟩,⟨(R Z1547 u78 78),Z5452,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩,⟨Z3606,(R (R Z7789 u95 95) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z4934 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1851,Z5643,Z1851,Z1851⟩,⟨(R u127 Z2866 127),(R Z7246 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z334,(R Z4114 u78 78),Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R Z5037 u78 78) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),Z6716,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),Z7429,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z547,Z4458,Z547,Z547⟩,⟨Z1352,Z5325,Z1352,Z1352⟩,⟨Z2408,Z6884,Z2408,Z2408⟩,⟨Z3445,Z7638,Z3445,Z3445⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4780 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5491 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2667,(R Z7043 u28 28),Z2667,Z2667⟩,⟨Z3641,Z7826,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3975 u76 76) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1044,(R Z4954 u78 78),Z1044,Z1044⟩,⟨Z1923,Z5695,Z1923,Z1923⟩,⟨Z2914,Z7275,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z366 71),Z4262,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z5206,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2204,Z6761,Z2204,Z2204⟩,⟨(R u126 Z3303 126),Z7468,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z644,Z4602,Z644,Z644⟩,⟨(R Z1392 u95 95),(R Z5383 u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2507,Z6902,Z2507,Z2507⟩,⟨Z3506,(R Z7696 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z847 65),(R Z4826 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5526,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z7156 u116 116),Z2735,Z2735⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R Z4876 u76 76) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1782,Z5579,Z1782,Z1782⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7200 u116 116),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4055 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4984 u78 78) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5818 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7341 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4343 u112 112),Z436,Z436⟩,⟨(R u121 Z1265 121),Z5253,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2235,(R Z6808 u28 28),Z2235,Z2235⟩,⟨Z3357,Z7546,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R Z4660 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,(R Z5424 u112 112),Z1490,Z1490⟩,⟨(R (R Z2582 u54 54) u58 58),Z6941,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3568,(R Z7753 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z4899 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1818,Z5627,Z1818,Z1818⟩,⟨Z2852,Z7226,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4096 u78 78) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5023 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u38 38),(R Z5844 u112 112),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7409 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z512,Z4407,Z512,Z512⟩,⟨Z1317,Z5298,Z1317,Z1317⟩,⟨Z2339,(R Z6860 u98 98),Z2339,Z2339⟩,⟨Z3417,(R Z7594 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z770,(R (R Z4742 u76 76) u78 78),Z770,Z770⟩,⟨Z1558,Z5476,Z1558,Z1558⟩,⟨Z2652,(R Z7011 u98 98),Z2652,Z2652⟩,⟨Z3611,(R Z7802 u98 98),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4939 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z5672,Z1871,Z1871⟩,⟨Z2878,(R Z7251 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5042 u78 78),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6720,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 Z3243 127),Z7439,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4477,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),Z5337,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u63 63),Z6888,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3454,(R (R Z7650 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4792 u76 76) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1649,Z5496,Z1649,Z1649⟩,⟨Z2672,Z7052,Z2672,Z2672⟩,⟨Z3647,Z7834,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3991 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1054,(R Z4960 u78 78),Z1054,Z1054⟩,⟨(R u102 Z1966 102),Z5705,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2926 u116 116),Z7280,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4283,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),Z5218,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2210 u44 44),Z6772,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,Z7473,Z3319,Z3319⟩⟩,⟨⟨(R Z650 u78 78),(R Z4624 u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 Z1425 84),Z5391,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2518 57),Z6906,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R Z7707 u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),(R Z4832 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5552 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7173,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z4841 u76 76),Z873,Z873⟩,⟨(R Z1706 u98 98),Z5563,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2761,Z7188,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R Z4967 u78 78),Z1067,Z1067⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z5796 u112 112),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨(R u57 Z2939 57),(R Z7290 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),Z5230,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2220 108),(R Z6783 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3327,Z7505,Z3327,Z3327⟩⟩,⟨⟨(R u46 Z659 46),Z4636,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1435 84),(R Z5398 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),Z6912,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z7717,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R (R Z4884 u76 76) u112 112),Z909,Z909⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨Z2825,Z7208,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4067 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z4989 u78 78),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z5825,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7372 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,Z4359,Z452,Z452⟩,⟨(R u121 Z1276 121),(R Z5285 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6818,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),(R Z4668 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5436 u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2611 u98 98) u122 122),Z6964,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3575,(R (R Z7768 u28 28) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z4924 u78 78),Z961,Z961⟩,⟨Z1825,(R Z5634 u112 112),Z1825,Z1825⟩,⟨Z2858,Z7233,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z326 71),(R Z4102 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5029 u78 78) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2068 102),Z5854,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7416,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4434,Z531,Z531⟩,⟨Z1331,Z5308,Z1331,Z1331⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6868,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3428,(R (R Z7610 u98 98) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z776,(R (R Z4747 u76 76) u78 78),Z776,Z776⟩,⟨(R Z1578 u63 63),Z5483,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2659,Z7021,Z2659,Z2659⟩,⟨Z3617,(R (R Z7815 u98 98) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4946 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1899 102),Z5685,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7265 u98 98),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4231,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,(R Z5048 u78 78),Z1202,Z1202⟩,⟨(R u121 Z2125 121),(R Z6746 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R (R Z3260 u95 95) u125 125) 127),(R (R Z7451 u28 28) u116 116),(R u127 (R (R Z3260 u95 95) u125 125) 127),(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩⟩,⟨⟨Z609,Z4490,Z609,Z609⟩,⟨Z1376,Z5346,Z1376,Z1376⟩,⟨(R u127 Z2444 127),(R Z6893 u98 98),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3489,Z7668,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z819 1),(R Z4811 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1654 u95 95),Z5509,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2683,(R Z7097 u28 28),Z2683,Z2683⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R Z4846 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1735 u38 38),(R Z5568 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2769 u125 125),(R Z7192 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4024 u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R Z4973 u78 78),Z1074,Z1074⟩,⟨(R u7 Z1986 7),(R Z5800 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z7301,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4315,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5241,Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6788,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,(R Z7524 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z4650 u112 112),Z705,Z705⟩,⟨Z1458,Z5403,Z1458,Z1458⟩,⟨(R u121 Z2550 121),(R Z6922 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,(R (R (R Z7739 u28 28) u95 95) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z4889 u76 76),Z935,Z935⟩,⟨Z1805,Z5617,Z1805,Z1805⟩,⟨Z2837,Z7214,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z310 7),(R Z4075 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1123,(R Z4996 u78 78),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z5833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z7382,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 Z486 106),Z4374,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1282,Z5289,Z1282,Z1282⟩,⟨(R u46 Z2302 46),(R Z6841 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3384,Z7581,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),Z4711,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1539 126),Z5448,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2620,Z6985,Z2620,Z2620⟩,⟨Z3591,(R Z7777 u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R (R Z4930 u78 78) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨Z2863,Z7241,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z331 71),(R Z4110 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5033 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u112 112),Z5860,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u108 Z3107 108),(R Z7424 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z543 u76 76),Z4446,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1339 u122 122),(R Z5320 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2402,(R Z6876 u116 116),Z2402,Z2402⟩,⟨Z3437,Z7618,Z3437,Z3437⟩⟩,⟨⟨Z780,(R Z4776 u76 76),Z780,Z780⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5488 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z7039,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3633,(R Z7821 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3955,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1034,(R Z4950 u78 78),Z1034,Z1034⟩,⟨(R u102 Z1905 102),(R Z5690 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2908,(R Z7271 u98 98),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z363 71),Z4255,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u20 20),(R Z5054 u78 78),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z6756 u98 98),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7463 u98 98),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z623,(R Z4594 u112 112),Z623,Z623⟩,⟨(R Z1389 u95 95),Z5358,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2463,Z6898,Z2463,Z2463⟩,⟨Z3501,(R Z7690 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R Z4821 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,Z5523,Z1658,Z1658⟩,⟨(R Z2691 u20 20),(R Z7145 u98 98),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z4870 u76 76),Z897,Z897⟩,⟨Z1771,Z5575,Z1771,Z1771⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7196,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4040 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1079,(R Z4979 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7327,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4335,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),Z5245,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,Z6795,Z2230,Z2230⟩,⟨Z3352,(R Z7539 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4655 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5410,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2570,(R Z6936 u28 28),Z2570,Z2570⟩,⟨Z3563,(R Z7748 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R Z942 u20 20),(R Z4894 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1815,Z5622,Z1815,Z1815⟩,⟨(R Z2849 u63 63),Z7220,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4092 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,(R Z5000 u78 78),Z1127,Z1127⟩,⟨Z2047,(R Z5840 u112 112),Z2047,Z2047⟩,⟨(R u121 Z3048 121),(R Z7403 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z497,(R Z4395 u112 112),Z497,Z497⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5294 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z6856 u98 98),Z2332,Z2332⟩,⟨Z3390,(R Z7590 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z764,(R (R Z4737 u76 76) u78 78),Z764,Z764⟩,⟨Z1554,Z5473,Z1554,Z1554⟩,⟨Z2634,(R (R Z6999 u28 28) u116 116),Z2634,Z2634⟩,⟨Z3608,(R Z7798 u98 98),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R Z4935 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1853 108),Z5644,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2868 127),Z7247,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4115 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5038 u78 78) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6717,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3208 126),(R Z7432 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,Z4460,Z548,Z548⟩,⟨Z1353,Z5328,Z1353,Z1353⟩,⟨Z2412,Z6885,Z2412,Z2412⟩,⟨Z3446,(R Z7641 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z4781 u76 76),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1643,(R Z5492 u112 112),Z1643,Z1643⟩,⟨Z2668,Z7047,Z2668,Z2668⟩,⟨Z3642,(R Z7830 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3982 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1046,(R Z4957 u78 78),Z1046,Z1046⟩,⟨(R u102 Z1953 102),Z5696,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2920,(R Z7276 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z367 71),Z4266,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1215 84),Z5213,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2206,(R Z6762 u116 116),Z2206,Z2206⟩,⟨(R u126 Z3305 126),Z7469,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z646 u78 78),Z4610,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1393 u95 95),Z5385,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u57 Z2509 57),Z6903,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,(R Z7698 u95 95),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),(R Z4829 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),Z5528,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2738,Z7157,Z2738,Z2738⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z4877 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,Z5584,Z1787,Z1787⟩,⟨(R u126 Z2813 126),Z7201,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4059 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4985 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5819 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7346,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4344 u112 112),Z440,Z440⟩,⟨(R u121 Z1268 121),Z5277,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,(R Z6810 u98 98),Z2241,Z2241⟩,⟨Z3359,Z7547,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),(R Z4662 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5425,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2584 u58 58),(R Z6944 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3569,(R Z7754 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4901 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,Z5629,Z1819,Z1819⟩,⟨(R u127 Z2853 127),Z7227,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4097 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5024 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z5845 u112 112),Z2055,Z2055⟩,⟨(R u121 Z3058 121),Z7411,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z514,Z4411,Z514,Z514⟩,⟨Z1320,Z5300,Z1320,Z1320⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6861 u98 98) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3422,(R (R Z7595 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z771,(R (R Z4743 u76 76) u78 78),Z771,Z771⟩,⟨Z1559,Z5478,Z1559,Z1559⟩,⟨Z2655,(R (R Z7014 u98 98) u116 116),Z2655,Z2655⟩,⟨Z3613,(R Z7803 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4940 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u38 38),(R Z5673 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2884,(R Z7252 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z339 7),Z4207,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R Z5043 u78 78),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6724,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 Z3245 127),(R Z7442 u116 116),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4478,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z5338,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,Z6889,Z2438,Z2438⟩,⟨Z3469,(R Z7653 u95 95),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z4800 u76 76),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1650,Z5497,Z1650,Z1650⟩,⟨Z2674,(R Z7072 u28 28),Z2674,Z2674⟩,⟨Z3649,(R Z7835 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,(R Z3994 u76 76),Z194,Z194⟩,⟨Z1056,(R Z4961 u78 78),Z1056,Z1056⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R Z5789 u112 112),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R Z2927 u116 116),(R Z7281 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z386,(R Z4286 u112 112),Z386,Z386⟩,⟨Z1222,Z5220,Z1222,Z1222⟩,⟨(R Z2212 u44 44),Z6773,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z7474,Z3321,Z3321⟩⟩,⟨⟨Z653,Z4625,Z653,Z653⟩,⟨Z1427,Z5392,Z1427,Z1427⟩,⟨(R u57 Z2524 57),(R Z6907 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3524,(R (R Z7710 u98 98) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R Z4833 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7179 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36546 ok36546)
