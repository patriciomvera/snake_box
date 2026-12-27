import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s28032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 8855256905078282829868) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 720657306387382280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9076870067985174806694)) (node (node (lf 42334217805837) (lf 131951865233436) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1117010363385823284) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 828750301761896460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507124990128)) (node (node (lf 14161207443) (lf 125358553464916) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1080976068271767610) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687700) (lf 6493992588950267789338) (lf 123159866687700) (lf 123159866687700)) (lf 140203706269886)) (node (node (lf 990879889489035404) (lf 9150611967044938924060) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194654) (lf 891806190077001770) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522869))) (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464516) (lf 91264834125832) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 130857723248842)) (node (node (lf 253969) (lf 125355869110316) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 1144050653250650164) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 8191327223218675843084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2040053)) (node (node (lf 47830836371475) (lf 774704900767809564) (lf 47830836371475) (lf 47830836371475)) (node (lf 532509) (lf 1144037459110920250) (lf 532509) (lf 532509)) (node (lf 122610245066955) (lf 882793493264105504) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 10671579287) (lf 119852807651368) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 8412697199984778100822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 972881985465417790) (lf 123709890961569) (lf 123709890961569)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 1105978) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 136347495383092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 909834881834975240) (lf 14966972619) (lf 14966972619)) (lf 69826572574823)) (node (node (lf 1433735) (lf 12214288438) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1116992771199664182) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 882806691967041556) (lf 135804250415255) (lf 135804250415255)) (lf 16712130775)) (node (node (lf 50031738740763) (lf 1035913683047710748) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372719) (lf 8855392024062220468288) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832803997) (lf 7969786163542802956324) (lf 14832803997) (lf 14832803997)) (lf 3227927)) (node (node (lf 106113677893777) (lf 1144019866924613672) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 9372063008604333998182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 972881979022901310) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 1630343) (lf 100064886702132) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 131948912115764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298454544) (lf 828743704692031500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16040911055)) (node (node (lf 5436219409) (lf 119859653066816) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 954868679756480570) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 6125057705276382412822) (lf 48934106603593) (lf 48934106603593)) (lf 1121531563521802424)) (node (node (lf 2214830101) (lf 7527136358968959959068) (lf 2214830101) (lf 2214830101)) (node (lf 4362477601) (lf 1117009263874179144) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195735) (lf 909828290939273254) (lf 123710025195735) (lf 123710025195735)) (lf 3227943)) (node (node (lf 12013838499) (lf 1117010363385823272) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 134705074077790) (lf 48933703852101) (lf 48933703852101)) (lf 13208400238163494748198) (lf 3408225)))) (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 125355399856260) (lf 954857684640153644) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 747680004065902600) (lf 42336231399437) (lf 42336231399437)) (lf 16712081637)) (node (node (lf 81000834017453136398098442) (lf 426024) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 1117012562409111604) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7969732107153134878732) (lf 48933972254741) (lf 48933972254741)) (lf 811091)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1080980466318344250) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 972878684917268506) (lf 136354476007636) (lf 136354476007636)) (lf 3195139)) (node (node (lf 4228128799) (lf 918828887084204072) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 9150593979034708475980) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 999900284157935664) (lf 1843297) (lf 1843297)) (lf 3277119))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 100059450884148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 882802288551657480) (lf 1695823) (lf 1695823)) (lf 130857051963562)) (node (node (lf 647199) (lf 12885426228) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 963870381587251254) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 828747003763834900) (lf 52232775720983) (lf 52232775720983)) (lf 8523817079)) (node (node (lf 10256777044239291965446) (lf 1116978477548240924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 918839882200711232) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 8191327234213792120864) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326221)) (node (node (lf 14966579351) (lf 136347495333928) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 9371972927815693402198) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 909834889216999492) (lf 123709958062240) (lf 123709958062240)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 85765396856839) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 954868679756480564) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 972886377069330440) (lf 16040845519) (lf 16040845519)) (lf 13503521126143398363182)) (node (node (lf 1695919) (lf 14227767354) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 8855392018564662329398) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 999900282278887444) (lf 135804653068487) (lf 135804653068487)) (lf 17114783927)) (node (node (lf 120407194837147) (lf 819740898920677404) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117023) (lf 9371909865326282195008) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034775) (lf 999900283352629284) (lf 53332690034775) (lf 53332690034775)) (lf 3162395)) (node (node (lf 864779649745649808) (lf 125351037042728) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127008023109831) (lf 134702523580428) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603336999258325028) (lf 7969903274725300846660) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359063))) (node (node (node (lf 9740205138888510980100) (lf 126450682724363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 963882476215304244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (lf 140203773452495)) (node (node (lf 96767761850508) (lf 14227767368) (lf 96767761850508) (lf 96767761850508)) (node (lf 101717107859607) (lf 1116998268757737530) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 6494001593950499291158) (lf 66526426882121) (lf 66526426882121)) (lf 16376496348)) (node (node (lf 88521223397517) (lf 1008892084880998428) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 1117010363385823304) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025162911) (lf 1071957877524906022) (lf 123710025162911) (lf 123710025162911)) (lf 3408169)) (node (node (lf 15235080355) (lf 1117019159478976552) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039095364) (lf 1103503967650562116) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 15504007335) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 918828887084433452) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495239061920104460) (lf 101166075904008) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16644882660)) (node (node (lf 95118293049477) (lf 14630469672) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1080987063388209204) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 7969786150348663422988) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007267)) (node (node (lf 117108525670547) (lf 123159932829786) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341787) (lf 1144031961552699450) (lf 4228341787) (lf 4228341787)) (node (lf 1558297154224275482) (lf 828753601639006240) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3482023)) (node (node (lf 6375596059) (lf 1080958476085461032) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 9372062994310682837068) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 882802289357127728) (lf 53332287299617) (lf 53332287299617)) (lf 3178821))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 105557411708980) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 104465953177608) (lf 7449747535) (lf 7449747535)) (lf 1941677)) (node (node (lf 1187975) (lf 14362001460) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 864791188845625398) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 828750302298767380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8523800679)) (node (node (lf 118209782210711) (lf 819740897712701468) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956087) (lf 1080969471201968192) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 7305658340891777351716) (lf 15101305051) (lf 15101305051)) (lf 3260687)) (node (node (lf 53328528793629) (lf 116553870164008) (lf 53328528793629) (lf 53328528793629)) (node (lf 954875284410613892) (lf 9371972930014716657754) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504023779) (lf 108863999836230) (lf 15504023779) (lf 15504023779)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 85771235573788) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1080969471201902644) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 999917870841004040) (lf 62127843418185) (lf 62127843418185)) (lf 16175194343)) (node (node (lf 2214731789) (lf 15301640250) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 8855419040162426601526) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 882786896194338836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9372063017957162926262)) (node (node (lf 981871590655615114) (lf 918820090991296540) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1144019871287656622) (lf 9150593972437638709312) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364451415) (lf 8191327236412815376420) (lf 69825364451415) (lf 69825364451415)) (lf 3293467)) (node (node (lf 1008911880453079184) (lf 1117004865827602472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035945575865442438) (lf 134702523777060) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676933) (lf 7969903275824812474438) (lf 15906676933) (lf 15906676933)) (lf 3342681))) (node (node (node (lf 221195) (lf 1144019866924613643) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1117004865827602484) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 8781316788803793485836) (lf 14698586323) (lf 14698586323)) (lf 62129856716849)) (node (node (lf 1812127763) (lf 16107044936) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 119852807815226) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 972878684648833046) (lf 66526963769417) (lf 66526963769417)) (lf 1720444884563640382)) (node (node (lf 88521223348365) (lf 8265060165114212745244) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 1144034160575987784) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612375) (lf 891803991053746214) (lf 140202699612375) (lf 140202699612375)) (lf 3309867)) (node (node (lf 1351717) (lf 864785690750517292) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 738667307118723080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577781959) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 9150503889449974857772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 972867685371379720) (lf 121509793849485) (lf 121509793849485)) (lf 16040878283)) (node (node (lf 7526974222789667537028) (lf 11543199788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 1117019159478976564) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307415701) (lf 972878683977744396) (lf 119311307415701) (lf 119311307415701)) (lf 2023603)) (node (node (lf 116558702747794) (lf 136354475212896) (lf 116558702747794) (lf 116558702747794)) (node (lf 483373) (lf 1117012562409111610) (lf 483373) (lf 483373)) (node (lf 122610379350171) (lf 972878685319921696) (lf 122610379350171) (lf 122610379350171)) (lf 3211529)) (node (node (lf 10805829787) (lf 4832264232) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 9371954912317672259668) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401054597152) (lf 8191327243009885143088) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211591))) (node (node (node (lf 872488965) (lf 425991) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 123151745237044) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 118759604551688) (lf 6375989319) (lf 6375989319)) (lf 15906676941)) (node (node (lf 1302667) (lf 15435874356) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 8043645207327418089526) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653084887) (lf 7231862348601457147924) (lf 135804653084887) (lf 135804653084887)) (lf 7986798647)) (node (node (lf 963870386419851398) (lf 918820090991247388) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823216705567) (lf 8043699256020504772672) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 7969759141945038684196) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 10625756967207516225552) (lf 131948912001064) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026937276964839556) (lf 9150621011627589025888) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892579) (lf 1071967774337515594) (lf 1892579) (lf 1892579)) (lf 3244369))) (node (node (node (lf 319495) (lf 100059182333963) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 116553870278708) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 6051198665889813790732) (lf 62127843385361) (lf 62127843385361)) (lf 140203907735783)) (node (node (lf 3288473609) (lf 17046683706) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 9150620988537844842550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 972858889278717972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 206716307161176)) (node (node (lf 18143888236565) (lf 1080949679992553500) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019320927797406) (lf 981896874993221704) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105784551419033653416149022) (lf 7969786164642314584102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277089)) (node (node (lf 2885984291) (lf 1026937269984591912) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 134703329247300) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 999917870841004112) (lf 1892455) (lf 1892455)) (lf 3162463))) (node (node (node (lf 1269899) (lf 10469572636) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1080980466318344244) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 828747003226963980) (lf 14430134467) (lf 14430134467)) (lf 202317723467824)) (node (node (lf 12013707411) (lf 123158993305676) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 139646433034298) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 6125039693076896153626) (lf 136903762043093) (lf 136903762043093)) (lf 140203773386943)) (node (node (lf 720662262378037388) (lf 9150539909450900865052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 1144040757645852744) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579599) (lf 828759099868315690) (lf 140202699579599) (lf 140202699579599)) (lf 3244337)) (node (node (lf 55528894341157) (lf 1026915279751774252) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 909804095508938760) (lf 13893214411) (lf 13893214411)) (lf 127008828350631) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 864785690750566444) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 101165002031112) (lf 1679437) (lf 1679437)) (lf 16175128805)) (node (node (lf 80999653353768227677749252) (lf 136349911810076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1144031961552699444) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 7969714092754625363980) (lf 1744981) (lf 1744981)) (lf 974947)) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1144026463994478650) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570708) (lf 828753601236353050) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1148553160883421374)) (node (node (lf 1302559) (lf 94561490010152) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 9371900864724097204300) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 855785096081817648) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 8265123224305089069100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464460) (lf 972868784883023880) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 130857723248810)) (node (node (lf 385041) (lf 131952938975276) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 864791188308705334) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834291348) (lf 7231799298206673846292) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007269)) (node (node (lf 10256632915856606773254) (lf 85765396955164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434221) (lf 1144039658134208570) (lf 434221) (lf 434221)) (node (lf 122610245066907) (lf 7969876233336327274528) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 12819095707) (lf 123151745187880) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 9150566962934502342742) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958095064) (lf 999903583229689918) (lf 123709958095064) (lf 123709958095064)) (lf 3424585))) (node (node (node (lf 2483134469) (lf 475147) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 139646432919604) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 107757508788232) (lf 16040714443) (lf 16040714443)) (lf 62129856897071)) (node (node (lf 1695879) (lf 12885426234) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1144014369366540342) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 891813891221798932) (lf 122609976631495) (lf 122609976631495)) (lf 16712130743)) (node (node (lf 85231410240267290920763402) (lf 1080949679992504348) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 9150539929242110165056) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 855785095276511268) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 123705863938193) (lf 112155286896680) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 16443179016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 195719848542276) (lf 8191327250706466537534) (lf 195719848542276) (lf 195719848542276)) (lf 3424597))) (node (node (node (lf 40134925950981) (lf 9328607284) (lf 40134925950981) (lf 40134925950981)) (node (lf 1062946280693907620) (lf 136347495497780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461164236816) (lf 7010429357724455305228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16040911023)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 963875879145439290) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 6272631657866327261206) (lf 66526426882133) (lf 66526426882133)) (lf 2007277)) (node (node (lf 2214830093) (lf 7822284264148849655836) (lf 2214830093) (lf 2214830093)) (node (lf 106115691389105) (lf 1144030862041055304) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 101166210482214) (lf 140202833862875) (lf 140202833862875)) (lf 3260711)) (node (node (lf 15235063971) (lf 1144034160575987752) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1103490773510832196) (lf 44535120437257) (lf 44535120437257)) (lf 13208400242012120989734) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 1008900880973905964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 792716001010696200) (lf 44535388872717) (lf 44535388872717)) (lf 136355549855972)) (node (node (lf 95118293082253) (lf 475176) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1144034160575987764) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 828753600296828940) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 811059)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513974) (lf 1117009263874179130) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 999900282681540634) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 6375612447) (lf 954857684640038952) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1071957878195994672) (lf 53332690018385) (lf 53332690018385)) (lf 3309887))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 963870381587218484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 891809487940616200) (lf 5436465227) (lf 5436465227)) (lf 1974509)) (node (node (lf 647215) (lf 589876) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 981884780365168694) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 7969687075554907602964) (lf 48934106488855) (lf 48934106488855)) (lf 8121147495)) (node (node (lf 84023517546408279781031942) (lf 774704901304713244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 954868679756546112) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253801626) (lf 6272640672762163413028) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162383)) (node (node (lf 14966841503) (lf 139646432870440) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 8412724223781565628506) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709823844512) (lf 107764488208452) (lf 123709823844512) (lf 123709823844512)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 85765396856843) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 963875879145439284) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 111056043720712) (lf 44535523156041) (lf 44535523156041)) (lf 13503584177088541343790)) (node (node (lf 7600842271574581133446) (lf 14362001466) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 100067571941522) (lf 9150539923744552026166) (lf 100067571941522) (lf 100067571941522)) (node (lf 122609976533143) (lf 1071957876316946452) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975)) (node (node (lf 120407060603027) (lf 8264961085922410414108) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 8855419045659984740416) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 891802891542118436) (lf 69825498701915) (lf 69825498701915)) (lf 3195163)) (node (node (lf 1008894837821505680) (lf 136347495497768) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 963883583311200390) (lf 134702523645972) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 195719848296484) (lf 972885277557784644) (lf 195719848296484) (lf 195719848296484)) (lf 3178841))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 981896874993221684) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 666609716033650700) (lf 6107619411) (lf 6107619411)) (lf 140203773452463)) (node (node (lf 1204243) (lf 14362001480) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1144019866924613690) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 828753600967917590) (lf 53332287332425) (lf 53332287332425)) (lf 2089087)) (node (node (lf 121506840682651) (lf 1080949679992668188) (lf 121506840682651) (lf 121506840682651)) (node (lf 869299194036617376) (lf 1144031961552699464) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862863) (lf 7305793449980110340134) (lf 140202833862863) (lf 140202833862863)) (lf 3162411)) (node (node (lf 12013887651) (lf 1144050653250650152) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 666609712007053320) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16577847527) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 1116987273641525292) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920055308) (lf 855774093314916360) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16644964582)) (node (node (lf 112710479093893) (lf 15301640232) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 1117015860944044084) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785989) (lf 882806691430170636) (lf 121510330785989) (lf 121510330785989)) (lf 2007251)) (node (node (lf 117108525670533) (lf 139652607492186) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1008926169741606970) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 828759099197227040) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3514795)) (node (node (lf 4228112407) (lf 1116987273641295912) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8265105231896812109908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 7969876242132420296752) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 4832313396) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 107764488110088) (lf 5302214727) (lf 5302214727)) (lf 16175177957)) (node (node (lf 1302673) (lf 14630469684) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 7527136373262611120182) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748167) (lf 720657309608706068) (lf 119311441748167) (lf 119311441748167)) (lf 8523800663)) (node (node (lf 819742003734659206) (lf 85765799706652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 1116998268757803072) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853205) (lf 747687703466000420) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 53328528777233) (lf 119852807700520) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026932878448541828) (lf 9150666044325327929434) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 972886383511928902) (lf 1876195) (lf 1876195)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 3489988615) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1116998268757737524) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 5534689831825006821388) (lf 62128917192781) (lf 62128917192781)) (lf 17114734831)) (node (node (lf 3288473613) (lf 15435874362) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 8855446061760190873654) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191327264458147414166) (lf 7969876226739257507860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2039929)) (node (node (lf 981870491076804746) (lf 954848888547131420) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019871287656606) (lf 9371954901322555981888) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364418639) (lf 828755801064947750) (lf 69825364418639) (lf 69825364418639)) (lf 3178785)) (node (node (lf 1008911880453062800) (lf 1144026463994478632) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 1103500666968145956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 972886377069412422) (lf 15906676901) (lf 15906676901)) (lf 3359067))) (node (node (node (lf 352267) (lf 123151745351691) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1144026463994478644) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7969669056758351577100) (lf 14295916739) (lf 14295916739)) (lf 202317723713616)) (node (node (lf 5570224147) (lf 16643981384) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 123151745351738) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 999900282413105174) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1720444884563509310)) (node (node (lf 121506840682645) (lf 8855355975473992138780) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115221553312) (lf 1117015860944044104) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245099679) (lf 7969885243834116915238) (lf 122610245099679) (lf 122610245099679)) (lf 3326251)) (node (node (lf 29140078370853) (lf 94562832252972) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175202411205714526218) (lf 747674506507681800) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16577781927) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 101166210138120) (lf 130305886871693) (lf 130305886871693)) (lf 16040878251)) (node (node (lf 7527046280383705464964) (lf 11543314476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 1144040757645852724) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330671253) (lf 7969849200743446724620) (lf 121510330671253) (lf 121510330671253)) (lf 1859795)) (node (node (lf 116558232961156) (lf 139653010145376) (lf 116558232961156) (lf 116558232961156)) (node (lf 483357) (lf 1144034160575987770) (lf 483357) (lf 483357)) (node (lf 121510733439179) (lf 999900283084193824) (lf 121510733439179) (lf 121510733439179)) (lf 3227913)) (node (node (lf 10805829783) (lf 112155286732840) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212121) (lf 882809992917844030) (lf 123710025212121) (lf 123710025212121)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 1105972) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 125351036928052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 122058139484168) (lf 7449731143) (lf 7449731143)) (lf 15906676909)) (node (node (lf 1433739) (lf 16107044916) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 9150449851752004452406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110881943) (lf 828753600833699860) (lf 122610110881943) (lf 122610110881943)) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 954848888547082268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216672799) (lf 9150503900445091135552) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 828759099465662500) (lf 15101305037) (lf 15101305037)) (lf 3227925)) (node (node (lf 106113677910173) (lf 136347495383080) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 118759604551760) (lf 15504007331) (lf 15504007331)) (lf 3260753))) (node (node (node (lf 581639) (lf 126453166161960) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 117653516124212) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 6124985642184786214924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203907735759)) (node (node (lf 5435957257) (lf 12885491776) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 9372062982216054931510) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 999880487445594132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25233924184)) (node (node (lf 18143888236557) (lf 1116978477548388380) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1117004865827602504) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 855785095410728998) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309861)) (node (node (lf 2886000675) (lf 1117009263874179112) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 134703463465030) (lf 48933703852103) (lf 48933703852103)) (lf 65428391780423) (lf 3277151))) (node (node (node (lf 1400971) (lf 112160655638556) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1117009263874179124) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 7969687071156861091852) (lf 14430134419) (lf 14430134419)) (lf 16175194349)) (node (node (lf 14161191059) (lf 131955086458956) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 954875276826345530) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 828750302701420570) (lf 136904298930391) (lf 136904298930391)) (lf 140204243271902)) (node (node (lf 990879889489084564) (lf 9371900838335818137628) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 1117024657037197384) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579551) (lf 7969786166841337839658) (lf 140202699579551) (lf 140202699579551)) (lf 3309873)) (node (node (lf 55528894275589) (lf 1116987273641361452) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698520779) (lf 76971182751752) (lf 14698520779) (lf 14698520779)) (lf 135805726941383) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 94562832302124) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 882786895388639240) (lf 44535388921925) (lf 44535388921925)) (lf 16711999717)) (node (node (lf 81000833945388945089052676) (lf 139648446742556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1008926169741606964) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 6125057699778824273932) (lf 48933972369429) (lf 48933972369429)) (lf 974931)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 981901273039798330) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006221012) (lf 828759098794573850) (lf 136354006221012) (lf 136354006221012)) (lf 3162371)) (node (node (lf 2214846491) (lf 94561892663336) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150566957436944203852) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918370892693662) (lf 101166881570864) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 8855419034664868462636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 93463857414152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130857723052202)) (node (node (lf 253963) (lf 12214255668) (lf 253963) (lf 253963)) (node (lf 91882494649641645491159056) (lf 100060390441014) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1761367) (lf 6051225691885624573972) (lf 1761367) (lf 1761367)) (lf 2007253)) (node (node (lf 10256777031044682629126) (lf 85765799608348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 434205) (lf 1144046255204073530) (lf 434205) (lf 434205)) (node (lf 122610245001371) (lf 8191237162221244547104) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 14966579355) (lf 125351036878888) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 8412724221582542372950) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 1071961177267748926) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457353))) (node (node (node (lf 4630618117) (lf 1138746) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 105557948629044) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 972885277557686280) (lf 14966972615) (lf 14966972615)) (lf 69826438291535)) (node (node (lf 1433759) (lf 589882) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9371864823832450269238) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 101165002522644) (lf 122609976631447) (lf 122609976631447)) (lf 17114783975)) (node (node (lf 85232590831888008332066826) (lf 1116978477548339228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117047) (lf 9371900858127027437632) (lf 140200686117047) (lf 140200686117047)) (node (lf 8265136760400524181660) (lf 101166076264484) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3293463)) (node (node (lf 123708011454621) (lf 116553870278696) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 134704670638088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542244) (lf 891820483728162884) (lf 195719848542244) (lf 195719848542244)) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 112155286732811) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062946280693907596) (lf 139646433034292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 17114718415)) (node (node (lf 11879456909) (lf 139650862661696) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 981890277923356730) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 6493992586751244533782) (lf 53332287348809) (lf 53332287348809)) (lf 2007261)) (node (node (lf 1946329101) (lf 918820090991411228) (lf 1946329101) (lf 1946329101)) (node (lf 106115691389089) (lf 981902372551442504) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025162959) (lf 972878685722574886) (lf 123710025162959) (lf 123710025162959)) (lf 3309863)) (node (node (lf 11476983971) (lf 1026943867054456872) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 1103492972534120516) (lf 48933166948361) (lf 48933166948361)) (lf 16040911075) (lf 3490145)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 1026915279751823404) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920104516) (lf 720660604922314760) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 136355549855972)) (node (node (lf 112710479126669) (lf 12885426216) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 1026943867054456884) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 7969741114352389636108) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1666396739890462770)) (node (node (lf 10182836931262867980292) (lf 136353804124246) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261814) (lf 1144030862041055290) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 999883785980477466) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 2080595991) (lf 1008900880973791272) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9150666036628746534988) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 7231979457584931782704) (lf 53332690018337) (lf 53332690018337)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 1008906378532012084) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 96762392346632) (lf 5436465223) (lf 5436465223)) (lf 1941733)) (node (node (lf 81605370723245044590002182) (lf 13690830900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1080963973643714614) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 6051252713483388846100) (lf 52232641372183) (lf 52232641372183)) (lf 8121147479)) (node (node (lf 100615985488019) (lf 774704901707366428) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956091) (lf 981890277923422272) (lf 69823350956091) (lf 69823350956091)) (node (lf 990912328639266970) (lf 828753601907441700) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 4832313384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 9150593986731289870426) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 972885284000301124) (lf 6913040483) (lf 6913040483)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 85771235524636) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 981890277923356724) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 118753162035208) (lf 62128917192783) (lf 62128917192783)) (lf 110621361578709332299202606)) (node (node (lf 1187857) (lf 14630469690) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 9371900852629469298742) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068439) (lf 7305793440084505690132) (lf 135804653068439) (lf 135804653068439)) (lf 16577781943)) (node (node (lf 711654513434574986) (lf 864776894657544220) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200551833759) (lf 9150566950839874437184) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 7969885242734605287460) (lf 69825498701911) (lf 69825498701911)) (lf 3244315)) (node (node (lf 1008911880453079196) (lf 954875276826345512) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 134702523695130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789637) (lf 999906875724660804) (lf 15369789637) (lf 15369789637)) (lf 3227993))) (node (node (node (lf 9740205152083120300038) (lf 100064886734902) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719403) (lf 1008918473160097844) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 7969660049559096819724) (lf 5839151123) (lf 5839151123)) (lf 9372026984762097385646)) (node (node (lf 1543675923) (lf 15033172040) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 116553870278714) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 7305658333195195957270) (lf 66526963769429) (lf 66526963769429)) (lf 69826438225983)) (node (node (lf 86322065875085) (lf 1116978477548503068) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272048) (lf 1008926169741606984) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202833862815) (lf 882796791798988838) (lf 140202833862815) (lf 140202833862815)) (lf 3195179)) (node (node (lf 15235113123) (lf 819749693805723692) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 693631310173929480) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16040911047) (lf 3424613)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 7822338316140471222316) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 891802890870751240) (lf 121509793849541) (lf 121509793849541)) (lf 16644964580)) (node (node (lf 112711552966797) (lf 16643981352) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1144037459110920244) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 909828289194442764) (lf 117112149942421) (lf 117112149942421)) (lf 2023651)) (node (node (lf 85771907383428) (lf 125359358771296) (lf 85771907383428) (lf 85771907383428)) (node (lf 532539) (lf 1026940568519524410) (lf 532539) (lf 532539)) (node (lf 1558295504352788506) (lf 855785095008075808) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3383707)) (node (node (lf 6375596055) (lf 100059182432296) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8265123246295321624660) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 972874282441506864) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508196) (lf 112155286782004) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 108863999754248) (lf 6375989323) (lf 6375989323)) (lf 16175177933)) (node (node (lf 1433745) (lf 15033172020) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 7822284278442500816950) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 7969714097152671875092) (lf 119311441748119) (lf 119311441748119)) (lf 8523800631)) (node (node (lf 963857191810515078) (lf 864776894657495068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148527) (lf 1144019866924679232) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 7969741127546529169444) (lf 14832853197) (lf 14832853197)) (lf 3326223)) (node (node (lf 10625612834976808796176) (lf 123151745237032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276495052932) (lf 9372063002007264231514) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 111063023091786) (lf 15369789635) (lf 15369789635)) (lf 3178833))) (node (node (node (lf 73735) (lf 3489988619) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1144019866924613684) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 5682263784414951669772) (lf 62128917192777) (lf 62128917192777)) (lf 16175194319)) (node (node (lf 5435957261) (lf 16107044922) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 8191237155624174780436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 206716307161176)) (node (node (lf 981871590588432522) (lf 981870486714007580) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287591070) (lf 9371981922920320254016) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364418591) (lf 828759099599880230) (lf 69825364418591) (lf 69825364418591)) (lf 3211553)) (node (node (lf 1335331) (lf 963886874261880872) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 8191327255104513048646) (lf 15369543845) (lf 15369543845)) (lf 3391835))) (node (node (node (lf 614411) (lf 10469408796) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 981901273039798324) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 6051225687487578062860) (lf 14295916691) (lf 14295916691)) (lf 202317723713584)) (node (node (lf 10134659219) (lf 17046683720) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 131948912115770) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987498056) (lf 7969903249436533407766) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140204310388959)) (node (node (lf 121506840682637) (lf 8265096193911231774748) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 1144037459110920264) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 972868784883367974) (lf 140202699612367) (lf 140202699612367)) (lf 3178801)) (node (node (lf 55528357437477) (lf 918828887084269612) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500821782538) (lf 792710503452475400) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 15503777959) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 8265096202707324796972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 882796790993436680) (lf 121509793800333) (lf 121509793800333)) (lf 16040681643)) (node (node (lf 7527046286980976582794) (lf 116559775957036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446953) (lf 1117024657037197364) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 7969876222341210996748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1728691)) (node (node (lf 954848892909928580) (lf 136354743648356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532533) (lf 1026943867054456890) (lf 532533) (lf 532533)) (node (lf 121510733439131) (lf 1071957877122252832) (lf 121510733439131) (lf 121510733439131)) (lf 3260681)) (node (node (lf 12819112095) (lf 116553870114856) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 9372026969911710318676) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 891817192172601406) (lf 123710025212065) (lf 123710025212065)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 1138740) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 126450682773556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 130854232637448) (lf 7449862223) (lf 7449862223)) (lf 15906480301)) (node (node (lf 1695883) (lf 16643981364) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 954863182198407222) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804250415303) (lf 792714903646765076) (lf 135804250415303) (lf 135804250415303)) (lf 17114800375)) (node (node (lf 1269787) (lf 981870486713958428) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 9371864829330008408128) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 7010555471708161441828) (lf 15101304989) (lf 15101304989)) (lf 3162391)) (node (node (lf 123705863954589) (lf 139646432919592) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 9372026976508780085344) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 999917876880851032) (lf 1859779) (lf 1859779)) (lf 3293521))) (node (node (node (lf 1237127) (lf 94567328546860) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 119852807815220) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901283135817486237712) (lf 6272559594774731063308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203907735727)) (node (node (lf 3288604689) (lf 116561118134336) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 105557948629050) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 8191327227616722354196) (lf 1777753) (lf 1777753)) (lf 16712130777)) (node (node (lf 15944730714125) (lf 1144000075715264540) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 1144026463994478664) (lf 4362592305) (lf 4362592305)) (node (lf 105785658228184424395685918) (lf 882806693175001126) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162407)) (node (node (lf 11208532131) (lf 1144030862041055272) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 16443179088) (lf 44535120453641) (lf 44535120453641)) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 1663115) (lf 119857237147676) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1144030862041055284) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 6051252709085342334988) (lf 14698569923) (lf 14698569923)) (lf 16175194289)) (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 981896874993221690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 7969714100451206758426) (lf 136904298930389) (lf 136904298930389)) (lf 140204243271870)) (node (node (lf 990879889489084556) (lf 9150566931048665137180) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570617411) (lf 1144046255204073544) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161194702) (lf 972878685991010346) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391797)) (node (node (lf 88255274378863047984037892) (lf 1144008871808237612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 972854491231649800) (lf 14698537163) (lf 14698537163)) (lf 131407143297191) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 918828887084318764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 738672804676943880) (lf 44535388921869) (lf 44535388921869)) (lf 16712081639)) (node (node (lf 81000834017446539126980612) (lf 11543085096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1080983764853276724) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 6493992581253686394892) (lf 46734814781461) (lf 46734814781461)) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1008922871206674490) (lf 12886417590) (lf 12886417590)) (node (lf 136354476007638) (lf 792718202181648410) (lf 136354476007638) (lf 136354476007638)) (lf 3187075)) (node (node (lf 2214846487) (lf 94562832187432) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9371927886321861476428) (lf 15235326147) (lf 15235326147)) (node (lf 9371950412022486253726) (lf 972878686393663536) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244351))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 8412724198492798189612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097415308) (lf 101166881308680) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 129757540335786)) (node (node (lf 385055) (lf 475188) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 954863182198292534) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 6125012668180596998164) (lf 52232775721031) (lf 52232775721031)) (lf 2023543)) (node (node (lf 10256777044238822162438) (lf 85766739132444) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 368669) (lf 1144050653250650170) (lf 368669) (lf 368669)) (node (lf 999920078253867210) (lf 999887084515360800) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244301)) (node (node (lf 12819095703) (lf 131948911951912) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 9150593984532266614870) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958095008) (lf 891820490707484740) (lf 123709958095008) (lf 123709958095008)) (lf 3490121))) (node (node (node (lf 4630683653) (lf 1138760) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 918839882200645684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 108857020432392) (lf 16040714439) (lf 16040714439)) (lf 13503584177088541540430)) (node (node (lf 1695903) (lf 13690830906) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 8265096208204882935862) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 972878684514615316) (lf 118211661586583) (lf 118211661586583)) (lf 17114783959)) (node (node (lf 85232590957989897410068490) (lf 819740897981153308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 8043744292016778559552) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 972878685588357156) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 123708011454609) (lf 123151745351720) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 1103463281961631756) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 7969885260326791331908) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 125353654517812) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 954875276826345524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 7305577262904345001996) (lf 5839167571) (lf 5839167571)) (lf 17114718383)) (node (node (lf 11879587985) (lf 13690830920) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 1008911876090232890) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 828752501456273430) (lf 66526963769431) (lf 66526963769431)) (lf 1941725)) (node (node (lf 88521223397525) (lf 954848888547246108) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 1008923970718318664) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862871) (lf 999900283486847014) (lf 140202833862871) (lf 140202833862871)) (lf 3326247)) (node (node (lf 12013854883) (lf 1117015860944044072) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 1103500669115629636) (lf 48933703852041) (lf 48933703852041)) (lf 15504007367) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1144008871808286764) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 101165807435784) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16108011748)) (node (node (lf 112711552868493) (lf 14362001448) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1035951066443415604) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 7969759128750899150860) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023669)) (node (node (lf 10182981046450943836164) (lf 139652339056726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16644571321) (lf 1117010363385823290) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275530) (lf 828752502127362080) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 4228112411) (lf 1026915279751708712) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9372026965513663807564) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 855780691592855600) (lf 53332689952801) (lf 53332689952801)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1080963973643681844) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 972874282441244680) (lf 6376005711) (lf 6376005711)) (lf 1941709)) (node (node (lf 1187979) (lf 14227767348) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 1116992771199549494) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151126) (lf 6125039689778361270292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147447)) (node (node (lf 118209782145171) (lf 9150359765465805717532) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356211759) (lf 1008911876090298432) (lf 35738356211759) (lf 35738356211759)) (node (lf 999919527894007962) (lf 7010510435711887654948) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 1318945) (lf 112155286781992) (lf 1318945) (lf 1318945)) (node (lf 1026937276964839618) (lf 9371954915616207143002) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913024035) (lf 909835988728627270) (lf 6913024035) (lf 6913024035)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 85765799510027) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1008911876090232884) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 122052099571720) (lf 53331750395977) (lf 53331750395977)) (lf 13503584176538181550126)) (node (node (lf 1140957193) (lf 15033172026) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 9371909859828724056118) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804116066455) (lf 7453367392674450538516) (lf 135804116066455) (lf 135804116066455)) (lf 16577650871)) (node (node (lf 8043492070650799079562) (lf 85766739279900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 9371927879724791709760) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001951) (lf 972867685371740196) (lf 53332690001951) (lf 53332690001951)) (lf 3277083)) (node (node (lf 8265006124671624773776) (lf 1026932871938015272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035945575395639430) (lf 134702523744288) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369789605) (lf 8191327254005001420868) (lf 15369789605) (lf 15369789605)) (lf 3277145))) (node (node (node (lf 106507) (lf 126450682773515) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1080976068271767604) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 8191020978444014092300) (lf 14430150867) (lf 14430150867)) (lf 1974385)) (node (node (lf 1812111379) (lf 15301640264) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 117653516124218) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 7969741119849947774998) (lf 66526426865737) (lf 66526426865737)) (lf 1720444884563640414)) (node (node (lf 121506572230797) (lf 7822338307344378200092) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272032) (lf 1080983764853276744) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610245099727) (lf 7969876236634862157862) (lf 122610245099727) (lf 122610245099727)) (lf 3244331)) (node (node (lf 8338730055520019054755) (lf 94561892728876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 720652908340805640) (lf 1663051) (lf 1663051)) (lf 16040911015) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 8043699245025388494892) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 90165322481672) (lf 112713566560397) (lf 112713566560397)) (lf 16040960203)) (node (node (lf 6346382602072256233604) (lf 11543150636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622121) (lf 1117018059967332404) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237829) (lf 101164465651724) (lf 121510599237829) (lf 121510599237829)) (lf 2023635)) (node (node (lf 954848892909928580) (lf 131956428636256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483381) (lf 1080983764853276730) (lf 483381) (lf 483381)) (node (lf 122610379350219) (lf 101165807829024) (lf 122610379350219) (lf 122610379350219)) (lf 3178761)) (node (node (lf 6375858207) (lf 3892740136) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 999895880608383024) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162439))) (node (node (node (lf 1089541) (lf 9060024331) (lf 1089541) (lf 1089541)) (node (lf 1333088032240467976) (lf 116553870164020) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 12348686344) (lf 7449731147) (lf 7449731147)) (lf 16175177901)) (node (node (lf 1695889) (lf 15301640244) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 7896071254737473241142) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110881991) (lf 8191075026037589147668) (lf 122610110881991) (lf 122610110881991)) (lf 7986798679)) (node (node (lf 963870385950048390) (lf 85766739230748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705591) (lf 7822338327135587500096) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 7010528450110397169700) (lf 14832853149) (lf 14832853149)) (lf 3178773)) (node (node (lf 10625756950164884652048) (lf 125351036928040) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 9371972933313251541088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 972888582535184458) (lf 15369789603) (lf 15369789603)) (lf 3211601))) (node (node (node (lf 188423) (lf 9328558120) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 112155286896692) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 5903624713299868942348) (lf 53331750363153) (lf 53331750363153)) (lf 16175194287)) (node (node (lf 2214731785) (lf 16643981370) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161703) (lf 9371954895824997842998) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 909808493958610964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25233924214)) (node (node (lf 1286173) (lf 1008892084880883740) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 9372062987713613070400) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658228184424664186958) (lf 7305703377987562766374) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3244321)) (node (node (lf 2617548835) (lf 1008922871206674472) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1103500667773452336) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 8191327257303536304202) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987))) (node (node (node (lf 1155211) (lf 10469457948) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1008922871206674484) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 6125012663782550487052) (lf 14698602707) (lf 14698602707)) (lf 1657386792661942320)) (node (node (lf 10403094675) (lf 117661435084876) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 136347495497786) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 6051252716781923729434) (lf 123709622509781) (lf 123709622509781)) (lf 140204310388927)) (node (node (lf 121506572181645) (lf 8855392004271011168284) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1117018059967332424) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 999890383050244134) (lf 140202699612319) (lf 140202699612319)) (lf 3211569)) (node (node (lf 55528894308389) (lf 1008900880973856812) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175256455500754599946) (lf 882782497342062600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 131407143526599) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8855392013067104190508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 891803990382395400) (lf 130305886822541) (lf 130305886822541)) (lf 15235375275)) (node (node (lf 7527046286980775231620) (lf 123156845821996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 1144046255204073524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 7969885229540465754124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1108019663920054450)) (node (node (lf 116558702747780) (lf 136354877866086) (lf 116558702747780) (lf 116558702747780)) (node (lf 532525) (lf 1117015860944044090) (lf 532525) (lf 532525)) (node (lf 121510733373595) (lf 7969849211738563002400) (lf 121510733373595) (lf 121510733373595)) (lf 3293449)) (node (node (lf 14966595743) (lf 117653515960360) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 9372062998708729348180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 104465953325118) (lf 123710025179297) (lf 123710025179297)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 475143) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702001000833034) (lf 131948912001076) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893198023) (lf 891820483057057800) (lf 13893198023) (lf 13893198023)) (lf 1957999)) (node (node (lf 1302663) (lf 17046683700) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 1008906378532159542) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441649815) (lf 855785094202769428) (lf 119311441649815) (lf 119311441649815)) (lf 16712130791)) (node (node (lf 50031738724379) (lf 1008892084880834588) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 8265096213702441074752) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832804045) (lf 7305703376888051138596) (lf 14832804045) (lf 14832804045)) (lf 3211543)) (node (node (lf 123708011454623) (lf 954868679756480552) (lf 123708011454623) (lf 123708011454623)) (node (lf 98530627489893313900199942) (lf 9372063005305799114848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 1071975470918910040) (lf 1859747) (lf 1859747)) (lf 3342673))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 123151745351732) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298487312) (lf 6493920523659648335884) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114718439)) (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 918839882200645690) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 828747003898052630) (lf 53332287348821) (lf 53332287348821)) (lf 16711884985)) (node (node (lf 18143888187405) (lf 864776895194464284) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1008922871206674504) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658223678075989245982) (lf 891813892429758502) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211559)) (node (node (lf 11476967587) (lf 1008923970718318632) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 134704671424600) (lf 48933166964745) (lf 48933166964745)) (lf 13208400242012121219110) (lf 3342687))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 981902372551442484) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 6125039685380314759180) (lf 14698569875) (lf 14698569875)) (lf 16175177905)) (node (node (lf 12013723795) (lf 123159530176596) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1008918473160097850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570708) (lf 6272631660065350516762) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 140204243140798)) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 1144050653250650184) (lf 6644359235) (lf 6644359235)) (node (lf 8265145767599913156766) (lf 882798990822244394) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473717)) (node (node (lf 125905692565667) (lf 819749694074175532) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 693635708220506120) (lf 14698504387) (lf 14698504387)) (lf 135805189808295) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p28032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c380478b8fba1e2a3d7c78d0f5d1d2641387489deb05840db4edf80be3c823b6c19b01951cc63b68240815b1cc4056474d80b21d323aec75d010d1d061438ede8e5f015405680550e5e205c3a08ef502453c8e338845c9e4317bc1124f1f80e63ac278ec7970e2d1c3e02a80750e1e3bf2761cec303713c6e1bd83f6843b08740564e6784ea399a78cc7990f5720a43d54f1780f60a04065472b80aa02b439588270e2e01ac0028eec9e2b0ac40654e97815a3a5c092479b815a1cac3978827102e1c5c3cd8069000e0efa789c4f707613c4602f828301953c3e1f1845a9e1b01b475981b89e0f063c0388f069e1716242304f0985aa1d92783c0f105aa3ac2782c0b705793c0e16883589e0300e40434efd885601541bd8efc9dff015477ec3dd07813be677c80ac9df71ed422e4e6d9cda02b277cc72f0e3601aa39ac73501593bde02a81249deb0b441114e018b1e3802779c71b0f711c2e02a870a9de31cac0564eef8c060812776c20d04353bae02a822f007a019a774c71b0ef13b9e06b823104de1d92772c31516353b8e1af82a49d3b163c2304e95830602cc06286ed0c9a0cfc3378e7986b60af23b2c0551d2a1f743b282190022001473c4e9580aa1c7c3a28e9c843b3a5410e478990021e22766c24905691d36078818d00e60c4c16a81431d9a3a643a647718fba1dc23a8c18f00e21d423c9c8170f253b860ef82648f431e343d04edf8cfa0af276ec1711c391d4619e81430f161f743a8475d8eba02b276dc04b04b23b660ef82028e5b1cb40564e01815a1184700872a9daf00ec02a80d702b201a439c810c9dab3acc0da4e8b83ba3a2a769c6d306153b4602a80cf010601a4767c71b0e4d3b36078812284770c4c11d4ecb94ca0c5c57c4ec98a922eda406c05f10193b1e14283549d8b11a42454ec39d321d5a760c7bf0f1a1ca275fc54b1cad3aa603b80e504b63aa2386c70d0f7d3af614182228e271c4c3e3480d8506203275dc6a90dad3ae641887d590561f522cac5951d6f389c36c481d903e2072399c73301591f0641587c09d0707141b84e4d83460d62416c82f105a393239cc73910521c62496c317125939a602e81a71cd11db60568e830ed91dae413876a93fb0c5c4fe4eb583b6177410f4761902e1d82759c7570e37205c38d4ead80b208c47564eb180ae02b474b812a9d5f031c1ac4ead8076019a392c8290e493aae73182a09cdf1a3473787e89d53012c04b4e9f80e601640ed8e9f047a1d7c753c8290ed93a5674a87609d4b07141b94e9180b23a7a3aec72b104e1c8a387c7a10e1b02b438787348e0f1d743b287070e1a1c5c3cf8e909d471cbc056470b815a1cac39787070e161c5c3cd8e919d2201aa750c8170f353a7e0ed821a9d3b019c001812285470a8c056477781060a7c39288290eed3a6e74b80ac9d273a4c0564e99902e1d0274bc7411d2b205c3974e938e62385409142a38e660a8c3bdc70d0ef53a4600383c08e7b209c39e4e8f80ae00f406b8e8d80ce39860568e610e2d3a2e147805f05c6088a3a7c8010e9d39d673a875c9d1306340914e87904e1d723a5c8290e951e5e41387969d0b02b43a58e8390521cb2740c36706a939fe3a981b69cfb037473e4e6d9cda1cca73ec1b5015a39843a9415180f2054273dc0f502651d0e3a188010ec539e609180671cef1cf473ac8270e2d39ce3aa8e7190521ce2737c82f102539b610c8e6b8e1a1d92734c2e5026508363b280ad0e1a1cca102c205003e08320aac07902a9399e0ed821882ab03f40aa4e65853e398e05687751cc3209c3954e5f80be0a3c406c1dd04451c46388880c9cbb1aa438a86f09cb7008401982029bd301e40aa43538d5237a21a8c353018a0d4272cc6590df9395e27884551c51395635284f90dc1394e0f381e90d3d38ce2a18e328e271c4c41147158e2a20b2728c08d084d393e35586d49c9b1aa43794e4b90361df6415877c8e2b1c5440c86d89c931b0c35083050dc1391e35486d89c8b077c02582068f0720bc3c14e438b261f0441587e09c83085416c47c3903e1f0a71fc6bd0df91f4e3e9882f103138f60e285aa9c7714f40be48158d1a1f5c40f88148f9320bc3e44e3986e238de15982ab019538d633d86e89c670704046817c9c631a446fb4e2f8516091a716c62f0a6a0fec2104e2b8dde19cc416882f100d38a636a85931c4f207440f87e29c4b1384711c4670915388600e80310761387e26584c3020d37f61c48dfc9c3b03d408a4e1b8bce1a7a70cc4450352132c2bf4e0f9c0e383c26b4e178f3a385640087429c270f34708c5e70be21a7a707c19f1c0e1b1c2c140c3817a030c01a41e183c2078c34f44d38d96134c030843f07993836030843f0795382e22480ca9c1314ec2114e07833e15fa702c42b08bd165e2a585968fb3209c3ec41d381ea045a0e6c1d301660732701c0e706d20af2700c8270f6937fe143866c9bfb01f421f840089b3136434b84d28b0301841c083cc8afb1604063857c9bf718f46fcc6931bef150c3744df583ca091a6f9c6d70b8a37c640d87eb90561faa6f7c6930c7a37b629d86e89bd71aa4300863f1bd31b5c37888191bcf20bc4164de5820a053a6f1c4f10db511d62398475006937860f282890455377e2a48ddd88d6143a6edc4e5089e376a5c4c45108aa2e226edc3bd07d1) (q (ReplayFast.packedGroup 6 0x1aa42d983fb0a4e400431050038d9e136a800c63f0a8e1bba7ffc46f093d3ff62d986209ff707141b74ff98a6a0fec2934ff78fc2164a289c54b0a253fd614583549fe7206c36c4ff1822612827f7c5b70b6a00d27f6c4ed09160e542134f1588e2149a154c2a91e293fae32e80ca8387070c0de80ca9fd3185c374486f855e0dc2434c869062e21ba7f3c2af0d013f9603a806f0823114c2084e4d85163932381c6c70e053f8e02c879f1d4239ac751800d04353f8600e82029fbf14d42964fdd87020f2a3aac1b50eaa020a7edc04d01313f6639287989faf0f0478e806a9fab11140cc84c31bca148c0e1857e9fa71cf43914fd18d4608227e7c5b90c413f36138835f0e661e2c19e4fcb81a61024022875c9f9314f40c04fc7807e0f641e08fc59e3a01a27e1c0fd1e593f062b784770a4d3efe0d080fd02993ef631e84249bcb148c6f24fbb8d8e1bf27dcc1a102653b561af81891da93ede0c982d502453ed623b85310ac2149a7b1c38109963d8a7b5c62d1ed53ece0a68151020a149a736c07100b209ec0c78e6c9e5f16fc79745fb806203e407d83d30bef17dc2fd869e9f6314fc7d7c6a50dd13eb62a086e89f571b2437d4fa98ace168a176c2e105da3e9e1c6838b0d3d3e963d083be8e6301cc13b83130e613e8e77b83b09f4311bc24e4f9f8cb61bea7cec28501ce0d9c15a4e7583ae3bac73a82189f370c8c0864db9888a0f4a6d7c431085a36e46d785ed07993e6621787e69f2f01740d380ca9f2b1b1c2b386fe9f2700e41f1840b00d23e4676780849f1f1c843df84609f1b06a40994f8b8c5e189a7c4c6650df53e1e1b1834e9cff1cf473f4f85834e0a141b182e5069d3e0e32986249e8b09d40ed807300b23a8c3b08f449f030a1c33e82b88edb01743b64f7f84f23a8a7bec6350dd13dee189818f0285382e0d58e0a9ef30ddc1df4f778caa032a7bac4a502693dce31882669ee31e343b34f6f80a60ec27b6c5d907991d5639287549e9f11247a74e0b8526382a7b5c5b30c4d3da631586269ecf3bcc22d4f659d6606da7b1c44507953d3e37c8f4e9ec31d240a24f5f8cde183a7aec40b01093d6e2c881b69eaf1f9c39a87170f423d5a7acc3e700d93d5e0358007077d3d5635086e89ea712b40954f518fce39fa77dc7e71df53d3e149866c9e9b12240874f3d9e7a0d3a7a5c4bb02713d261c083d29e8f00941014f4584320b441a7425f84be1ba2105c1e104153d0e38d806a9e83111c2c04f3f8df20d5279ec2930df53cee1bb83c09e731b1c37d41e38406078c3134f1b8c5e1ba2787c6f905260d5a786c1770dd13c1e1ad834e9e030e041da4eff82ea1ba277bc387070a1a7a778c04b04be107c04d4eed83221f9a773c0671cee3a22771c6c70ace1bea76bc7e50b25010e137822d00851dde08d854102f9010e069804304a21dda768c469072e122a181c6cf05f90bee17d869906051cbe02f872e9d2b10f474a4eb580aa3c323bbc06f0eed1d76037875c9d3f0164776421d80b20872709c0611c251c3e219870e8e0f016c3834e8f830e3a3a269c4d309a908ee039823a9d3b036c787482f885e3a72415c2711dc520a603a8f1a904f09ec783481f80b63ad240bc0ef1dad204e0378ed0901f061c77b4805830e3b9a401c42d1dfd20060378f008ff709d474f406b80aa01aa033c05500cd01a602a806880db0154036414380e2050a10cc0590431021e0378086847b01cc11e414580e205120a3c071028d0f0602d83c0810701bc04143f380ea0fca1dfc05b077d0f1602d83c48787016c1e1421f80b2087a10dc059043504ae02b812a824b015c092412780ae049a094c0570251048e02b812287e301d41f843f580ea0fd2042c06f0109022603780888ff3114c206424180e609021fbc07507ed08fe039823e8fef207c3fb47a3903e1e8a3f6c81f0fd91ec641587b08f9b205c3e6473b902e1cea3f3c8271de11c1641387048f53209c3fd478f904e1ea23c0c78f0f011f963f387e48f8f1f9c3e347b38fce1eca3d3c7e70f4d1fce40787f88f4b203c3d247ef901e1fba346c82f0d191f7e41787f28f1b1e3440247dd8f1a1f7a3e8c78d0fa11efe3c687be8f2b1e343ca47db8fba200a3adc7dd0eb51f3e40087da8eb320043e7470990021d6200bc829002d1a36409868c802f1c2400b47058e0a005a76ac0d700aa3b5279bc313031e09dc19e4e6780b2399a744c0f100ae3a22798c1851e613af602f8ebc9cab1b0472a4e2f80f638ba200c07d0801027e03b809e813701dc04d422380be088a115c05f0455089e02f8226844b017c112422980be08a2123c07b048d37d603d8df4893f1a9424f43cd80c20f32099c05d026504e602e81388277017409d409980ee026204bc077012d027603b809c826f017409b413580ba04d22ebc6a30bad128e35284a2893b1a9424e44a18d4a1282370c6a10dc1379603c8de4829f01e40a7414d80f205320a9c07902a50f3e03083ce87a301841e843cb80c20f2a706c3891c19378602f8de09e6b1d5c0da4ead830a0d847564ed59daa019a799c19b1cf7017473d4f3180e203bc0ac81429e1b16441f38f0c9e5f16f401a4ead81b2056476a8eac9e5b01740cd81329e5709c406e835f053d108631e84209e5317541d94f27804600c41e64f25809204520e6c59f03990f4e03083d29e43) (ReplayFast.packedGroup 6 0x445e1ef83d71865445635686d88e271c4c245511381b208c413787e71d2e1c5c0018066a2230f746dd510f87ce36c2886c1db1d3d3a4613a8e909ceb08bc73a510b905a3aea884c6370dd1441e3b0821a8183030405882bc9897312c2048bfaa20b18d430a4f659eca3baa6e9c3dd1b9531266248dc707c6374a881c79d1d423854751800b0249440634d869509ad43fe3d38822a1fb185430985b10bad43ee3529010a1f309ec78450f78a7e3ffa87ac3d91b5543ce20f86e8a1e31b6c3898e24a1df1cf4091506f8d521bba606c3fb0c41300631e8095084d2ffe0c6906e97df14cc3744bed97da30045f5815b17fd2fb65f68bef02ba30325f6c15f02b22fb2876d0e918693f5e00a80051fad43ae1578372a1d30f741f18da69fb33f640424dd598a20f746ea4fc79dd61c5c10b87e69cdf0b047374ce1895633826abc3771f8d34c669882331aad439e116822f185d3b5e77482a09cdf16b480d86b91cdd04ae10f874302551bce37988359dae20d2420c253056920ee41d83171081439629b86e8a1c708c41178d3aa1c342847fb50df8e3a1e741ee83bf000e01a286ec26f1d3d1c1e383821a83df1a6c34e81eea1b714dc0c050d986ee0f5c1df50d783ae435613e821aa1a7046c08a854109393d0e7a187b887e310ac20283f1073e1e4e3c987aca1a3111c1e650cf8bea41e2866c0c7016e0742865c41721930e0c20050c78d921bf2291c5231bd143167298222a18714340a350c180ae065439950bf816202bc1c18051006942f62928dfca17709d410f50b9832604aa433c8670c9142de0be8fc901ee37a285ac56709ee168a859c1c3214d017e02f82250056032a858c81b0fd6170a857c659215b1b1437d50ab88de42a6367869e8d171a2c16750a78a7a169a852c6c9068a1bfa725c4770a4e0ee426d477f8732170a343c6870fde1714341868b0dae392c16746878efe208416786870dad428e0ce903aa14313ac2e4c39b2015121e34484870b91427e373909d82fa05ec024809a884b0fec212509b8b5a170c20687b30fe142662d982430c45425e36784d0a127152c287508d8c7a02541324863809a027a42fcc1b1aba0f646af47ed8fda202a42ec85d10c6217a72cc6c51cb142260fa85caa0471144339485d863221727c1cde70de134f63158f829a6f1f1c2454d2f80ee00a400d8079023605fa695c6330dd134062a184229963189c314862b0cd932a66588ca902b63182426c53110991dde3bb830a90bb0c5c42e4cff80ee01ec157909290c70c8c4314ce38a7213dc7ff4c13886e21b632688678fb61cca430ccad02b6316242bc33706a5213603e80790ac614aa3bbd08d017601f400d807b00561a84111884d0eee0da41b2886110da218c42b8ce30406217460981f51ed6219a609c07b1825338e1b4807b19c6408a436c77706d21a8443685410dd20c8c671831710bd338e00d802b212e18ec1044c1399fe338c1898d2f182608c469e4ce39a6e338c16a8d2a90db01dc014801b00f601e408d817f0dce099418b832310bd2186430886c90a301f403c853321312136680884d10a1340618d90888eef01dc014801b00f21ddc0bc4cff80ee01ec03c8c7519fe0934680509988e214b284bc07700f601e4130826706d21b9c0be45e58bca1a7a84ac077003601ec01586e91fa2099a849c63704c94246133908f803600ac1044f8380fa01ec7c1484d862e2132767c03900d23b3c4004861862e2182846c029017204ca370c6c10dc1422e3298680a1130c94431508782ba320a842ccc71a12057464c50838512079411250819cee048a83fc28320f12766026809a939b27644e68399138941f60f581ed0d3d41ee039826d0e6541e60ee82249e3310cc1bd83c51e320fda83bc38508de0ec283ac59f0b0941ce0738369056941c62ee83c2a0df03c474b506d80ea10d43f34dcf84f6065c7514d258b161572691cd230b1616446924d239b9e163c691506b81ca095404d506983460532833c0e720cb0674065506381ce41860cf80caa0bf36b41f18dbaa0bb111c1e8505b8502094c82cc1df048d415e1b3834e905b20b440c451188d214426f8c5cb1be21b5a1c6c47909920e3434f504b80ba412a82ac407080a3192826d04d0619414e33a90518e222082826c6c1033a41327e2cfc5077d3ae675c8510a09f18a43178400a09b074427d83070dc1412e03084d8a093038c63550478072101c042504587ba0f0a3b9c78d0ee5410e027811aa08306340788142a07f3b3c041503d81b610ac74b4f4d808e3d3281dc07b0516032a81cc62f0c451ce61f284890e7201a281bc0ed01e2315239cc739021d40d61c0804d083e026c31d83b69d2f015c74b503380a61754104503180a600d2817c6cd0d3d40b613681d9049608f2815c671054940a625b9027888a0f421dcc43f07713a6e0c38e9b025140960d1828b069d0afe072809a856f0afc05a82b6a047098c132817504bd40862a180950301290e1428358941f290c1918a0ea03f114c715501d92a60c84570501b8b5a171280cc5390dd1405e29c849ca02b11dc294411f81ee053208cc11f003a0462809c4710939404631586e887730e241e643af875e00841dc500f809a105c1c183b0a01b14cc238849ea0171f043f585c30d12122a804c7c10915401e35186e8a00b11c425050018a6a))) (q (q (ReplayFast.packedGroup 6 0x29ea5c9cb9322fa13c452c4b9394be13bc53b4b2b89e22caa563cac709de2afa5b4c91911e613ac4814b5f96be2da46e0890296bf2d7c9088ba696bf2e4c5cb84e916bd484627184ef16cd2e9e5b984e1174d483e6788d651872361c68c88051b41483609a82faa25f00cc01085b5225d482e27888aaa2e3114c22a8a56950722ac27288b094ff29fc5458549150529fe2a6854b14fd446e228911a9bbf114c6ef503d8502039415c4dc189ce13c44754d9991da13a44844d1f9a3e37042c78dc29aa301d481e4d299aa2314469491711b31482606480b70571481e0bd817f01c60742902c10f1ce606da695c6a31a55377e2a48ff71bbd2dbe229844f16dd480e0e08370968f15345a35165a2ca19ca900c55120dd47fe23784f9093947f63208672a3f7111c1e551f98a9a139c38a4515827a14528e3c46b238d47de31c8df6a3eb012404b51f38c6a3d525d0c54b174147c60fc81f7131947be2dd869ea3db15442a58ba6a3d7113c2c94ba58aa22e928f4c6cb0d3d27960f989e4a3cf14cc2388053009e12821c8c63307213f9e31b8fe69a6f34dc3f84e518a8639428f2c39d20152d4e18e8b52a3c7038c04b51e18a76168a8efc54d0ddd37ce2d686ab1be5477623b9096a3b71af437d51d98d561b5a8ebc63f0d010e46019802107220e0c89751d58762175a8e9c04b01312536805894c92f329ec1928978a3a3113c84d51cf873a388a427c325062e213a438c35f0dda21c28e6c4e90da9459e8b384d8a3971b2c30051c980fa11d424e849f0706044401a51c78aa2143a8e2c0c706ad1f4e3e98514974315345d04ff18a7e0ea47f851c3838a42da7fbc7d51fed465618b91949fdb13b47f686daa3830c748dfc31715cd46f618e88e4a37713b42778b74a3730c745ab51b7863a2d328dac30f17a146ce35a83310de13fb62a1881b0f823fb28d8c4fb0d8213428d7c7c70fe1462636286009067462441951ad834203f40a751ab90361b5a8d4c81b0db5469e4048672a34b1ac432086ee9a273614689858f1b11468e0858884a34311a4849519f949a29245278a5314aa466623490930d5246628cec47b0d3d466e82f8c38a3331f4c36b519788861a028cac31d15d1464e1568268a323166471386da905b20b436c518f8d5a2a0a8c6c39b1c49462e0298426999708042eb4cc9997e332c3768cc8a313207475d5187833207228c2c19901953a6e02b8e9a929b206c7234935929a24d28c1c30b06dd460651f831b128545fe35e86fe96d313ac27684df16d1373627584df11d5348e18b88769a4306640e74957927e0c9418b8956927f28e418d893e99b324ec65bc317064a254a49dc93b063628da659ccb519b2163c66e494d863a0c9418b894c8b1b13742c6858b0b22348c2448cb68b1b32cc6e6858d1a4124d649a8321062a24ca49ac935063628c2659c48919b61634659517d89da22f28bdc199039545e649b831b146542de29e90b69e53014c79450018c5e4002398c18f0e613ad606d8eb4a1bf036c86f43f186f20fc284dc399213540ae070902a9b9f01646e74d25885e34922fdc4470bf51c3e06d870e89631ab425850c38322430a212c535084942ae35290aaa0e310ec8384f5d81aa3d72833c28520cd41d60cf90749f2703547c9423b84ee08ea417c0df105d20ae06e882aa2bb10cc414481f84f2207a409c0391025454e0f3915ca29f014c8a75133834a44ca89dc0e52275447e020911e9803150c60050998c624262291c1a50a4544fe0cd81349e1f06ac7874fb981fa3ee2400c0cf10013ff63168ffc9beb06948a94de58bd244fa6c0c1a51bc935fe1448df4984b36046bf83d9184945de2ee8706a2eb11248b9c28d019545c61198ed4a2df111425b8fdca2db114c2c9516b838a429a8b4c1dd0445459e84b8f32a2cb1ecc4085163868a431a8b0c2830451457e017801d04111e6e3cd8001001e3f128aec2df044d456e0ee8226a09f413c31151598cf2414436d515781b21c1a826ce7700d13f5e1b2904c9dab00ec76a4f2b84963caa383cfd70e0d42ee22481ab0df2160a843c1db2175407618b8315115133f6027811c92c7407418a831b12c512c62718467096131ee63d908719f9455607385a893870e741cd89c29e8f00e47a35153820a148a8a8c1d704f608628a7c2530baa45360ef8206a29711c4294411f834a047a3aec0d508621d728a4c69f1dee16ec01a47158d521c5281fc5ed21a13d1e067903f00cd34c669882311e8d3eae1aa8fab069d451e07e8e68a28b0ad431b82bca213039c0e481d1056a0af429e9108a1a700841c190d2a28703d41708132a283069c1ab513f8d2a1a4434d8e53227b0a0c112513b84aa013404b50b18d5616b485886d6a1ab177486a51398a86060289bc6390d4637b2804c46920111c5638a86eea26b1b7c30a51338a4a053a898c2e705ba1a7a897c2030bad44b616890248eab03443aa512b8db61c4e234871298f7057c0ac8c7aa25306542568124a24f40341d85125832a048a891c6e90cfe0ae2890c5371bd13d1e1178d3e803300647a3511f82be0344042511d8dbe14127bec53b1ef9446e8288672a233307c60e83d51841201616a8804a22f14f428450ff8c5a182a879c5590fba1d1a662c41d21e51c36386845e998743fc1f44c039806330c1ee8cc49b4f445c61a83e51b4d) (ReplayFast.packedGroup 6 0x2acc55a87d7157128ae56e8ae515be1f5c57046d195ce0c7436849d3818e02dc08d81d102f11b465a48b35167a2d3c5a285490fad16368cc8a8f1456292453f91711c55160e18485831dca290480f8a53065a360a2c1ca2f1496463a25ccde90a7a410c0bf42f18c620bc4131867d1a090bc68dc85b30c62189c221807d07de18fc35181ff0baa12e430286030cc617bc2f585ed0dd214dc2a08543080200c41c7869f0596163417885470b0615f40d484d709ba29748ca831d0e2a491c5d18b350fae2cf2178c6a30c621ba42a185b30c4e14dc200803103fe0e3c34f82cb0a821b441aa82f103460b74059819d20060af427f8b5f04ca05dc92f46d18d4618c437485430b66189c29b8401006207fc1c7869f0596009c03e85410a6e1b442a0863104ca022c0b7817502ee032c0d682e1026249822c6c63f172616342a38a388b1b467c5c986d104ca46642c6808b14920ca47cb8a4d1cba400c54046d184b60af405980e71bd2377a2c6c26500fe274a25cc5d503fe46e42d986310c4e110c03e83ef0c7e1a8c2c6866d044a182433e83b90dd2300413285370a8205bc0ba8177011610040138031071e032c25c835103563e5c8018a4e89731b442a3857d035212e436784d709ba28e452e8a9b10660c74551cb3b169a2d0c3eb8b3295370c7454d8b5694bb2d4c4198317163d28e651c8a5d1066298c53d8a710fae2a2252eca65151629cc3eb8a7c94732a4c38a8a94897315f42d986a305960c2434f84b9241e28e45758b688da306b43688131149f13fc5af830f24bd1b460d685b30d460b2c184869f0da2130451c8aeb149e0c74528cb33167629745a14a4f95aa279c5dc821516d2359251ccb9316de2a8a2c6d1b90b6618c431384430c7e1a8c0628657050e0a4414990e50c6242342d986270802160c0188de90b19274e8cc8a471492293451c8b7d22e2152c4cd829d1b2d16362d986310c4e42346fe826500fe17541f786a314a2293c374854102ea05dc4e991c115fe2df418e8b29166e2ce422a84690b1a3fda57fcaff062e2c0257fc31d16622d048d08b4a94eb0c5c57f49d395ce29d45be8b3d13a62c0c5ae829d08aa30946c783131a0d2df62299165082129d65be8b9d171e29d41cb844f177b1b7c6d54b5983b61cc2573c317164129d65de8b7d173a2e3c52ec44f24b9293e374854102ea05dc8cc8a471492293451c91710a96313c6868d771a4e336c7568d96947328e44d18a7714da297c196829d072e3632526ca8514d629744d08a7516b22b9a524ca871522298453c91a114dd291e5278a45149a291c52491a18a961f5a8ccca9514ca29cc4d58a55153e29f48b88ae7853a0e5c6c84a9d952a29945398a7d14fe1f5a528c25f0a8246645284a9b862e2b9a528ca511dca290480f8a5314e22a74549832d08a6363a528ca511536499c829881b053a1f544d189a1135646844ce48fda41e237c47e85511b12368c1af8d1aa3334654575c317063a2b9e5738ae515c246645755267949e29545269199149149963519256a31f414c36b8ebb231d498e2b4813109b5292e525829d133e268493189aa949729544198a4d0aa2292a906c30f24192a6e36b8ebb1535498e2a8883294a328fc54f8a511af30cb41a94d0584ce098c045828705792a8e6bc8d551b0634141898a3d132e08545144a2f947e2a7c42b8a2e859f0c5c16782c1063a2a8a930c4ff16be497e6c38b6f987234646b28d091d5a331a547c9a3151e297c53b8a2d14da497c5484b5988aa2dbc5ac525f842a0e5c2288d6ca4bb0e5c2758dca9bbf410c0bc4a8194e22a0454e8ddf1525496e31886e891fb23ac48484eb11f946e63519258a03f294c54e829d13513b968dc8aa0906720cc8374bb38ad216a25d6c3311cb92e8e7728b4e970b2eb45d18b85176a2ecc2a686b3203d496631892578a7a1ba292ac6310d463eb2270c90511ea138448748df91ba236c27088dea4a70a0415c524da49a240a44dc89d09de226a928c4ef11f9493e27088b0a49b23cc270890ca497135c7c684d09e8f09447a3470d8ce21c32924c3dd0e0d34ee1c083ce99cf30446738d2d1a76350c4028d0ea4830e749205247968a491618e8a7c9d73151c8b546ef8d6615442358eb90ddd490e05b8586a4830e6c5ad523f8732422291ec541093d1d460778750a47738dc1b95239874612828a4c6cb229120b6354882ca36f46dc544478f8f1e1c8a901c5790df53e0e90180ca900f3e0c40350e189d643823d3c7a70fe148de2a191f2a46b113c5b852338a8247fa515c6b30d6a28aa483c54b0a9a241a5a3c54b168d48c60fa8888a34f1fb433c50e188aa4382850d0a1234d177e10a85dea45f11042bf47c380661202288c7c30a2148b61cd8a56a4573e9c1e95229873a3b14913d1af0b954896228840c9c87390c474521ba43623b209bc101026d488e90c8592a4430a6c33a521f872a43f290ec4790d3d486e27089089c87139447e47d7872e113c2758e431d891f0e3eb87c31d8948663f28810a427484c026817e9c4b0e5c712521790421fcc2ef52158c7e1bea7fbc54b1fee424a909c17b02fe038c04d5211803e00cc1d8517d966a0e5c59e502f965a0e5c59c4cdd8d4616c48174ba789da13bc4764b979a52337259fcad509d62b02595cb2b167d2a6e3558a9a97272e4c5318a9309d6)) (q (ReplayFast.packedGroup 6 0x2260b786550ca20bc430e82450486055c2d986a30c62092433e82250dd214f451580dd04d21754199808881a7151c4194089861e18fc26d817b01121b7438a88e3193236dc6dd8c390a96011482f902f07e10226044831d1221022638a8c991b0e36dc0698409086a0de404446dd94a22d4226dcc9d1b96364c6e480d3080e10ac044837506f643446e3417b921232746e58dc90dba101c48340dd8a7a19f403d81570116024412c81750bae47541ca80270196136c187817b01ba0cce42b831d17250376187818301b905ee31f854702f60ccc4198b6889b7060c18784db0e2603766c38d651a3236f46a38c391b7603742c78f6489b7151c26d87138f1e1c4a515c6a30c62445c374491195262a242a58a389213491c8be8907063a491c1cb8a64920f0c7453944db89b61b6c5bf8bb5173e2e443eb8bbe89b7206c41187c10fca136c7628b63170647ac5cc44db975e2e1c91a85928667136c19948fda12e1b3c34e82fc91cb0cb41988aa891c32cfc565485790ae2ccc5a184eb16a1215e59584ef09da2cba3c7c78f16fe2e7c2758bbe8f1f46ec922471396ae2cd42778b4489b71c4c26d88310f1e0c5458544dba366136c3588ad88f1f1f0476283151631136e8d984db0de11c4e7238a2b1cb90cce5258a530666391c40d87c11d8a2ae442b8ae48dbb2d5c5aa8b45169e1c4c72744e189de2bba167c8b30aa222c20b7c2f10c3a091412185b30d4618c416785d7149a05bc302866d044a02dc0638449088e0af47fa826901222a0406184e1070a274a270c5230d46030c78683a5018e055c351878f219a04cc16583071dee1b0436e84e1241e23f4489921b17291e3e1d28385018e37a421481570d461b0c77b90cd05a21e3c52788e511c2241c47c8a9d11da114448b49079536293a470ca47237e152c47048e5949e28bc5738d1314aa23923c7c6df212e13843c788df920e24442a889088f1f1e3c46f83151226486c58349139b9a390a3c7cb9714fd1386270878f1966347c694890f922615244874a9f9aaa438c613478f95ce1e3a54ecd451b3e358c6c28c3704e2036473a4a9b9a26295652a8d9f0b1e345252ac35f1a1e345c6888c0f14aa33ea0b7c63105e2187416785b3149a175c3518a8102dd1e6e02d879a951f0c544de4a819f5a388252ec0510235293e61d8da31ace342c6c48d4901b2438c5274a558462036c527c1d71cd9293604a8d0082df18c42d982cf0bae05bc02882f100f6091441d8035074a046a2c6c33109b70cb45574333956a215c570417ba17606a417d416f8d460bc4167807b0486091431885b30bae184c3308a4d0122022c30e883b019600d41c2816f0a6e0524296416f8d460bc4167807b0486091431885b30bae184c3308a4d0b1a17ac04885ed0bde20ec01a8ef7074a0e1404580cb012a176430e863f02de05ec374817509b6293c52a83331bd6297427f8b8523da2d7c53fcdbd05ba370a52ec13120050cce0c18329066606b4170813109fe2d7c6db8dbb1b661c3c61c4a558a8e15f40d484d709ba0c7451c4a4f9496293c529cb4d0a962d42527c5471bd60ca40d68131168e238a26dcee5149e04c426b84db09ba151c36d8a3910462b9c3f28593062e2be458184511649293e8de878e82f714f40e1817a82df1a8c17882cf0c6229340b786e8949b090c3188269057a02cc07386e9224205e22c6c2cf0c6216cc178807b048a175c30985eb0d4602442c64a4b90662a8c5a84a2b975a206c19687c1154e3b1455546d19d8a2c622c6c2cb1dee1e02291c53d1ea912e607c80fb0d3d0b3e25c82f104b2090c2d986a3059e148c16486c30d3e041407d817902fe14f486686d08a470c1c16784b905e2096412282430b661a8c515858d05921b0c34f8523020208941804a2b888e1b46302866c8b1b0b3c30282f1048609141118351059e12e412c905b0402187403d863f0b661a8c318866d08921754377858d13a628ac36086d10dd116361a8802308fe041423d80fb08ea16340bf4a2b86a21a7c4e980f901fe040c26d817f0da315042c6c53d0b1a28ac36842cf861e0b3c330861294930b2417e42cf85e2090c33685eb05e2090c12c84b90cda148c2ea82f104860914111866d0972008c12c905b040207c430e807b0c7e09242f68a4908fe041423d80fb08ea05fc0bc82cf0a7a067c2c24a4985e2090c33685b30bda187412c8245044612e4011905b03e201ec31f86a304921a7c07c80ff020605fc0bc85370a8214f428484d71c1e0b3a291c2c919ba041408080fb05fe05e40ce835489730bc412c905b0c3a0914121807b0b6612e43308522945f28bc54a8a9f22e23612517c9ab14aa0a7454f4825833e05ea3c7ca9d151502261f9878f0111148e100863f0baa18142f785eb0bda148c3c0c83b00691bbe2a18fbc8a470e4c23e84790a4611cc34e802703e2092416786ef06aa068c0ce8dde8ddf0c3c17e45839bd205e2291c5230afa161c0cf8e3a859f0d442c18309059e13fc5af8db31aca36b46db8da11b7a361c64c805b086609ec0cb8fca859f14f40e185a9030205f426e8109027a0b3c18b8781104a1b6c77291b70dde2c3a25cc2f104b2080430e8245048616cc33680c3088e12e24e9c5370a4d12e606382010baa0e4c239847d1bd212e44e94a2b863a46fc5a38a2b145e0cdc6d14a2f9562) (ReplayFast.packedGroup 6 0x1b5a5aac4ad101d2d4e2fe885696a310b486f4b4f84e640aa56cc62b15b11bbe04a86ee884b18bc2124ae58a622b925a6c53320252d2e07a913e968f14e485a438f871e434a5a2c0591f8d2d0e13f8e94968301d46094b3f80ae3a4a59ec1891f992cee2158dae9673015c8814b37830e2442599c3e3007e01a2598c7630e3a019c002821a901f437c1ee8e15101e004c0018fc4965f01c45ff4b2b855a0a9c0654b198a622c6208bc0511c42045a594c05107612c9e0e38b1e8cb7196c7f54b25850e418a58fc349068e032a58dc1c706e12c662b185a6961f022c8c94b0b8c4635fc30040439b0e351c64c80431ac92bce44d82b894cb2a7c26a4a0b858e27024e9c2e70d3d041e34b8699020d0bc629b82f091c31d2c38c458389de23aa296c1c51f911206234848e85e3274c2968fc1034a032a061ca6511c1009e36e8a0b0c661a8c01386e8811306646f44027804e120406185370a7a160c31985b305e20224559d05b0d01160e5598e2114ba160c8648af28b07031c8668582951f2a3c5ab4b019ab608bc61845b78b6e29421c9c47907252bfe367921c95ef29dc7628a8495e702247fe4aeb862e291a574c65711361a02573c31513dd2b962b0901495c3266427889a295bf11bc8a44adb862e2c0a56cc6510c452b56365919c94a318cc5284ab580fa2ad2565cacb1af632441278d4095972b2c1258251191d2b2e644824d1a712b1e23b90a8906303244184a738a12425a44dc281050e188a240c4811a551bc614082468903150c2a08537004e226c3a684810de229ca4f5c1a10269226e56385b30c66175c33e8ffd0c460e0c1408401106302dc15a40278c661a8c92b86330d463eb40134173808a3d72013c6330d461ba40618633004e07040dd8173055e09941578cff048612043a8c83b019505ce4f585430a6e05cc3a6ca9309021bc20b9c02713d605ac0b981bb02ae0da41b3889b06b62ae482d85090e9a0b446848d7d198e1d446d0474d901a04cc6848d651afa36843a68cf0890318cc32a91971ff9009e29b80c30c661a8c41882af21d609941b885b30a120c2c17382dd06861a7c7f38655217603a481d8023004e412c2404ac7a0b62b0631985b3157b19f43114abb834637a2418c9eb1572410c4f58ab90a8614dc06181791bd2068c1b8905b10612ae60178fe093d718cc35189eb0dd12ad61c18034952b0e0c8cb8400948f291c57984ef160d291e2768a4694e729cc7fe45cd864617324fec31913f927ae31980c30da214dc2a189eb14e618cc06186d10a6e150c4f58ffc94e718cc2d9890914a3007c01991d493d718cc1c885b310624754200801f0192091a488c0ed024920c62d986330c46189c32a86f187221002368c2af04d11a9e18590ea818718cc3518fad018601dc31986a3152a180c69585370a7a150c0ba8ab3072a013480783b11c4200cc01385b507020e14527808b055e098c1b8828b1ffa0ca431f8655217640ec7cb834314e60b2c34f86a70da227ac3e08ab5062e2942368c3530de2244441887c1062e1b445854ab38c662a862d985d691372e4c191889a952b030c3518ab31a5614dc2a18175152a0abc87583710b9e44c418549eb8f0a206c36a8b27154227ac5e08adb0586390255acb0d16362be47688b02952b012c31982030b6e2a52559c6330d4637e437485371db61a6c31986231ed61954557c38f08012a5676d804b040600cc54a862695570d641b84aa986020bf40d38134954f16cc1784a65958e13c45324aa58166490a3a8c2770ea12a8e14782248ea30c4c3a84a9f888a0f32061c0c30c662a7635190e4953712b45ff4a8f964e0cac56d4a7389ba13645af40c3951e29cc06186330d4616cc2eb804b152637dc54ac09b016e1002549c5b30c663ff431381df12112a3e53980c30c6644ba545c3ff1ff92a06189888a94e716cc3198a7294ff36846de86ed1b7d29f60a4852894e7030c2eb825905e1299655e8abf09da2b02061c6030185163636682c70d3d0fc62c683f094ab0cb45524a53807601a2528ca7d1d8a2a2a527c63312123ff2389c7131822438c6964a4b9b823662523c4f115d928e618b8b06945f0c04515c1010d3d278e4ee8ec513c5288e05a80b306a9282e2a18d2a93831b3c8ce49098c4e195c12348e39d8a288a061c6330d46030c7d6900e858f0b1c471490785c21a7a2e6c3171415136e23b89d28187173406186330d463ff431386571bee136a44dc89b16d1136e1238033009a136a389c713153d030e2ea80c285e30bc431148e3859200d242bc2910449209647484ed11d91e3e02c91128dbb150469543f195d20cdc55d417b889e1662061c04d012a0fc431981570d4616cc7fe86232132495c1dc900f0706095484182450a821b7406384290882030c7fa811102f64334187920701fa339c664878f104a35a461e8d8b1b4a34741168ed4904b1bb46ce8d9f1b06356c6188d1501be09cc2ee822d24911e3e6798d671b1230ec6d188051a3505ee08880c70a824334187920701fa339c0bd8b21062e2a520bdcd1302f61c4e119822d18351b76807808b009a01dc865883b08e2150406591c902921264412852889b73eb41d843f18c661a8c872808882df1b3c23d82c90d3d02260b786090c621a8c7d680888667150423a80350222127a0bdca8f1381037657b831714c5)))) (q (q (ReplayFast.packedGroup 6 0x335e17a8ca98ffe318263cc37718ca003c1ba82730ce20384216805b0e6a1ccc77d878d0ee2100c32485d90bba316c7948c59205a31368418c5c988b069c09c84bb18da0f6c6354be98df20d623ffc1830ffe315c79680fd027231540c78c6306ca3f5c05a834e8fff06147dc8c548bd709fc21883cb079a129426584bf0bb231bc63686ed032e193469287cf0ffd17962f585e4974f022c0c046358c6a427a5b4c65b0d0128c65188dd3188928c61ea83d9189920965b48825174e13c447f431f94060c6418f8a3097cf31e465449dd93ba0cb44d84be5897a12cc34f4a8f8986132472943f187e22a3a0dac0d703692f8e267869e97b704c45e6c6cf09a929f629b8a7c94070c74191831714052f2e80e88c3063a229a5e4d05519a12d4e5a98cd7081231aa5a9c40b080a31a2528c0db1e86309a1dbc03303d229441db491d888e2d4c2fe803307a5112e225891c957b10b42c883db08c115660b88ee88897112c12a86370d222af2225c2af1792112c15882af0492204c0ab86a10d4a0c3c08c8bcb02be05745e791871799112e35082af1df23b0c15780db07ba2f2422586a10d46184477585590bea0c3c5ed45598d423a52225c3dd07ce0f8c35186a504921c5c38c87d90e4a2004201844f0896101c1d78be517ce2f8c21f8dfd1c1a01846d28eb30a1612945f481830ab13b0e31b8ec30cfa3b5a767c0cf1d9d2f26350830f17913be61878bdc9dd3012408e4ee5880a309c3db87ab07e53b5e34882530c453b56168881e9da3014408e4ec3855e1a848da4c27880a309a759c6a3056218dc1548f1700ee42425e5c6a1061e2f2a756c0db07ce118477980689d2b0c3c5ea4e939d821172740d08320fe099a48ec2af0d422472736ce971672398e00983be9693390434f4b11a34622fa0f6c1ed0c492956081814c86630cc452a4acf96222b3c1958b4886430c8418a894e9c9f105428b8d2699ef18ac7aa4cb188de47a2656c07d00f63da2653c4530b31123623384e3091931ee63d8ca6994b18f46fb486190c2329263ecc7d19ee05746564c7f82ba31fa05ec0bd017601f403d8cb082b7056c0db452f88ee14ba721c3b9084539060198031059536be2d88dae9c771b148f74e0f8c76401a6fcc07b00fa3daa665c63b075a332a6efc2671b9b039404c4dc98ae23ce26c4d0831bca188a5ecc3f90c412f0e076819502492a360ab891a944f149470349f793462a340fa89f693cb47c44f28a26923b0c3c5e14485890a1a8445e86a51206042c441848909ba2da435088bd0d46247444a81f70dca1b8c5ec8e3d1b112f6635186a517b22f44029820900660ed2242c6a5090a160e45784ef1155121635284850b0523be5958f828b070c5c46444858b0613bc242848911de37346e448ef8d461a9448084ef11dd372626e86a5104a372447a4dcd8d520b348d54dcb9e3a2e526e4c6e51f5116960e285a48f231e5c3c8491b81aa2e542038fd8921f036c59945798af23e7a46fc8df121e246a5a7c0e1169d371e31885b90c45370e29f8c128bbf1ae42ef4dc18b7236fe32f86229b6f1a947d64daf9a0218026d2c4b71c190bf635282fd0602069c51790ab02692ef65de8dca9b47402c7f94d4b8d3e18047298da2982f305c1ef8d4a9b470a3c17782229b43197c8b14d9387c6364a6cfc8b5062e233a6ccc53f074e1272505ca0b00692c962248b249b2f469c2e5457b8d8e15ec37f494d872e25326c7c44908823f3a6c6c477155d2d8e10a8b629b171a8c77f841f0c7627626c4cf55061d347668a82331a392fbe3528bee9b0b152c8374d7d8d5a1524714479381da061c90243a186f20fcc3c983a099f711bc7ff849d00a2387265ac05109392b662dc8ad898f332d467d8c7881f703dc07d85289af719447e74cb582be31e263bc15f02b231da657c43b22ed32ae58f86fe9903320462d4ca798da32ac0ad8cb49903329c0ad8cae98f332040ac8c7899f7057467d4b5796ae19e268ac03d1a2935de01e8068810700e40414d4981e204926a2c5391f5d34e683e82469a53110429290c89a4f11048644d1f870e0eca68ecee9053d346e36986149a3317a434f4d178baa44d268ac23300cd344e01c80689a1f06a409c4b4f84e6398c5a74d0d830e3b0c0914d0983ae086a3cac7950e51148e31885229a0f22d4458854d117d341606f8f5a9a030794144822293d703f44f54cf1887e0e241e94ce79fc60f0466dc00f002a3a7a661cde520fe175a659c43d0862164a5c3c62d170d327621e864e9933015c02c82da991f18dc1314c8987f63f7a627c5310ac614a261ec291045130ee06c8ed700d5309e215845c984b1b1c37d8571113f1104200489d913e13b444e4c138c5e3d52608c6730fda170a607d1970caa1882600c6550c452ffe66186d49783014c55a4bbf8ae2136a5dcc26f22ad0b363f587c10b960b342474bb5833205325d7c0e11e452eb60ce8e809747015477c4b9f8bea1602470c03b01de056406b814511c201a25ced15307a648ac01982eb044d2e660ca84a912212e5e21c90d8972b10cc1bd83be972303bc0c2814483db091c0f686208e7300ec39c4b8f832a3d4a5c3c5b30c452e163298622970714cc8a54b7f88aa42825bec0d900d511b6076846d095d2dbe1f7862096c70b1416c4b5d81ae06d475980688b2b13b42ca4b57a0a2) (q (ReplayFast.packedGroup 6 0x318a7fbcbeb094a2e740628c6d095212ac6378c67034a067c48e8c5518ae31c406b90cf1d363b9c01e8c589ea71d1c3d083c2973b060c0628beb1ea641e411290830452316484f8c5d05a23f14638807304f2314c63082e3173a31ac62b8ff701b6066481b8b3e9ea72fac02a8183016603142ec85ef0bea17cc6388c6708763d4c62981a7034206a40cd8c6318aa31bc62b827f0dda01c406b8d570e5a1ccc6328ea70fb6193433790a9044634040ea8c5d0476092414d82b918bd42a605f80b9178e08847e282f3025a3ebc62c4f538bde31c42fa8c6708762fac85a8f5318de06ac0cf90a8a16b2fac05980c50446077462c823318be318485a82bd0c0e0c2285acbeb18c208cc62f836906c642a65ce8c569ea7319c2568c710bb2060c16881290e8e1e8481983c500ca003c0098b3f04fe09e47a98c62a143031476f509797d6060c0ee8c59007a427c84b8c63033a069c0d181ab18ae314c81b8c6f01ae12a40338e770249425e5f581dd213e079462e909718ae06645408c54a12f079462e8beb03ba427c62c803d01ae019c38f877b1e573cac84b509f98b208cc84bcf7318bd128629c84a0a123319c2ec83d0a0bf10ec21e843718ce31bc6d28c6896872d0c62f5033895a0f0a7e5c67118d53a6e1688d0118ba09e403980c50446077462c822917d63a3c21d85f518cd2e765f580d718c6060c0628055173a0b448b48d010452316462e85f50bde319c638843b1f8e1c6c7e58d76973b2fac06b8c63018e03145e3903318b208cc62f8c611ee631c413f905f18ce17d41129083173a31742528a8f00e631bc21e8e9a9ee702cc2f78f8121063dca82fc18304fe10ec82f84ad18de069462a903720df01c459f505f96723a6c039904b801e31741e285d9210540ce5f580d7018a0774867907918ce17642f78c710876355c8198c649c773a2462a45bb9a0201cc62e412184a60ae2015c0f100e2060c062872e804b0b44111401783ca317403981dd18b2314c825828f095a31bc0d581d50bb22f1c2c28025005631a400b8c6a805702dc11081e503ce0a3c0d585bb006600ac71d835880571484827402598b2314c2568c6f03aa00ac01280cb088231ac6348beb002f0dec02d803d1dfa1c3c3cc8121002d16162f781e518ba077462c84a5006600ac012904318ce12b42558c6f18da112470586f90b0a414683a80e8a097079462e81dd18b21294019802b004a09e463890311c1631bc2568c670bfa410e22383d2a06309e4638826d18be17bc2c24f539ea63172817cd0118b940ae2208c6ea03f1efc3a3501d850641fc1148fc518b1404e073876ca01710ac1bc83f2a00f002c09148678bb20386635828918ba01cc1418c5f052231c402b826b01c210c43388866878f31c4338843101c2176413580c9094a0f1c62980570326342462d828918ba41ec7f5c7db0c9134260c9805705aa04ac7518eb10ec2004410f412b8016003409547fb851e17ae7848c5a878f0f1c2f547639d5631c2105cc530bb212940ed876318c60a1462f86cb04151d8e135819305aa087c3b18e150251082e2ec8239178e198c6e387fb170e082c62c49878bb231b4135805317d6316406d83e71aee1c5c743898718ba0a2462d822f1a11261e62c85d904723fac62d828318be09841258233130d0bd662982f518c528ae07f8a2a9fd7076413a822f04353c2e635842b085a10bc2188c6918ce31bc6388389099647ea2c2cbeb01ce315c63580cd016a3fac62d85851fee08922c2c0cd17d631ac0738c571fd6316c05a858518ce401c112458581ce315c5f5818700e6015463580cd016e02cc1ee880f095a35dc2528c6f0e2e1c8438d87e70f7e3f1c13c8c6318e23d3c37c866f1e161612803c033016e0f327fbcbc7085610b42178c6918ce31bc5478cf09fd701cc0c38275045e39d474790f905a210bc2188c6118c631bc6388f0f86c63c3a7f0c13318a53c1e136824b1e0e34727ecc4a5095a04ea7e1c1950322062c6298c551f86315a6f0cf430bde37827ebc4cb18dd38062178e009f9b31847458c589f970f746354fc9829a31527e3c07304ee3a8a7e2c22f1f7b31841748c5a9f5f3bdc8184fad835204d27c1cc5f04660384139867121060a841258c5c8a9f153c2304f71a0922fac63c8233007a3d6a7b4c36318c104ee09d8c529ecb004410c4f5d86d231827adc0db00d531e61ee8bea8ffb092c11682a08f533bec62d81dd01c21ea43da87fd1d421f6c21d805b07ba11842a785d9210641e462e828f20f6318c0c98c53044e2ebe1748c608a9f0f7421d88031dfa0f0c63c8c690a9e2ebc637477384f208f43b986489e7318746388c6f087a0a0415e82b504a63ce462c8c5b03ae09f433786490ffa1d8410f82d1060e31827a9cd011e870b8c6304f3985020af48418607061e3182794c07322193c8e1688f1d98ba3c368128c549e1331ac77dceeb17d53be62ee843b1d421d841e0801521a93bae070827d04623b5e1ee8cae8ff708b412587fa9d8710b46354eb381c231aa755c43118d53a5613780591d3e3aac0ea81db049238bc62e4dd39e12314a66bcbc70dd12ebe2168dd30ffa1ea475087b507822ebc1ba801506ee100c66b8c649ba709cc338842d0c91335e1398671085a349c2928c551e52063c0c68c5918c6314c66b8c5b0bba08b43248f710435) (ReplayFast.packedGroup 6 0x9d462e826f18be09ec631827d18e2028c13580eb00562f1c2248c6f1ece0d645d6835505a20b2462b835b06c6186c2c78a2f05f234346294f6784fa19946384e698dee186c34f4e3b84d610bc2a3802b178e451c1728e6918aa04e407f847b094a12fc2608c670d3e0f7471d8c690a1a2e543ce87cf0abe3cae37583589c770b941358e3b18be0d8c8a086191dab476c1864e3b84e609b46388df58c3a31726a5c1970ffe0b946314c4d805604d20f4c1e903ca00cc1e6843f0c512df60c9871b00ae084c7e38c5d0e2e1e5c00580130fce09ec62d8beb210617642fe880318cd24760c9805704261e2459c87170e361e5c39e81290246129400580130f0e31c448e8c67085a200c7e385d918992ce61098bc71666319477b806907ba0f9c6338c6d1bca17d45f283ce8f13064c02b82130002001c001803d024631643a38e9920fe1e842ec880318ce17f46388787886209fc751472b98c6065c0c48c6f18ae039c395473180b231740398c630e2e1c6c3f38dcf18de3184395cc630326314c0c78c5501fa062462b802b06d204d40e885611bd11c2e1188b7c88c7035c03443398672065c0c58c6318ae3da4142802b178e442219cc3dd042610ec02d827900e602b43f387351c2a1c5c3d0833908c6177462d907f22c23164168803d00d6407462984ad1cc62e3a231c07304f210ec19c805b04261ccc73587350f420f74015870b20660f0c62984a5203a316c76a81388673016c10987350f420f7401585d90e1640cc1e18c53094a04d409c82c902023f1466e915f18b108fe14182b9049218fc6f2842d07762f1c22081a718d23bf43cc879f1d4e1eac3ed84630be61cac62e827922ba1c3c327823f067205046318c551bea352a395c283049211046348efd0f323a9c23182571b1d118e841822518ba075410bc2790479069e2ec81a718b60a0c8b082bd05723a0431d860d060a31820d3c5d9085a084c02d802b0bba31c422482871bfe3d3c3758c63034e3c5c0658c5d00f2076c3988c54834f09ec02e8c5303260b54060835b067e1e1c3c48e99200e02b205ccb39077d00ae5f580b918d6084c0d38c670056316c06383e707c631b463285811fba45bc2ec85ed094a12fc6378c7118a604b413e8d09165e318c0d18c54817331ac05c842b18d210bc63781a718ce085c6d28c6c842f00ac62d8c6b017210bc63781ab18c606a462982d5033e315c0d29037034e319c2158c69071210c463882130b223edc6868747042e1efc3378463080637f43288573208502e605c8bea842f02cc062835b06be0af462f4183894a0f2a05ccc6b042600ac62d80b900e200040058c550342068c6298c63209a3eda05cc21718ae31ac10981a718ce00ac62d80c7017231c42f6858118ca060c13d827518c631740d5861d18de2ccc5a9858f1ecd16163df845a8307031c0d38c67017231c42f6858118ca31ac109802b18b601640c18ea30e362cca05ccc6b042602e40d38c670056316c02c8183018e09f4751872b0e3608bc599806918b2319401b8003070217541e58f010766129487b8e97097e314a10bcc6b042600ac62d8183033606640ce905f18a5084e06d8bea81732fac2ec81a718ce031c05c83cd0702161463240b98056316c13d82170426318c71d80b88b0b31ac0158c5b00b2060c01f8b330b0a1c5c10a873d0fce01c40058c55024606846294d1780d2001c1e041a78056316c7958c53034e318c13d8183034231540388c6b0336315c06f81a918de01645f583dd1c0219bc2168ea31d4241bc68b85dd213e31c268bc707078208bc1bb8c5918c2345c632509f98d63cac629819b18ae037c0d08c5500e2060c0158c5b00b2069c631827b035231bc5f583dd1c0219bc06380c50bb219b48bf8612a12f0f547bc506f98d63cac629819b18ae06a4637858f18da16a47fbc3db11d93cae635842d0056316c0c18f2b18ae037c7fb84ad18de06ac0d2905f98c6315481b827b05aa41ba7fbcc6b1e56315c21680df1ee7203c5f54f2b98d610b40158c5b0332067c0ce8beb18aa31bc63180db095a209a74dcc7118d20e2481f4e3b9cee01b25cec275216916160158c5b00b2060c746807118aa06840d18dd318c5092e30e8c68817f0ee463440b9834e068c71d8c5280572fac05c802b0336315c06b8055035231bc0d38c63173a060c033871b017e340462e8fc7025b10bc63540bf975e00aa05cc02b018a02fc05c8bc7007a00fc62c8c6503ba089411186cd05e604b47d7402b973a314c1258c7117d6161474d802a96873d0c6314a818bea08922c2cc53173a060c0628beb0056035c2c28c6d1fee04a470a871d00da019c1ef803d18ce433c62c424ba142092c6298585212e31b2125c1dd03ca31745ce8c570332067462a8c6306263dcc62e8c5918be098412589848057315c0ce8c63033e31bc0cc8c55018a2a041128223214217641688c711d1210f413f874500561e2c3ed80d916852a0662b819d18c6066462a8b9d03ca2a0462e458597d62e7406b905f18e242840ee81e518b2317401e80670e2e1c7c39e877b0b0a3cac63145858306068c2c290370249417e5f580d7173a060c82f8e9b213e0004001803d167e31641398279216b317c854d05b18b9427e5ce8e9b01ae060c84f80670016420284fc055173a060c06b8e9b1dce3a3462a827f0346))) (q (q (ReplayFast.packedGroup 6 0x3340738c57030e2cfc0388c5506ab040c0828e1285f33aac63885fd04490b4e141802f0049040675880ad85a2089a02cc0a301d600c45e380fd01fe040462a8071015a0be41698c71050e0a4c146829118be318c62e8c5b1d660c4c02c85ff06aa319c48f8c6f17c631a486184351d090d5605682d318e20a4462d828718be028c02c8eb305f203f462a807106aa3b0c3964355815a0b4c638829301fa0a3462a8c6318ba0c4c148835485a70be405680fd18aa01c408080ff01462f1c1698c5f0506133c286855f1c22319a2afcc5b00b210ec16b872c8a1b02b41698c5f0506316c07e8c55050a318c1408c5d0626143463385dd11a5143605680c91e4d133e07e8c55015a0b4c62f828518c60a0462e831305060d5662d81db01463a9c12042d385a6316c63080ff020200bc1748b55044d0b4e3a78eb305a631bc21e82f900b203f462a807101463a8c75087331cd600ac1aa8c670bba435410e801505a20f14252813886ab02b4064810101fe00c45e38e1285a73aac7598beb05f2016407e8c5500e2028c75180ad019200c401582d318ce177477c821d07be0b447a58c6c85f302b406480b501fa315408080ff0062008c0148191030a063c6378c5718c6382c833828f18e22fac62f8c5b05f2319c7758c6a85f32f1c2658e1107a502b607e8c550062133c17c8c67015a064463782d389960f2a056c029004600ac26780cb0a1a315c82480ad18e2404c62f867108621bd406682d318c60d5462d80fd18aa01c42af8e948a1b02b46388eab01fa31540c2855f015a31c401480230056133c06580cd06aa316c02c807101461ccc3ed850d0c9d157e17c8c67099e00c47b6450d81fa31540c284cf05f2319c01886eb1eda0d5462d80fd18aa01c40518029004600ac26780cb019a1bd4169850d18c50be60568c710dea00a4011802b099e032c06682d318c60d5462d805901fa315403880a30bba10ec17c8c57030a1ccc10e87db05a23cac32742f9819a412463c8caf17d502b637a8029004600ac26780cb019a0b4c631835518b6016407e8c5500e2040407f80a300622f1c05686f718d2157c17c8cf10d3e186c1ac8c5d05a204bc0ed8e670ebe1d8475387ab1d4609040a0882885f300ac16982f918c5157e5e3802b01fe04041698c630dee31a405685d90bee157c63346f78c320be434f455f8dea00a4011802b099e032c06682d318c60d5462d80fd18aa028c219855f18de1bdc0c28c57209231e43838bea8def01c410e8ce705a231122afc07103221436781821c815b00a4011802b099e032c06682d318c60d5462d805901fa3154038810101fe028c0188bc70dd61bdc37c869f18de064430c8c69086a143405687350f9e1ebc2af84a5105316e41fb904306f6319a3ffcc5f0e9f08c45f542f98dee0be41ac46f586aa316c1698c6317d608c46308f8518bd133e16b82d318c6133c63085e585ca1ffa267c429016e0b4c631835518b6016407e8c5500e2028c39987350fb61ebc1bf8c71099e10fc63385dd1e12317c324866f1ed20af2267c0fd18aa01c4051842906aa316c02c87350f5e0dfc6348c71085201c405180590e6a1ebc7518ea10e661f6c7fe84cf0a1a31bc2228c6718d617741bd8649078211441f944cf885200c400e83f707ea0de420183b318c90dfe21484470892110c6338c6f099e31a2169c35518b6016407e8c5500e2028c0c782d305ae0dfc21484470892110c39a8c6718de31a43d784cf8a1a20a21bfc2d3020203fc5e385e505a60b5c07e8c5506aa316c08080ff006233c41bf8d0d18d10dfe01882d306fe247c63382d701fa315403880a3031e0d5462d805901fe040467887350f5e0dec02c802b178e0fdc28584cf0d3e186c5ac44cf8dea13342c3437f85a60b5c07e8c5500e2028c0c7835518b6016401880ff020233c439a87af06fe1d3c0758bc718de3464634850d21860c4c62e861b0d3e0fdc1bd8c67099e410a68ccc551a1b016430e8b5996b23172678cbc719e231bc21c843518ce31a45f1d0430c322f8a678c91f175b3b0c633491f8996410a1bfc2d305ae03f462a818f06aa316c02c8071020203fc0518031178e02b41bf8c6f18d610b42158c6718d2132c2fb8cf086ff2f1c21c8c670bee4342169c2d305af084c63542d398e203f462a818f06aa316c02c8071014617fc5d68733015a3a8c73587cf1d4234342528d1918ce177483883c5002a0dfc1be821f05ae0b4c630868d17d620641ef86d518da1b7c48f4d19894a03f462a818f099612fc6378c6d0dda34946354d0d81fa315403880a3031e0d5462d8059175a1ccc3ed80311a1a31bc68c85dd079e319a68cc6ed01463272686cbad006236e46338d0f06aa316c2ee805901fa315403880a3031e1ccc73582d1210e087c62e81d71e12316482d8c5e975b03fc07e843d087610dc6378c6718d2387c67845ff805617fc36586cd027117fe08080ff178e16e434f4355975e0d522fcc5f90bfe1a7a5aacbc7005604e43658d18938300bc1124355805e088a051c0a304d600bc11180a306aa31c413f8b4286ab028c135802f1dbd028e62d826f18be00ac014826b06aa2fac13d8c630046419c62b80cb18d609d462e827d18e202ac0518031005e2f1c717861b055a0d3c7fa82c913821be4734865f18de04048218c5316aa319a1aacc5b18d6) (ReplayFast.packedGroup 6 0x28c1418c5f1d6601646298057051e318c0c987350f5e08ac3f38753019203ac017802b039a315c1af8101032612942bf8589037108ae0568c55024e319c285852522ba31a20e6c0e10512317403980a30506317c759805918a6015c1478c6303261cd43d780c9004a31bc0568c55024e319c0e684a5095631b42cf81051c0e31a4285915c839b03841418c5f1d660164629828f18c6064c1448c5d00e6028c075802f020103860708c6b024e319c02c8c5301d600bc5f583dd138217641e1879d1c2a088c16890b9168503865f5805918a6129463582d7014603ac01780e10e5e064c631802f027904ae22486f920e904162208a2681c3049c63383dd004a31bc0568c55006200ac03a800118d201a4220852508021c842bf84030f7e162422d4025805e038462d812b051e00940708c5b02560a3c02c8c53032a049c63384ad015a31540828103014603ac0178bc7171e1d1c3d082d71d6201cc03a800f18ba31a41e285d90456187c17b869e82871764112412b98c6049c63380eb00b2314c0958b8f0e8e1e8474c80e118b60654256805701460b5c7588fc7209504ae0708c5b05a201646298195005e089c433822281c30164629812b05aa0384631412b824e319c0a18c710bba01646298195095a028c07582d702563ac2070c0e118be049c633814318e217740e6854700560b4463083631daa0d5a0e6c12718ce016462980eb05020a1462e8c6305aa14345c7414383060b5c0a140e197d63acc02c8c53032a049c63384ad014608c407085dd18e2050c0c1c07300ea092c62e414380b2314c0518195024e319c25680eb1d2d03867f18cdb078902b60a180e118e202b462d805918a60634038812718ce028c07582d718d610b46308a9b167e31bc16882d51e1e318a0a1cc5f1d660164629818d014601c402b81830e6a1f740568c5b0286318416a8c6305a207340708c7100562fa46378359024e319c02c8c53095a063401586eb0aba0d3c1b28c570b1e31aa0c1c05918a602b462d814305aa318c1688c5f039a0384638812718ce00ac21c8be918dd050e0938c671d86317c0a18c631d660384638805918a60634038812718ce028c075802300523ac425284ad095631bc63684491c161be48284143839a3acc0708c71015a316c02c8c53031a01c40938c6700ae028c01180290056050c3968733104e060c3d5878b094a12b42558c5d18de31b41bf80cb0c3a31a41bd83f70a162a942bf86eb0b3e0cfc1af8c56839b3acc0708c71015a316c02c8c53024e319c149828d18c6317416a8ec3030503860568c5b024e319c16980e1015a316c02c8c53050a318c16a82d70399038616b812718ce02b462d80e105a73c2462f40e180b2314c0568c5b039a318416a8c6301c200ac7c342a39dfa31a20e6c12718ce10ec02c8c53031a028c038814781d62cfa070c12718ce10ec02c8c53031a01c405180eb05a20b5c59f40ad805e03840568eb3227a317a056c0e1028600bc0a38289051e0a0c62e8c6318be02b40c1414781c227020a1c1271759038601780e1051e04f67a1822281c30b5c63185e90bde051c0938c6718e210ec02c813d020e314c0c68071014603ac018801d004600a40178bc71d6212942558c6d01c2317c75e82c90b1a0bfc23a911c81c3016462985d918c617bc63885e9028e015c0938c670876063405180710e6603843ed802f030631740a182470492193c0938c6708760164629818d00e2015c051832d1f960a8a0a1c12718ce01646298071031a03ac0518eb1095631b42568c6f00ae1ccc3c5872d0e962cf419e814318ae0d6c0ab81cc8307049c633805918a601c40c680eb01463ac42558c6d095a31bc02b87330f161cb43a58f7b06263cdc0ab8b3d06b6073462b40e1831a03820a3c12718ce31c421d805918a606340388057014603ac018802f05a20b4c62f8eb30446340439680c918ba1d2c18981470a16413a093c05918a600c45e38127032a06346378c55088a0d52093c05918a6049c37b8c5b18c20b546318beb0dea0be42ec82d1014600ac3a181830e8b3e1c62f418380b2314c5f582f90bb2028c07580311d6608c43a28447166238540c1474581463acc37a82f90bb22fac1188f2918ba0164629812705aa318c168875f1d2a1d14038835b1e191d7e7e58c708e8b3acc74a82a5001a441c3bc4743850a0a2c62f8c5d1d6608c479446f78bea0be237ac2f90bda1d8a0c1c18302490be601882f9079917fe33786711e9e31c22fec03f0426294422e8c69080642f217cc05918a6028c0758429088a10fc6378c6918d6065403a82131d2e00c425283ce824f049c2228c6f00b2314c214819518d6084c07580a3087e31a403a8b3e824f31ac01883cd0bb20f2c05182130bfa31bc25b8c6d17d617fc09383e718be1d1470a82f91cd61c7462d8069000a087a2ffc031079617f463784b718da028c09387451c2a39ac1f3871d099e17dc62d45fd842600c41e685d9079611ec252805918a6028c0758bc7032a10bc75880710256315462d81030bf1133e7598b33173e319217cc02f099e0a0c17c455f8abe01aa2fbc2310e16157e0028218824f016462980eb094a049a267c05918a603ac01884cf05060a141408c5b18c631741e583cd094a176485c850d8e86421a267c05918a6028c0758031004600a40158bc70196)) (q (ReplayFast.packedGroup 6 0x31a42208c6f06723ce462e425d97d60f74109802b1dfa3a843dc8461184e11742c48c6508060ebc24b854118da073c55e8c56847f09242148beb04fa0a8c1178c5904a631740ed87728173095c21481a717d608fc62d8f5d18ae035c63580b918e21124221825d18de31a475080751b9e0b4e7b48c6281732fac13e82a3045e3164630825306c6317439583390e1e02e2151cbeb04263b5a12ecbeb08860a8c635423f84ae0abc3738e810bde31c46358beb047e31bc19c8c5d05ae340212bc1a701923e0415c8c7117d631ac1ee82130cde20c4214805504ba316c12b8c5918c20da41b18c5718c60b4c0c48d0118ba35dc38d8fc684bb2fac1ee842904fa31841b4836318ae318c0c4870f18d21104637882f0dda1ef43ed864c84af3bbc83f423b81922f1c891842901922fac02a80230056092466b867f228a095c12e8c5d18b201cc0ec8c611c060d8c62b818118c6035c0c482770e661dc411d8fc886270f747ad42a78626318a0d3cc6b034e1d04638833f18b6177463385d9077231a421b807500c209f45f5805500562f1c10982a705023c5c8a282b5057a1114129866f18de3164374822f007a0d546368e8d0316315c2d090cc86ab0f9c2c58f8f1eb50a9e10981a70e8231c419f8c5b0bba319c2ec83b918d22fac0fe8c650b0203248a2862483fb10dc01f83e316a60de41d08ee50b823d7a0d3c33f18b617640d3866f0cfa0aac6388c6b04fa1774633821300563aac5f5805506aa0ee42228c6918de01d47b48c630dda065c39a878d0c95069e19f8c5b0bb2069c7c082b918e20a042ee8c670c1e0ee47b541a7867e316c1538c6b049217645f586130c1e17041af8c670bba0f740d38c7103fa31641298f6922fe37fc2218f6a83fb08bc0eb803d1eb607f43ad871e86bf1764307802b07720d541ab844718e10d5e31f8ffc86ab0184065802d07990cfe2ec82e317d50cf6729822486270d9c62b42ff9fae314a05cd02b18d1003e216818707b612ac05c800f1cd902e61ed80b88457008c62640b9830e12ac05c41cd885a0f5479d405998ce316c137805b042610a4011802b1df631c4221844918d231bc03a837b18f2016439987e71d4639ac38b8ea1077e3f64168822a80b3008c015819518a601645f58b950f3e1e847358721039a157a17acc71088631a42248c6f00ea016c109842903ba079462c8c5d04da0bd4399877120590bd67e18195032e0bd20f4c1e9150104a61718445178e317c17f83d3094a132c5478c53099e1c5c39e8227044a0b4414781290326318a17fd02918da0f9c109803306ea0e041c48c6518d210ac42b8c710ce23b92171c2e322c10be67c68c6e85c731ac16bcc6105a70b4417482e305d60b7c629891d18c50a0e01e80cd08c601ac62b823301ce317a125c2311d661c6c03641cd85a204ca0c1c3811d661184338903f18e1051e2f68c70817f319401f83e7046217fc52880be827b314c0c98dd2825731b41ef8e8b22b6318c1748c530956064c7364127826a04cc25a84c1120d04068348c5481c30a442f7805e815b0e0481f40a38c7a0ae202cc02300563dd2014c2830279009631882688047049c6338ec318d6008c0a38c568047073416b812718ce31e45f580230f421c840364023824e319c0708c5b18f200a4011812b18e200946378b2518be07345f58bb90bb2016462980a300ae040416b81831eae064c6318f4f0cf611240568c5500622e541df8c6906ee14942008c65082a335a0e6c12b18e2038462d802518de008c014814718ae2c943ff414785ae04040938c6700b23dcc629412b85ae04040938c6700b2314c635812b1ee6315a095c12b028e317c635810100b2314c0708c5b05ae028c0938c670bba3424631836701ce31e415e90710cde3fac3cf4147824e319c07085ea825704040708c5b024e319c02c8c5301460b5c0958c710bba342463182850ff6317a095c10101c2316c02c8c53014603ac149828d18c631740c982d51e3d040616b812718ce016462984ab18da12940708c5b004a31bc0568c55004600a408081870326315c631859f02562fac638814718d63bac62f906306ce43320a3c59f016a032483a8e07068e052c690410181c2316c0938c670496318c08082850526317c7848c70820312940808183039a31c2080c05918a6038462d810118c20b441258c63024e319c02b80a300563a8c38d814705a61d3c3a242d381c2316c0568c5500b2314c02b80a3005e3ca474f8c5d03ae38bc8128c5920b609241ad8e6518bd051e10a83bd00da2faa080c4a5020231c40c181468497016462984a501c2316c05180eb05aa04046388183167d08ae2af8bea828f016462980a3028d040608080e118b6049c633805918a6015c05185dd039a3a8c7508761043e00541e0820d98f231aa0e6c12718ce038462d85dd0c7e009463780ad18aa008c014802b00e601d44348c5d18d2110429280cb154a187c8c4410181c2316c0128c6f015a31540938c6700560324080807300ea3174634828d0a4a31c42c3861f0bba462443441018202317c0708c5b00b2314c02b80a31d461d840e68c71051a31743a78e66839b049c7848c668203038462d812718ce0164629805701460a1c1408c7118ba1774039820d210d0386080805918a603841478c630326219a080c02518de03841448c5d00e6) (ReplayFast.packedGroup 6 0xa341e340e198d6017402c8c6717d6006402f8c5b04623acc223843f18e231a43388075027a0f3c2ec80e11d2a318a09ecbeb00aa0064759805f18b609bc02c8c67087e31a4118844518de41b43ba8c6b088e31c433882a506b604ec62e802b094a04f463181410dd63fd20a0c01900be316c1378eb317d6015402e805918ce10fc63480750e6a1e34635844718e219c4325413d8032017c62d826f1d662fac02a805d00b2319c21f8c6900ea1cd43ee8231088a31bc836877518d6111c6388671054a0d6c376882b0aba315c2c490cc827731ac02e805918ce006402f8c5b04de2fac1188eb300aa00ac03981db1e5241ec75185d90ee21f6c38d812d18ca0e0486883cd18e203243388b4f0482192c1ad832d1e8a318a096c03f07c63d6a095c18718ad038602e801900be316c1378beb04623acc011802b043a0b4411f40c1804600ac09982e118c10176635812d18de006402f8c5b04de3acc5f5823100ba04f4631805918ce0184218842b18e231a403e8e0a80bb01646338023005604d4265812d18dd016663583bb0032017c62d826f17d608c4759802b1dd601641ee842d18e21c1c2ec80c118ba01ec14680cb00ba314c095883701c104ae0c9813b18c5030602f8c5b17d60064118826f085a3acc1ee87070bb23bac63883bb00b2076c0608c63052604ac09d8c531f2e01e403e8c5518d20dec125876f0f5a09040a083f68277008c0158bc7031a06540c38c5518de315c7a7867b0dd205ac28c814e8257017c62d8073085a2fac1ee801904de08c475980e180aa1f9c38b806c8183017c62d81db00e610b45f583dd003209bc1188eb300aa008c01580c11d463d5c3b084a502760862060c42d17d60f7400c805f18b609bc11880230056064c62980c104321d9c74387170e16001c09a84a51f4903060c9823880bf00647598beb00be09ac148828918e2317463584310ce2038463383dd018231643d4812b0bb21922095cbeb00323acc02f826b052231c41448c5d18d6038463383dd0182316414a843100e6318409586df0c22184c090c6330d010386635805f052231c406480191d662fac5cf85f518ca0ee40fe8c68818300f4119806b0e2e1dac816405f80be31aa05cc0e118c1017e00c8beb0172319c216805f0bb217bc63882730ce20304090823318b21ea432441219d662fac1898037000e00fc01e880318ca31643cf85d503ba1dec103824905410306338842d17d60f7475987170e421e5c3df854e80bf02e46338019052a2fac015907918b200f411983130e3e1dec7c1822505ea017a05cc5f503d217d4015844700bd00665f58c5f003202e462d85f505c502e66358c5f003201840158121017210c42158c7118d20a1c03e80ca817308ec09080b918ba09d40398beb18c231ac1098c5f003201840d3805500563a8c3b0908705a2030463882870e821ddc065425798c608fe16a8fe08183317c0d380b918ba09d4635821317d6015411d80731d461d8484387330ee21cd43c681db01820a143278241066e318a11dc0b918ba076c6308c5f034e02a4395828506c61d0415e82b518e219bc1248772824302e462e81db04ea2fac6308c6b0426317c00c81a700aa03242148445088e31bc63880c101c3352c0ca8c52818301cc39a87330f1a1dc432482170cde092415c40b997d602e4630822f18b231ac1098c5f0032018402a802b1e2e048411d914f088a10fc223866f06d20d8c6328c6f18d231c462b8c6307c601d413e81891c0102e6635821318be006403081a7005631840608f17017210a4222843f088e31646378c6918e2075c03a90d704fa39ac11f8e9e81833184635821318be006403081a717d601540158c5d00e609d474887611cd6038406080cb085211143998c6f047f352c8608c52818301f4060885a81c33174039821317d60154143828518e2318c39587868183179c2f68628817331ac62f801900c22fac0158f170242453c21f866f18ca31a401f83e314a1006605c8c67034e2fac0158c6b04260f74216801918d23bf475087b901c2317403d8f171e22316c11f80c10cde19f422e8c7120aa09f4151914f045e316211fc05d18a62fac11f870f04f60b4a11fc18703260a9a070cc67034e2fac635801918d23bf43cf8e6b047e038462d8275210e095c387823985a232a462940e18472006405c802b01c108fe11c801918d2319c63580b9005608fc62d80e19bca0384314423f834e2fac77e87991d4e076c13a870f0e823184638872b042e0a14766401998ce31ac2168beb07ba084c05c81a700aa008c015807d1e22316c00c823f0182317415e874118c20a146388c630e563f1c75087610786207c252813b85a20b5409d40c18056030478b423f817200ac03e8f1118b6319c0d3823f18e20a1c065805d18a637d412bc42d17d6084c02a8c6106c6318c39582d51f8e1d84843423f885a2fac1ee8213034e015413e82a3045e3164630836906c6315c6318189024231743988fc71d42345a090c2810241006605c802b00fa3c4462d8c6b18ce2fac33e8c7104fa0a8c1178c59047e0abc00c8e36847f19f46388c6b0cfe2f1c3748beb04fa0a8c1178c590476317419c8c6f085a084c0d38e4f1aae319211dc281108102e663381a717d60324214823b0dce095c05c8741057a31c4635866f047e316c740860304ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc5f580550fce3a3438b8003007e01b474b8c6507ba129402c400d801600546298019019a02dc5f58055046208bc62f8c5918c2039c1b18c6b18ae061c00887e71d461c5c7508b33001a31940038003167e3a5c10a84a5100601667ee8c6680230054629801901ce315c0c3807300e23c8c02c400d8032033405b80b1015e2fac0118bc7166601a463283e707ba17540298c6d18ce3c0436f85811fba0e0418682c715bd002e00a8c530032033405b8beb00aa318c0c9800d18be31ac0058c5b05aa39d40088c588017003462f800b18c6017e5f5880d18b200f400c82e3002a314c6358193019a015475e8d0103ce31742f98fc70e362ce2006c00b17d60034119823100d631640ee8c5a801b00640668beb002a314c6318193001a43e462d400d80162fac006803d18b201760ee8019016a088a006c01518a6318c0c98beb00aa00640668e8d0016318c00a8c53003202d40398001001a317402e8c5903be01ac02f87171d0e02e48b48c5a81730b5410c406b803202d45f582310446316a02fc019019a019c5f5405d801600546298c6317d608cc02e8c5b05aa216202ec5bb0017318c02e8c5b00d602e46328c6b004601cc62e81e500ea31a400c80b11782316400582d1002a314c0c980cd17d6017c05f8c5e8183167c08240bf824639dc68a40b980d6002c00082d1002a314c0c98019019a2fac63583e3210201a2035c01518a6064c00c80cd016a2fac02a87e71d461c5c7508c6b00be01ac62f8c65025a08cc62c90cf20f2319c2ec81cc80d70054629819317d6015400c80cd0fce1c5c05b80b1015e008c5e3805f18be03a463082df05d6018462c8f71173e319a030c1dd1f5d017e16b8bea80bb0b4400a8c5318c6064c00c80cd016e2fac02a90f91cea08c462c8c5f18d6004602c87e71d462cfc38b8761000600445998069043e31941ee85d90b02319a02cc01918d6005462980cd17d601cc0058c5d0246453c70a8c650e3a2cca00ac05d18b6017c7858059003200540738c57019a2fac02a8061045e316463082e518c6062413d87e700e642a2030c06106b6017462d80591d0e017c1688e6718ba1f6400c801501ce315c635822b094a03345f5905b18b239d48a88f0b014e09f46318c7114461be43758c6f0b1e1572030c05d18b60164743805f05a2399c62e822b0d9e006400a80e718ae31ac05a8beb178e223415686f11a72075425a821918da029c75a405f802a08ac5f5806118b60b8c365805e80c3006400a80e718ae08ac0308c67099631bc0c58c6b085e12fc636859117d60f9c8aa8059019a01544e38abf10e608443f3406180b21e5c00c801501ce315c635822b094a03345f5802307ba10b48388b9518e231a430e8c5d04ea1e6c0c582f880bf01643cb8019002a31ac11584a5016a2fac5e382e30bb243142638c671e16411202cc01504562fac5e3805918b60b8c365805f18da12d47298ebd00b23ef202fc22b00322fac00a805918b60b8c365871718d6033405880af00462f1c1f3828316663164632880d03ba0bcc7d740598f961ed438b8019002a039c62b8c6b045612940668beb00b208bc62c8c6100be31b41f3859108c62ccc279803718ca120c8a785d518ba3c0413a8c67085a1e6c2f2872a80bf006400a80e718ae31ac1158beb004600ac5e384bf09761b7c0938c6718de173c1ee882f0cde16e43064059803200540738c5718d608ac25280cd17d63d6463684bf0976319c637842d0316016413d8c611c76318a00ac22b002a319c25f8c6d17d6017c1f38c6a80bf08ac00a8c67099631bc25f8c6d17d6317c02e8c5b0032033412587b918d610bc2c5845b08c2060c82a86711d35005611584a500be1c5c3cb820d18be017462d826f17d600641188e87004631ac074842d077e005410c82d11e59017e011802b02662fac62f805d18b608c411584a50032033405880af00462f1c16886cf00be31bc26284bb18da0f7c141806b18b200fc06081e11f5e319202fc26f17d608c400c843900b2062c62b904918f20c4c2fb80071f4a1d9a02cc019019a2fac02a8c6b07ba016202ec02300562ebc09940599eae0004189401980b2319c0708019088a02e4637401980b2319c5f5801900be316c11880e10276314c0c98c630056063462a807900c206546378e0b18e231ac338903b18ba01741378eb3017e1c5c38f8e870ef63a4415087fd0bb2092462c8e5b07a504ee02e822a817f0174635805918ce2fac00c805f18b608c40968fdd18c90176635805918ce01845f5801900be316c1188eb3005604ec631903b18ba01742ec8e911d0e1c5c05f84bf1eb231b205fcbeb0032017c62d823118d600ac02c8c6700c204ec631903b18ba01742ec8e911d0e1c5c0968c6501c2314c0c6819518aa31bc03c84c3096e032c4c3820a80bb04ec63180e118d601646338beb0032017c62d805d18a6065463784b718da160405f405d98d6017402c8c6700be316c00c8eb317d612fc2658c6d18de0f9c2c583b9049631a43dc845b0306415209dc0e100b2319c0c9819705fd0386635805d00b2319c030801900be316c1378beb04623acc011802b027631740708c65007e0f8c0968ba30e2e01d40068e8718d2086421f82d12076095a070c05918ce0e0409d8c5d00f631ac02c8c6700c2006401580e1079a40ec06583cb18c6) (q (ReplayFast.packedGroup 6 0xdfe3158ae886f71b3c931437984da49321bacb6516e215345b64365a1e624421b0ce0d08450d7e3108627088e45ca0adc0e31fb5029e29280a681a303440ad433f831a352219cce990ec23d947db4083849a020a189c04d0706105c1d9430d832e1bb443642ff85fe28c41ef83db07ae310a17fcc4905fe0f941f08c4685ff37141f38c3e851f43b46d84229851e08a217cc39d09da368a17bc36123210bd63d38dda85e71f1431f871102510bc627c823f1ca90bbe2a686f285d718dc6db42e58d760ef42d682150bc10b8e35c8b6285af15d47cf42758c8209d20c3c4670d5a13b436c85951036206441187c10f921f942468e23095e11b42c98047030e043406f873b1e690b4e82986d6856f14f471e42a79c1a1082152c53d0b490a8e2d685de854313bc4a6429f82161242148c6cb09ad0a267d9852a81970a24065857719550a262ba8f8885070bc41fe80cb050315cc53e427d8c4e1884146866c84eb201c339405d8c820172136c26d09d24942136c8e909c623aa133c913243623fa12ec53f0939095e7df84d2849716c48f4424189ae03d49254207840e1bfa11fc46f1ffe127402883b300620e1c1c084d109ae06a40999143215508ee3168aa0847310b422e422b808a0e7c3ca80848447139c88a4209840a082431b8ee0843f0c5c4dc421d862e26da10dcaf5062e298210cc42d101d084e0c381b684232c7c2bd865a841b17bc61e420b8d8a15ac33486fa840f0dbc1b68b250df907f66218407188107a60f481fd139d080e1ce8a5883fb27340f48397139107a64e189cc83cf194c8b141e59e7a1bfa0edc32b066e2cd20ebcd051ce63d320dac0ef0e71013e027804b02fd069e02a823104de3a320c9c5650b51060e31b8bee82d703dc0aac199029d051e02480988287180431f87148283239455b413d8c4e099c22190ca827711448ac412d8c5e3032095c6370c6904a62298672824f1fac3be868b0b89041629f91f28203194c37e40e18cae3dda05fc39d0b8502e631e826881630d147ca40ab80fa110483040a7834a48ba052c8570c4501ae1de85e280c306840aa405f855e0db202ec5ad182101663158ffd1a3e188201ec46f1b3100de31d85d680571cec087402989c6473a012c6311b6d008e34786e880330fec7c540178c7a293200ac29320c9004606f8f98801b013455a400b87f200163178fce80070034168801118b600546298003003200144068c59206240ba002c00b00090036005801901d2004462d8003002a314c00c802518c6003462e903118b20774014400d804a318c0088c5b001a00546298beb0016006406680230056079400b8c551dce00dc01e8c5904a6080a012c01918d6004462d800d002a314c5f580030156029c066827f0f1231c4033871716fa43ba00bd0691c5e37a429b8ba68023318400a8c5317d6002c00c80cd0022316401e800304f6318c1378c5f06c60034011802b060e0b447738c5520d2436c6f44011800609bc5ce400d80062fac0068c5b04de09f413d8275045e317c6388c6318ba316463083630cfa094c15b400d800602ac5f5800d18c609c462f8c6b05ae017a006c00301560032005c0030032039c62f827118c609b462e827318e209bc6f08c5a800b03a400c400380063b0c6338c6b086210ac74d40038016001462d8003001b3d0c00a8c530032033405a8beb044608a472f8c590466317c07385f518d6315c6338017101d000e00a8c53000604ac00180b90e2e1e5c3b5800b000a316c006801118be016417782f700ba319c0308c59205a31740f280251c5d018600c9049016a02c40578023178e07740308c650286073202ec01920920054629819518de063462a8beb178e04a47ea85f880b30064001801518a6063462a800b000a316c006801118be033405a8beb004600ac02c8c5d1e0e3f3202cd06903824092001c00b000a316c006801518a600640668beb00aa3a34001803d167e3164168805c801b008c0158bc700e601d40388c5d18d231540f28e2f1bd218c428f86e8800b002c00a8c5317d6008c00680a518b2001438e870918c201641ad836518ae061c0da8e8f02ae01c4080405997d600ac0528c5903ae006406680b50016003400287171d0e0864168805918be3c1c62e821b002a314c0359025168a063462a40a5801a002c00a8c53003203345f5805918be02941ad80050e3a1c7c05f87090ef6315c14f8187064e06d2002c00d003203345f580670172000400240bf86ca3182052c05918be0034005801518a6006405a8beb005601ac0028195030e31bc62b904901721c5c3908e870f7e02946338eeb1e7e31c2052c019002a314c0c38c5720920654637818d18aa003400580b7016202bc5f58023178e3f5405280bf18ca17f433881470bfd02fe0298381006a07540f0821b099217647a440a580320054629818718ae41240ca8c6f17d60f8c1f380a518c902e600c801518a6061c62b9049032a31bc0668beb166601b46328c7907ce319c052d16f18d9001602c8c5f001a00546298019019a02dc5f580550fce3a8c746878f0e2e1d8400284a500da086c1de909080d700546298019019a2fac0398071014a317462a912d0ec90166006800b002a314c00c80cd17d6039c62b81870eca31841688363002201cc0388f1c80230054629801901ce315c0c38c6b019a) (ReplayFast.packedGroup 6 0x38c13241a38ac6068a48ac30b1ff5068e0d186fe9227280418c8aac92133b1454349078216000a481c1bb10dd240618b8323141923fe4c78323134923be07a8fac91d7023c21148e98fba2c6a32ec34b0cba431a470c3a511c1224633685268b4f3b14448421f843e269a273c5a709cd23862d883ad10d105be35185b302dd029684180a4918b1954864434da3a609920e7c0b7018e073a0bfc6c9069a05fa447c91509da2402446c5310dd118d631a8baa829306ec29b814921390a0623b828090e721cc18b8323130914be26d8fbf0a5d21ce4cb8319130521b618d8327130921a635284750b19139e4ea84e713ad219e274888e90c70e048fd4861996a127a42ec6a90a9638a242dc8af09c622c242cc31716391126852844922c5061e2a68186908315848ee483b862e2c8a164c2c91551165627b8594906f158430748319d4a3fec52181ab22d520ae2a090fa856f137415b43ff87fe18822f1c3750a9615445b345158a6e4052198c5430a290cae33086630ea1076e1958ab10656076c56e432b8bc60cac1988ac285670acc7e748299f4e384a413c19b0271072605b80c7039117fe1b385fe881310244138407080a324a413cda9081632520fec1fd189610142058bf88813325c6da84091b55207e42e87ce82ff15b437f4089811205fa407c325129120361928968900f1e2c43c47658eca259a108c3d30421200e19289648c9f20ec32746bb90761aea26bc83b09ad19b641d866c8b7f20ec2df45ff907617fa306c83b0c190d7e41d835e850720ec14140cb9076032a103c83b040d02ae41d80aa900320ec71c40e190760382108c83b0421003641d800c8fff20ec5e04015907600523fec83b16d11fee41d88ee8b1b20ec2c647f390763fba3eec83b16551f3e41d8b1e8f8720ec59347af90762c923d4c83b15690cce41d8332858f20ec16347a7907648ea3cfc83b21451e7641d903a8f3720ec83342a990760aa20e1c83b03851e6641d8e0a8f2b20ec71b4475907611d23c7c96d064a298a3c6cccd19aa12b4651478b821622aa190c32112be0c9452242d78ae21e2a159ce0d0c01040641d85370ca618ac69e90110d1e0b5c0808b1f05661a0230cc56322d50fe632985630eb6186479086970d920fe48128c4e8f17476c29b8bbf0c2f185c7aa4789918a0c5c455475f8a621d7a3bfc689017d1df631e8f548d0b0c944a74683873a0be434186851a6e170a3bdd1e51fe51bbe0fb8e6e8a2b0254377817f07de14523bcc5b9161519662a18c12878f19641e347778c5e36fa3bac4fb1f51196618c831713e50f1e502832314650ac641d90af1cb206ac32c86c50c5616e41e38ad91b1e37f481d8b0b05621a023b9c83b0d8a42b410586ff052642ca3b8c02f0f851d9e8f291a88c5316e432f86288ecb0c6c576409f813e218c025823a8d2b2d849208b768c3314c42b1869b0d2a149c30c875a8ec71a7c3b0c83b1e5d1d7e2b185a28eb7158c37d47538a6a3c6a3a7d21902511d2e32f90ac811302240c04035907601dc774803508ea0e8e1d1825c8e8b446c36a4135945604d20fec1fd17ed1d0e1ec8d6c873f0ddc1cf47418a72141239cd16d02521cd62a392148e67139c6be47318a8a1ba2397c53120211cae29990048e3f08bc674470f885a0efa385c5611c9502e604a80b88e0f062c0db46fd8b5a485a37bc5390b451bd632f91888de704b434d8ff88ddb138c71146e58466308a146c6210c4e0a3469c43eb8b5a0faa108c211163e3eea36fc40710011b464f289f68d171a2c43046bb80f24612345cc7d02be056463a467f8dca168a33dc6fb06b1021e043845e8a4314842208aae88773d4c09243c388760f0a26bc6cf09ae440434e867a810f3b04043467b95fe282a1e2c071078919b623f847d0069169e27184ed13bd0aee0738367057508fe303823e84fb16cc2d3827c8b8f33f476885d687d71fbc3d287f30b8e0fac11785e0883b10747ed466986360c5c4a2465b9f561c02327c07b22e919360388eec8c9712a419f41a38346295231acba5176d15262a5854916d5187e19283231259183e23b84d48c1b0b1c4e945ff8dfa2c9437f45fd82f2436c03045f9949623ca2fbc443219117d62d6877e8be71b242b186fe8aef22ac45a84eb115d08fe30486c108de13e48ff85771caa33ec11f83a314c917ae0d281508bd309cc6598e648bcb114c33c45e386622be22efc65f1f9d16fe16380350b7e42aa289c3ef0a2517762b48bda8b8b0e241dc903f1b8d16ee51b84ef1465047601880210239169e3318fce8b4b014c2ea8f008b2b11bc80b45938bce16022bfc9031106042c45e4261857a098212bc47704ad15e65848959021628fa12bc2570a4d15de3608cfb09ad09de13d82771aa5095e23b82572029157e5728561176a169a2aec4bb1f7e40522a7c6531b9114668c08317064a2562286cdd71bb2328462884071d9d03460c280d089a70614470400f81be003a267c0df1579132e35991de89931a9465844c78c56303a262c405201513062169096896b095481e425984b2391218fc249063d12be29f923888db033c689445d855e323a210c4a7172d10560ac8b9087f318ac5c243f78c6e1b421ebc5331e2905ae0b3816a87a71b1c2bc43c78c5635ea1e2c43915350b261648a2e878318ac48443a18c6647521c3c4291675))) (q (q (ReplayFast.packedGroup 6 0x1b4c4958a3110932d5c2ccc29510a903660d889350c3e1b4c3a280d8892f1a8c11d84972021036642986af0dae208c3f288210e2224d41ad80d9128624e442588490f25036630f863b0da643f41d689211a020e5442986af0dae208c3f288210f4a06c44928a6f10ca295c8b88e5717fe16641f6818b0872018c8ac80d9046634ca492c6d30c3e18ec87e83951456214c35786d710461f9440d87b1124a2984518898f194d2496369863b21fa0e5436b881b0f621dfc227898e90ab09a403f921f0825214e515893e8e8b11741578d0103670c2c38941b1836206cc2f4c317124906ce19281b19456187c124893506b62b844d1885310aa2664491899513361b6c357844f10461f940bd81b1036617a44d382af0306268442e8733135628cc4cf45e98db6208c3f2844f22b217a43a24a3b8ca62e1a516c4f1145928ce319823b0ca63ff42a78a94946311448b88a5e945f351c61c82331b0d257e0e380e084a309444af4a2b8d4618b480c46998d3229e2495ca9109e2298230fc61f125527fe53684f114ad21e65f3887893bb23c46dd408781aa021a4e7c653139e0e0c7fe49cf8ca627fc7fe48f98ae21d2a14fcec5053e26822bcc4911d8a15e418b8a868ccf18b411d85b32422388434a866711f2091c44047f98ff204a41abc3ef06ad26fe2f68dfd1ff92416045809106560ffa47ac90511e926ce4ee89be845f30e46a3822f046635946c3867d1b1126c60a98151005e031412389ce935b26c44d689b3144f13bc76249918de22b024c6cb011a850d960ca83648c4700bc311837f048d1a565c38ffd048e032486444df848a04f2130c4df159626444c68695131102ee03d8077015e02ec1304a0f8dca21b24c9c92913a202044c94a0d9a62307c1168c2a941716e41594a058b72197c70891889407199c332875093cf1f844048738857f012c15f49cd8c56422a273c9cd0c29137e27389e713c2137c4ed474f8ca616cc5c3837f20b216dc12343498692053234ac74f194d11d623a8694939f273c1e04a01957637a40d2870091f3008400f86670cca091c200862691e323e44784805990632445fe8c8d18e6201464d462581c2188a1ffc62500f61d841ff878093ff227c2008701018e3eaa4fec62f1bd927e67628a1693ef137426c837893e7151c31f86f28b7b0ee47a0862083db14fc78d4033877207b401985bc89cb13747d084e491cb03248e245bd8b7a0f020edc28f03b505065678141066e239457149219bbe098a23ac47512422e6a12bc56104ad24861cb839b171511d61cc839b17010f365c48920817b1a6c05e847483db0f3486883b9019207b21e0c62b078218824f8c6c70cca480a4f7cec9176127b60ca8d0a84eb1ac413a49d387fa3f0243dca9f079a274c26a474390f61d0a48cc91913da0f941f38d9093db30b41f08c2892332464617468b8d162fb24f2c5e717c9277e3658e1b04810d7e2d9862d06bd275e1dc90d11ff921fe5a98bc9199d21f643f888310fa217444244c98b7213224e9c0c71cf50ed601883b492432dec5ad845316e523c647888e708a623b2345c68b045e248248bc57d11f2237c6ec48fb9386274a47cc8fb122e114447c49d59c1a41747fe49cf9802100244acd01041a2e1a2fcc9cf1835139627285f890cf219c44a48fb889e115447d44e5949613924c3cda7130d220611d87a91ed521ee43d8c2107ca35b243dc3e707c2307243cc87902772204441813b10f5274e6d991111871273e6af83dd1ac5273670685ed1ff927260738af28c4b188c312807d0ec11b9637290e7183208c46a046e59ab21b9469a49c79832353c1ee8d4c936f0ebc17f49199b2636523a1cc231ade0f8c6ba424f9a5a322c1278d528bc7178c61083db183d178e1ef83e71ae115263a1911886eb178c1ba854916e91d0e3a183e307ba35aa3a1c7431ae1000e01d80390005243606b81b885fb115417e428f851e26dc87a8c3689cb2464272890c9387270c61b83db1869270e1ef910e9383409c82e91da930f261c6d649b9889e2e324dbd0e907aa30ca4d2c0c91d5d0bf691186788443088417e498f82c6104a4c3cc3907b236ca4c2c39b244e4632180caa306011cd65bf873521c11fce3f982c7215525a655285a892cf1b243ad477f89e205ec7138de286ab10bc1aa468989fe35922e1c7eb0f82170c344848e859b1dfc166479388a604a4653916d0cf232cc139818b1cf91dee271877a86630424198469989de2982341c63b153913b690588b4895f037c3c943b789da1a0a041c0cf01050aee0ee83b68433035c10c41a38d32068a142c28505750e3e23984ae827b04f431142f180620e3a0d3c6c105e1036606c81a686ab036c1aa428388ee0a0a008c18b00210ede00f83b692bf036468e493381c6362a46ec631154d0c5618a88a691b7237427788da89c3232427184e083471a740d18c4e920b13bc4824331872a0cc20a4c0b302910afe12d82be9257247c499892a92b32b4c2768ac892670c6449947a78216123231acba10c6908461e98211016607043d34921990231dc63f8cf890db21b44908323124525364fe8a0e9293252418c831713d925264ff8323145124b656b84ed159924064808a3b063227e2400c0b5016602dc0e0835910010c7e501831f15ce27c2186c43d0619247e193831b13dd0d361a68262923b) (ReplayFast.packedGroup 6 0x5fc4748a0281b3018c31686a324ae06cc103823b0b66223409e83950da6184c366828122760d8c1b482ad02621b6c40d87c101b20c5c4d64131847638840a986d30c2626fc1ca85b31bf2018c36d881b0f8204c416f8cdd08ca122c66c41318d9a046436986010d160cac44281430a8e06b42d481310a090a0692b822784d2056c026821f86e20b747d142078b6608ec35183f702b60134875886f07420b741738ef683d70d1436482068367030c31686a304761b4c44681418b6618b430992110d2a198433190c9048e189a061c5b7047618b435185b3111a264454a83c080c7018c061925502822522061c14100c61b4c316823b0b660e5436285cd03d604f412186d5043e030c36d87450365087e564895922562b420f5c5cd03d6018c36985bb112a184c2d989bf0de907ae0a0823b072a1b1436980630b76244c0f5814104760e5436285cd0da6018c2dd889512263aec36980c30c260b2c4df8323093d07ae4968ad7158a166436d414184760e5403181eb0b6618ec14081410d5e1b4c113813d04861b5410f86d685071cc414146d5847615e44e78026843f1b7410f83170da90b2e5c981b390361f0457b81b30b320b2a36ec9a7133616644d145cd8b9a018a36ac9b50b3226ba2e6c6a30c5a4392140c1eb2372018a113c6dd03d721cc0a0c281044e050435780630da608ec44a83950c261a6436a86d7064607ac4df9255093e173427885991421127e2d986f51b3e166450b8a1b1422115442e41eb8da6018c11382810d3208ec30983ad074a37e42a086a308e21bb426e849f0666292c08889df03d61b2c5c380ad24951bb6031828124aa050435786d50dae0c8c41087a50476018c34c8395112a17342cc884b14211b5603182270502050419192551145199e36986128503199c031814123722bac35786d50502018c1138667237208ec1ca81410dda1d1618b873190361f04398859915fa3b1457d473196263b1458346ed8d5e1b5440d87c1072a0c5c141417982f209541b84283962e3b1458442818dba199a131c281161e14dc4e982830fba090c13146dd8d06018a333c063044e1a6411d83950c5a050435186dd21ca199a36ec3231139199e35786d50646206c3e086670dba16644fc8a148dbb287c7628a248ccf238c50e422780c61b7403186d30cce180c2db82270c6608ec2d98579004e0c2438986831136273a333c0630da616ee3a780268597242453c422f93ea0c6451a414180c618b46db822f0da616ec11d83950d5e1b1433386d710361f045c986d3061208ec1ca85b3112a1a8c2458e2308ca184c71092110596281434f83510d9605044c646c580c61a663169264845f1b4c2dd830900c608bc175831e845f1b4c2d98063004e194c11d862d0c420e0c612860310b6141411745bb84760e5431686af00c61a8c36992570b7615e46db866794f2299c53b85990dad15e63168db70af116ee31680630d46495c369848317261b4c03184830af218b4351925704760e5435786d510361f0476290e5150e06cc542859990421c4440d87b10ff115e631686a3004e43943298fe70ccd018e03189350476187c15783f708ba090c7ed815b016627345554491914e0a7e18d887480c70a7c031840f864a0c5c4a3429f80c6082e498831b145106c6105865f0d8a177c3ad90c880c71b4c309823b00c63884908862d0b6624d435181b105960a7c248840f0a3112463698b5f0d961a7c23b8730881f1abc36b88190f060b0464c88230fca2084388835b064a0c5c4ab884f0f26254214fc06303621abc36b88210f4a206c3e087b10da6184c2ec823b072a2e4c14f8a9114c2250c5378a790efe113c37684911d8a057c1f48f19081d0a7e36981b100c62e4c11d86af0dae20843d28395112a0a7c8bc884b12ad0a7e491831b132d06c611d8063072a18b435181b1111a0a7c65b8325062e13bc4a7429f8d5e1b5c40d87c1064a32dc18b8ec512a906c635786d710421c443698613112a18b42d980630d46187c44689bf03621a6442d85bb23960c6c31f8939204624da0d8c23b00c61abc36b881b0f820e540d981b10af229e20d8c6af0dae206c3d8862d036245e20d9ca671d8a29aa0d8c4510ea903663e0899d1332248c277888d053d018e36989350c3e018c22e8d0103620abc0d9406381b228ac03185990e8a13c44074745864a252a2ccc06301b228ac3a2859909e2200a3a2c6af0dae206c3d880630c3e18ec06c8a2b0e8a13c4192896b08a61d523a2c6af0dae206c3d8863b0e8a1d54228880c8eab1b4c424406380c61b6c41087a50c3e18ec36990fd075a2484680839501b206c43aa88531096200a429c32512e5212e22a83ed22b208cc1188d328eab03640318a2b0b330c944b840638db6206c3d8861f0c7624d436990fd072a03640d88a2b06b61d542cc880f0db6208c3f288210f4a206c3d8824900c516663698ad3157e11442cc47558db6206c3d886d30c3e18ec87e839501b206c449a824906b6212c3aa832512d6114c2cc47558db6208c3f288210f4a206c3d880638efe113c8f583ed0826062c03183250ea9212e06c8a2b101a28ac30f80d90c761b6c40d87450d5e1ec4425829508a22d5a425c6d310aa11443a2c32512fd036606c88a48b3316648ac40d9945606c449a861f0da61abc36b881b0f6203643a289ff0c76)) (q (ReplayFast.packedGroup 6 0x3aec41187e510421e9440d87b10fd622d41db813d14b1081e185837283eb0abc74183291d72442a0d8c1b103ea064c3188ebb10421c4440d87b10a32255c22981290bca47f431f829504d201fc20883ef1f9e28f418d894083eb07d40d88183055e18c475d88191bce255c0d9893d0407475c6c241f58362064c49d83b712ad06c60a081b083670c6c45341b1832624ec1509178832724e418d8a3482831a940a04181806e22da0a0c631203102464a68091006e187c2a086a52022346a09ec5f50325024675d881b036200dc0488323027a0c8c75d881b0fd60c5c0fb85cb14120e7450340919d76206c3f586a9112e02440a0899b030226720a0cebb10360c643f59089146e0e741174091912e3aec40d8091028106c601b8900835b1904811419389e247ac22783990a9615342068f1907d102460fa809083030be41ce86d10b95050675d881b10da23fc09e8323133a266c15b91e4827b1fac4c48983131602ee1ce82cc81231fac19185cb012248b45334091a47e080a044c2730e19018e185836c808713bc87840378da6018c0218193035a16c401b86030176022466583a5058e1b342d8830f04422382045c15b12d23f6a044c193035a010c36980890c7616c401b86030362197c2ef9099201e022c47c82691e0a4322045c4ff061e2d7c4ee4089832606b42d880372422388402186030176018c369808909ba09b404889bf061e297447a8825011604f48648ffd0c7e17bc41983530a8e0ca447e40918c0618ec13684dd017616c401b86cd0d461b4c23b8a5d104a3ed45728841106e17742e28fbf04860602044c0430da6064c30185b1035a00dc71083950176018c36686db10361f041878a5d040e26fc0a088dd012214f404580890a0a403c12a8ffd145e17bc4f185a7136637aa048c6db0da606ca045c9bf1c4214f40448091201e022c83b8ffd06f60caa0c0c537120a06048848268836706cc1654207835a1a0c0a041c98f5222420d9c3170391064e03181930da608ec0d986128393206c3e08282836716cc31686c90d46197451d86530c421bec72785211c1e34e20d6c043063d064e0a086d3004e184a0bcd023244a053631f8b6e82930ef464f413b9bf208ec0b7813a828716cc3168627118a2e1a05ec6cf0a6202f42ae88408283010c49a413d8392064a09dc3ad074a1fca098c4bb05f503661918898818729247d682fa817b14c4385404380c637e411d85b30186010c1d283ad058e42ac525823b00860e946fc8063075a16cc31686a3017a163424986e8817b010c3698613092e030c03186d30476010c30981e70b660e946fc83ad058e42ac06c862d0b7a15e405e82af0cfa26c431181310afa36f46d98dbb18720f741ba41319b9a15f41b48507022a31ec46f83c71baa21f205ec6d30476010c309857900c6079c06c83ad074a16cc6fc862d0d4604c413484df0286056c05e860d10dd04c6369823b0c2616cc31680d9152a189c84180630b66010c11d83a51bf20eb416390ab01861b4c28386e510e5036611d8043074a37e403183ad058e11c466e85330da634ac30940438da6030c41280630da6010c09d813101861b4c28489dc808708ec71092110b6618b436980d90af2010c44d89c90572050407290db0de242fc31340438da603642bc823b02821b4c061850901b204c436985790c26052429b8157047638849088df906b62974909813d038205a41958b871afe010a09ec23b03020dac0268e2f1101036631686a30dd20364301809f0476045c0988e212422030c2d9862d00c61b4c2a2813d1136272415c86f106de02cc5c38dbf0652053431f85091cba31ec442413d8c5a16cc301823b24220db41b98e2f035e189c5c38e4f0a3618fc05685ef0a1229cc0d641318476388406180630da6142452e81310276184c0d98e0f0d9a092411d8e210b6618b429b813d137e081c1b1836904aa05e42fe8de9018e069486490a509b2237c48b850c840f08ec31686a304d20244499821e836718b435186e9026208ec06180630da604ec30986cd1c42297428483950b6618b435185450db620843888227052a0da41568fdb0366337416f82e1040e0acc31f86750a31081e6fc84d50522145c2b9835e8367206c3e0854508ca14742458c7b12ea25bc2cc8976827715e410341318c5a1a8c374806301b2180c11d8e2114ba030c36981310a6e0502098c6cd0c0608ec28492110b6618b4351809f0a8a04c427387790c7e198c2f782470c4e147c28d8cdd05ba04ec0d79073035b1b94130413b86e231ec14a813b078d04c6563847705c20a3472784d481b308ec36980c30a1248442d9862d0c26029436985bb1322283a061ca2b01b2137431686a324ae16cc11d8df900c61b4c06181ad03661ba40988143111a0ab409e8667137e045c47a8379050206fc2ce8367065633244e182e7900e1d92140c36f0686064c3ce41ad80c61b4c06c80c309ba18b435192570b6608ec6fc861306f21b3430f86e9050222341b482ad137e06b431086011c9e0ba44fb41ad97660caa061c62d0d46495c10380c281b328ac0318df9036604c436980d90c5a08ec351925702860ab42d9888d027a44ec14a8df90262081c37481170c2638840a981ad06ce21e20d6c36f037e16842ce832b198e421453f8b1112f5050e134815b06e504c61a291630892) (ReplayFast.packedGroup 6 0x80610081ff0f010d3607691248007000c034434791160c5c444433d9ae612a467641e18d3e078408187fe867328ec3298633156616cc79086330d46175c727901086671b944c9880486570ae4437420b84161a5216fc2df0c6a2ea218fc39920461fb42e5414d903620643ea8de702990c362f6905c85f710ac2028e9c84730f5411c42f98e7a1e5c25684391cc644a216fc63513dd08ce16f823305f208b450684ab18110be660a84ab180d08ce69882330462338216fc2df0956339438f8c0a85eb4584106868085df00741da42eb81ce0af216fca0d1a7d08a61148c3d1c7d030e36480c322fd06ae34b81aa85ab357c21c8d6685931ab48e642659fea3b1c1324149939627a44f0899310ce0522112c63b2106089466180b506990aee1b382b9923a0d32155c5350ef90a2e3198cc30576089210fc4f70079087682c86248417186c30e8a4e825b16cc09642098c8238aa0eec1dd014907e61128771067907b6494831b1375042e510810b125d07061de918d07d61f1205cc0b9110e07dc44b41bb89fa39220d5c69b0d3a0b22097c12f0b7d064e1cc82f50be905f613d83330752044c25141018cd22904192895a81a707bc24e40c5879a2eec4dc8b7a817307e49184093868a17ca047c791073d023603d807704c9018e031820b011e170404980950c5e02e404682088127112c652408d8a86024c8c5406380460c7a027c47701a5008e01181ed0201008e04781010da6170402780230c7a38c42a1909500c606ec0e081ab03261f3a031c5430c7a38c46fd8095204205f407b8063157604b437c8ff88047013c04781010a86170404681bb038234bc06280230bfe1ff468d4207840e27b466f4207831a0644679408d8da6081c2e08205009e0b54145808f0202150c3698363018a1ba45e78bd10da208740468e331ca244e407b8a5c843b150c3748363068e207c15c83d317ba164410f40c582021b4c2e0910480c7008c37f81a51bd21494211404f811e04042a18063018a08741b3908d0172329472681df009e3f4210ec0630da617040d5c30b00be1852062c08f0202018c369821d012a150c0be82af10de393484640638da6087404781010c5e38c465686d3100203140d5806305560b7c05587af0c410b7e04781010da618bc71880c50356460a062c08f020218bc7188cad1002170414582050a86404416f80c506b206ec7698be1179e2f44368858f17b90b7e080808f0c5e38c465688010da6018c16a81bb01c22f643ca42d58da6460a145c08f0202150c0e282d50516023c369916b0ac615ac2b691c3011a207c48a428b812a05f48b581a5216e07142a1809502fa18f42928e08835706ac1ac828b052640e216ac08f0da60c2c418421d8b821852080c1010417170468d41f590461f94410871110361ec47f287928203023c36985c10202023c36985c10122082c84782af00c607d44d28fe7002a1a9a105c2050121064e3178a0317b1060672e89f31059023e49a82eb0c3e124404786af0415023e10e81930dae206c3e0808f064a0c5c16f8788811f206c3f5808f072a172c0fb8180843b0b5410e40cb8c7a14d41fd87530d261a442938fdf025a069447580e0811f18f429a83fb0ea6109484a868f0d22023c313824301950bae0f6819285d30c2c02f414d9b0a053484942d5832618bc7d882d50f110b7e4aa82b712a50b5675d881b05a60c5c49d85830b910b4e43b83250921082e207820a859b1a4406942cb88e2034e0968ff90c7e034a0c9c5c103250ade1cd8a26856706fc4af422199fe3f9c02f90eb0caa071c00a419383260acc110419383260ace15b8325056e0a340f8831b05661e241cc85cb0fde208436b86db0d5e28b2159c28d03e20b2c36b881b0fd6172c1ce82b285971abc51442b3856624ea15bc28d03e20b2c20786af056d0b2e49886af051a07c415bc6d710361fac2e583990f110ace0a082048563194c77142ad8d5a1dea150c39d091d0a4611682d2851b024449a40c58c5603141458624850706c424840bd9f6a0ee405e42819bf20d7a117c62d045d061e16a818684fb16e43bb41ed8d4a07b213dc473074509b605788e8806b012401a42638a62157a130c27f061908be064827c844f1acc177418784f60ce2048c091030d087e2818bde83eb07041034091806e02440fa86d302030404158861083eb07d40c342038ace1d2a0fac0910ca63f9c30f4181864a17a2048c1f5040606041138091043e009456d831716420edc5864227840607d40c080910282087c92c8317160626f458681f70ece138c2428686843b0c9418b895c840707d40c08037107507d60c3821f01220bac0488181043e07d431b821d055e3aec40c8de70da6089c117826104060c5c57e42619d7620646f3881b01760c5c1018b04845f11741218637161e33fc15790e504c61a445af8503098e2f7c3a8830b0686240a113c0910302087c0fa821d14ea3aec40d80bb1471087610f882b0122087c31b818103ea33fc1578ebb1032379c01b86d3111e2164101821d044e0c5c58a422784c643942818bc517ae08cc5e940bb8fd602ea110c317064a254210fc18103630c946914181917e06040c3c0371a3506060488181036207d467f82af0c6e055c75d88191bce0d6c175821f14ce29b40c38a6904c6080c535421f812206040d882eb03ea)))) (q (q (q (ReplayFast.packedGroup 6 0x129408f8d03067e385438e846d191605c40e5408f9836358c1868d65001e357c0228ceb015e120c6ae8b4d121e1c5c39e81130b22023c68884a50265044e48787210f7e1c743ac84f305f6129405a4045861a35946b180af061a35946b1800f1abe0114024cd670b1623b2022cf63169a3862007c30d1aca358c241805707b60d54252846f001e03d41b585910b1634446b3819f00923ccc2668c1b1916211c0e5804500720bc40ab81131aba0ae46b082c70541003e0078355094a0c346b28d6319d6306c5a882191c2a3444099c33f02d6340a007c355094a0c346b28d63085a0eec02b8851026633ac26c85730ade1d44135800f1a22306c06d8b2f1a06047e0b3811e82670c345a6805110a20d546b28d6300ae0dac2c8858b1a22359c0cf80491e6615bc64581d105da1d441a0813286d70c346b28ff71ac50d561868d651ac60ce61ed832106d1023e2c8858b1a22359c2228e06808b1304022840b011d0c8625384ab1ace23bc675430d9ac61264181cd5d044a1e2217ac57d11be359a178c3df1b9611b2024c0491db90a1e14384430ed90bb660d803900a212941c183811ac2357c2fc8a8d1c390ae625282f10702358448d8d5e854301f40288bd50ec506ae0d58e10852b03547498084851b44fc6754259886210bc6b487af1acd08ae205822a81ff03fc25f913e843312ac10c424589a6340a119c42b1ac108b65ea86e883d3340c6948d6081cf12945ca40e5897a12cc41440e385f61edc3d584c480af015c3c440cd991600462368c1a800301543dc87b50e3600440008068816f015460d40b59c1a358202bcd6300ae3594057c3e71835015e2fc80b700ae17b40f440578bf2358c06680b717aa35a4218822d1ace08cc6ae858107023f742c985d913ca17c425284bf19d6015c0ca8c1b01c6355407280e719163444037858f016a32ec24c8051097202bc7688d5b02ae09fc00d40b582be39fc59b40af816602d405782c70cf5038e02b8d671ad2358c06680b3016a02bc14a8671048a322c02680e3058e344433d836b1ab61c0c4388260848b358c6b4867104e6359c21880cd00de3fac8604233844a358a116cd630bf245bc6ae822587c6306a0ffd14d1aa507f61f283df1aba02b46af41fb9d9e093430e8d5280c3149403041f9897633aa0f4cc1b1ac617e41f185811ab9078e21680db08b61ee4750871b1a2d071e1fd80168297052c23f8c8882b738b42d98019048a40041d5866c82670b1c181412f8c12009a085c5431c1d0236063856b0cb501ee237812f1799006e06b8f50802b19f400a85a30a7a4784085828d0b52006c159832080371b9c03d801b00fa02340f1402d861e331a00ac5a30a7a4784085828d0dee07e437b85a902161b4c00a81c70266160c18e88da802b16a48f085a30a7a042c37b802d05fe07a4223867d0da600540ad836d12c507a636984ef2336056e159830e82670c3c8cd402d803600b41d883b68217168c29e86f723c216a433f810b02b604cc173810b02b619fc2d491e10dee168c37381330a7a07a452b832503d22592099c13303f317541d741e98c1219f41d7915f040a0ae467e82590c3a21fa099c13305fd056e0f486f723c2056c2e08475021607c42d185310a7a15fc913897909020c944be41e982b6168c29886f723c22a245388a7b14c607a423482a10f8a1fbc32885f51531056e08585a30a6214f437391e10b52056c54b894514e2298c19389fb03fe26a433e85d50c06089448c82b905fe1d0c1188edb1bfa07f20f4c6f70b4614f42bf415b8b4614f419288828217168c29e810b02b607a44c08325152d07a62d491e10dee168c29e810b02b607a443582b3061e0e8a0f4d1e10dee042c0ad8475075e168c29e86f70cde04642bf8cb919aa33446698c0503ee07ec1aa415b8b4614f42d4867f0266056c0f483692362136423d822d1e5907a6252867d0cfe16a42d1813302b6181c8f086f7075e14c429e86e705da046432b81f9046607a449389c50f161e320fcc2f50d8607e2119c2330dc90bb60cd8139045b3924190415b8cfe16a409991e10dee26da099c30d207e1b84360803108f213540cd82ed0265042e30491e10dee16dc30188570b4614f437385a90cfa1e3c1e0815b022e3d041348339078e042c4d4894513f61b94506808107b60f7c5fd410b8216276c4948993120d042e19c86e5141a07cc2f183db021608b465e43c793a229c40f98a188783168c373853d0f1e175c2da83b7a07e0bfa198c469222a206c3e087d5091a0cc471143b58a9a20d426543a98a4a227a02ec8b7117e017445d43a58d561bf48ec407380e63dfa1d1c119075e0a3423a857f198105263728148873f1a8c8fb43758a82069a120c46f09f21b04919923d074a21ec12043378a7a1dd2171c33705c50dbe3188dc71a02282a1b4ca5b062e2bba1afc3dd00050ce64e38c1707ce0f6c60a432b97e22fd41168bf284df0ce4304802704de1a1418b826f867218240139178843b1b5c75d821c8203040412983390c12009c3198935065618747f3421d8d562de2080c3390c12009c30f405f80fa18cc08085cf00be396c20080c9016e031c10e405f8c120c2c12481010baa0ce430183b90cde017c0ed82538cfa094c5c341db83b6366c6ad8d9d1862360c01f826f07b208c461d41018672182401380370201) (ReplayFast.packedGroup 6 0x47ec6b483cb018e032402b8bd50cde19c46aa804500a20a041d740518a76028c1b040458702013481a8ded076100fe201840707620134645400f87020f2c2228d67018e34ec6b18c1b17aa35941f383690952003c6754039800e32ec0d4819f034a33ac6888d0302b2084a01acd5d0b12358c60d80e30169003e2f885e70269001e007803902da001c6ae803519d603d46b1808f007e306c09280cc807f14e42ca8b4b0b5500d66b18c1b006a03dc68180451abe001c6ae8bd500f6243c21887171ad21cf42fd84a5067d00d60038d5d02da359401a83e5183500d60288d03006a306c68880071aba00e40078589007e1c7438480d11e4a322a01ac0071aba05b401c800f00ae2f540738d67033e16746b1808f1836049403d8c8b086247d40a38d6904be193c2ac80d30069039e0288d0302da359400785890952192c3a38e150fa21c742798483183600e423680cd9dd2322a028c00702da00e4028816b169a0462028c0511ace05b46b284a9000e357401c800f0b12344460d803f0e3a1d64279848302310146003816d0072003c6c09017023100fe01f8462808b358c0038d5d085a01ec60d400782da359401c800f0b12015c0288007083a126c29d8531191601146af80e7019a358472785f71ac6359c2d482d51ad20354253816b03a6340c1038ceb078a03c4099843b0f6a190c23040e7808a357c0b6811f1ac90116003849b0072011476840cd983610cc01c8057000e1074645846d0e421efc0bb8d62800f358c0038d5f02da359401c805707b6039c3dc871b035e35840668417028d039e0038d5f01ce04740b68d6507b610b400785891836036c22d84031651047601c811c82ef003c2c480db03d205dc22d41af82da35941ed8ea1035e2e52073cd5f02da35941ed842d0072003c2c4805703c60e0c13d8d611fb6322c06a840708b61ee40fd8ea101cd078e0f181fb9abe05b419c8d6483c712542418d5f02da35941ed842d001e162425284f30f961f343cb87b9172a35840fd856103c507ee8b385a883c7110444f90cb0806322c06a845a800f306c6b18007191601141c0816d0072003c0928403080e358421f8dfd04ae0f2a092c16d1aca0f9c23687210f7e1c7438480cf0072003c2c4845b085e10c42158d671ad23584899807d03f6340c6aa80d104b23442003c16d1aca00e402b8147082e100c6b18d610856306c06d83e703d21ee43db871b0f5601a400383f2808b0e040b68d6501d603d407b8ceb1a0606340f18c8b008a04943a387bf183607a601c8d6300ae051c0b68d65001e162406d83e70235078e1c080f519d603dc681818d01d605b46b28045024a385438e8c1b08da05c61f38d6282db00e40078bd502da05c40f18d5d00a212641c08ed11e022ca407c853b0c720d8472185b115a9078e6b1816d183601ec217842b1ace36946b04171801e015c01c81470a7647d40b6817109ee12641534171807204620b6c00f183616246af8d630bf210b406d807b1aba12640b6840303c6116c2ec87b90e3611b46bb8c8b1a5a107c29d85d51eaa18420b6c07b1aba036c01c800f0b12015c7ed8b2919160e0c2368d610e42101c2c2407b8072003c2c4808f121e3bcc74e4039801e16240ab8039191605c40b68d111a06061403d8d5d1ac6037c0db81bd8eae1c6c0b3c90f183501ee60d8039191605c4688816d1a060614007858902ae358c06f81b70eae1c6c02b8bd500f635dc6968ef124ad046e20184170466116a03dc039191605c403d800e8073003c0ab858903d2357460d80391a22358c03d806d819e11b4036871d1ace1c2438340839aa6020c6aa407b8a7a16ac853916f0bf100e660d803903d235740288157001e059c0de81c51a06086467580f51e662d2c5728d6305da08940e88403080e3c4c6b0807d1a4e01ec08d42259ac6306c1f385f9097e359210cc0f1031a306c067805500de358c112873d04320494216842b094a02d46af42259ac6306c01c80cf0e461c5c823808508da358420183e70bf20e0c6b28f131c1908660c6873d0e921f9c744904104d60cd4168834f1ab507a60ab8c1b1f26358a0e8c46d019e3e420d7c4a5064105de2038c8a82671e5c39e83bf00260492036c0df007211b438c871d0e4a1c24042904701a2100c0f440018316037c3dc87bb00021c6c384846d00da35dc4868c8b052e34b47548d5482573f4c19f408f80ae100c20581471915003e0078057011e35740998c1b0256344428084a51ac6243c38b87970e7a13046af84bf19d60cfc681816722f504ae095800f023104ae60d81d1011e35740ab8d6302563e4c645412b844a055c0d7805702da05dc681812b00e2061410d80df00ae306c02a803f121e2d7438b871d06b61c240db844d0fce09ac14c82bd1aa904ae0958f5483a304cc00785088267359400788250dc235940078266811f023c0078a5c811f023c6af80f501ee33ac6818133094a0cfc70a8c1b16a2358a099c00f01ea33ac0478d5f026614046b2413389560da408fc3df1835023e028800f17aa3c040478ed101f2047c2d88ad509721afc5af8688823f0e044eb408f801e01447808381076218e45ea8df6801f358c1868d65015e003c4764045894a12a41e584451acd003e0078d5f011e0e046b18c1b061a35940228ceb015e015c2c8858b1a22359c222819f0796)) (q (ReplayFast.packedGroup 6 0xe01084a500fe01bc00980071976015c60d80cf001205746818003087e0e2425b84bf0d76359c675826b01da065474b843d207e35a2001cc1b094a00446ae8013000e32ec6af885f00061c5c3cb873d1ef202a416a891103f100860038cbb00a6004c0228ceb0182359c0038cbb01da00446ae8d63004201467068d5e80430f542169129095a1d1c3d08f788023004c0038cbb0042322c0088e0d1abe358c00480d502be05746888d03183617e40018717008a33ac17c80c11acd011607e913e8043013402b8417013227641c183b124aa0c4a009c0210026359a010c021008a322c025c41b083208b2010c441000e32ec0288d0301de01146458d6500ae01846ae804b013a026c0ab802118363d340da84010e6e02842858f608097001c65d80611aba11040288d03008a322c6b280570492019c010804b0802306c696850b07ca134c68880ab04d6090c6a981d9047a1dbc38d890f1ac5019e0308d5d008a322c02b809902ae01b4688817500cd01b60038cbb1aca014468180ef030a075c6b1406797aa496a030c0451916015c5ea89d91c9e496a028c0131ace14940d280511ac635940228c8b0026359c2208525219635740038cbb0912011c0308ceb0bd605a46888591095d018600980611acd004e6b183ef1836036c00940539a060574004405182ae0542022c007197605940044041800e32ec0af8008802735946b080071976306c01d80551ac60f9c2c5842f00d23ab438b871d0f2e1d6402080131aba122421081131abd01063ec8797085e162c6b0843f0886357c6b484a70786176c320870f09ea190c36b855706fa19343e940139aca358c2c58c1b07ce10bc0038cbb007601a439087bf08b6100c38b873d173233ac38e87591d5a19bc03e805500ae4324285900d00261d44135864d1a0603f41d7921100f61ffc6af8037094e13d2009c0071976066c0d082451a2100260048d55183601440368053000e32ec02280ef1a0603b467585d50026204c124824d03fd004e11289ea8013001c65d804501da33ac028801300ce092400485f9044a0e0490483ca8013019c1248c1b00a201b40298007197601140778d0300f203b4675800901d6004c6b180d50082015c0e8846d0806101c38d8d6107061ea41d481df1ace354c21780871a220a1c1428d691ab6065c039406d8026020c033cc1b000e32ec02280ed19d603bc68180eb00fe204c112913f0bfa3efa022c0510026358c0038cbb008201146b28067070601b460d81d108da204c20187191ce2043c2418f6f0107092403f8057011e494c127407b8806086c03d83af1c1a114c02984a5006e13d203dc383224e37f2036c3db0106357a033c045000e32ec0208d631aca35842038c1b07ce0742022c0510026358c06a80071976010460d80451ac2101c82381d10e4e17e438d873b1d320e048b78067021e04346b380ad0906028c01a85a5079e0f2c27f8d2d011e476c30281f724120b7c15583ae808b306c0288d6301aa001c65d804100fe00447068d5f0bf20d7c022881280a3358c6ae8f93183500ae01a85008027358c06a8007197601040288d6500da35741f0848902e608ac3938013005501b60288d650cde358c0038cbb008201b46b08407085602bc14a406d80a235943378d63000e32ec020806d1ace162c21780c480db02d404180511aca358c03d8d110b2201b460d407b816a020c1c08c1b00fa001c65d804108da07442018dfd0752142c03d8d02816b01446b2866f1ac603540038cbb008201fc6af83db085a0a5420184071ac201f41c180b51a2203341d48d271a06142c60d807b06bd03366b18d5f085a35943378d670b1603167568c1a816b10b40038cbb00820f6c14a84071ac2100c06a8591099e1eec38481b701a2062c68183a91acd01463378d6301aa001c65d804118363e4c6ae80b508da074438b87210806101c3a487bf1ac201f40088e0d1abe10b4230858900a2359c0538d271a06142c20a807b1a21014606a842d08c220bc17c8d1119d644fc07e8050816b358c60d8f931aba19bc06a85f901060e048b78d61070e359c82384070e4e1ca474c87bf08be16240518d3b0c0e141a051c0071976129425f8bc319d5023e60d8d2d1aaa1c4c7a34011894a001c65d80850106369425f8d6719d606544888e150e3a0042043c0071976057c2c7806c810b17e43c44083810a020c60d40859ace021421f8e0d011e37f42858d63094a001c65d8057085e0894675836508ae163c22780871a22322c0b48fda811f3834252843f0806105c6b18c8b01aa10bc043822519d5021e03780071976015c07681951d2e2444135873f0d761c9488f8d10810b306c0418e0d094a001c65d803b1a06021c20184171ac6089464580d519d605740958084810f0ee41c18e0d1bfa2b945c183b1075e358c0298605006e180c06240839b4a05c46b2407b800e32ec0ae80ef0e2e1c643a48725028a001c65d815d00ae06440c78d671ab611043cf879b0105014606a80071976340c0ae80ef0082113c60d881300d2011638c8e711f3500d66b18035070238346b0803f079611146b3807523f635a42148d3b0bb2306c06d8007197600ec02a858900ae2f542d2805104c238146ad87b90f6e1c6c39280670e2601ec0228c8a80f7001c65d8087223e09247ce8d1080a300d46b183811c1a) (ReplayFast.packedGroup 6 0x1540008d6100ea33ac0ca800700123554338827304c22d0459f8d5b0dd60b444d24007832a306c06d8d6900aa00046b08075000e32ec6a9807304f21c6c860872d14a61f6c3d58c9d0c92154422883f4801302142228d6719d6065460d80db1ad2031c0648055000634440008d6100ea001c65d80090e2e1c6c39e8787069a356c1689056801302142228d6719d6065460d80db0bb2001c65d803b00aa000c68880011ac201d402b8a530012356c13f82610cde114490484b504921d746454009818e03241b38f9d228a0bac12a90af04c900160038cbb1836015404280031a2200046b0807500ae02b46b484371ac6036c005800522de12fc6b38ceb014603b40ca873f1d3235443c380730e4a09ac1398d5b1aa635541b382b50492095436f8c8a800b00246b18c1b1aca0f9c0248d63183635941f38005001600240428381000634440008d61000e015c0cf84c311ce072c91e803e800b002c0048c1b1ac6036c0008d61010a02b46b484370702001c65d803b080600446b283e700d21c843df845b0b16359c0028a9e8023306c6b180db0002358421b80071976015404280031a2201d402b916f097e359c67580a301da065474c8d510f0e01cc13582731ab6354c6aa83670f3e0ad400b81ce801700246b18085015a0e0460d83cb06d211141f38d650a0e476c280800107ae0bd2004c085015a0e0400880091a76002c1e540098022000c6888001000e32ec7da8ce30026322c70480090ba2055c0ae82ef02aa340a009c00719c6004429d8085000634445ea804d083e3c0477f80031a22383c8f140118b12306c6b180db0002358404280ad1ad210dc0038cbb007600442228d67002619bc7568d65003623dc702901f0145006e6b180011ac202140568013080e322c0268058802700446b18085000e004c1b488f708a2242a009c38119c60f244eb83ae802302141c08001000e0f2c2c08fb519c626fc1d7400380ae000c0c58d630082037c2c78c8b0022357400984031fb6055c0db87570042358c0208c8b0022357402b801308063f6c026809b000235841c0803f24aa0eca009c0b70006358c2c780df0002358421a818b00ea001c65d801302c23d42009c0111aba004c675801b004202b46b4827300563552010c5f90e36358c06f80071976294c60d401b8082322c0088d5d009a01dc0018d630b1e037c0c58547000235840038cbb00ae1d5c3dc81b7037238140ab81590532025c20e8d031aaa095412d80fd235a07240f78526802709ac0018d630b1e037c0c5805700263554010866f005635a400d8e990eae39e40dc401b800e32ec07680111aba006c001402b8082322c0088d5d009a2f5413c8d53198a41aa010c007197603b40088d5d0006358c2c780df0002358421a818b08be1ee43de87bb1d321f6c3848b37024644a40dc84a505a2357c1ad832f1fba34ec6ad844711ca17646b486eb0c8d004e0038cbb01da00446ae80031ac6163c06f80011ac210d40c58075011235a4009845f0f723a6400dcb37225212944318d5e8027001c65d80ed002235740018d630b1e037c0c58299037202b43ab8d5f1d3244a2008c0031ac6163c00080111ac1000e0008d61000610ac6b14003800635940108d69002607f460d4013804235a40098d5b0312000c6b28d670002358403a80071976015c60d803b01ae118c00d871d04ee1c2432780390b22358a00dc055003500860018d65004205c460d40218026356c13f81890002358403a80071976306c02a803b01ae006e73084628027000c6b28d67000235840038cbb00ae358c02080df0b22322c03b87991ad2306c01d80e307ce118c7568d5d0e2e1c84338804d0ed61efc6aa811b013641ac15f82491aa634b40ec82168007359c00180848023038c60d4003800e12dc8b7844507960e2c00184a10069000e00190291ac6004425b85068023181c4784003896e11141e58007071e00aa000c0031a2200040208c8a8003012c0018d11002235740038cbb00ae358c06f8013018e10a421f84410886357c6b380451ad20f540c5858f036e055c0ac80991a06306c00e890f1aae00040a78717105e142c3ec86410ab5004e6b180031a2200446ae8013000e32ec030801b094a12dc25d8d5f19d610b41ea8f791c2e2cda00dc0511836358c21680111aba0ddc02d802100c2151c0018d1101be001c65d804707de243c6ab87170f2e1d2426086b7003616240538d0300e203bc0c28159102e051479887051bba11ac16185af1029006e6b180111aba243c38e8709085a016c03080031a22037c03e80071976015c01c875104d6006c68185250752161c0188a031401006e038818502b2006a030c0031a22358c06f80071976359c0c5858f1dea011600881bd1ab900860088d5d07aa0142001cd63004201440088d5d1836243c39087bf0e2e1e5c38d80db00aa00840018c8b0026015c0e6806119d644fc022819b02720074681807100ce06440c78d671ab61104055834b20e9019e21680111aba01f402b8ea304d61d442218d6900e6190c1398d5304723554201906a80c310b4009802100a600446ae8c1b121e1c5c39e871b01b6015402b91291ace167c05380ab1a0609ac038818d1d45014e0038cbb01d603b4146402180223574010871702cd008625280111aba004c3cb873d0982357c25b80a31acd))) (q (q (ReplayFast.packedGroup 6 0x3aec40c8de7055e00b431f83531b0a12441948e83116900b60088fe7117500460118011117e36848b188b90c7e22243558df305220e92008c02d0022003c75d86311036208441187eb0f621e943f288a7092200f445981c7115a04f4455403d9d7620646f3881b0faa152c6c291a5221618fc45c83110a263f3a016c0231795004645a802d1166004445f80931795004645a8bcb001e18c401688b30a6200443748def059900b601e802d1036476436b8ebb11721ab445f8203116100f65e58011915a17040088091117e07c410286a91be205041ce88ae805b1f0431788a7063621d46db88af056e22aa00bc8ab0b8200b42e080170d7a00cc45a87351b8622ba019c53b1825005e00b802d915a004601688b7006600444574033801e0094248401f86ea1242008c483003e004445c40318632225a016c8b7080622f4011809122c607c431f81e711760c7c455401f8b5a100c1ce80bf0fd2229c41e801f03d60c1485888bc803f16b4452801f0d720b14346846708d222c445982d70921007e45285d9117a008c45b803722b6006c44440138d42114435881ad041209d440488110a8e1fac3d887e50bea22dc31d80131152007c44682cf09f60a94248401f8c7622d42a588b30d062fbc43a88af0aee00e200ec4911156002600e88210e22002200ec2c90db622c42c184ed168e3aec45f4009915a114433c80091152055c41c835b0d3213b445a81f50db5005645584dd09d2160c01e88b0801b042c44b829b22b222ac22a86991169000635189fd0082000400680330e99000601980150c12007c0068603000216cc26383d10c6600dc2eb80a5009a0eb44e6802706f214140a4401580660074304800d0c0616cc31989cd004e027c00a826f0c4e420c76c803713962d6c5098a6312da02040f9832b190a08c464340158066182400689cd004e027c3198681003a16cc26380011bf228ac01885c7005a141400a402d939a1e64074907505660b9c1bc802c8067007400686091bf218cc34089cd0c7e00cc159886f065203741a98eca8067010400686330d0218fc4e6800106d2182430180dd043a20646f38ecb24022cb46bc8af0803b1824000801d0e8234aa00ec00d0c660074695859d002a1a0200ecd2b001a18cc298801d00663ff454a85b30c1200343018001098e0f441878986806714e4298853d0c12003430180010b66131c1e88df90c66194c17f80150baa050c0458aa50b0e06a401b826921061e641bc8332803b14c4304800d0b66131c000837306e2007409086530b0e005200ec3430615003600682af0cfa00745c3801f0de1007602282af072216cc31986a3003a40641d0400d808a16cc319800d003a175c1c18d450761007633e8b8704a63b62006c01f008a16cc319889b0d46007433e800d0e5e0234019401d8b6618cc2eb8253132100363018609003a007c02285b30c66226c00086a3001a0eb414589910e5e00cc0638265241a017a022c67d1ff900ce2d98633080243241c882530bad00c600e803115720e82000c5b30c6600042eb803315662e1a019c2b10c12009c3018045017a05bc0a98633000216542d985c70bae37e4351867d008e275c0198dfd15fe189c8088edb00920c3c204804b17ce16842ce8014809724e418e896080930acc1b882dd0441011e31985b3000219f432b8655056218240138603008a02f40b786cf0bae37e435180471b1a1874200837b0d3e0e443a8810114460aec16e8372808f16cc31985d71bf22a4c1c98200808b16cc31980010bae180c0ee82b10c121a8c337804506120d44397805f0c4e3ff4549905b0492011c32a86030d46275c72080e5071a0052023c35103b501162d980010c66175c1588609004e011429882631c1e2ae2022c5b306fe000431985d70c12011406381bf061643ac5498e5b080101162d986330002175c30181dd056237e41ac805f1ffa2a4c32a826d01c100063198d450b6618cc2ea804106fe050c01b86030b7a0ac430480271bf21a8c2db820b202201142b4859b0aca349c1548ffd04d201341d0804706b20ba41f88309000230c2023caff09ae0b8447d88f2808b01040a185d50b6e082c2d986330562182401381170c0600dc2de80450cfa44ec1578ffd2192031c132826f0afe0c3c60140458d4601040a185d50b6e082c80885b30c660ac43048027022e0dfc01b86030b7a09a420e804d07420e142bf804515fe400c1708c0311e50116059835905d20c2c1f88cbe80831a8c397403f8d46092a000c20d0cfa000487181ec800b02e4002403b8ae245fa00dc30b003500e61cb844f131e05ea01ac469029900ae238814b05963fc43b040218aa211ac90083570a1d005e45d89cd0cfa005c45280210c0e38fc45c8889045208540008363060d008600b88a5117a018c45b86031112458418588b90037085400040178cfa458c5e54013865a229a008c8af0c0a22dc00980111161004e45586bd094a261405c865f1b420dba008c203115622d40088605116d004645786bd0e6a181c45d400f912e0c64453400b8c1222da004c29d1111001e7dc8d0f026e14a2002c8a1116e07cc44940038386158c3ad82930dfd00066b18303010a0014252800f010a0e0400284a5079647ec69d80031a222f54029800101fe06ac4134001810a11146b38c1b1ac6036c6b484290bb2) (ReplayFast.packedGroup 6 0x391c40c8de7200208ec4668d850c7e2e1c76d842680470a0c46b800311b2000419188991d76206c01188c70176232446b800311b23aec41187e510421e9440d87b10fd60504467813d0f11008e5e588d700062364000832311323aec40d86a9108a150c01186a5005605048088789119a233c75f88d48047025431e80010fd623241a381f7024e121c0848fed0a5a233a001c8d7000600944688001108a0c8c5e581b11132008c8b18345089215ec3fd83470cd607dc6f988d2804b235c0008025103a0c8c0d8889924aa00a452386da804b0004012839f0361009600080250052233a012c58911ae231c012880b0fc6000c3638001108a0c8c5e581b1113249541858a4704221ce446a4025804a23540f38bca804b202c0018025118e2f2c8b180b10c7e04a44674025873e0a0a001c001000623440128029864606c48dc8898804b235c467800311a2232c0008223004a2324192887710361f041cf88c71c4a1e22012c00311a2000419181b124aa2262001c8d700020074001401f863a230a00ec0010646226401282828007232c35688c909c2119c36c881b0f821e9c0148877118e0c8c44c80950c7a0cc47f688cd0006233a00dc3ef09b5005e2a0817c802b1394412401393e21b1c2dc874b0c5209f46e085711b1a10043718b48802307dc3f5901a8007158c3a58b19002a213436480110006068c2f98017002600747df8bb5005e006a00ec53112ce313c3498e3521fe223200dc30f0601004600a801712ce110c008875f1f6a141200bc0150d92259c2b1817f109a14c433280030c2e0a2200ac01307f2005c2b1917f002a182a00bc19d0026005c149834e802f00542b191db0c29005600985630a620054295852703321a5c0f240158ac6005438080130eb61a5c6279025170d005635185311fd1004e0098b19038a187a009c5630a62004c30c80150a4e0ff42988563109a496c34786ff0f862c6200ac69708fe0d2437f40138a62313c349925a802315d422183d6801f0c94000400d81b20002005c31d000100160b181f48003001445b8015000222dc002c017000900064568005001a22ec0008603116a22e430488bd115600dc355802d089e38a42a38bcb214a456c005400d915a007445e88ab08a2181400286bd001e00345e58345002206cc43a833705ae090445a88b3115e15dc4f38397201100460028345045222e445588b113820ef46b8400d915a007445e800f1156114430288b91112001471f863f001a22c435b806b0fea1fdc3e0880b1c4a04a433b88af116a0a6c29c8e0f112d0036002801d117a38fc31f917f0a8e22b4006800f115618147ca803b116a22cc09487d7102222bc3f2916d0c5a16cc09d823b112a16f42f1400f8c0a22e44448005041e08544528bcb1c920c141a290a50262030a006cbcb003a22f444486051172001445585d5001a229410a85d30b9e22b422881dd001e35b42a4839713aa13e4457400f8e8622aa006ce49060a4294814828e8017222400d88a4801322ac1cb8043116200142b3883d0ee61242002c009000a36dc2484009914e18c40184005801222dc00888bd115e0034456839d001622ec45583af08a200142bb8bbc800b002445b8011117a002c45d8889114e001414d88970a460a7a002c8af001a22b400488b7073a002c45d8451002222f46cb80050a461242004c00d115a002c45d88ab001222fc00f88b90026003a00fc605001322f4455800d001622ec0048490801b00344578015116e22ac00f80331169007e00588bb117e2dfc870863f0a8e152c37988b2802b1244085800e801b22f400888b7001622ec00a8889001a1242005c8bf003e00e4020800b007a011400888bd0d423df201ec8af002222f4455839b1162493c3598607117207044444039803e22bc45f88ad0082182445b803d117200e445888ab231a46bc2fa40418082124200fc047003e22b2023c491020a010645e8027002222da00fc8ab117e100c00f88b5000214e445b803d002222e445e86b10b5a17d40d387e911622f2c3ef83bd0376178445282151111007e20188ab117e010445b801f025e011a00fc01f1505011e4558403008222dc02386091179011e45586a91d6e21d448f91eb0a96060c4594045916a007c45580450a6a14fc2a188b3115e21d42a5839b0a2204fc4534045802233dc45e401f915600b445e8609116e01142bb801f0a7e196411f4045915600b445e86a11efa22ac01688bd0c0e22e430488ad007214e40d3402d802213c445b80011169007e45a88ad002222f43758399089e010445d801f1162341c541802d076a45b417e827f0fc21f8c1ae87eb0f621e8c2e5841304a20fb2020c8ad089e0e6400888bd0b8200f445c85f50fe2064c3d987e51162104c1ba81a710ea14cc0b18597116500f645b80110c0e22f201cc8b7115622bc1ce85f50fe21ecc3e387e5007a22d42bb91d1007247ac76283ef10ea151c26d88b2807b22dc00888bd115617d43f4878309f6222418a88a91c92229417188a6803f00f42e0801e807b170423784f90dd619bc29f90f704ba21841ca805d1172132407c8659022900b64588a83044d005e00888bd002e2f2a008c00f179618c441e8023002222ec0f388bf1d76206c01688b30306032c45788ad09220ab41ce91e521ca12142e1402d8046004445d81e7117e)) (q (ReplayFast.packedGroup 5 0x2344009878908aa181410488d28027003c4688003002a233c00488d90a8e15342a588cb119a1b0423b860f09a214bc30283b8801f000c00588c31c920054467800911b2004c2a3854d0a96232c46686c10c1e003c7dc851510ed004e00e88c90022235400a8013119d004600488d90006181c46986b10002210c30488d10f120d1c0fb800b1186392446082c1042a1bbc00887690f0a1fd411a823705b20b6c17282a304e2019419d80f30c8a3a5a004c009119e0056001800105060c8c291889880130a0c00186590006005432991db0a8e182446887890012234c46381931196153c1ba88cd0fae232200ac00d11aa000c35e86a10c6232948728db7118e2334464878908d21f5c1cb84eb0a8e122c17986fa8013000c302874b11a2151c30388d500122324009d0e10f11002600180010a82181435e86a1108a005400484f908de069c009907d002d00566d0801e8013000c32f86bd06de0362003c605000500163f2854723d5000e00180270c29000e3c4802510421c4440d87d5004e235400288cb0006236400a88c7204618fc7fe83ef1c1a001c8e388cc800f235c01b802711aa00944108711118e408c31f8b8703be3ff400488cf000a232c40d87c11c4a232429c800311b206b4469862d0b661ec44228a8b23ce21a41ff80071b5e006429281070222050443b83271131006646390230c7e0ffc07d872b072a05e200ac5b30f12002446788d7000a232c274802510321f246f388210e22009c46a800311b2211442184030a760054466812d03020fec00c90010c7e08bc238847d0e2a232428291fb0a8e154c2aa852b13d600841fa87ad02b622641238d7f004648840ea84b119de19cc33a83bd08b24372011c005119612b401288210e22009c46a88991afe48840c3833c804337442568cf4802b235c00288cb004a20646f3881b0faa000c01088d88013235c00288cb09d2009441187e5004e235400188d90a9a47e48f584550c7e231c399812d1199001601188d111ae005446386a30006236441f802510421c443c4802711aa408c0d6863f11a618b47fe86cb07de001446780091bfa1de492c8282801320fc46b800311b2005446380250f12009c46a88210e22008c46890230c7e3ff41f78005119e06b446986cb0b6600dc351884508ee2a2c01f8ae503c2040c2ca820111920364004400590421c44228867910461f9440d87b109e2104465382f70009009e01188d10006009c16940258006236475d88d6802b008c46885b3002a232431c800311b2235c75d8025119e00d402788cc804b008c89b88d0802b008c468863911ae000c46c83a7043e11bc29f8015119e) (ReplayFast.packedGroup 3 0x20c5c1418347000a2344001800103ee003400584dd0d4218c432c90e51b6e231c466922911910016003828311a60014463800f11aa48dc001400591a6003c46a800b09ba005446780030f12113c30488d1213617d40c983ef0fe2232c002800b000613e44648015119e002446c87892342233426d8282801f002c00a88cf00122364001800f0a8e15342a588cb119a13e43c488c90022231c0d6839710121ec4912801b0505004600a88cf00122364007854d1196152c46684770a8e3fe2007c00911b2005446787890d621154104400b802a233c00488d90006004446a800b1186392446086b5001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28032 : (runProg 6 (evenMask 217) (s28032,get4 s28032 0) p28032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h68 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,Z5219,Z909,Z909⟩,⟨Z1919,(R Z6733 u68 68),Z1919,Z1919⟩,Z2665⟩,⟨⟨Z267,(R (R Z4748 u12 12) u76 76),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5388 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R Z6936 u28 28),Z2131,Z2131⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4862 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5539 u93 93),Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u100 100),Z7309,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z704 u94 94),Z5045,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2450,(R Z7668 u104 104),Z2450,Z2450⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5275,Z958,Z958⟩,⟨(R Z1971 u104 104),(R (R Z6813 u68 68) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u7 Z304 7),(R (R Z4778 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,(R Z5417 u90 90),Z1205,Z1205⟩,⟨Z2187,Z7031,Z2187,Z2187⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z506,(R Z4904 u84 84),Z506,Z506⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5571 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2332,(R Z7463 u104 104),Z2332,Z2332⟩,Z3359⟩,⟨⟨(R u71 Z742 71),(R (R Z5080 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5790,Z1735,Z1735⟩,⟨Z2493,(R Z7737 u28 28),Z2493,Z2493⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3994 u12 12) u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R (R Z5338 u90 90) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),(R Z6857 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2830⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5452 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z7129 u28 28),Z2225,Z2225⟩,(R u121 Z3047 121)⟩,⟨⟨Z615,(R Z4947 u90 90),Z615,Z615⟩,⟨Z1584,Z5614,Z1584,Z1584⟩,⟨(R u126 Z2393 126),Z7518,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3425⟩,⟨⟨Z798,(R Z5126 u84 84),Z798,Z798⟩,⟨Z1788,Z5868,Z1788,Z1788⟩,⟨Z2560,(R Z7787 u104 104),Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4256 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5360 u90 90) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2055,(R Z6891 u28 28),Z2055,Z2055⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z344 7),(R (R Z4830 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R Z5511 u93 93),Z1370,Z1370⟩,⟨Z2244,Z7202,Z2244,Z2244⟩,(R Z3120 u128 128)⟩,⟨⟨(R u30 Z664 30),Z4980,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1620 30),(R Z5670 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2428,(R Z7591 u28 28),Z2428,Z2428⟩,Z3501⟩,⟨⟨(R u65 Z845 65),(R Z5163 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z6558 u28 28),Z1829,Z1829⟩,(R Z2637 u52 52),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5225 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z6751 u68 68),Z1931,Z1931⟩,(R u116 Z2703 116)⟩,⟨⟨Z271,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z271,Z271⟩,⟨(R u71 Z1167 71),(R Z5395 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6955,Z2151,Z2151⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,(R (R Z4869 u12 12) u76 76),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5548 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7358 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3319⟩,⟨⟨(R u7 Z713 7),(R Z5062 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R Z7694 u28 28),Z2454,Z2454⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R (R Z5313 u90 90) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,(R Z6831 u68 68),Z1977,Z1977⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,(R Z5422 u93 93),Z1212,Z1212⟩,⟨Z2196,(R Z7058 u28 28),Z2196,Z2196⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z518 u12 12),(R Z4919 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1553,(R Z5587 u100 100),Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z7483,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3380⟩,⟨⟨(R u71 Z749 71),(R (R Z5086 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z5806,Z1756,Z1756⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7742 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4057 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5342 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z6865 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5470,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,(R Z7134 u28 28),Z2232,Z2232⟩,(R u121 Z3057 121)⟩,⟨⟨Z629,(R Z4954 u100 100),Z629,Z629⟩,⟨Z1589,Z5624,Z1589,Z1589⟩,⟨Z2402,(R Z7528 u28 28),Z2402,Z2402⟩,Z3441⟩,⟨⟨(R Z805 u76 76),(R (R Z5132 u84 84) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1808,(R Z6062 u28 28),Z1808,Z1808⟩,⟨(R (R Z2585 u54 54) u58 58),Z7804,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4295 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1128 u94 94),(R Z5364 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2868⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4839 u12 12) u76 76) u100 100),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1375,(R Z5519 u93 93),Z1375,Z1375⟩,⟨Z2250,Z7216,Z2250,Z2250⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z680,(R Z4995 u100 100),Z680,Z680⟩,⟨Z1649,(R Z5678 u100 100),Z1649,Z1649⟩,⟨Z2434,(R Z7596 u28 28),Z2434,Z2434⟩,Z3509⟩,⟨⟨(R u65 Z853 65),(R Z5185 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u52 52),Z6618,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z2643 116),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R Z5247 u100 100),Z922,Z922⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6796 u28 28) u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨⟨Z290,(R (R (R Z4760 u12 12) u76 76) u84 84),Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5400 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6988,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2951 121)⟩,⟨⟨Z473,(R (R Z4876 u12 12) u76 76),Z473,Z473⟩,⟨(R u30 Z1450 30),(R Z5558 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7413 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3335⟩,⟨⟨(R u7 Z720 7),(R Z5070 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5752,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z7707 u104 104),Z2472,Z2472⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R (R Z5327 u90 90) u93 93),Z976,Z976⟩,⟨(R u7 Z1987 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R Z5431 u100 100),Z1224,Z1224⟩,⟨Z2213,(R Z7072 u28 28),Z2213,Z2213⟩,(R u57 Z3029 57)⟩,⟨⟨Z538,(R Z4937 u90 90),Z538,Z538⟩,⟨Z1560,(R Z5595 u100 100),Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z7494,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3386⟩,⟨⟨Z762,(R (R Z5105 u84 84) u93 93),Z762,Z762⟩,⟨(R Z1760 u100 100),Z5827,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2535 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4068 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5349 u90 90),Z1088,Z1088⟩,⟨Z2042,(R Z6878 u68 68),Z2042,Z2042⟩,(R u117 Z2852 117)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z5485,Z1341,Z1341⟩,⟨Z2236,(R Z7147 u104 104),Z2236,Z2236⟩,Z3069⟩,⟨⟨(R Z649 u93 93),(R Z4968 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1601 u93 93),Z5636,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2413,Z7561,Z2413,Z2413⟩,Z3447⟩,⟨⟨(R Z809 u76 76),(R Z5146 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1816 u100 100),(R Z6362 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2598 116),Z7819,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4467,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5371 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6900,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2888⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5524 u93 93) u100 100),Z1379,Z1379⟩,⟨Z2259,(R Z7253 u28 28),Z2259,Z2259⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z689,Z5005,Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5686 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2439,(R Z7613 u104 104),Z2439,Z2439⟩,Z3524⟩,⟨⟨Z864,(R Z5195 u90 90),Z864,Z864⟩,⟨Z1893,(R Z6717 u68 68),Z1893,Z1893⟩,(R u116 Z2647 116),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z5266,Z938,Z938⟩,⟨Z1959,(R Z6802 u68 68),Z1959,Z1959⟩,(R u117 Z2757 117)⟩,⟨⟨Z295,(R (R (R Z4770 u12 12) u76 76) u93 93),Z295,Z295⟩,⟨Z1191,(R Z5410 u90 90),Z1191,Z1191⟩,⟨Z2177,(R Z6997 u28 28),Z2177,Z2177⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4887 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5564 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2325,(R Z7449 u28 28),Z2325,Z2325⟩,Z3352⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,Z5773,Z1724,Z1724⟩,⟨(R (R Z2480 u46 46) u64 64),Z7727,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5333 u90 90) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R Z6844 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),Z5435,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2221,Z7087,Z2221,Z2221⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z544 u76 76),(R Z4941 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1569,Z5600,Z1569,Z1569⟩,⟨(R u126 Z2386 126),Z7508,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3413⟩,⟨⟨(R Z783 u12 12),(R (R Z5112 u84 84) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1764 u100 100),Z5845,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7758 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5353 u90 90) u100 100),Z1108,Z1108⟩,⟨Z2049,Z6887,Z2049,Z2049⟩,Z2856⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5501,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2240,(R Z7163 u104 104),Z2240,Z2240⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z653,(R Z4976 u93 93),Z653,Z653⟩,⟨(R Z1605 u93 93),(R Z5655 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2423,Z7584,Z2423,Z2423⟩,Z3472⟩,⟨⟨(R u1 Z817 1),(R Z5151 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z6538 u28 28),Z1822,Z1822⟩,⟨Z2613,(R Z7843 u104 104),Z2613,Z2613⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5379 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z6922 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4852 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R (R Z5531 u93 93) u100 100),Z1386,Z1386⟩,⟨Z2271,Z7294,Z2271,Z2271⟩,Z3257⟩,⟨⟨(R Z699 u94 94),Z5019,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5701 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2444,(R Z7633 u28 28),Z2444,Z2444⟩,Z3547⟩,⟨⟨Z882,(R Z5202 u90 90),Z882,Z882⟩,⟨(R u117 Z1900 117),(R Z6725 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2655,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5222 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R (R Z6738 u28 28) u68 68),Z1924,Z1924⟩,(R u116 Z2693 116)⟩,⟨⟨Z268,(R (R Z4749 u12 12) u76 76),Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z5389 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6942,Z2136,Z2136⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4866 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5541 u93 93),Z1392,Z1392⟩,⟨(R Z2291 u76 76),(R Z7322 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3263 u125 125)⟩,⟨⟨Z705,(R (R Z5057 u84 84) u90 90),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,(R Z7688 u28 28),Z2451,Z2451⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5285,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1974 u104 104),(R Z6814 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u7 Z305 7),(R (R Z4781 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,(R Z5418 u93 93),Z1206,Z1206⟩,⟨Z2188,Z7045,Z2188,Z2188⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z514 u12 12),(R (R Z4905 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5576 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2334,Z7464,Z2334,Z2334⟩,Z3372⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5794,Z1743,Z1743⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7738 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R (R Z5339 u90 90) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2019 71),(R (R Z6858 u68 68) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2832⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5453 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z7130 u28 28),Z2226,Z2226⟩,(R u121 Z3048 121)⟩,⟨⟨Z620,(R Z4949 u90 90),Z620,Z620⟩,⟨Z1585,Z5615,Z1585,Z1585⟩,⟨(R u126 Z2394 126),(R Z7522 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3427⟩,⟨⟨Z799,(R (R Z5127 u84 84) u100 100),Z799,Z799⟩,⟨Z1790,(R (R Z5990 u28 28) u68 68),Z1790,Z1790⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7791,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨Z157,(R (R Z4260 u90 90) u93 93),Z157,Z157⟩,⟨(R Z1124 u94 94),(R (R Z5361 u90 90) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2056,Z6892,Z2056,Z2056⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z362 71),(R (R Z4831 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R Z5512 u93 93),Z1372,Z1372⟩,⟨Z2245,Z7203,Z2245,Z2245⟩,(R u126 Z3204 126)⟩,⟨⟨(R u30 Z666 30),Z4981,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1637,(R Z5671 u100 100),Z1637,Z1637⟩,⟨Z2430,(R (R Z7592 u28 28) u104 104),Z2430,Z2430⟩,Z3503⟩,⟨⟨(R u65 Z847 65),(R Z5171 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z6602,Z1831,Z1831⟩,(R Z2638 u52 52),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R Z5228 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z6753 u68 68),Z1937,Z1937⟩,(R u116 (R Z2713 u100 100) 116)⟩,⟨⟨Z287,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5396 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6961 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2946 57)⟩,⟨⟨Z459,(R (R Z4873 u12 12) u76 76),Z459,Z459⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5549 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z7359 u28 28),Z2295,Z2295⟩,Z3322⟩,⟨⟨(R u7 Z714 7),(R Z5063 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z7696 u28 28),Z2459,Z2459⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5318 u90 90),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z6832 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,(R Z5423 u93 93),Z1217,Z1217⟩,⟨Z2198,Z7064,Z2198,Z2198⟩,(R u57 Z3020 57)⟩,⟨⟨Z519,(R Z4921 u90 90),Z519,Z519⟩,⟨Z1554,(R Z5588 u100 100),Z1554,Z1554⟩,⟨(R Z2345 u125 125),Z7489,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3382⟩,⟨⟨(R u71 Z751 71),(R (R Z5087 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z5817,Z1757,Z1757⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z7743 u28 28) u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4059 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5343 u90 90),Z1077,Z1077⟩,⟨Z2031,(R (R Z6869 u68 68) u104 104),Z2031,Z2031⟩,(R Z2849 u53 53)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5471,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2233,(R Z7136 u28 28),Z2233,Z2233⟩,(R u121 Z3058 121)⟩,⟨⟨Z632,Z4959,Z632,Z632⟩,⟨Z1597,Z5629,Z1597,Z1597⟩,⟨Z2404,(R Z7547 u104 104),Z2404,Z2404⟩,Z3443⟩,⟨⟨(R Z806 u76 76),(R (R Z5136 u84 84) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u100 100),(R Z6130 u28 28),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7808 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3725⟩⟩,⟨⟨⟨Z164,(R Z4308 u90 90),Z164,Z164⟩,⟨Z1129,(R Z5365 u90 90),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6896 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2869⟩,⟨⟨Z387,(R (R (R Z4840 u12 12) u76 76) u100 100),Z387,Z387⟩,⟨Z1376,(R Z5520 u93 93),Z1376,Z1376⟩,⟨Z2253,(R Z7217 u28 28),Z2253,Z2253⟩,Z3211⟩,⟨⟨Z682,(R Z4999 u100 100),Z682,Z682⟩,⟨(R Z1653 u94 94),(R Z5679 u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2435,Z7605,Z2435,Z2435⟩,Z3517⟩,⟨⟨(R u65 Z854 65),(R Z5192 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),(R Z6713 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2644 116),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R Z5256 u100 100),Z924,Z924⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6797 u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨⟨Z291,(R (R (R Z4762 u12 12) u76 76) u84 84),Z291,Z291⟩,⟨(R u71 Z1175 71),(R Z5401 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2167,(R Z6993 u28 28),Z2167,Z2167⟩,(R u121 Z2952 121)⟩,⟨⟨Z484,(R (R Z4882 u12 12) u76 76),Z484,Z484⟩,⟨Z1461,(R Z5559 u93 93),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7434 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3337⟩,⟨⟨(R u7 Z722 7),(R Z5071 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5754,Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z7708,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R (R (R Z5328 u90 90) u93 93) u100 100),Z982,Z982⟩,⟨(R u7 Z1990 7),(R (R Z6840 u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,Z5432,Z1228,Z1228⟩,⟨Z2217,(R Z7077 u104 104),Z2217,Z2217⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z540 u76 76),(R (R Z4938 u90 90) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1562,(R Z5596 u100 100),Z1562,Z1562⟩,⟨(R u126 Z2380 126),(R Z7496 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3388⟩,⟨⟨Z773,(R (R Z5107 u84 84) u93 93),Z773,Z773⟩,⟨(R Z1761 u100 100),Z5835,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7750 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4125 u84 84) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5350 u90 90),Z1103,Z1103⟩,⟨Z2044,Z6884,Z2044,Z2044⟩,(R u117 Z2853 117)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,Z5491,Z1352,Z1352⟩,⟨Z2237,Z7148,Z2237,Z2237⟩,Z3071⟩,⟨⟨(R Z650 u93 93),(R Z4969 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1602 u93 93),Z5637,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2418,(R Z7568 u28 28),Z2418,Z2418⟩,Z3469⟩,⟨⟨(R Z810 u76 76),(R Z5147 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1817,Z6386,Z1817,Z1817⟩,⟨(R u116 Z2599 116),(R Z7823 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5372 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6913,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,(R (R Z5525 u93 93) u100 100),Z1381,Z1381⟩,⟨(R Z2264 u12 12),(R Z7254 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z691,Z5009,Z691,Z691⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5691 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2440,Z7614,Z2440,Z2440⟩,Z3525⟩,⟨⟨Z875,(R (R Z5196 u90 90) u100 100),Z875,Z875⟩,⟨(R Z1894 u53 53),(R Z6718 u68 68),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u116 Z2648 116),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5267,Z940,Z940⟩,⟨Z1960,(R (R Z6808 u28 28) u68 68),Z1960,Z1960⟩,(R u117 Z2758 117)⟩,⟨⟨Z296,(R (R (R Z4772 u12 12) u76 76) u100 100),Z296,Z296⟩,⟨Z1195,(R Z5411 u90 90),Z1195,Z1195⟩,⟨Z2180,Z7005,Z2180,Z2180⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4888 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5565 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2326,(R Z7450 u28 28),Z2326,Z2326⟩,Z3353⟩,⟨⟨(R u71 Z736 71),(R (R Z5077 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨Z2481,(R Z7733 u28 28),Z2481,Z2481⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5334 u90 90) u93 93),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R (R Z6845 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4796 u12 12) u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,Z5441,Z1232,Z1232⟩,⟨Z2222,(R Z7097 u28 28),Z2222,Z2222⟩,(R u57 Z3034 57)⟩,⟨⟨Z545,(R Z4942 u90 90),Z545,Z545⟩,⟨Z1572,Z5606,Z1572,Z1572⟩,⟨(R u126 Z2388 126),(R Z7512 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3415⟩,⟨⟨Z787,(R (R Z5113 u84 84) u93 93),Z787,Z787⟩,⟨Z1765,Z5850,Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5354 u90 90) u100 100),Z1114,Z1114⟩,⟨Z2052,Z6888,Z2052,Z2052⟩,Z2859⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z5508,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2241,(R Z7164 u104 104),Z2241,Z2241⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z654,(R Z4977 u93 93),Z654,Z654⟩,⟨Z1606,(R Z5661 u100 100),Z1606,Z1606⟩,⟨Z2425,(R Z7588 u28 28),Z2425,Z2425⟩,Z3495⟩,⟨⟨(R u1 Z823 1),(R Z5155 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R Z6542 u28 28),Z1823,Z1823⟩,Z2630,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4740 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5380 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6928,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u65 Z422 65),(R (R Z4856 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5532 u93 93),Z1388,Z1388⟩,⟨Z2274,(R Z7297 u28 28),Z2274,Z2274⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z701 u94 94),Z5020,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5705 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2446,Z7639,Z2446,Z2446⟩,Z3550⟩,⟨⟨Z884,(R Z5206 u90 90),Z884,Z884⟩,⟨(R u117 Z1905 117),(R (R Z6726 u68 68) u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2656,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5223 u93 93) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,(R Z6740 u68 68),Z1925,Z1925⟩,(R u116 Z2694 116)⟩,⟨⟨Z269,(R (R Z4750 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5390 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,Z6946,Z2140,Z2140⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4867 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R Z5543 u93 93),Z1427,Z1427⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7343 u28 28),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3317⟩,⟨⟨(R u7 Z707 7),(R (R Z5059 u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5730,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2452,(R (R Z7692 u28 28) u104 104),Z2452,Z2452⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z5289,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,(R (R Z6824 u68 68) u104 104),Z1975,Z1975⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1207,(R (R Z5419 u93 93) u100 100),Z1207,Z1207⟩,⟨Z2189,Z7054,Z2189,Z2189⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z515 u12 12),(R (R Z4907 u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5585 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2336,Z7465,Z2336,Z2336⟩,Z3373⟩,⟨⟨(R u71 Z746 71),(R (R Z5082 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5796,Z1746,Z1746⟩,⟨(R Z2503 u128 128),(R Z7740 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R (R Z5340 u90 90) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2021 71),(R Z6859 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2842⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5463,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,(R (R Z7132 u28 28) u104 104),Z2228,Z2228⟩,(R u121 Z3055 121)⟩,⟨⟨Z621,(R Z4950 u90 90),Z621,Z621⟩,⟨Z1586,Z5616,Z1586,Z1586⟩,⟨Z2396,(R (R Z7526 u28 28) u104 104),Z2396,Z2396⟩,Z3428⟩,⟨⟨Z800,(R (R Z5128 u84 84) u100 100),Z800,Z800⟩,⟨Z1791,(R Z6014 u68 68),Z1791,Z1791⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7798 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨Z160,(R Z4271 u90 90),Z160,Z160⟩,⟨(R Z1126 u94 94),(R (R Z5362 u90 90) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,(R u117 Z2865 117)⟩,⟨⟨(R u71 Z363 71),(R (R Z4837 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z5513 u93 93),Z1373,Z1373⟩,⟨Z2247,Z7204,Z2247,Z2247⟩,(R u126 Z3205 126)⟩,⟨⟨(R u30 Z669 30),(R Z4991 u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1638,(R Z5672 u100 100),Z1638,Z1638⟩,⟨Z2432,(R Z7593 u28 28),Z2432,Z2432⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R Z5172 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,Z6606,Z1833,Z1833⟩,(R u116 Z2640 116),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5229 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6764 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u116 (R Z2714 u84 84) 116)⟩,⟨⟨Z288,(R (R (R Z4755 u12 12) u76 76) u84 84),Z288,Z288⟩,⟨(R u71 Z1171 71),(R Z5397 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6967,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z461 u12 12),(R (R Z4874 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5550 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,(R Z7389 u104 104),Z2310,Z2310⟩,Z3326⟩,⟨⟨(R u7 Z716 7),(R Z5066 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5750,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z7697,Z2461,Z2461⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R Z5320 u90 90),Z971,Z971⟩,⟨(R u7 Z1984 7),(R (R Z6834 u68 68) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z5428 u93 93),Z1222,Z1222⟩,⟨Z2207,Z7068,Z2207,Z2207⟩,(R u57 Z3021 57)⟩,⟨⟨Z531,(R Z4923 u93 93),Z531,Z531⟩,⟨Z1557,(R Z5590 u100 100),Z1557,Z1557⟩,⟨(R Z2346 u125 125),(R Z7491 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨Z754,(R (R (R Z5103 u84 84) u93 93) u100 100),Z754,Z754⟩,⟨Z1758,Z5821,Z1758,Z1758⟩,⟨(R u57 Z2509 57),(R Z7744 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4060 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5344 u90 90),Z1079,Z1079⟩,⟨Z2038,(R (R Z6874 u68 68) u104 104),Z2038,Z2038⟩,Z2850⟩,⟨⟨Z334,(R (R (R Z4818 u12 12) u76 76) u93 93),Z334,Z334⟩,⟨(R u30 Z1305 30),Z5472,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2234,Z7145,Z2234,Z2234⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z646 u93 93),(R Z4966 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1598,Z5630,Z1598,Z1598⟩,⟨Z2407,Z7548,Z2407,Z2407⟩,Z3445⟩,⟨⟨(R Z807 u76 76),(R Z5138 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1814 u100 100),(R Z6254 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2589 116),(R Z7809 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3727⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4316 u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5366 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),Z6897,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2876⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R (R Z5522 u93 93) u100 100),Z1377,Z1377⟩,⟨Z2254,Z7220,Z2254,Z2254⟩,Z3231⟩,⟨⟨Z683,(R Z5000 u100 100),Z683,Z683⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5680 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2437,(R Z7607 u104 104),Z2437,Z2437⟩,Z3519⟩,⟨⟨(R u65 Z856 65),(R Z5193 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),(R Z6715 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2645 116),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5258,Z926,Z926⟩,⟨Z1955,(R Z6799 u68 68),Z1955,Z1955⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨⟨Z293,(R (R (R Z4766 u12 12) u76 76) u84 84),Z293,Z293⟩,⟨Z1182,(R Z5402 u90 90),Z1182,Z1182⟩,⟨Z2171,(R Z6995 u28 28),Z2171,Z2171⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4883 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5560 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7444 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3341⟩,⟨⟨(R u7 Z723 7),(R (R Z5073 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5761,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7723 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5329 u90 90) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R (R Z6841 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5433,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,Z7078,Z2219,Z2219⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z541 u76 76),(R Z4939 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1564,(R Z5597 u100 100),Z1564,Z1564⟩,⟨(R u126 Z2382 126),Z7497,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3390⟩,⟨⟨(R Z779 u12 12),(R (R Z5108 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1762 u100 100),Z5837,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2541 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5351 u90 90),Z1105,Z1105⟩,⟨Z2047,Z6885,Z2047,Z2047⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4823 u12 12) u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨Z2238,Z7149,Z2238,Z2238⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R Z651 u93 93),(R Z4971 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1603 u93 93),Z5646,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2420,(R Z7578 u28 28),Z2420,Z2420⟩,Z3470⟩,⟨⟨Z811,(R Z5148 u84 84),Z811,Z811⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨(R u116 Z2602 116),Z7827,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5374 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6918,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R (R Z5529 u93 93) u100 100),Z1384,Z1384⟩,⟨(R Z2267 u12 12),Z7279,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3254⟩,⟨⟨Z693,Z5014,Z693,Z693⟩,⟨Z1659,(R Z5692 u100 100),Z1659,Z1659⟩,⟨Z2441,(R Z7623 u104 104),Z2441,Z2441⟩,Z3545⟩,⟨⟨Z877,(R Z5197 u90 90),Z877,Z877⟩,⟨(R Z1895 u53 53),(R Z6720 u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u116 Z2649 116),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z5270,Z942,Z942⟩,⟨Z1968,(R Z6810 u68 68),Z1968,Z1968⟩,(R u117 Z2761 117)⟩,⟨⟨Z297,(R (R Z4774 u12 12) u76 76),Z297,Z297⟩,⟨Z1200,(R Z5415 u90 90),Z1200,Z1200⟩,⟨Z2183,Z7012,Z2183,Z2183⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z491 u90 90),(R (R Z4892 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5566 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2328,(R Z7452 u28 28),Z2328,Z2328⟩,Z3355⟩,⟨⟨(R u71 Z739 71),(R (R Z5078 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5787,Z1729,Z1729⟩,⟨Z2484,(R Z7734 u28 28),Z2484,Z2484⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),(R (R Z5335 u90 90) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),(R (R Z6847 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),(R Z5444 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2223,(R Z7123 u104 104),Z2223,Z2223⟩,(R u121 Z3045 121)⟩,⟨⟨Z599,(R Z4944 u90 90),Z599,Z599⟩,⟨Z1574,Z5607,Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z7513,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3422⟩,⟨⟨Z788,(R (R Z5114 u84 84) u93 93),Z788,Z788⟩,⟨Z1773,Z5851,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7763 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R (R Z5355 u90 90) u100 100),Z1115,Z1115⟩,⟨Z2053,Z6889,Z2053,Z2053⟩,Z2860⟩,⟨⟨(R u7 Z342 7),(R (R Z4828 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R (R Z5509 u93 93) u100 100),Z1368,Z1368⟩,⟨Z2242,Z7167,Z2242,Z2242⟩,(R u116 Z3105 116)⟩,⟨⟨Z657,(R Z4978 u93 93),Z657,Z657⟩,⟨(R u30 Z1608 30),(R Z5662 u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2426,(R Z7589 u28 28),Z2426,Z2426⟩,Z3498⟩,⟨⟨(R u65 Z840 65),(R Z5156 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R (R Z6550 u28 28) u104 104),Z1825,Z1825⟩,Z2632,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4743 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5381 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6932,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u65 Z424 65),(R (R Z4859 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5534 u93 93),Z1389,Z1389⟩,⟨Z2280,Z7303,Z2280,Z2280⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z702 u94 94),Z5034,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5706 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2448,(R Z7648 u28 28),Z2448,Z2448⟩,Z3564⟩,⟨⟨Z887,(R Z5207 u90 90),Z887,Z887⟩,⟨(R u117 Z1911 117),(R Z6727 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2658,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z5224 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R Z6750 u68 68),Z1928,Z1928⟩,(R u116 Z2697 116)⟩,⟨⟨Z270,(R (R (R Z4751 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z5394 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6948,Z2145,Z2145⟩,(R u57 Z2941 57)⟩,⟨⟨Z436,(R (R Z4868 u12 12) u76 76),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5544 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7348 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3318⟩,⟨⟨(R u7 Z710 7),(R (R Z5061 u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5731,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2453,(R Z7693 u28 28),Z2453,Z2453⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z5292,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1976 u104 104),(R (R Z6829 u28 28) u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z5421 u93 93),Z1210,Z1210⟩,⟨Z2194,Z7055,Z2194,Z2194⟩,Z3018⟩,⟨⟨(R Z517 u12 12),(R (R Z4909 u84 84) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5586 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2342 u125 125),(R Z7480 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3375⟩,⟨⟨(R u71 Z748 71),(R (R Z5085 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7741 u28 28),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R Z5341 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2022 71),(R (R Z6864 u68 68) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2846 u53 53)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5466,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,(R Z7133 u28 28),Z2230,Z2230⟩,(R u121 Z3056 121)⟩,⟨⟨Z625,(R Z4952 u93 93),Z625,Z625⟩,⟨Z1588,Z5617,Z1588,Z1588⟩,⟨Z2401,(R Z7527 u28 28),Z2401,Z2401⟩,Z3430⟩,⟨⟨Z804,(R (R Z5131 u84 84) u100 100),Z804,Z804⟩,⟨Z1805,Z6030,Z1805,Z1805⟩,⟨(R (R Z2584 u52 52) u58 58),Z7799,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4292 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1127 u94 94),(R Z5363 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6894,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1374,(R Z5514 u93 93),Z1374,Z1374⟩,⟨Z2248,(R Z7205 u28 28),Z2248,Z2248⟩,(R u126 Z3207 126)⟩,⟨⟨Z679,(R Z4992 u100 100),Z679,Z679⟩,⟨Z1640,(R Z5673 u100 100),Z1640,Z1640⟩,⟨Z2433,(R Z7594 u28 28),Z2433,Z2433⟩,Z3506⟩,⟨⟨(R u65 Z851 65),(R Z5176 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z6614,Z1836,Z1836⟩,(R u116 Z2642 116),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5234 u93 93),Z917,Z917⟩,⟨(R Z1946 u46 46),(R (R Z6783 u28 28) u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨⟨Z289,(R (R (R Z4759 u12 12) u76 76) u84 84),Z289,Z289⟩,⟨(R u71 Z1172 71),(R Z5398 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6978,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z462 u12 12),(R (R Z4875 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5557 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7401 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3328⟩,⟨⟨(R u7 Z719 7),(R Z5067 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5751,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z7700 u104 104),Z2463,Z2463⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z5324 u90 90),Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z6835 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z5429 u93 93),Z1223,Z1223⟩,⟨Z2212,Z7069,Z2212,Z2212⟩,(R u57 Z3022 57)⟩,⟨⟨Z535,Z4935,Z535,Z535⟩,⟨Z1558,(R Z5591 u100 100),Z1558,Z1558⟩,⟨(R Z2347 u125 125),Z7492,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨Z758,(R (R Z5104 u84 84) u93 93),Z758,Z758⟩,⟨(R Z1759 u100 100),Z5822,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2522 57),(R Z7748 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4067 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5345 u90 90),Z1082,Z1082⟩,⟨Z2041,(R (R Z6875 u68 68) u104 104),Z2041,Z2041⟩,(R Z2851 u53 53)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5480,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2235,Z7146,Z2235,Z2235⟩,(R u121 Z3060 121)⟩,⟨⟨Z647,(R (R Z4967 u93 93) u100 100),Z647,Z647⟩,⟨(R Z1600 u93 93),Z5631,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2408,(R Z7557 u104 104),Z2408,Z2408⟩,Z3446⟩,⟨⟨Z808,(R Z5142 u84 84),Z808,Z808⟩,⟨(R Z1815 u100 100),(R Z6310 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2590 116),Z7812,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5370 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6898,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2878⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R (R Z5523 u93 93) u100 100),Z1378,Z1378⟩,⟨Z2256,Z7223,Z2256,Z2256⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z687,Z5002,Z687,Z687⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5684 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2438,Z7608,Z2438,Z2438⟩,Z3521⟩,⟨⟨Z859,(R (R Z5194 u90 90) u93 93),Z859,Z859⟩,⟨Z1871,(R Z6716 u68 68),Z1871,Z1871⟩,(R u116 Z2646 116),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5260,Z935,Z935⟩,⟨Z1957,(R (R Z6801 u68 68) u104 104),Z1957,Z1957⟩,(R u117 Z2748 117)⟩,⟨⟨Z294,(R (R (R Z4768 u12 12) u76 76) u90 90),Z294,Z294⟩,⟨Z1187,(R Z5406 u90 90),Z1187,Z1187⟩,⟨Z2173,(R (R Z6996 u28 28) u104 104),Z2173,Z2173⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4886 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5563 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2323,(R (R Z7448 u28 28) u104 104),Z2323,Z2323⟩,Z3351⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7724 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R Z3903 u84 84),Z35,Z35⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5330 u90 90) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),Z5434,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2220,Z7079,Z2220,Z2220⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z543 u76 76),(R (R Z4940 u90 90) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1566,Z5598,Z1566,Z1566⟩,⟨(R u126 Z2384 126),Z7503,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3412⟩,⟨⟨(R Z780 u12 12),(R (R Z5109 u84 84) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1763,Z5842,Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R Z7755 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R (R Z5352 u90 90) u100 100),Z1106,Z1106⟩,⟨Z2048,Z6886,Z2048,Z2048⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1359,Z5493,Z1359,Z1359⟩,⟨Z2239,(R Z7158 u104 104),Z2239,Z2239⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z652,(R Z4972 u93 93),Z652,Z652⟩,⟨Z1604,Z5652,Z1604,Z1604⟩,⟨Z2422,Z7581,Z2422,Z2422⟩,Z3471⟩,⟨⟨(R u1 Z814 1),(R Z5150 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z6518,Z1820,Z1820⟩,⟨Z2611,Z7837,Z2611,Z2611⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5375 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6919,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4850 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R (R Z5530 u93 93) u100 100),Z1385,Z1385⟩,⟨Z2269,Z7293,Z2269,Z2269⟩,Z3255⟩,⟨⟨Z696,Z5018,Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5696 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,(R Z7624 u104 104),Z2443,Z2443⟩,Z3546⟩,⟨⟨Z879,(R Z5201 u90 90),Z879,Z879⟩,⟨(R Z1897 u53 53),(R Z6723 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2651,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5274,Z943,Z943⟩,⟨Z1969,(R Z6811 u68 68),Z1969,Z1969⟩,(R u117 Z2764 117)⟩,⟨⟨Z298,(R (R Z4777 u12 12) u76 76),Z298,Z298⟩,⟨Z1203,(R Z5416 u90 90),Z1203,Z1203⟩,⟨Z2185,Z7018,Z2185,Z2185⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4896 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5570 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2330,Z7457,Z2330,Z2330⟩,Z3357⟩,⟨⟨(R u71 Z740 71),(R (R Z5079 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨Z2487,(R (R Z7736 u28 28) u104 104),Z2487,Z2487⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3993 u12 12) u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1047 u53 53),(R (R Z5337 u90 90) u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2016 71),(R Z6856 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2825⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4798 u12 12) u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),(R Z5447 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2224,(R Z7128 u28 28),Z2224,Z2224⟩,(R u121 Z3046 121)⟩,⟨⟨Z609,(R Z4945 u90 90),Z609,Z609⟩,⟨Z1578,Z5610,Z1578,Z1578⟩,⟨(R u126 Z2391 126),Z7515,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3424⟩,⟨⟨Z794,(R Z5117 u84 84),Z794,Z794⟩,⟨Z1787,Z5852,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7765 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R (R Z5356 u90 90) u100 100),Z1121,Z1121⟩,⟨Z2054,Z6890,Z2054,Z2054⟩,(R u117 Z2862 117)⟩,⟨⟨(R u7 Z343 7),(R (R Z4829 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R Z5510 u93 93),Z1369,Z1369⟩,⟨Z2243,(R Z7178 u28 28),Z2243,Z2243⟩,(R u116 Z3117 116)⟩,⟨⟨Z663,(R Z4979 u100 100),Z663,Z663⟩,⟨Z1614,(R Z5665 u100 100),Z1614,Z1614⟩,⟨Z2427,(R Z7590 u28 28),Z2427,Z2427⟩,Z3500⟩,⟨⟨(R u65 Z843 65),(R Z5158 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z6554 u28 28),Z1827,Z1827⟩,(R Z2635 u52 52),Z3757⟩⟩,⟨⟨⟨Z247,(R (R Z4744 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5382 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6933,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u65 Z427 65),(R (R Z4861 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5535 u93 93),Z1390,Z1390⟩,⟨(R Z2289 u100 100),Z7308,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z703 u94 94),Z5039,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5707 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2449,(R Z7662 u104 104),Z2449,Z2449⟩,Z3568⟩,⟨⟨Z897,(R Z5208 u93 93),Z897,Z897⟩,⟨(R u117 Z1914 117),(R Z6732 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2659,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28032 ok28032)
