import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s46578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 126455380754476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592305) (lf 1130488178797658132) (lf 4362592305) (lf 4362592305)) (node (lf 123710025113761) (lf 7969741119849947774998) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647185) (lf 3162479) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 7896125297933001785398) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410282221763) (lf 1130507971215212582) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093864) (lf 8781442903887011250214) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 117110136283269) (lf 7822284264148849655836) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040583343) (lf 123158993305676) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 6051162634893771505672) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1085498367919587536)) (node (node (lf 4228128799) (lf 123156577386536) (lf 4228128799) (lf 4228128799)) (node (lf 65425170161703) (lf 8634112172065223917654) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 8191210127429340741640) (lf 66526963769429) (lf 66526963769429)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 9150449850652492824628) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277955) (lf 1130500273559961622) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 8781370839695903424538) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731785) (lf 3506553) (lf 2214731785) (lf 2214731785)) (node (lf 95669055742114) (lf 8634112154473037873206) (lf 95669055742114) (lf 95669055742114)) (node (lf 42336231399437) (lf 1130525563669954602) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444022773874507946) (lf 8781695105466144456742) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10805764245) (lf 8633995046589074866204) (lf 10805764245) (lf 10805764245)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 7453160220494521352200) (lf 6107603027) (lf 6107603027)) (lf 2023651)) (node (node (lf 14966579351) (lf 8634058103580927934504) (lf 14966579351) (lf 14966579351)) (node (lf 4362526761) (lf 9150639026026098540640) (lf 4362526761) (lf 4362526761)) (node (lf 1558297154224275482) (lf 8781695088973470040072) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531660455) (lf 116560312827956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 116561924366530) (lf 1130511268944838682) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808136231) (lf 6272640670563140157472) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 8264898035527627112476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292645) (lf 136352327729216) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1130522266477199422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 8191291221909447508030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 8855473069064303984668) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 136354877866086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531272257522516036) (lf 8560009900915381501960) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147447)) (node (node (lf 15100813469) (lf 7084369473998944649260) (lf 15100813469) (lf 15100813469)) (node (lf 3422904347) (lf 1130493675550572552) (lf 3422904347) (lf 3422904347)) (node (lf 14832803997) (lf 8191102043237306908684) (lf 14832803997) (lf 14832803997)) (lf 3211543))) (node (node (node (lf 9887797121270329483268) (lf 3277151) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 2751766537) (lf 105565330604086) (lf 2751766537) (lf 2751766537)) (node (lf 126458200121538) (lf 1130525562998865952) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266164902) (lf 8191102056431446442020) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 8264952078723155656732) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 8634058116775067467840) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1130522267282505802) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 8560262142076933308496) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944730714125) (lf 100066832859176) (lf 15944730714125) (lf 15944730714125)) (node (lf 3557072917) (lf 8855401042256591503444) (lf 3557072917) (lf 3557072917)) (node (lf 47834326425623) (lf 8191102041038283653128) (lf 47834326425623) (lf 47834326425623)) (lf 136905708437720)) (node (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 1130488178260787212) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973774) (lf 8560262109091584475156) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3211577) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 136350985551916) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362477601) (lf 1130496974890811412) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714764448) (lf 6494019608349008805910) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (node (lf 1044928033423917192) (lf 8634031089679745056822) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129206509461699) (lf 1130517866820010022) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076801067) (lf 8191210143922015158310) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1252047977422446610) (lf 8633941003393546321948) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 62125695672361) (lf 136353133035596) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353743) (lf 7453115184498247565320) (lf 132506252353743) (lf 132506252353743)) (lf 1085497268139327664)) (node (node (lf 6375596059) (lf 136350717116456) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 8634085152666482901082) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 7674728314962298044424) (lf 136904298930391) (lf 136904298930391)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 117659824472116) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13624729795) (lf 1130514567211335702) (lf 13624729795) (lf 13624729795)) (node (lf 195720049868836) (lf 7453232287984164061210) (lf 195720049868836) (lf 195720049868836))) (node (node (lf 5436088337) (lf 3391869) (lf 5436088337) (lf 5436088337)) (node (lf 128654538793122) (lf 9150639002936354357302) (lf 128654538793122) (lf 128654538793122)) (node (lf 114912724082885) (lf 1130511270421233712) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 8560289142783976652842) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563942551) (lf 8265096193911231774748) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607919) (lf 1753174) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 5903651732698609958920) (lf 5839151123) (lf 5839151123)) (lf 2056403)) (node (node (lf 53328528793629) (lf 123156577386536) (lf 53328528793629) (lf 53328528793629)) (node (lf 8120705077) (lf 128658296356966) (lf 8120705077) (lf 8120705077)) (node (lf 9224371956933029675210) (lf 6125012663782550487052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453))) (node (node (node (lf 1188972292932182020) (lf 3244369) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 2751782949) (lf 119858847760436) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 1130522264061280282) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 7674593220167616217120) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 9150503900445091135552) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1130512371275055172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058063) (lf 8781650082664010203198) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6107144219) (lf 7084324435803647606824) (lf 6107144219) (lf 6107144219)) (node (lf 3691421747) (lf 1917034) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 7453223270889304653832) (lf 119311307415701) (lf 119311307415701)) (lf 16712130791)) (node (node (lf 15100813457) (lf 8633895976193365557292) (lf 15100813457) (lf 15100813457)) (node (lf 1414163271698956314) (lf 1130507969201946632) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 53332690034775) (lf 8560172032700990390284) (lf 53332690034775) (lf 53332690034775)) (lf 3162395))) (node (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046832169) (lf 8265006136212335362102) (lf 7046832169) (lf 7046832169)) (node (lf 50032947060803) (lf 1130496975964553252) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032807) (lf 8560262117887677497380) (lf 8121032807) (lf 8121032807))) (node (node (lf 14295408787) (lf 98966515908636) (lf 14295408787) (lf 14295408787)) (node (lf 4228243495) (lf 9150593972437638709312) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1130525566220091472) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662138928) (lf 8781695132953935151192) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 88521223397517) (lf 8264961092519480180776) (lf 88521223397517) (lf 88521223397517)) (node (lf 134152566751380) (lf 123159530176596) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110881991) (lf 7674611221371986198536) (lf 122610110881991) (lf 122610110881991)) (lf 2056411)) (node (node (lf 15235080355) (lf 8633995055385167888428) (lf 15235080355) (lf 15235080355)) (node (lf 4228309039) (lf 1130496974353940492) (lf 4228309039) (lf 4228309039)) (node (lf 1004422578034032798) (lf 8191048005539336503318) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3326265) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 8633895980591412068404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953567392) (lf 1130514567077117972) (lf 12953567392) (lf 12953567392)) (node (lf 1859683) (lf 7305766419586253045782) (lf 1859683) (lf 1859683))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (node (lf 981897982156300482) (lf 1130534359494672422) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545429098538) (lf 8560181054193896308774) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10256777044239291965458) (lf 116558702215196) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 62126769446929) (lf 123159530176596) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353681) (lf 6493920521460625080328) (lf 132506252353681) (lf 132506252353681)) (lf 811091)) (node (node (lf 10805829787) (lf 112161460944936) (lf 10805829787) (lf 10805829787)) (node (lf 1107989974220161190) (lf 8855473103149164445786) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 7674755336560062316552) (lf 16711885013) (lf 16711885013)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 136351522422836) (lf 100617059377319) (lf 100617059377319)) (node (lf 15235375299) (lf 1130531059885998102) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 7305703371390492999706) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 112163071557696) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1130522265537675312) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 8560262124484747264048) (lf 1957999) (lf 1957999))) (node (node (lf 14563844233) (lf 117658213859356) (lf 14563844233) (lf 14563844233)) (node (lf 106114751766673) (lf 1785946) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 6493947543058389352456) (lf 14295916691) (lf 14295916691)) (lf 1728691)) (node (node (lf 87046201075363972919820304) (lf 128654135607336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1405189058732671028) (lf 131957099724906) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15101305051) (lf 7674566187574735667212) (lf 15101305051) (lf 15101305051)) (lf 3260687))) (node (node (node (lf 145138219352073) (lf 3391829) (lf 145138219352073) (lf 145138219352073)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1468229559387799623) (lf 1130493677161185312) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 127008828350631) (lf 8781397864592202580000) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161191059) (lf 8633850931400998748188) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 8486457142587358347328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 1103509465208782916) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913796814) (lf 7674755370644922777670) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 120407194837147) (lf 94569274638376) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170915) (lf 116561923440716) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 6272640657369000624136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943)) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 499757) (lf 1103500665089097736) (lf 499757) (lf 499757)) (node (lf 12913148743045081579550) (lf 8781587004781436207116) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326235))) (node (node (node (lf 112711552966797) (lf 3457381) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824421) (lf 116560447045686) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979607107) (lf 1130514568150859812) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161833) (lf 8560054953404329705510) (lf 7584161833) (lf 7584161833))) (node (node (lf 12147990677) (lf 7896026204447548293148) (lf 12147990677) (lf 12147990677)) (node (lf 11879702695) (lf 8855491103254022799424) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1130531064315183192) (lf 14966972615) (lf 14966972615)) (lf 132507192107185)) (node (node (lf 720662262378037388) (lf 7822284270745919422504) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228309031) (lf 9150666041026793046100) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 7231916385199915925512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007277)) (node (node (lf 1351717) (lf 8634040091381441675308) (lf 1351717) (lf 1351717)) (node (lf 105565935550638) (lf 1130514566540247052) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332689952801) (lf 8781370837496880168982) (lf 53332689952801) (lf 53332689952801)) (lf 3260715)))) (node (node (node (node (lf 1597603) (lf 3473723) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 7822284277342989189172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4765294659) (lf 1130491477466808342) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 8560145016600784257046) (lf 15772475619) (lf 15772475619))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 7181033515) (lf 9150566945342316298294) (lf 7181033515) (lf 7181033515)) (node (lf 1053962173398212802) (lf 1130512369530224682) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234498250) (lf 8560226090190170095654) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14429905047) (lf 136349911810076) (lf 14429905047) (lf 14429905047)) (node (lf 91882494649641645491191824) (lf 136353669906516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670224) (lf 6051207670890045292552) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2007267)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (node (lf 9076653868811560468630) (lf 128657491050586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 8781587002582412951560) (lf 52232909905947) (lf 52232909905947)) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 9150503893848021368884) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704884293) (lf 1130494776270176282) (lf 5704884293) (lf 5704884293)) (node (lf 61029808365639) (lf 8560172040397571784730) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14026940553) (lf 7084306414808068325404) (lf 14026940553) (lf 14026940553)) (node (lf 26941055082509) (lf 123158187999296) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1130511271360757822) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833871) (lf 8191246185913173721150) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118757994446996) (lf 119857237147676) (lf 118757994446996) (lf 118757994446996)) (node (lf 132504104607913) (lf 136354475212896) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569923) (lf 8781343808202534502408) (lf 14698569923) (lf 14698569923)) (lf 2007221)) (node (node (lf 12953329823) (lf 6715425585324827770924) (lf 12953329823) (lf 12953329823)) (node (lf 4093992987) (lf 1130484879457419272) (lf 4093992987) (lf 4093992987)) (node (lf 15101305045) (lf 7674584201973245181964) (lf 15101305045) (lf 15101305045)) (lf 3195157))) (node (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 57727112241161) (lf 128654940913716) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023044291) (lf 1130507970812559392) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 8560172043696106668064) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 8265105220901695832128) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1130525565549002822) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317645164718) (lf 8191291228506517274698) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119857371898002) (lf 8264952085320225423400) (lf 119857371898002) (lf 119857371898002)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 7305658325498614562824) (lf 52232775720983) (lf 52232775720983)) (lf 8121032793)) (node (node (lf 3422871587) (lf 112161729380396) (lf 3422871587) (lf 3422871587)) (node (lf 4362575901) (lf 1130531058946473992) (lf 4362575901) (lf 4362575901)) (node (lf 123710025162959) (lf 7453277320681902964756) (lf 123710025162959) (lf 123710025162959)) (lf 3244321))) (node (node (node (lf 918828892453732493) (lf 3359083) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104984289447) (lf 126456051843126) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328519692063694914) (lf 1130531060825522212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835915945) (lf 7674638259462424887334) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14295670933) (lf 8633895967397272535068) (lf 14295670933) (lf 14295670933)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1130534363923857512) (lf 1712209) (lf 1712209)) (lf 132507057856721)) (node (node (lf 990879889489035404) (lf 112161460944936) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7986405399) (lf 8486511197877514797142) (lf 7986405399) (lf 7986405399)) (node (lf 1777753) (lf 7969786148149640167432) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 3020234789) (lf 8855419034664868462636) (lf 3020234789) (lf 3020234789)) (node (lf 1581121) (lf 1130525561656688652) (lf 1581121) (lf 1581121)) (node (lf 1585320401054597152) (lf 7231871356900223533078) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 8855491092258906521644) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592289) (lf 1130491477332590612) (lf 4362592289) (lf 4362592289)) (node (lf 123709890961617) (lf 8191102048734865047574) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 8043699250522946633782) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206375243971) (lf 1130511269750145062) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355549880488) (lf 7305766428382346068006) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7822230220957683957892) (lf 7896071240443822080028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 126457528238156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078771728) (lf 6124949611188743929864) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1085498367919587504)) (node (node (lf 6375612447) (lf 126455112319016) (lf 6375612447) (lf 6375612447)) (node (lf 65425170161687) (lf 126458199326806) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709622509781) (lf 8781505937789120135176) (lf 123709622509781) (lf 123709622509781)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3309887) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 105565196386356) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713411) (lf 1130507970141470742) (lf 13624713411) (lf 13624713411)) (node (lf 1053968771877191842) (lf 6125057707475405668378) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 1053937981860438178) (lf 8855473083357955145782) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535388872717) (lf 1130531061228175402) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177963) (lf 8191210146121038413866) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659209) (lf 9150503880653881835548) (lf 10134659209) (lf 10134659209)) (node (lf 132503030849709) (lf 128657222615126) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 7674521149379438624776) (lf 5704933395) (lf 5704933395)) (lf 2023635)) (node (node (lf 14966841503) (lf 119858042454056) (lf 14966841503) (lf 14966841503)) (node (lf 8120705079) (lf 128657893703776) (lf 8120705079) (lf 8120705079)) (node (lf 1558295504352788506) (lf 5903633720499123699724) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652258) (lf 8486466143189543338036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112163408068740) (lf 1130512368456482842) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798886) (lf 7231871362397781671968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1204243) (lf 8855193845887406506012) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 1572928) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1130525565012131902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090855) (lf 8781587032269226901566) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2080612379) (lf 126454307012636) (lf 2080612379) (lf 2080612379)) (node (lf 8855301943827497320592) (lf 1884262) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257522515988) (lf 8781370829800298774536) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 7986798679)) (node (node (lf 106113677893777) (lf 100067101294636) (lf 106113677893777) (lf 106113677893777)) (node (lf 1414164371881738282) (lf 1130494775062216712) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14832738461) (lf 7674638245168773726220) (lf 14832738461) (lf 14832738461)) (lf 3227927))) (node (node (node (lf 9887797121271134814221) (lf 3318163) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 7046766629) (lf 7527136373262611120182) (lf 7046766629) (lf 7046766629)) (node (lf 126458200178887) (lf 1130531060557086752) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076870067985174806694) (lf 8560036937906308562980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182836931262867980292) (lf 8486313007608072929308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3154468903) (lf 8855419045659984740416) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1130525565817438282) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 8781623070961850581072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888187405) (lf 7527091329569755938856) (lf 18143888187405) (lf 18143888187405)) (node (lf 11363464594523139899412) (lf 8486484175180238897236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65427317907527) (lf 8560036922513145774088) (lf 65427317907527) (lf 65427317907527)) (lf 1121531563521933528)) (node (node (lf 15235063971) (lf 128654404042796) (lf 15235063971) (lf 15235063971)) (node (lf 4362592311) (lf 1130491476795719692) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708973726) (lf 6125012669280108625942) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211559)))) (node (node (node (node (lf 548899) (lf 3227961) (lf 548899) (lf 548899)) (node (lf 95119098552453) (lf 7084369478396991160372) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691323553) (lf 1130500273425743892) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 7453277321781414592534) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433745) (lf 3457393) (lf 1433745) (lf 1433745)) (node (lf 1044931881915957384) (lf 116560447045686) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129207314800843) (lf 1130522264866586662) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 8560145025396877279270) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10256777044239291965458) (lf 8855301932278463594524) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 62126769446957) (lf 1671244) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 7674476113383164837896) (lf 132506252353741) (lf 132506252353741)) (lf 974947)) (node (node (lf 4228112407) (lf 1376296) (lf 4228112407) (lf 4228112407)) (node (lf 135802505322663) (lf 8855446081551400173658) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 8560172030501967134728) (lf 15101272279) (lf 15101272279)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109426215) (lf 123157382692916) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14161600707) (lf 1130517865746268182) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648525766692) (lf 7674593216869081333786) (lf 1603338648525766692) (lf 1603338648525766692))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 1130512369932877872) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 7969849220534656024624) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563860617) (lf 8486457122796149047324) (lf 14563860617) (lf 14563860617)) (node (lf 106114751766697) (lf 123159932829786) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 6051225685288554807304) (lf 14430150867) (lf 14430150867)) (lf 2056371)) (node (node (lf 53330676293661) (lf 8855473075661373751336) (lf 53330676293661) (lf 53330676293661)) (node (lf 8120606761) (lf 131956831289446) (lf 8120606761) (lf 8120606761)) (node (lf 9224371956933029675162) (lf 6051252709085342334988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162383))) (node (node (node (lf 145136608681988) (lf 3293521) (lf 145136608681988) (lf 145136608681988)) (node (lf 22542605918217) (lf 8486511179185817124916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757849154) (lf 1130525562596212762) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 131407277777095) (lf 7969741125347505913888) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5570256915) (lf 7822194192156302082076) (lf 5570256915) (lf 5570256915)) (node (lf 130304007577765) (lf 112163071557696) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1130514570298343492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 8781695118660283990078) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6107160603) (lf 94569274638376) (lf 6107160603) (lf 6107160603)) (node (lf 434227) (lf 136355548954736) (lf 434227) (lf 434227)) (node (lf 9003002018649834406084) (lf 7674584199774221926408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130775)) (node (node (lf 15101075617) (lf 100067101294636) (lf 15101075617) (lf 15101075617)) (node (lf 1414164371210584090) (lf 1130512367248523272) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 52232909938767) (lf 7674755338759085572108) (lf 52232909938767) (lf 52232909938767)) (lf 3195163))) (node (node (node (lf 95118293049477) (lf 3375461) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128457) (lf 9150449851752004452406) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829040083011) (lf 1130500274499485732) (lf 58829040083011) (lf 58829040083011)) (node (lf 7047274537) (lf 6494019617145101828134) (lf 7047274537) (lf 7047274537))) (node (node (lf 99516339626131) (lf 7084369465202851627036) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 1130531063778312272) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792259289136) (lf 8781695136252470034526) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 86322065875085) (lf 100066832859176) (lf 86322065875085) (lf 86322065875085)) (node (lf 1098977826827436180) (lf 8855473099850629562452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881943) (lf 7969759126551875895304) (lf 122610110881943) (lf 122610110881943)) (lf 3113020)) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 11732417495893667069982) (lf 1130500272888872972) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 8781343815899115896854) (lf 1843297) (lf 1843297)) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 810742502202319010) (lf 100067638165556) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 106115624206496) (lf 1130517865612050452) (lf 106115624206496) (lf 106115624206496)) (node (lf 843875) (lf 7453340372176197894166) (lf 843875) (lf 843875))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 58827026571307) (lf 8486484158687564480566) (lf 58827026571307) (lf 58827026571307)) (node (lf 1053955576194228418) (lf 1130500274902138922) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630361895557480490) (lf 7969903258232626429990) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12282159251) (lf 117658213859356) (lf 12282159251) (lf 12282159251)) (node (lf 91880723694654925561987088) (lf 126458065109076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898670284) (lf 7674512142180183867400) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1666396739890462770)) (node (node (lf 10805829783) (lf 7896161319033439420456) (lf 10805829783) (lf 10805829783)) (node (lf 1107989974220161174) (lf 126458467762266) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711950553) (lf 7969903241739952013320) (lf 16711950553) (lf 16711950553)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 1474612) (lf 127005338443943) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 1130534358420930582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 8191147086930162090010) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940557) (lf 3539325) (lf 14026940557) (lf 14026940557)) (node (lf 33538124898341) (lf 116561118134336) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871693) (lf 1130525564072607792) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929895) (lf 8781623053369664536624) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563942537) (lf 8486484144393913319452) (lf 14563942537) (lf 14563942537)) (node (lf 132504104607917) (lf 126458870415456) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698602707) (lf 7305604282303086018568) (lf 14698602707) (lf 14698602707)) (lf 9224480056518695862450)) (node (node (lf 10625756967207516225552) (lf 9150666016837537234984) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1405189058732654632) (lf 136355146301546) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 14832853205) (lf 8191075021639542636556) (lf 14832853205) (lf 14832853205)) (lf 3293455))) (node (node (node (lf 11342520453) (lf 3424597) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128487) (lf 8855473082258443518004) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027736550504854511682) (lf 1130494776672829472) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805726941383) (lf 7674701306558673305632) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 8634031095177303195712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 1130534361507938372) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317913796782) (lf 8191264204709729747014) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86871888846994) (lf 98967321215016) (lf 86871888846994) (lf 86871888846994)) (node (lf 12148170899) (lf 8043744298613848326220) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 6494001586253917896712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577650871)) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 499741) (lf 1130522262853320712) (lf 499741) (lf 499741)) (node (lf 123710025195735) (lf 8560262104693537964044) (lf 123710025195735) (lf 123710025195735)) (lf 3522845))) (node (node (node (lf 774704907479523460) (lf 3506533) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 92919941079177) (lf 117659958689846) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175256455500821782594) (lf 1130517866685792292) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8121032745) (lf 7231916401692590342182) (lf 8121032745) (lf 8121032745))) (node (node (lf 14295474325) (lf 8043600157037493141532) (lf 14295474325) (lf 14295474325)) (node (lf 12819243183) (lf 9150639008433912496192) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1130534362850115672) (lf 16040714439) (lf 16040714439)) (lf 132507192074449)) (node (node (lf 990879889489084564) (lf 7896071247040891846696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4228309015) (lf 131955623329876) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571222) (lf 7305703361494888349704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007261)) (node (node (lf 2751766563) (lf 117659287601196) (lf 2751766563) (lf 2751766563)) (node (lf 105565935550622) (lf 1130517865075179532) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332287299617) (lf 6272640665065582018582) (lf 53332287299617) (lf 53332287299617)) (lf 3457325)))) (node (node (node (node (lf 106663500726404) (lf 3506491) (lf 106663500726404) (lf 106663500726404)) (node (lf 810742502202318980) (lf 8265006135112823734324) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5033730115) (lf 1130493676490096662) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 8781505945485701529622) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 7181000739) (lf 119858981978166) (lf 7181000739) (lf 7181000739)) (node (lf 1679437) (lf 1130514568553513002) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498218) (lf 8191327237512327004198) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 118209782145171) (lf 1277980) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645491159056) (lf 1736788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898653840) (lf 6124994647185017716744) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2007251)) (node (node (lf 12819095707) (lf 8265105207707556298792) (lf 12819095707) (lf 12819095707)) (node (lf 4362526773) (lf 9150666044325327929434) (lf 4362526773) (lf 4362526773)) (node (lf 52232909840411) (lf 8560262102494514708488) (lf 52232909840411) (lf 52232909840411)) (lf 3260681))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 819750800968704162) (lf 112162266251316) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 11953868503918561476612) (lf 1130496975293464602) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808365607) (lf 8560262112390119358490) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879587985) (lf 92369446043676) (lf 11879587985) (lf 11879587985)) (node (lf 11068316686594672508964) (lf 126456722931776) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 121510062301325) (lf 1130512370872401982) (lf 121510062301325) (lf 121510062301325)) (node (lf 110620845065368920025317422) (lf 8560181067388035842110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118757323341960) (lf 8855446047466539712540) (lf 118757323341960) (lf 118757323341960)) (node (lf 132503030800529) (lf 1835104) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569875) (lf 6051252706886319079432) (lf 14698569875) (lf 14698569875)) (lf 2023543)) (node (node (lf 15100813471) (lf 8043591158634331406380) (lf 15100813471) (lf 15100813471)) (node (lf 4228276267) (lf 1130485978969063432) (lf 4228276267) (lf 4228276267)) (node (lf 15101305037) (lf 6494001588452941152268) (lf 15101305037) (lf 15101305037)) (lf 3227925))) (node (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670245) (lf 9150666023434607001652) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 1130512368859136032) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 8560262115688654241824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 7527082315773431414812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 8486466149786613104704) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1130531063107223622) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 8781587038866296668234) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1286173) (lf 9150395800859894513704) (lf 1286173) (lf 1286173)) (node (lf 3557187621) (lf 8855473095452583051340) (lf 3557187621) (lf 3557187621)) (node (lf 48934106488855) (lf 7453232278088559411208) (lf 48934106488855) (lf 48934106488855)) (lf 1693419988264484952)) (node (node (lf 6644097059) (lf 116559775957036) (lf 6644097059) (lf 6644097059)) (node (lf 4094074925) (lf 1130534357481406472) (lf 4094074925) (lf 4094074925)) (node (lf 123710025162911) (lf 8781442893991406600212) (lf 123710025162911) (lf 123710025162911)) (lf 3277089))) (node (node (node (lf 918828892453707908) (lf 3391851) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128104447402121) (lf 131953610063926) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813212455107) (lf 1130534359360454692) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803241) (lf 7969786164642314584102) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516339626117) (lf 100066027552796) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452267) (lf 116561923440716) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 5534653800828964536328) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856689)) (node (node (lf 1302559) (lf 116559507521576) (lf 1302559) (lf 1302559)) (node (lf 34638307680295) (lf 8634085150467459645526) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 8560081958509419560968) (lf 53332287348821) (lf 53332287348821)) (lf 3187075)) (node (node (lf 3557105701) (lf 9150566939844758159404) (lf 3557105701) (lf 3557105701)) (node (lf 4362592317) (lf 1130531059214909452) (lf 4362592317) (lf 4362592317)) (node (lf 123710025212121) (lf 7305658333195195957270) (lf 123710025212121) (lf 123710025212121)) (lf 3244337))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 128654404042796) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 1130493676355878932) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 8560036930209727168534) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 8486421108292781178934) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314784459) (lf 1130512369261789222) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 7453340380972290916390) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 8043645193033766928412) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 128656551526476) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 6493884492663606050824) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919390896)) (node (node (lf 2080595991) (lf 128654135607336) (lf 2080595991) (lf 2080595991)) (node (lf 105015642841255) (lf 128657222615126) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 7305793433487435923464) (lf 136903762043093) (lf 136903762043093)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012546469922) (lf 112162266251316) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14161584323) (lf 1130511268676403222) (lf 14161584323) (lf 14161584323)) (node (lf 7046996005) (lf 6272640667264605274138) (lf 7046996005) (lf 7046996005))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 128654538801323) (lf 126456051843126) (lf 128654538801323) (lf 128654538801323)) (node (lf 1495239061920104516) (lf 1130534359763107882) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726093) (lf 8781505956480817807402) (lf 15906726093) (lf 15906726093))) (node (node (lf 14563860629) (lf 112160655638556) (lf 14563860629) (lf 14563860629)) (node (lf 106114751783081) (lf 131955757547606) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107619411) (lf 8191029983444245594120) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 8191210140627843104918) (lf 8634085125178692206632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120623145) (lf 131956428636256) (lf 8120623145) (lf 8120623145)) (node (lf 122610245066907) (lf 6124994649384040972300) (lf 122610245066907) (lf 122610245066907)) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (node (lf 116561454579844) (lf 1130514567479771162) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214755541699262988326) (lf 7305658338692754096160) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577771) (lf 8486421113790339317824) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 1130531062570352702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090831) (lf 8191327250706466537534) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1946378259) (lf 128653330300956) (lf 1946378259) (lf 1946378259)) (node (lf 8855301943827497287824) (lf 131957099724906) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531270608053633044) (lf 6125057697579801018376) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 7986798647)) (node (node (lf 123708011454621) (lf 8043600165833586163756) (lf 123708011454621) (lf 123708011454621)) (node (lf 1414164371881738266) (lf 1130496974085505032) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 8265136760400524181660) (lf 8781505939988143390732) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277079))) (node (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112224777) (lf 7896071254737473241142) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575865442498) (lf 1130534359092019232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 8191210142822503530532) (lf 1908841) (lf 1908841))) (node (node (lf 10537312403) (lf 8633886960198017777692) (lf 10537312403) (lf 10537312403)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1130531063375659082) (lf 14027448519) (lf 14027448519)) (node (lf 62129454063665) (lf 8560289163674697580624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478020867438799962132) (lf 7896026211044618059816) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 99517816152213) (lf 8486511196778003169364) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8781397851398063046664) (lf 52232641372183) (lf 52232641372183)) (lf 136905574121688)) (node (node (lf 11476983971) (lf 136350985551916) (lf 11476983971) (lf 11476983971)) (node (lf 4362592303) (lf 1130493675819008012) (lf 4362592303) (lf 4362592303)) (node (lf 1008928926708908190) (lf 6493947550754970746902) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227943)))) (node (node (node (node (lf 1161964990027153412) (lf 3277113) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 99517145063557) (lf 100067638165556) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624206496) (lf 1130507970007253012) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976446263456) (lf 8781442895090918227990) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 1044931881915941000) (lf 8043744286519220420662) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129207314768067) (lf 1130525563401519142) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 8781505954281794551846) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1252047979033059346) (lf 105563585773596) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 62125695672337) (lf 117661971955796) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 8559919828922833928200) (lf 123709085556881) (lf 123709085556881)) (lf 974931)) (node (node (lf 6375596055) (lf 8043699242826365239336) (lf 6375596055) (lf 6375596055)) (node (lf 135802505322647) (lf 123159932829786) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 8781532959386884407304) (lf 16711885015) (lf 16711885015)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 126455917625396) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15235342531) (lf 1130522263792844822) (lf 15235342531) (lf 15235342531)) (node (lf 195719646969892) (lf 8191102050933888303130) (lf 195719646969892) (lf 195719646969892))) (node (node (lf 9731940489) (lf 3441021) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 131953610063926) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1130514568956166192) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 7969930285327948841008) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805747849) (lf 116558702215196) (lf 10805747849) (lf 10805747849)) (node (lf 97318390276241) (lf 128657491050586) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 6125012661583527231496) (lf 14698586323) (lf 14698586323)) (lf 1859795)) (node (node (lf 10625612834976808796176) (lf 126455112319016) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8120705065) (lf 136354877866086) (lf 8120705065) (lf 8120705065)) (node (lf 9224362949183415074970) (lf 6125039685380314759180) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211535))) (node (node (node (lf 1188972292932182020) (lf 3342673) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 57727112241189) (lf 8855446060660679245876) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468229558850871362) (lf 1130531060154433562) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131407277777063) (lf 8191102054232423186464) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 8043555121041219354652) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 7896161332227578953792) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1130517868833275972) (lf 1695823) (lf 1695823)) (node (lf 131407411994831) (lf 8191327254005001420868) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6107127827) (lf 8264916056523206393896) (lf 6107127827) (lf 6107127827)) (node (lf 450611) (lf 1966192) (lf 450611) (lf 450611)) (node (lf 9003002018649834406036) (lf 8191093033839028895752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130743)) (node (node (lf 123708011454609) (lf 105564659515436) (lf 123708011454609) (lf 123708011454609)) (node (lf 532541) (lf 1130514566271811592) (lf 532541) (lf 532541)) (node (lf 105784551419033653416149022) (lf 7969903243938975268876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244315))) (node (node (node (lf 112710479093893) (lf 3391845) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046766601) (lf 105565330604086) (lf 7046766601) (lf 7046766601)) (node (lf 58829979623499) (lf 1130507971080994852) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 7010528451209908797478) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 8634112159970596012096) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1130534362313244752) (lf 14966972619) (lf 14966972619)) (lf 132507192107241)) (node (node (lf 88521223348365) (lf 105564391079976) (lf 88521223348365) (lf 88521223348365)) (node (lf 134152566636692) (lf 126458065109076) (lf 134152566636692) (lf 134152566636692)) (node (lf 118211661586583) (lf 8560054936911655288840) (lf 118211661586583) (lf 118211661586583)) (lf 2056429)) (node (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 106115691372719) (lf 1130507969470382092) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 6125039690877872898070) (lf 53332690018385) (lf 53332690018385)) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 774711505958748292) (lf 105565196386356) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953452704) (lf 1130534358286712852) (lf 12953452704) (lf 12953452704)) (node (lf 876643) (lf 7969849206241004863510) (lf 876643) (lf 876643))) (node (node (lf 113261375897744) (lf 3473779) (lf 113261375897744) (lf 113261375897744)) (node (lf 7181017131) (lf 8634058111277509328950) (lf 7181017131) (lf 7181017131)) (node (lf 1053962173398221003) (lf 1130507971483648042) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407411765419) (lf 8560199068592405823526) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12282224791) (lf 123155772080156) (lf 12282224791) (lf 12282224791)) (node (lf 91882494649641645491191848) (lf 128657088397396) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1008921229322190992) (lf 5682272789415183171592) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023669)) (node (node (lf 12819112095) (lf 8265096200508301541416) (lf 12819112095) (lf 12819112095)) (node (lf 1107986125593821334) (lf 8855491117547673960538) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570708) (lf 8191264170624869285896) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 127005875314855) (lf 8486421107193269551156) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 7969849208440028119066) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (node (lf 24741897609229) (lf 117660629778496) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1130531061630828592) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856929871) (lf 8191237178713918963774) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 87970997764232) (lf 8634058096983858167836) (lf 87970997764232) (lf 87970997764232)) (node (lf 132503030833297) (lf 128657893703776) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 7674539163777948139528) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 10805829789) (lf 131952670539816) (lf 10805829789) (lf 10805829789)) (node (lf 4228358187) (lf 136355548954736) (lf 4228358187) (lf 4228358187)) (node (lf 14832853197) (lf 8560009903114404757516) (lf 14832853197) (lf 14832853197)) (lf 3326223))) (node (node (node (lf 11342585993) (lf 3473749) (lf 11342585993) (lf 11342585993)) (node (lf 2751782921) (lf 126455917625396) (lf 2751782921) (lf 2751782921)) (node (lf 118211393151171) (lf 1130496975696117792) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 7969849211738563002400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 116561118134336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 1130514570432561222) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 8781560015069509140550) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119857371906203) (lf 7527082322370501181480) (lf 119857371906203) (lf 119857371906203)) (node (lf 12282388643) (lf 117661435084876) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 7010510420318724866056) (lf 1761367) (lf 1761367)) (lf 1117028512710705334)) (node (node (lf 2885984291) (lf 8633941012189639344172) (lf 2885984291) (lf 2885984291)) (node (lf 4362575925) (lf 1130525561388253192) (lf 4362575925) (lf 4362575925)) (node (lf 123710025195727) (lf 8191102047635353419796) (lf 123710025195727) (lf 123710025195727)) (lf 3178785))) (node (node (node (lf 918820095555379332) (lf 3539301) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104447402149) (lf 119858981978166) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328513094859710530) (lf 1130525563267301412) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136905372803303) (lf 7305703377987562766374) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12147925125) (lf 8264961085922410414108) (lf 12147925125) (lf 12147925125)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1130531064717836382) (lf 16040845519) (lf 16040845519)) (lf 132507192074417)) (node (node (lf 990879889489084556) (lf 8265006128515753967656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7986470967) (lf 8634058128869695373398) (lf 7986470967) (lf 7986470967)) (node (lf 9076770979996205891734) (lf 7453277314084833198088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1941725)) (node (node (lf 3020202019) (lf 8486484153190006341676) (lf 3020202019) (lf 3020202019)) (node (lf 105565935485086) (lf 1103500665357533196) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457315920) (lf 6494001593950499291158) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522861)))) (node (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 8486367063997741006900) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 1130494776001740822) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 8560262110191096102934) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 10994736874783114616866) (lf 9150593966940080570422) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535388921925) (lf 1130517867088445482) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 8560262118987189125158) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782210711) (lf 8265060165114212745244) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645356941328) (lf 119861129461846) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (lf 2007219)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (node (lf 3691421737) (lf 131956025983066) (lf 3691421737) (lf 3691421737)) (node (lf 50033349713947) (lf 8781623031379431981064) (lf 50033349713947) (lf 50033349713947)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583082487970) (lf 8486457135990288580660) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 117111747289283) (lf 1130500273828397082) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780423) (lf 8781650062872800903194) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14027071633) (lf 7527028272577902870556) (lf 14027071633) (lf 14027071633)) (node (lf 11068316686594672508940) (lf 128655746220096) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793800333) (lf 1130514569895690302) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666798638) (lf 8781541996272953114686) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118757994446984) (lf 123155772080156) (lf 118757994446984) (lf 118757994446984)) (node (lf 132504104607889) (lf 128658296356966) (lf 132504104607889) (lf 132504104607889)) (node (lf 8043744303020015894674) (lf 6125039683181291503624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147495)) (node (node (lf 10805813393) (lf 8633886968994110799916) (lf 10805813393) (lf 10805813393)) (node (lf 4228276251) (lf 1130488177992351752) (lf 4228276251) (lf 4228276251)) (node (lf 15101304989) (lf 7010510422517748121612) (lf 15101304989) (lf 15101304989)) (lf 3277077))) (node (node (node (lf 9887652997286160605188) (lf 3473755) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26940786647049) (lf 131953475846196) (lf 26940786647049) (lf 26940786647049)) (node (lf 117661570228418) (lf 1130514567882424352) (lf 117661570228418) (lf 117661570228418)) (node (lf 8781695141208057757862) (lf 7231871364596804927524) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1220629) (lf 7822230220953321111580) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1130534361642156102) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 8560289160376162697290) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236565) (lf 98967321215016) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074917) (lf 126457528238156) (lf 4094074917) (lf 4094074917)) (node (lf 52232641470535) (lf 7674593206973476683784) (lf 52232641470535) (lf 52232641470535)) (lf 136905775456473)) (node (node (lf 11208532131) (lf 117659287601196) (lf 11208532131) (lf 11208532131)) (node (lf 4094074909) (lf 1130484879725854732) (lf 4094074909) (lf 4094074909)) (node (lf 122610245099727) (lf 7969849205141493235732) (lf 122610245099727) (lf 122610245099727)) (lf 3178789))) (node (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 136351656640566) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 1130496976098770982) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880550) (lf 8191147093527231856678) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226791) (lf 117661435084876) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 5682227753418909384712) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507057660081)) (node (node (lf 2214846491) (lf 117659019165736) (lf 2214846491) (lf 2214846491)) (node (lf 34638307680279) (lf 8855446079352376918102) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882133) (lf 8781442887394336833544) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 3557138469) (lf 119858310889516) (lf 3557138469) (lf 3557138469)) (node (lf 35738356260913) (lf 1130534357749841932) (lf 35738356260913) (lf 35738356260913)) (node (lf 123710025179345) (lf 7453232285785140805654) (lf 123710025179345) (lf 123710025179345)) (lf 3260721))))) (node (node (node (node (node (lf 286739) (lf 3178809) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 131952938975276) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575921) (lf 1130494775867523092) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764496) (lf 8781397859094644441110) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1216014783430770704) (lf 3309935) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1044931881915957412) (lf 112162400469046) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 120410416439491) (lf 1130514568285077542) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801099) (lf 7969849215037097885734) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1252030385236402194) (lf 8486367050803601473564) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 35737416622121) (lf 131955086458956) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595533) (lf 7231754255613330292744) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367650955440)) (node (node (lf 4228112411) (lf 131952670539816) (lf 4228112411) (lf 4228112411)) (node (lf 105015642841239) (lf 131955757547606) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 7453367386077380771848) (lf 14564384981) (lf 14564384981)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794660253730) (lf 116560312827956) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (node (lf 195720049868868) (lf 7231871359099246788634) (lf 195720049868868) (lf 195720049868868))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 128654404575394) (lf 8855491097756464660534) (lf 128654404575394) (lf 128654404575394)) (node (lf 1495239061920104460) (lf 1130507971886301232) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726061) (lf 8560262121186212380714) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805764233) (lf 7896161312436369653788) (lf 10805764233) (lf 10805764233)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839151171) (lf 8559964864919107715080) (lf 5839151171) (lf 5839151171)) (lf 2056419)) (node (node (lf 1318945) (lf 9150593959243499175976) (lf 1318945) (lf 1318945)) (node (lf 4362510377) (lf 8855491124144743727206) (lf 4362510377) (lf 4362510377)) (node (lf 122610245001371) (lf 8191029985643268849676) (lf 122610245001371) (lf 122610245001371)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 8634058110177997701172) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924366468) (lf 1130517866014703642) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407277777123) (lf 7453232291282698944544) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812111379) (lf 7084324429206577840156) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 8633995066380284166208) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1130534361105285182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 8560262132181328658494) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50029725442067) (lf 131951865233436) (lf 50029725442067) (lf 50029725442067)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 7231862342004387381256) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 7986667575)) (node (node (lf 12953329809) (lf 8486322023603420708908) (lf 12953329809) (lf 12953329809)) (node (lf 1414164371881672730) (lf 1130500272620437512) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 1826911) (lf 7305793435686459179020) (lf 1826911) (lf 1826911)) (lf 3293463))) (node (node (node (lf 112710479126669) (lf 3490145) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670217) (lf 8043645207327418089526) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 1130494776941264932) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 8781505953182282924068) (lf 7584161895) (lf 7584161895))) (node (node (lf 12147925139) (lf 8855247889082935050268) (lf 12147925139) (lf 12147925139)) (node (lf 7449468971) (lf 8634085138372831739968) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 1130534361910591562) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792662138960) (lf 8560289168072744091736) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88521223397525) (lf 8043600163634562908200) (lf 88521223397525) (lf 88521223397525)) (node (lf 134152566751396) (lf 8855446078252865290324) (lf 134152566751396) (lf 134152566751396)) (node (lf 65427317907479) (lf 6494019600652427411464) (lf 65427317907479) (lf 65427317907479)) (lf 2056427)) (node (node (lf 12013854883) (lf 1409068) (lf 12013854883) (lf 12013854883)) (node (lf 35738356211759) (lf 1130494775330652172) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926440472734) (lf 7010456384819777716246) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 8043600170231632674868) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567408) (lf 1130512368053829652) (lf 12953567408) (lf 12953567408)) (node (lf 1013430876934635680) (lf 7231979443291280621590) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 9150548930943806783542) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456770) (lf 1130531060959739942) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1630363545429098570) (lf 7969876236634862157862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1252047979033116695) (lf 112160655638556) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 62126769446953) (lf 119860995244116) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579089) (lf 6272559592575707807752) (lf 132505178579089) (lf 132505178579089)) (lf 974899)) (node (node (lf 6375858207) (lf 9150503887250951602216) (lf 6375858207) (lf 6375858207)) (node (lf 855784546461073558) (lf 8634112174264247173210) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 8560181037701221892104) (lf 15101272277) (lf 15101272277)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707747) (lf 131953475846196) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161633475) (lf 1130525562327777302) (lf 14161633475) (lf 14161633475)) (node (lf 195720049623076) (lf 8781397861293667696666) (lf 195720049623076) (lf 195720049623076))) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350187) (lf 136351656640566) (lf 33538393350187) (lf 33538393350187)) (node (lf 112713566560397) (lf 1130517867491098672) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 8191327243009885143088) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14563942549) (lf 8265105201110486532124) (lf 14563942549) (lf 14563942549)) (node (lf 132503030833321) (lf 136354072559706) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916739) (lf 6272586614173472079880) (lf 14295916739) (lf 14295916739)) (lf 1859763)) (node (node (lf 10625756950164884652048) (lf 8855491090059883266088) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1405158271735988264) (lf 9150666053121420951658) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 9224371956382669815962) (lf 7305631306099873546252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244303))) (node (node (node (lf 145138219294724) (lf 3375445) (lf 145138219294724) (lf 145138219294724)) (node (lf 3288670247) (lf 9150593965840568942644) (lf 3288670247) (lf 3288670247)) (node (lf 1468229559387742274) (lf 1130534358689366042) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 128108608413863) (lf 8560036935707285307424) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 8264916049926136627228) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 8265096213702441074752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1130525565414785092) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994799) (lf 8560262135479863541828) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404368998033204142098) (lf 8633850937998068514856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282405043) (lf 2031736) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 8560027915313891016712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 8265006124671624773776) (lf 7822284272944942678060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 499765) (lf 1130517864806744072) (lf 499765) (lf 499765)) (node (lf 12913153249393756454942) (lf 8781559983183671934988) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277083))) (node (node (node (lf 112711552835717) (lf 3424613) (lf 112711552835717) (lf 112711552835717)) (node (lf 89464347790445215167578120) (lf 112162400469046) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 58829979639883) (lf 1130512369127571492) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098345) (lf 8191120071929467584550) (lf 8121098345) (lf 8121098345))) (node (node (lf 10537312389) (lf 7527091322972686172188) (lf 10537312389) (lf 10537312389)) (node (lf 11879702699) (lf 126456722931776) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1103509466550960216) (lf 16040714443) (lf 16040714443)) (lf 132507192107217)) (node (node (lf 121506572181645) (lf 7527136365566029725736) (lf 121506572181645) (lf 121506572181645)) (node (lf 1499191) (lf 128657088397396) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 8781415865796572561416) (lf 122609976533143) (lf 122609976533143)) (lf 2056413)) (node (node (lf 8338730055520019054755) (lf 8043744281021662281772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691372703) (lf 1130512367516958732) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 8560009908611962896406) (lf 53332690018337) (lf 53332690018337)) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 810740302977712260) (lf 7527136372163099492404) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1597507) (lf 1130488178931875862) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 8191210135125922136086) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 3154468899) (lf 8855419040162426601526) (lf 3154468899) (lf 3154468899)) (node (lf 1053962173263995074) (lf 1130511270018580522) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 129207851638955) (lf 7969930279830390702118) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14429708439) (lf 126454307012636) (lf 14429708439) (lf 14429708439)) (node (lf 91882494582086001678942224) (lf 131955623329876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118928) (lf 5903633718300100444168) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056437)) (node (node (lf 14966595743) (lf 8634031081983163662376) (lf 14966595743) (lf 14966595743)) (node (lf 1107989974220062870) (lf 9150639022727563657306) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 8560199052099731406856) (lf 1794139) (lf 1794139)) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 8855355988668131672116) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704818755) (lf 1130493676758532122) (lf 5704818755) (lf 5704818755)) (node (lf 57731273252903) (lf 8191210137324945391642) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456905) (lf 6346436651858344083484) (lf 11879456905) (lf 11879456905)) (node (lf 33538393350181) (lf 119859653066816) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 1130534360165761072) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929839) (lf 8781532989073698357310) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972865490509791368) (lf 9150566931048665137180) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106114751733905) (lf 131956428636256) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134419) (lf 8191047997842755108872) (lf 14430134419) (lf 14430134419)) (lf 2007253)) (node (node (lf 106113677910173) (lf 136350717116456) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228358171) (lf 1130480481410842632) (lf 4228358171) (lf 4228358171)) (node (lf 14832853149) (lf 6125057699778824273932) (lf 14832853149) (lf 14832853149)) (lf 3178773))) (node (node (node (lf 92368641532036) (lf 3490133) (lf 92368641532036) (lf 92368641532036)) (node (lf 7046766631) (lf 9150639001836842729524) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1130500274231050272) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 8191210140623480274976) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013756563) (lf 7084360458003596869660) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693858444) (lf 8043744292016778559552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 1130517868967493702) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913600174) (lf 8560226107782356140102) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119857237680274) (lf 7822230227550390878248) (lf 119857237680274) (lf 119857237680274)) (node (lf 12282388627) (lf 119860458373196) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 7231871349203642138632) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 4362575917) (lf 1103509461182251016) (lf 4362575917) (lf 4362575917)) (node (lf 123710025195679) (lf 6494019607249497178132) (lf 123710025195679) (lf 123710025195679)) (lf 3211553))) (node (node (node (lf 918828891648401540) (lf 3457383) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318121824393) (lf 123157516910646) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175328519692063703115) (lf 1103509463061299236) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 132506789404841) (lf 7453277330577507614758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14295408773) (lf 8486322014807327686684) (lf 14295408773) (lf 14295408773)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 1130534363252768862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507191877809)) (node (node (lf 990878240020267148) (lf 105564391079976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3691307031) (lf 119861129461846) (lf 3691307031) (lf 3691307031)) (node (lf 9076798001593970114710) (lf 7674638242969750470664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 137455329968348)) (node (node (lf 3557072931) (lf 8634058105779951190060) (lf 3557072931) (lf 3557072931)) (node (lf 105015575691422) (lf 1130522263121756172) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457315872) (lf 7010510428015306260502) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178801)))) (node (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 8855301945472603127860) (lf 30239321546787) (lf 30239321546787)) (node (lf 6644359235) (lf 1130496975025029142) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 6125039693076896153626) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 1130522265135022122) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224435015574619766954) (lf 8560289140584953397286) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 963870386419851410) (lf 8486421093999130017820) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97318524526761) (lf 123159664394326) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 7010438362724686807048) (lf 5839167571) (lf 5839167571)) (lf 2056439)) (node (node (lf 12819095703) (lf 8265123222106065813544) (lf 12819095703) (lf 12819095703)) (node (lf 8120623157) (lf 126458870415456) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224275530) (lf 8560289124092278980616) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981128999074) (lf 8855392017465150701620) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111747289221) (lf 1130507970409906202) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 6125057710773940551712) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 14027202705) (lf 8043537106642709839900) (lf 14027202705) (lf 14027202705)) (node (lf 11068316686594672459788) (lf 131954281152576) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886822541) (lf 1130517868430622782) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143398363182) (lf 7969930293024530235454) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118757994430600) (lf 8634112140179386712092) (lf 118757994430600) (lf 118757994430600)) (node (lf 7084346957107568115856) (lf 131956831289446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 46734814781461) (lf 7674566185375712411656) (lf 46734814781461) (lf 46734814781461)) (lf 8121147479)) (node (node (lf 12953329821) (lf 98967589650476) (lf 12953329821) (lf 12953329821)) (node (lf 4228210715) (lf 1130491476527284232) (lf 4228210715) (lf 4228210715)) (node (lf 14832804045) (lf 7231871351402665394188) (lf 14832804045) (lf 14832804045)) (lf 3162391))) (node (node (node (lf 9887797112474236461060) (lf 3490139) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57727649128485) (lf 136351522422836) (lf 57727649128485) (lf 57727649128485)) (node (lf 126457663250626) (lf 1130517866417356832) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076843046387410583718) (lf 7674593222366639472676) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190509587) (lf 8043591149838238384156) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 8265123235300205346880) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1130517869235929162) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 8191327260602071187536) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236557) (lf 7084369471799921393704) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094074901) (lf 128656551526476) (lf 4094074901) (lf 4094074901)) (node (lf 52232641470487) (lf 7969741112153366380552) (lf 52232641470487) (lf 52232641470487)) (lf 136905708437736)) (node (node (lf 11476967587) (lf 119858310889516) (lf 11476967587) (lf 11476967587)) (node (lf 4094009373) (lf 1130485979237498892) (lf 4094009373) (lf 4094009373)) (node (lf 122610245099679) (lf 8560172037099036901396) (lf 122610245099679) (lf 122610245099679)) (lf 3195173))) (node (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 1490998) (lf 128104984289445) (lf 128104984289445)) (node (lf 129206509478091) (lf 1130500274633703462) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957033582760) (lf 8560081975002093977638) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 117110136348821) (lf 7527136358968959959068) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 119860458373196) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220432) (lf 5903588682303826657288) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132506789224625)) (node (node (lf 2214846487) (lf 119858042454056) (lf 2214846487) (lf 2214846487)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 7969849198544423469064) (lf 66526963769431) (lf 66526963769431)) (lf 3219847)) (node (node (lf 3020201989) (lf 123156845821996) (lf 3020201989) (lf 3020201989)) (node (lf 35738356260897) (lf 1130485979774369812) (lf 35738356260897) (lf 35738356260897)) (node (lf 123710025179297) (lf 7674593214670058078230) (lf 123710025179297) (lf 123710025179297)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p46578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1f68c91196e272c7d88faf19da319478a8cf71fae0ddc61948d591260fc41fa89d701260bcc65b8fdf0812319446a811913e523567e48c4f029223543b485550bd233dc2e481c113fd3f7e4498b6787ea0bf41f983f0941322d444748938ed21d9c394871f0346067c0cd8cf71866313c2cd8ce71eaa3f9466e43799f8e32943b38a0505320a6c4a8821b0e561c7c7f38337081631941bc83f7012a0dbc266889319220e541128fc90fca313c3c187af010e02a46768fe309c63f7c67b48938e2e08d413c8a0119f219a450443798ece281430a8fc7194a068c0cf819b07de33dc6198c4f1396166c2cc83c106f21a3c5b3889310f93f9e1fc8fc7194a1d9c5028299043632dc7f381a3032a33dc6328fa7014e3ee27f3c3f91f8e32943b38a050532086c65b8fb119da1da4394871f082a3c5405e8cf7012a3e9c2728fb919ba3f746198fe58aee15944f94fc78ece3f1a7f1c3f912a20fdc1b783891922075c17182250fc21f943bd87830fee1ebc7f18cb71fba0c4a7f1c21b066e102c6328095099a139c0438fe1815233b27efc59b19cd3f7665b84151fb7028c0938bda9faf3e9c3b4876701260b641798fc9196e313c7dc859b1f6202747eb8ce69fb312b424a4fd7892a33b42568bfc9f2b030c0648f949fab3c546764fd38f8e075c7e8c2250f121fa27e7c3f505fa0e5243dc8ab10f53f363f480870f121eca7e5c409196d3f263b48fba9f8f0be41524fc583821792466cf1519ed086e041817b1f8e313c0c28c33043623347e283f70fee0dbc1c4877b19221f841128fc303a23d6c652421b9f7a31947e38c4f030a30cc09082450e561c5c7e483690427084c008821a9f931da4395871718f60dac0fd814b13753f1e7de8c6502f601f43b4815502b2059c0ad8169001e00540618c1517fa009c02e87a30f4a1dfc3c187f90f763f14122821518f607ec0714fc59f7a31940bd808300fa23341fa83f908160c4c65b4fbd82f61da40be817f1f793f0e0418fc183ae08927dfcfbf0bca33da466c17b01061da404982fd05f23efc6488ca519ee075c2f485e50aaa23341f8836f044a1f9c3c287c51f82313c0ac80c301a604346194fc1830a046461948cd82f61da47e08c4f02fa31940e2814b028623327e0c76902aa05640e280d318ca05fc6194fbf8ed206340c48fbd9866313c7ddc0d302b13ee61898fb7810e3ed63fb8fb391461eaa7d8c7690ece02ac18987f70ef61eac04384cf09a23e927d7c769014e0c4c3fb87fd0ef61e143d587db010e3e9c67b85e50bd606c40ad8fab02aa313a7d6cc4f18ca3eac7d3876f0ed21d9c2cd89f7053223340a7817502e61f2c3e7803900ee1dfc3c2849b0f5a20ec2398087083602a466984b919d93eae0ad815d02be30545fe8fa9807201ca7d3c7690ece137426c8fa599ba3d546734fa38112022c1fb4fa185fa3e7e0ee823a91170bf40ee823c8f1f1e3c4454f9d811602dc7cdc41507e93e6601b80569f2f00dc78b4f959f22313a7c9c0ad00ad3e463b481589f1f1ca438f845f08c213c42b94f8d88421dbc78d845f09e2181a1f9c72b0e3e0e521f8c3f3011e0fc27c5c1cb08293e263b383010db602441fa41e98eda1d9c1f683390e061c2427486da83cf079c0f48732914316447b447918f2222827c3c7370eed3e1602a813c9f0704641ca4165829205927c0c75b1eff1e3444c48039156200a7bec0f11ef31ce47bc47938f263dee453876a9ef30d3c1b44f7183463dc41fa4f778e9a3da22fbc5f7115321943c6c78d11521daa7bac1e100353dce42985428b0b1cd4295858501fe15327b8c0930bcd3dbe39b852b0b0e1704079854c9edb14842a14f6b8e9616347b4c7350ec1214e44e88529ecf0da401f82149ecb1cd433a87490ebd3d8e42f886910353d86427885b916a216a449c89d11253d7e19e832901291bb637687769ebb005400b86229eb70be41504f598876003441488a30ef1146e35285b5090a1302289c513011a146a7abc1df05f20a8a791c4291e453d56275842909313d4e39c83669ea30c5c7a7c7e111461fda7a6c8850f893d2e3178f498ed621bc44e88ac83c307840f187329e8f13ac22e4f4589da12627a1c74b0bc13d0627a80949e7f034429e4f3d8b76131a79dc7490ec53ce62cb8f151e393cde2dd84ca9e6b1ab43bb47658e6a1d92504c71f0ebe2822799c6830cfe1d243b04f31816e09f402b4f2f8502015a796c44b09fa3cae4158f2991462112793c0e7040e006a792c2f50db13c8e27584909e431dbc3074f1f89ce146404485e49e3b2f342cd8bd49e23108c7884f1b89ca178e210845e8bc3178c04885e09e33139428c4f178172015a78ac1970c02139c2f24f1389ca117a788c4a909c61242787c4e508b93c362e187768b3f11b42cf876b10b63c2e45a88a69e130bec1524f0783ca0a82782c89910db22ac4364f0385763c063b587f3111a22ba77fc7290e361ab477ec5bb0eed3bee3988723046a0e5277cc46d0b452df632a8eee96cf18543894b6196c22d9c2be8b7c96c315fc2c08b6092170f341e9890a9def14bc298801a9deb1ad435b80869de70c2c3754ef1869a0f8c1e683c29ddf079417b82429ddb1724292859e94d32ad42bf8ab894cb29cc2bf8a7692d329941d183ad12d215fc4b24a659dda0e94532857f14d13bb64b9857f12e9) (q (ReplayFast.packedGroup 6 0x2f6c0518ff718ca0b1c65282db05560fc41fb83f905fa324413381d706261fdc3fd877b0f061f843cc822506ee403c619501180420122807c1210092008460a48f19fee31943b487290e3e400c648900f07e20fdc0498127037e04cc0e58c3319e617941bb8cf70ae61564478500f9fee3194801872b0e3e049c1ca50039f5e00ec7d5827300ad3fde7d7821b059232dc1638ca505b63ef4053900305fa32440eb900f06de3fda807c1a71fbd402e7d7821b059232dc12882c7194a075c05382db0556402a806c4090625402e204836f20130c4c7a78224a00b228c3f05003834e3ebc10d82c91f353ebe5fe821b1fca3ff4632809b0ede400c65290050346067c0cd8cf71866313c0ba815f1f4e3ef43b38faf010e401e14c8944a00b086c7f28ffd18ca0bcc5fe82ab07ee0fd41b783f9200a056c0af8fe3189d401604d8fbd035a1f543eb877b0efe1efc3d1805d0002009c00f8107182a2f6c0918c329ff7166c7fd500397fa086c7f28ffd18ca026c7de82f305561da43b382c1055231ec00a801900523eb4627815f00ba1e843bd87c920060fd404881a3033e126467b8c3319ce03242cd814ea0073eb463d821b1fca3ff415583f917fa00a4632809b1f7a313c0af8ff980ba1e8c3bf87d703593f963b6876705a60b5c17c8fd49f57086c3b687670112022c1fa83311f560b4c7edc2d71fab077c1544fab8436022404583f5066202bc20a421b9f8e329410d8fab1ffa32dc1588bfd015e3f1c6528fab1ffa32dc10d82b117fa0ab463d803b00e605a4627815b04363f1c6528fab1ffa32dc1588bfd055a31ec01d807302da305403b82db032a1da40638fdb1ff230cc0c28fe5020e1f043e1877f0f061f2c3d7814f010e3cb47d38ce719ee133c7ea4ff99fb6086c7e38ca51f563ff465b82b117fa0ab463d803b00e601dc24d82db032a1da47fc8f2d19ce166c67b8f1519da400c2aa90050ade3372802c4cf083a112c415877b0f2a211427f83090dca014467c8f2f17b5400e0ca87690bd2178404981c507e93cb624d87690ece3d5425784ad19ba334c67684d108323ffc67b84ed0bca17a42f585551e594006451882a9fff13440c480870f561ebc3bd8783108a20bc27e85c908953fe665b82b117fa05b460a80c705b61da43b38ff919ce3d542568cdd19da13447ff8cf703123fea7ffc76909da3f127fcccb705622ff40b68c15018e1db43b487671ff21c1414a8b95037e0c2c5704ffb829e1f2c3bf87ad010d3fe624d87691e2a12e467b8cd31f4e06247fd4fdb9f563ff465b8769015633b478a8cf71ff23f6c6194ffd832a0bcc20583f49fb73f6c65b4ff98b8e01f47d5819504363f1c65287690ece1ca438f81051f2a3f9408387c10efe1f2c0a782950b36339c7aa8cdd0aee15945c24fe59f5606541b7837707ee0bf46484fab84363f1c6528c651f7a3f9404481a3033e066c67b8c33189e3e9c7d580c91ff2026c05080a917fa2f6c676803100ee126c25684b919ce334c2cd8ffb8836053c239883b8f9e221441d4ff99f5e0a440434faf81923eba7f6c2db08123fa60538ff29fcb31947f4815b1fca3f8c20a8c4f07ea022c7d54fd19fa21eca7f4cfc7194a3f7c7f4838919220b8c0eb836f18ca3ef47f6808b012e0fd41fc8415035a02dc3ea8bdb0ef609543f082249fdb3f1c6528fdf1fd20e2464882e303ae0dbc6328fbd1fda3fdc7fa82f3196d3fde1278409044a06b43f088a30fa93fd61fa809507f213347f9c1ad1fe3021c7f7cfb30fa93fb67f48c650ede026c0508bfd17b600c47e480731fd7048c0b94fe99fbe0dbc6328fbd0e561c7c619839505fa0fd41fc84151f2a041c3df877b0faa3f940d68097013602845fe8bdb04ee3f9e01880569fcb056c7f18c4f1f56057c0588bfc9fc71da40aa4fdf87e20fdc17984149fbb1dec3ca80489faf03240438faf8f561eb43d7877b0efe1e0c3ea87cb0f8606bc0a785c902113eb60cd8f9096cf09444fcc10713df08943e289c5910a1f9a46ac0a31127041c02483798f7e0a6e451879484370de410d82450e561c7c38b829b07ee224c1b38369007e08540ee8c91072a09540918bda9127091410989bf03f631ea1bcc89313890a6e10d82fd05e632441278cb68437086c7e38ca50ed21d9c1bc89f705360a644e288d507e20fd44e8836f01260bf41798c91196e08943f287830f5e27e42048c6516ce04644f74b678ed215542f48cf71f4e3f6c04349f986f2271446a8b66938b1da410d8fc7194a1d9c394871f0112068c0cf819b032a33dc6198c4f01923eb46738f55138923561fc8fc7194a1da41bc876713ee0a6410d88d513f2022c04982f3196e3ec47d78ced18ca3c5467b8fa71fb63ee24fcc76906f223547e48c4f1f8e32943b389f705320a6c10d83f71fc60dbc1c48cf719223e9c11287e30fca1dfc3c187cb10721ebc04380971fba02542058c65013602840548fab17fa2f6c676814f0062138c004807719ce126c23948d586f225443b4872b0e3e30cc46a83f7072a08d44fa8fd7082a0ce413c89f90cce33e27ebcc3311aa0fe47e38ca50ed20de43b389f70532086c394871f081632dc7d88ced1e2a02f467b809509ca271666e85770aca27ba46ac76906f20bf41f68c9106ee27121bcc21b1f8e32943b48767140a0a6444988d507f20de4045809305fa) (ReplayFast.packedGroup 6 0x2f3434589a0a0730b847dc50238d1630a2602c0ab01462f3a46ac1dd00761cac38b903506d2086241dc2fd0536086c3b6872b0e2e0b4441d8c0507ea0fdc1fc836f07120d9c7cd8415012a40547ca903511aa408c4df83610e561ca406d8c0b17fe30041708185099a03247dc80ab014640cc39487271772304c01884e309ca01dc00d84b90865408e81c902291ab235481c903b055a40f661e8185184140ee61d8185183d40e660d8185186d23563b682d1082a40d41fc903711aa408a81bcc3d18d6308460580c9206540d60b68fa8a0670d841d781071f56201a46ac2ad1876307c06481bf00e6007401888d51789408e266876d05a21cac3948c6b183630dc63480c9204601dc039849b02da036c00d841708f6041c63887c10d1640c63bf9029907211d2811c01d006223545e04fab91461efa7cad0290062408a602c76d05fa0a6c168821b011205ec0d1819f033606547ca82e7180a3eac1228fe7203940be12d8c3c980b31ac60d8c3718a231d405384e11fae056c0ae8073007230127d5c21b05fa0a6c7ca82e7032a066c0cf81a302f602243b682d10ed21d9c7d58c57187a308465984e1205a2f1c018807700e6056c7eb80a9195e12b425c8cad19521a2c2cd89a104f6189465a502d8046028480dc0492027021c7d9cfb30f293eae10d82fd05363e540ea81950336067c0d1817b01221db416882ad202610541f8836f1f55404e3b48767014e02ac8158c5f1fb231727d5c2e70ed21d9c7d58c351832318406484e12056021c62e87af1eaa1e0c62d87c31f5f15940884fab8812275a7cac1950336067c0d1817b192630ec60f8ca118aa0b8406484e1014e021c3d787830f8610547ca83f090771db417e829b05a2086c3b487670022005400c8fad202640a4044809102f6068c0ca807700e6126424d815b1076067c7d7483b802a3eb4173901b1f56096c61e8cb3195a0324270859b0d1611dc41d814e8f9f22143e7502b85ce1da43b384db0d1627dc14e87ef0efe1eb404380a7186a166c6304fab98d630dc6288c7518e203240538faaa0531db417e829b05a20fd4813cf9b082a40960df8072a047407463582671781407612d8261178d406e3b682fd05360b4480d83f70712308412d8c1aa03700547d680190ed21d9c04881a3033e126480d501385fa404c1178ffaa037308460d8c17185230bc156868b0b3627da7d7cfaf183d404e008876d05fa0a6c168821b20260e244a8901b052a307c7cd8073203a0244810c3f5203f06fc20a4f9b811202bc7cd501d80321da43b38499002a3eb417e829b187606140088073012a056c0d181951f5d406e3b389b0a0270bf47fdc3f11f7b0fdc0ca84149f5f31546498c3b1942326c05382e101923eae2708ffa85371d9c7d7421b8eda1d9c10d829b13f20bf47d582d11f5f07941544fab93f20bf410d87690ece3eac7d783f107ee0cac04881a3033608ec67b8c4f00321264673859b13453ebe7d589f91ffa31947de829b18f60dbc1c48c331f5e041c3df877b0f2a404c13b8bdb004640660508048a0273eac4c5500f8c62114a805c3f903593ebe06180c91f5a313a7d5c29b18f63ebc7d5824504c23f9c5ed49f9853631ec6488249053631ec64881d304360aac3b689f900fa020c0bd8fbd18ca3ff465b82d105f20fdc1fa8ff786de0fe480449f9853631ec64881d31f5e3eac10d89f9196e0bcc1618ca505c63fdc80583f706de08943f288970f5e02542668086a017086c7d782c3194a0b8c0d1819f19ee30cc7d380870f5e1e0c3f283771f813fde10d8faf13f232dc7fe8c651f5602840548bdb19da00c47fb819f07e60fc4801c32b00ad3fde17983f506563c5a4fcc29b18f632440e9821b05561db43b3830505ba0b4417c82a9002a3eb46278ff711e2029c0518c6517b606544fc4ff785f23eac2668fa7012a068c67b48f185ba021c7dc87af07f21e0c1f887e506de089214dcfaf04360aac16382c9194a32dc16d829b02f6068c0ca8cf718ca3e9c05380870f5e1e0c3f288f11922093c7dc8fcf9f823f2e1fc836f07e123c614d817b1f5e086c1638ca5059232dc16d81a319ee3e9c0cf8c33032a319405380870f5e1e0c3e187ab0ef61fdc0cd8c4f0192023c15581dd11e20c4c7dfc24504763e561b7810691e30a6c0ca8c651f5e086c1648fca85373ebc10d82c9196e0b1c65282db055623c40ad8fe3189e3f3c14d82fd07ee0fd41c483f9082a30cc801818517b6028c466429b9f2a2f6c648829b18ca402c7ef429b9f5e086c1648cb71f2a2f6c05182c7194a32440eb8fcf05b60aac3b4829b07e20fdc1fc81cb01263efc466429b99221cac38f836f072a0894807829b0fc123363b48fb11f7233b47d388cc9f2b3ebc10d82c7194a32440eb8fcf11e2056c7f18c4f059232dc16d8ff713f3049c6198f9506ee06144fc4ff791e2056c7f18c4f0e561c7c6328fdf02ba0e540918c149f9f3ebc10d82c9196e3f3c1278c909f9f3ebc10d82c9196e099c8018bda91e33ebc10d82c9196e23c45ed82671f5e3fdc6329015189e404c1b7821b059232dc1638ca505b63f3c3bd87bf0fc23f04648838918663e5480bc185020d3f3e8098faf04360b2465b88f117b6028c7fb8c65058e329416d82ab0e561c7c3ca87f7201e0c4c1fc8fcea02b05a47f150139f5e086c1648cb711e2))) (q (ReplayFast.packedGroup 6 0x235610d883b05ce1f0412287851fca0bf43b488d5032a0fd41fb83f906de0e245fd903717be27c41568be504e62edc83884d509c22fcc78a8bf893e32f7c17387690ece1ca438f904b17e63c5405e8bf9012a138c2728bf117de15dc345856513e140de1fc87692072133426a84e1012a02f40e685e519d12fee17382450eda1da45f58bfb1e2a1c1465784d520562f1c139827b18d632d415a86df140d2fee61082e7048a32cc270902b178e09cc5fd8c6b1f223f8c0b380c32066302a815c01f0132406a5fdc24504e604b481b48d59fca0bf420a83f107ea0dbc1c481a303362fec46a8bea97f71dbc0ba82e7048a2fec158809d20f2416427080870f5e1e0c3e1902aa0730ac404e9038a0e73d5466c483b8f821e147f28fc70436324c5f4907710760274170824505fa065483983f507ee0fe41b78389183e40e483882b9178a09cc63450778f0a3f947e38be905fa086c0bd83f507ee0e2483b883a8f831e147f28fc705fa086c3e08c9317d20b8404e883b032a0fd41fb836f0712307c4d7907320a241de7f6903aa0e71da426a84e1193a3c5465049af818603247d68c3a9077324c04e82e105fa105462a83f107ea0e240bd81a30336307c650883b18751f0610d87851fca0bf43b782e70f8226bc20a83f107ea0dbc1c4817b0346066c0ba8bfb056241e4270809d056241cc60c8c17081241da83ccc611896415c83bc15f118d41ce17380870f5e1e0c3e1810720560324625502b8ed21d9c083810f000e03242b2902b205f310c7aa8c4497f72f8c5ef8bf917c2029c2709062935f1f0410d82e70f0a3f9417e876d0ece06541fa83f706de0e248178bdf17f60ab45f290730e0a2fcc3719075176e099c14a89aea0eb02d482350738ed23c545fc84e1031a41c45db80351e2d41c60518267010e1eac3d7877b0f061e543e1906f809241b6000810697f70fe4173906920962fcc05e906d04ce2fec5db506d8ece253c04a868b09c62fc25fdc26904b62fec5f2906b806a3cba825c0ab09aa412a18cc319010d41a60c28fed17c140be158902f12a24136820825b016a306c823c03500ad40be15883f9205e06144a88267208e02f405a904d09aa2f3a823c09d05ce02540648185099a4142817cfed12a2099c8178bbd186e02d401a9046a03b0274014901d00ba0c4c833c7a320cb22943fc47c184361e1417e8beb11aa06541fa83f706de0e243e08c2105ce1da478a8caf013e13547f68c3d207a418e0649050a0bb1e0c82ac7c3020d1f0661082e7196613843e08c3d1fdb06fc7f147c1831a03247f687c30f821e0c0b087af1816021c04c812d178d3fb60c681068f831f043e1877f0f061f2c3d7814f010e166c04b809f195a32bc56bc4e30129235617382fd082a315c1f883f501360e240bd81a3033630846598c3d107713840af8fd68f0b20ec01d82fd0536086c3b68f9b0f0a05ec0d1819f0336065420a83f106de2b5c46a827304ea1c0c7f68c19184230c420490549fdb417427084151fda315c61e8c93178e032417380a120a1418682980869fdb0b84830840920b62bdc15586e100e6328c0ad8feca0c330d45df80c9014641468288086a0bf225c3e1505d882a32cc67a905720ab1b8457b48d595ae0a6c0ee803b0e521c7c11e88d505c241543278577042a0aac82c905d18c2336426f905aa0bb1384170905b18b615944be505b814e10247dc5059983230bc053840909c240e282bc40918c1415620a876d0ed21d9c393871f0e0619647aa8977081231546318c5d0dc21a2c4d750538f86411644b87ae95af105414d81dd0076091411e88d5208a193c02b87290e3e15dc3b4904104ce2efc5de8bcb178a2f5420484df0aca2b5c0a48feca0a31ec4827cf4d020d411612280571343099c1348bd891ab315c61e8c93184232cc17380c909c2041c3e187830f5e021c05090508f0b0bf47cd883b03ba00ec14d821b07ea0fdc04a83f9082a0dbc1c484cd202a235415589a1048a08f43189045208e413c6498c2105ce0324829864f00ae32ac5e381070f861f143c187850f5e20c404380a5195e1134271841d1959414e1228cb504da414602b8bc6a09f091426687270e3e413c32c84e500ae099c826504f848a193c02b904104ce13343b487670e521c7c5e58bc5209a138c2738f39179a15dc5ea868b0aca2dd2826c2e1180a2f3c825c0870dc60c663d9831920931e243ff5047848a30f4133805717794116122903d00ae41040c28267177941061338bba934313343b687690ece268403e8083207640f418987f70ef6220481f8f1509e213b43829041030a30ac61486e30d16052c5ca50418ece311c6228c430dc61a2c4d786bb04ea18cc626503fa07e312c0c68c16a07f06140c48c2e934313341b7876d0ed21d9c81f8c3d1926308406490411eaa13942788cad0e0a32bc659868b0b362e544d086df04ea32d2820ccab208209cc13a8bc7196a18cc08387bf0f8a1dec3c287951062013c821c005089941060ee81070f7e1dec40383af06b2085a81fc4cd03ba1c9c38f90390156028c81f8bc5193a09cc79784e50cb208f281fc0ab0ed21d9c81f8f5509ca13c466f8c05188e33a434582730b36268281fc0a30eda1da481f827304ea08d45de8bcb180a1c0c5ec84e31e721b843198b90a07f028c3b4876700ae2ef460284e31e72) (q (ReplayFast.packedGroup 6 0x31f464c8bc509be028c85190b317d142f60be815f010e017c85dc7ab11461e82851c143214542863b382f9054a42847f24143833e050c85bc2f907ea2e46093841482871e1438f87270cc6067c7e4821b07e60b84122876d18fa30ec64c84df216e02e47f5814312821c0c14082d118d2074c11387e10ef61fdc4fa8be9013a0ae418b49f5806201ca0a1c2e1048a1db43b486e119460a041688c6903a6089c3f287830f5e250c0a18149010e0c344fa49418ed22e440a489409fd71dbc0938feaa1731dbc018803302ed42de10d87850e3e1c9c33183f30eda1c1464e90b58dc62cfa859c01f21520134113879500161dec415844c9fb3138c7ec50b189b6137c66a50af906a42b6043878b0f6942a63f087e90ef61e243ca88332085428e3c290a10e3e1c9c331819f1f92086c1f982e1048a31f464c8bc509be028c85180b32152024c7ec8c9b083a113441588330ef61e243ca87e9215701340018226a153067c7e48c3b07ee02541b784e704563284853c7e5031242963c187af010d428e3b68705213d42863b382f9054a0b1c142509f980a0b843b48c3b193232745e284df0dc62e440a5909d810e1eac3d7877b0f061e544179043a086013284dc087089a1ebc44b882ea1330b1c1524c9f99461d6464f50978fd2218c41950818e3e1c9c33182e10eda1c1483d90810f821f843f2877b0f061fdc3d790950dc6335c6238ce909be062404350958ece2e9c845c295062d42061708767191230e464684d50dc606245d39049810e0a543d99049062d41ee17087690ece41ec26a86e3174e2e4414a83170fee1dec3d587e1010e1f040a58c38a0f71da46448cd70f82137c3f4878910661134228841d0aaa337c27685e8940f074415447c183ae089a1f9c2450f0a086c63f83f30f82025c83d819f2102324c8458a07195e02a40938c5697f710742264a078062075c0cf8fc9187a0bac5fd87e30fd21dfc3c48a07106632cc849c4e7206e1da47ec8cad0bd232a42aa90919956423e320908d883a114a5fdc19f05d62fec1b781271fbd422e63f819f2102324c0eb8fc9187a025c17582450ed21d9c5e380a1014a315c6578f15050a32cc01d8a070efe1f8c113864119563d5465690898d16421e2cd8b2c940f40dc3f78839140e3f64656868b0b360a7423b82ab093601da7ecc7690ece3f62842d0830449413e82787e6a0f71e1463f821b07e641ec8408c9303ae30843e0807d05d6091483c8377202a089461e90838fce0324827507b8f0a065483cc72b0e3e0e5420a83f0a0d3107482cc56508a51f0610d90370f0a31fc17582450f8205ec0cf907918411f061f9878518fe086c8408c932106024c3e088d520f51f060eb903705d609143b487671f9230f43e082270c6219046558f5520b232b4043868b0f5a1dfc41c8ca91966166c23c841708bd32a63b48ca88f833f2461e903705d61da43f287e90f061e243d78833010e41a40c48c5719663c543e08caea1071e1463f821b07e6420464981d7206e0bac12287690ece1cac393871f07ee0dbc7cd8395044a02547e487e5187a1e0c3d78087031232cc27884ed0cc632ac65686410d16052c5c750818ece1cac38f82f9054a0b1c1fa83f7072a10540938284a0ff1904226507d802a0aa283dcc21206e0bac1229079810e1ebc3c187e506ee2fee3b382251f82074464989c785f20aa246ad069207a20ee80a8c5687e7086c81b878518fe0bac12287691fca2fac7e38c9307e60fc44e38bfb11aa021c1fb809320d2315c41d8c21207a06347f18cb320ef07142f2483b83ae0bac3b48fc920b230f465581890c8232cc1138f15107632ba834c17d02fe30f47e48c20a0b31da47e48c3d031232cc654c56f0bd12fee0eb82eb048a1da43b387ab0f5a1ebc3bd877f0f061e543f787e5044e18d43208cb519563d54656868b053a0ad46358281178e27a600f8048938f0fcc7d183f11fca3f1c6498beb0f0a31fc10d871f0e2e026c04f809918ae32bc5e38bfb138e0a043af8cb5026618d465887591759271e5f58c6b056a27a46558641138e0ddc0938c2093d32fac3b7876d0ed21d9c7aa8f1b195a32a4264868b094227a25fdc7270e3e196c331867703963c621f9c78518fe3f947e38c9303ae2fac10d903705d609141b782250fca1e0c3d783f311ab05ec0ca80870136315a1f9c8d5195e31fc7f28fc71926075c175824506de08943f287830f5e2fac81b872b0e3e0fcc043809b18ae2fec1ca50378ed21d9c26d84df203b32b47aa8caa97f72fac3b48f15196613840438099024e2f1a503c4e109c613946568cab13e31a2c20e859b08f10fce3b483f31f9230f40c4817d19663c5462b48d598fe3f947e38c9303ae0bac122836f044a1f943c187af17d6027c26a808702f60fcc7e48c3d031232cc41dc4d505d61f943c187af013e021c0bd87e90f1220cc3f1877f10721f0427684f1195a32ac345849f083a11d23e0c4d50ed217a42aa856f19561904228478584360bf43c28fe50f8220ec46a817b07ea0fdc1c4841513e23fb481e49f1882a0fe40bd807d05ce09143b489f105620c4c3fb87f90ef61dfc3f687a3140e3c5405e903f012a3f8c0b384e302b601740018027053a1a2c6084a0782f61db43828a070dc61b846158ceb030a09d413d8c4718e63f8c0ad901c93e310540bd906917bd) (ReplayFast.packedGroup 6 0x126c18b9067a0ce0182864c8a50f453ede3b48b9d052a052c5cacfb7062d1e7e3c283f313ee086c3b387691eaa32143198c8f21921e7a4fbc0ab013a32247ec8be68f3f086c3c287670ed23d5464284df07e60b84122876d0f3e0c5c3fb877b219e27dc5ca8fe51fb21c123cfc7670eda0ac45f38fd90f3d43263b386e319123f647f28be7218b0ac450246bb84361e140cf8fc902861b043c5830d07e60b8412287690ece18d48628f5512821aec6728ce305560ab415884e1031231c45f8828100762f3405180870f5e1e0c3f28fc106de0fc47d190251fbd431610d864103ae0fcc170824519aa4314864829d0fda1fbc3bd877f0fee1f8c7e0836f07e20fe418a83130dc6027466b8fd917dd432610d864107e609143b486b90d66432c7ec8fe517de27f404e90c8a1970fcc122876d0ed21c1466b8b9d015643260a588f0a18b086c320863519b60fcc17082450eda0ab41588c6f17de0a047ec870519ae301426a86e3052a428e3b48767172a43240a5877b010e1fdc3d7831b0f060fe43f283f120530dbc7e0478b8ed21d9c61c8c450c823d5462146c1861a067c7e481430c620fcc122878504361db43b384db0d16428c61c86350c82313462186c105560ab41588c3717c20a0401d8bbd014640a43c5879f8e0a2ec23c5c0b309ca3c6c22f80771882105c24d802508ea20fc026878b0f3d40a615587670dba1b8c1858c4715ea02cc27290290a311b060cf8fc90c6a31340eb82e1048a1d9c14e87ed0fde1dec3bf87f70fc63f041b783f107f20c4c0518a050d822ef2851c21b061a067c0a18785219a1a2c8518c8d1282321431e86390d1643142ce83b9219543460938bc2a19f1eac3f6829d03aa052c63380870502028c5e150cd84360c34345814307e618fc31d90bf055e43142ce90cb87823c2e389876b1e16223a864c7ab218f052c04350c58ed21d9c5cc50c399ae250467450c197de25045fc4f399e722efa85fc6350c7618fc345876d0ed21d9c5028b9905a216741e081f1216f18a4504c713141221aa851c7690ece421a84acf490c5122b6456876a861b067c7e4814304360fcc17082450f0a1da43b38c7d1876190464c8f551282428c64d8ca109b606242cd80870f561eb43d7877b0efe1e0c3fb87cb10721f941869095044a0dbc1f883f906361acc5cc509585561d9c3b4864119323d5464d84db0eda001c00581d3029e11e42398c6902b61acc02d8b9d17d21c140599045807601ca186c4db05c2021c3d6877f10721eac3bd87f711e20c5c00586b308f1050e0cf8fc904360fcc17082450f0a1da43b381431eaa2504186904518fa328461d8c9b09c2428c0cf89411942062484a80871f721ebc1fc878307e21f941b7822aa147029c0518c55024e2f1284ac19f128232842cd81891f920aac84a8087012e028c04e8bc517d242867f589f4a12b0aac3d687af0efe1e0c3e588390fca08ac113836f000e002c7d1814f08e6056c24d805b00f22fa2822c767172f0be415282a92142080c14386c1833e1db414090b705a10c360cf814312823f2410d83f305c209143c2830d0d761a2c5238c390d823232523c1d70f820a743f188a50fdd1b0610d8785048a0fcc0a1819f061a1aec34584db051e0b843b687690ece1c9c38f81890b362e3c4fb865b0cf219dc1688209172e2e541408a470d820ea47dc46c18ed21d9c0cf80970622301457084e5073e02541f68a948d77067c4a087670ed23d547e48c45190e338c0c481d709c223c405380a318ba049c5e6430d92821d9c3b48f551f920b8412282ab055a0ac435d86dd0dc60c2c18686c1188a321c67181890f8213847e64ca9a08a1f92360c24509b61a2c65487690ece428c36087830fca1f046448c3918ce02cc272859b00761464570902980e6220e0e284148d83220c3604ca997f231d46468ce9007602cc03b87c1093612e43f18ccf0efe106c81446bb92823f2417082451952136c34586bb11061e0c3f290950f82323284ac2450eda1da43b390bf0e0619dc84a8b8ea17f1da43b38b95212b1f042cd8c38995325043b387691eaa0b846438ce30f8213843f2878311060a5435d494189e232a20a1c7850e4e1c7c3318143128242063b382951751280678a8414928342040a187850e3e1c9c331819f1f92086c1f982e1048a1db44a08c3903ae1f043f087e30ef61dfc3fb87ef053a1a2c6228fd90e0a311c05586e3212925063b68143051e280416887850e3e1c9c331821b07e609143b489410e0a2eac37186e11912335c67581d709be0a0460288f102962e4a4a0c76d02860a3c50082d121021e1438f87270cc6067c7e4821b07e60b841228fd92162430485f8c8703ae430c4a08feb214d430e12287690dc233945c9828102962f3405188f0a17f1d9c85f50c18eda0a3c16882e1048a1d9c36e87030502429c85fc68b1751429e6438bcd0f82028c7a84a018f0a1c7c3938663140142060a187850e3e1c9c331819f1f92086c1f982e1048a3f9484090bf214e2f9c5f08be30f82029c0be8fcca17f137c8538beea1030fcc10d8769217e420426a84e109be335c78a8cd8a17f028c04e8127176d42067f281430f0a1c7c3938663033e3f241f98245043642040cf8fc905c21da478a90a3214f0ac450050a397ce2f845fc90a70f81050e3c2821b07e60b8412281432142)))) (q (q (ReplayFast.packedGroup 6 0x1b7436b84cd09ea3ee40c48c8ca1f343e464480bd21fb13a404a50f98ed213445ca8503031217ac6468faf89ea179218ec30502860c04122876721ee0fe420a819507ee0dbc11a83890da61b6c36e81e90de613cc27a827504f6301487c831d0ff6225c3c087c31f5e0b6c87e4faf994232644d7818d1f5d43f618087670db613d427984ef21da40fc0c68fad19b22f5463a8ce30186075401190fb883a003287ccc05183e0b6c18a87fb18362eec44b80230f32013287bc3f1046a3e22871d0f505b62e54871805117a943d60288bc4a1c7137426c8bcb21c633523c1c4dd09b21e0a879c25d18cd43c605689f4a1df033c7d64fa981123ea25eed0ef21e22f740ae8be0a1e3058c0af8c00a1df300c61a816117c543b63b386d30db61b742668318a1d731740bf8c28a07740ec60b817d183143a60bd8c5502fa05fc61d8fc9183d435e08380c9018a300215cc2b921ae2fa2873c4df09b6135426690a317e243960188f92a1c727a485150e18ed21d9c64d8f551931437e3b381d711e20a544d850dd85f21d9c15282a90556074447850db8ed21d9c24a90a30936007c02f50d983ae190411650d59f8208ac3208c98a1a7021c6548fc0a19f225c3f250cd820e307a862c0a3013a2eda85fc24704a22f0215cc2b9056231a283bc7d92073225c3cc502584a240424fbc77b0ed21d9c083810906de15541f883f9036617ac2f08c8d0aca17246428b991eaa1f8e3458c868f3f1da43b384db09be1e0e6438f5519091dfe043905302211dee06180c90f3d0fce3b487e282871e1410d824507e6050c3c1877f0ef6321a3f1c5550aca17a4646477b8ece1da47aa8c8509be30744fb82e10e561c7c1ca907907e2065436083f901260be483b8c7d20722f9c0438fd90f5632243bd86e30fee0c6a3bfc77f0286086c1f982e1048a1e143b487670e561c9c38f839520f20fc4360809305f21f8c7aa84990cc6005c20b8fad204a309c60f84df0c821f043c4c7e90f1220cc226502b8156021a812c7670ed23d541fc824506ee409464c8c3b0c822a4c0a481bf11ed40961708fc10fc21dec3fb902b01560274851864115491f8e3c2814320f21b0417c871f0e560e541f883f91f461dfc3c1821b07e60b84122876d18521f8c1bb81d7044a1f843bd87f7204a40ac051809d179a2fc414082d121a540ae1708295062540963b687270e3e1c0c32d90cd19c92ebe45a8812974f18d43208cda9703108c265477f82861e14395871f0efe0e541f8479f9f5a30e23bfc1430f0a1dfc5c0879f183d2e063bf878302861e1410d87690ece1c9c38f87e31eaa198c5c0879f18f92e5e04883f697031d9c3b48f550e561c7c1ca8b8105f242fc64c4b818ece1da47aa87290e3e0fdc04881a3093215dc00c82a919323284320856517011f8e3cf8c9a8eff1e0c0a1821b07e60b8412287850e561c7c1ca90791f462e5c6148c8703ae0ddc7e087e30efe1fbc14e82ab055a0ac4638902517e12e5e3c2814320f21b0404981950e3e1cac1ca8fa3051e0fe43c1821b07e60b8412287690ece1c9c7aa8663174e2ebc60e8b97190a41dc14084df20562f0a5d7c71f0e4e1d9c3b48f550cc62eba85fc64121030ddc5504baf85c209145d78c270c8242045234baf8e3e1cac1ca837721952e9e38f872b072a1db438190cb174e0ddc5d750a38ed21d9c7aa849517de12b466b4ba78ed21d9c6438c8f1eaa1b846428633174d419605380a3177d3f3e3b38af48fdb075c14e87ed0fde1dec3bf87f70fc63f3c189503b82fe061461a4f39a0ca0c5a5d7c76d0ece1c9c38f87030cb630c43708635174d1e0e5d7821b09b6050c1f982450f0a1cac38f839520f20fc47d181950d820fe417c8783183e3ce481c8bdf202a305c81d82ab055a306c812c03b204940ee34582e1048a42fc5234f398436050c3c290790d820be43c18c1f0d1606541f987671e7240547f290c517bd3ce603e821b02861e1483c86c105f21e0c60f868b175e136c1f982e1048a1db43b48c17207e3c543828f3918551e0e3c2814320f21b0417c81950e3e1cac1ca83f1175e0fcc10d876d0ed21d9c3c1818506ee3fb481d903f0d163c543828c470dc62a9a79cc6e321451e0e3c2814320f21b0417c871f0e560e541f883f9032a069c5d7821b09b6119c1f982e1048a1da43b3837720e2433c86a8bc50d1640e47e08a95176e1f9480a8783177a1ebc79c8c05010d435683c86c105f21c7c395839507e20fe47d184db048a1db43b3828105a2434c09690d50d1640e44e490d7855a2f9286ac9af18d240cc60450d3837e27d2867c76d0e4e1c7c381865b21961a2c65190cd8dc218d455150cb8ece2aaa5d7c21b09b6050c1f982e1048a1e143b687670e561c9c38f8717183a1e7c63e868b072a41e41f88fa3032a1b041fc8093172e41dc8158bc305021c0c32d8c8f0ebe1b845d38669175d40ae05180871f7240ac3d582ab17ce1dec81a87952022301a83bc769030a063461c8c8d20ee3f8a5cbcc7d0eda1d9c395871705a2319c1428367055a26f41b0812d180d1e7e17c90790d831cac38f81950d770e541fb41438f0a1d9c5cb8142861b321c3208cd48287050c0cf8fc904360fcc17082450f0a1db43b48767061a1b043c586bb190e3d5464284df13ee1e7c3598fb70e0a3f642718f1117ce125464182b10056) (q (ReplayFast.packedGroup 6 0x1da45cc87ed0e2e1cac38f839d0ec229642c6859306d22e142f08ba301ce03c42e481571895226e44e889a90a330fc7e48c228fdb1d9c04089b08537305c8778bfe852322ac42840818ed21d9c148881301021fb47e48aa7194e308c4de8c5902fe27240478091033a330c4ea8c9505520a6c00c8c8109320b7465e84d920b52756053876705b6275466386d70db61b743188b95148e13746408655197527562708af293933f245538c23137a31640bf8ca70ede1da43b3815902aa005400b80cf02f2275464a89c915da331c57984cd09b62dee24c8cbc95e70b6c82d4aed98b2308c3b7871f0ece1ca455584e909ea13cc65f8cc30c1632ec2bb85f10aca2dea555c76d0ece025436b86db016619dc38449c9994e325416d80a70ed21d9c0498499197a272417f8c81148e075c318829d0da21fbc36e8f389393329c64a82db1392331a4eacfc9184605fc3b4876722320aa4038809305b20bec24a8cc7197a272626d905a937b2a9c5558fc91846329c3b48767032205640aa9015002a005c067815b17da303404e802700ba1e8c45287ad0ff226f4154809305b20bec24c8317198e32f437184db197e021c78a818d198526f638b872b0e3e1db43b382d313aa0e4c1b489c9073626f2555cca70ed21d9c1fc8413032205640aa9015002a033c0ad8bed181a0274013805d0f4622943fc831305b20b6c554c2a919292a9e7e48aa70e561c7c1c94a0587f228423f6c081187e1fb44098aa68fdb1fb4040872b0e3e08c41c847ed8102204c1488a050fda30e2502c76705362aa411a8a05187a30fc38b871f0eda1d9c1688275081e1d7c626840115e62bb2554cc3f154f103c50847ed9026020410e840f010230fc395871f0722284218ec7671f8208945038c3a8103204c148876721a2050c5538c3d063a30e416e808107e20fd47c4836f0122065431886d7186a08ac36e80a71ea102064098291154e30f418e8c3905ba02047f2814321a21d9c1fc8f9b082a06541fb809506de13a462380ab0fda0c4c61d87fb0552225c0e887e504490c76868829b06392a9e86887692041204e148881321a21cac38f8767140a0cbc1958bb107e20fd40cd819f154e0e52409c72b0e3e1d9c4098c3f14ae0cbc1958a1117620e44553c279046a31343338ba8951308d41c84a578ece2812508c76721960f8c57a48139f921da4887876710260cbc50248138ece2bd4395871f07261d9c40983e31555204e395871f07261c5c3b38c2314ae204c13f875f198a2aa43378aa690271da43b38a95079a1c5c395871f06ce31b4508836106b60ea41e28aa910261d842c888b50af22a244278f6c94af1c5c395871f0ece0ddc1cd83a3190209c413c836714ad43de32d865f09e61b5a810c19b20420552453c143082a43da148c291102622d445383d10ed5447665e84db198d44663b3911894af1d7c52b511b83360fda88cc2a7054a00540478f90878f07441534291878e0a4288ac0cf02b144463718bb0878f0f1c88a9110a22f00940264af38cd22bca888c767155644441f0872b0e3e1d9c1c88271187a103c2008af4a22b0f1c3b383e315ea44441f0840f04e2444e1b88c38a2231cac3b38c371ea607f452c43c787c21d9c1e383e315ea1da488743c79f920f841e3510f882206440df8154a04f064480a43c78e561c7c3b3839315550a461e887170e561c7c3b383c5078e0d341a58291155629641b48367204e43bc7e48392a04f1cac38f8c3f21a2443c5de902707ea067c1ca90f704e21e12887d0d105561cac38f827304fa0e5461e819f05620fd45f09035082944361568c36a2170ad41588c6d04fa329a7e4c1991f91441e3b49106a2131da400f802117da3034883c0cf02d6055a813d0d107f2409c2058c3501420ebc407880d10c622143ce87e700923f040118c3904e230da813c2ab187a0ac41568be1186e00ec8135105837e05e2868c30105e6050a0f4c19b1f921cac38f8767060a050c18083f707ea0e5411a84150da640540f48275057140d605790349f3b0f143c9c79310253e563b3830109d21bcc36b47b98f7222943cb484b8102212c4a84c0598761a2c622484b860a212c3c28081049e096c1338c67178600d402b8089016a3e72425c3050e561c7c1808c0507ee0fd420a884b072a3e54127826721a13c7678e8bbca207093c6464f9581022542425c301180a0fd41fb80811f8e1d9c1c4884b0da61b6c11e86dd099a13a427a801503ba3eb481f8951060a0fd41fc8f9504b631a45f28c7305b6027c18c504d8ed21d9c50289fd13e627ac2b2846d19a9212e18284150e3e1ca432a864d21fe15dc4a8904d109627cc2b2826919b543fe3b4876d0ece3c5427a87090dad30161808081060a1d9c048819f032a1b6c20a90790c9a275c60289509ff703243bf4c0584d21024631484b84d233d2040c30502860c047fd8fc7063a0c140a183010e561c7c3b3836f072a067c1fa83f9082a020427986db0c96049c14540819f9243e4122884b012e020404e80ab21fe440427784e909ea30146448bf3188e33a466f8cd71f8200c403b841d0b361fa424d8863107a11ca880c7270e3e1d9c36d86d70cee197a87fd0fd193943e616d82dd18f9212e7e48127048a0c4c3fd88970fca1e644258fc1044a2f14001804c90970c4c3ff886310961d9c61c8c8521f2) (ReplayFast.packedGroup 6 0x8945038c54912741bc43187e9044a001c00188928447087c0ce817b011e1d9c1118b8105d2465c82c906f10c61fa47e082252333281c650506f8f3a1f1c837519784462e04174821f032205ec04780a101322f8c8839163180631540629193a09e3f0282cc22317020ba410f817b0122023c3b39059110a1ec43f3822b0c62021c36d917d89c23e9a82cc22317020ba410f8fc903361cac38f821d073244a40c8817b0122023c3b39059231e25ac8be832f0dae2ab463286b31dea462e654822aa2fb44644e5829518a9416610f8fc903361cac38f821d073246525c0c21f1f92066c395871f043a0e640c8819d0ed2442462c8cc3014201243cd8885231e2a6a111d12903360914125825904462e04636918b19892e060478089048a088c1a28191049609648be821f1f92066c395871f043a0e64894819d02f6024482c81d722ea22148ca91970d162e048c9912118e9465e0c8819d18c6463c67b86f519e9318e63186f518c946563b48a9a97030644122824b04b245f4894808f012205ec0ce821f1f92066c395871f043a0e640448223068a41648ba888503ae1dbc3b4876d0ece1a2c8c98ce319ea125424c86ff1701464e174821f1f92066c395871f043a0e640c8817b0ed21d9c270808715361ebc44b87e5045a19048c7919198ba3d5462d518f8fb61f140bd8769020e043c06185c902ae056c0d750598ede45fc82c91551942464c65150598ede31d463c86ff232231ca111c191048a092c12c917d043e3f240cd872b0e3e08741cc819d02f60244047876707f2088c174905922fe463c6348c7505520744411c82307d5463e0c8819d0ede45546508ca3231e464e37f8c9d2323182c2f88a9ea31f45540bd8091011e1d9c36b8ca5231b138404383eb0f622214410517f98aa4554628517d8112023c0508099014a31446318be318be0b2437f8340a0b30ba410f9129033a05ec048808f22ea221441083ea844305ec3b482208447087c8948191033a066c0bd8091011e1da462c8c6d0142455464a9175110a1f143ed8221820e06b4061917c843f44a40c8819d033605ec048808f0ed21d9c10f837f22fe3164661824504a2092c12c8221044602846538c6d198a455464a918b07f2463436b8cc709c21a2c0438cbd0f5e3d5424c88971976105c4179058a31b1bd437f8cc7197e13842f88fef810e3fbc0d9518ba2aa32540488089011e1dbc3b4876d0ece0d1489086f50dfe331c3458cbd231312545c08498843f44a40c8819b1f92306461180a105d2087c8bb918784a246167e481911832066c6118405033a30bc8c0817b1f720aac88c8295183d11ae6158aa71865087e7e489bd17be007c0ce8c2f2302066c61182e903223064050817b011e021c3d688a50efa1eac45187d50f2a1e8489480890ed20124122821f02c6055c0ad81ad00ba0fe4155833e82c73f240c88c1901221da43b380170186033c24c800d17fe30a4235816300bd26f67e4819d185e46040cd8c2305d2064460c80a102f6021c3d588a30faa1e548838bff00420124122824b183626f48225183a2c62f7a8c0c7690ece136426e8c291eaa309a8bfc1910336023c3b4876706fe442462c80a100921e543cb88a3114a1eac3df87a322f20b741718ca7192a44648b182a905562fb400a805d22fb056c0ab51798336064462c80a1033a330c0bd87690ece45e460680c50212159465d8f55197a45ee26c8086a2f3066c0c88c5901420674661817b01221da4067815702b6021c26c84d309ba436c65e5177994e0dfc61049bd82b606447e4817b1836306480589bca2eb0b8c0eb87670f621f9c043822d0c621ae436d8fa719ed45ce179911aa2e31bd4369516f8ece31ac7ea8c9290471d9c40f8823112e218c3f287b3045a021c31884e11f4e0bd436d516da2d2313a8aac1df22a945ae417844aa2d30efc65251678f6a11448b2c8251069458e3b382c3054945863b384cd0f3e324417a915f8dea1b5a8aed0bb010d456e04385031e521eaa3dcc7b901c5409e050809918a6409c5f35159818e031461c8fc91839435e3b490d7020e030c0ab515799260efc65351558ece0b041535077a0ee06b287bc7270e3e1d9c87b5151813245428a9c089067d454602e804b229f40e43d2514d8192041a8a5c5250b9216828a4c2f307e92ea65d48086a2871b24393871f0eda450a0aac76f0ed20bc419f8089016205548a3cf91019e05e28a2c76f0ed2003c01f803b02ae05640c88178a28719642728700a2831db43b382d705aa44fe17782a8a27b1d9c7d9513b9f921cac38f813521de0e4a40ac8ab102944e6050817f035a041c82fd05f0fb144de0199135816e015a899c7c5110a20c42285131912e44be417844ca25b15542f08c4aa2571cac38f8390a2531d9c5a4512790c61ea2892c01f00462f84891cc37224302c4164833ea23f2f744a2504581620b24822510f9ffa30f2856c1cb0c1d4086856884c9f67079417b82a89f5b218c3c34f9f85e208ea7c4c71f0e5215dc09485709ea3021c7d9804a9e73003c018817902ad2ea644287b095e704b42084aed82421042553c6f70dad1e463c8885693ab0bc47cf49bd8ede023c0448191137a0cfa3f6c7ed219527260ca8ffd0e2e1cac8778fad202a0da400a800f1fca08424dec2c902f11fb63f68767137a0e945d949bd8ece))) (q (ReplayFast.packedGroup 6 0xf96050817b0122023c3b3889304520ba41758631197a1b6c4fc4221a24232b210fc76f034e058c0ba815b014204140bd80910ed21d9c61c80c9229a1efc3e287c31146221444b87950f621f340a7821f190e125425791791905087e0bd872b0e3e166c64681a30732320450283e508de021a0b1c17b011e1da4395871f0ece3f240cd819d0322058c10f83e704420e648138c81191a314c8cd91a318fa446415482ab002a055c0ad8ccf080a465463f918f22c622145f387a700b9333e8cd9027035a44e43ed9159110a301c3d3910700ba2f9a110c19103360244047876d0ece44f4667822109b2138426984dd1f4e438436d86d70caa316c65d8cd719aa1bdc8518fd908260b4c655840505270ac44e64221999e44f41f3821f032206740cd8fc902f60a4c64a8c550142465c04387af0442225c0009054a32f44f462a8091011e1dbc38f87670e520bb416f8ca519261b6c36b86f70caa182c64e8577193245162f8856516fd088610f8191227a3154050819b192a333c1f3817b0112023c3b487ab0f5e228c44b87a10f2a1f543e18049020e088412280c307f210140ab8c9302b60cfc8d882ab00b90a4e8a283e7043e066c0bd82930002442408382e520c10a4e8a28ccf07ce087c0cd817b0122023c3b487670526055c00a80170186126408387bf0f8a228c44287950f6220c40248087048a0b94173823d197a331c318865520d232ea8a2c191008e02848328099228a315a149c191008e0a4c8cb819b052646d40ad8ccf225205ec04391b1052a46b28dac2e505b6329a149cccf225205ec1499145236246ce14c8086a3630f9c10f819103363f240bd87690e561c7c3d787b1112e22143e18107018a46bc8c78393153546be5f191071805451689481910122023c3b380a1014a317c5f18fd9228a3172149c15b225206440cd817b013246b41558293010e1eac4518795009209142088154a35b026466783e7043e066c0bd809100ba1e943d18897114a1f0c3d6810f010e15542b282e505ce32ec663865508c5333e89e83e7043e06440ce819b02f6330c6308ca101420b9466780870f561ebc45188970faa1f0c2018220999f44f40ce8ca10122023c3b487672356338c7aa849919b2005c21184d109be055c6678ce919ee056c0128fd90dae2fe437b9151056232ca1f3c21f033a066c1f38373198546ae048808f0ece135c26d8cd919ee438e32a86da87cf058c0c8819b02f6023c3b4876721c6409c6408c530f06466c8d18c7d22320aa4155801503be055c633815b07ce22943d1805d17ce458c63f840505be09747dc43e78f5a1f5c04383e70359468e0b1919b0f06066c640902702f60b947a8519b803e00845f39107180d45e6012804a8f071da43b38782a1c7024404787690ece44f487184d909c2134c26e8fa721c21b6c36b865519aa335c24c90a30dee005c00f8cab02ae0ac40ad9150a1c744f410f81910336466c415882f1062228c44b88850f421e543d787c521c6008c8d18c59192a45e405082e70092331c1328223198946a61768ca4a3470dcc10f51458d162a9c63250e3843e066c871837318d9438e0cd821f227a467c8cd8831110a1f1441788970f5e20ac45187950f420dbc8948191033a05ec048808f008e1db43b381dd0476090c122827104ea45148d0868b23461b5c32a86dd0e1213e41b98c5922f2329c050829321c5469e89e876d0dba1c0c32a8c991956316c65d82e501464696202831aa28b024404787690e4e1c7c3b38f550cb2451436b51a186e632f28a2c76d0e1245140c880910ede1da43b384991fb2005c1698157043203c40bc519b86de087c0cd919b06e6403e048808f0ed21d9c65e8f55093232ec00c84170aca403c121519ba27a087c894819b23361a2c8cfc3731929466e1b7821f0336466c8cf91a10c6241a48d1865506e632ea8d1c373198d4686048808f0ece090c36d81dd18f5467e89e821f0322066c0bd8091011e1d9c8d086db227a18c483486551976316c8cf8c98a343331c6328ca5233f0b94816519b811e091411d824103ba18c4834919b19ba31ec327826519f1466e32a822318de099466d421f82c644a40c8819d03363f240bd8c1d1832308c617913d0142460460f82e5010e1eac3d788a3112e1e54417919b06de467c614868b1866088c8218c31043e09ac610519f8122023c3b487671eaa12646138019082e090c8cec6310899466e7e4819d185e46040cd8c2302c6307489e8c1f05ca064460c80a102f6021c3d888851042100c1f551878c6208f2821c091011e1d9c36d86550c62410c6134b818be2140a4dec3eb0dba0fe41a242238122023c3b3864d0db5087e1228fc902c6307489e8c1f2252024404787690ece27547cf8241183600641328499186230a4326868b1865058e8948191033a066c7e4817b0ed2087c1118c19184630bc05082e923022e044de808717be1eac3d687af003e228c45288970f421df43f28a070496306c8aa8c1f03ae058c0ab815b052a0172503c08f0ece3f041128a07183d2e067e4819b0446308c17481911832028489491871841088e0c8804704462e048cbc0a120ca315a5c0c223043e3f240cd872b0e3e08741cc9129032206740bd8091011e2e04128824b1966315c8b79175110a463c8ca4b81843e05ec5c082e91125416604787671f82) (q (ReplayFast.packedGroup 6 0x2a6a10fc16302f60244047876f0ed21d9c0d380a1043e0c1c0d18221187232343c182290ef60dbc1f887f11922253419589a518fa0aa48b1915500322f9c0ba8c670932057c1308c870b3622fa4d2c2e7010e1eac3d788a3112e1f543e189f6929b1e0c0bd808f0ece0a9463e82e71fae056c0ae815f180e3ea45f347f1991a069c048808f0ede1d9c36b86f506661bdc19c8c8f054a3224305826d18fa17c44a6829513491dee114821f060e08840d18c8d0f061dec0b18c39014205ec048808f0ece453489c87bf0f8a057c451888517ce1f543d891630366021c63e85f105ce32245538c9084530c1c0d3810520f108861bb80a102c605ec8908221045230f461b915518760b8c12a8892844305ec89080a10192453489c87bf0f8a057c45188850f2a1ec43f38ccf0fe20882667c24b199b008c02447f1814205ec3f88be522aa09545f482e311251fc612a8cce860f087c050816302f60c1c66691210fe230fc65380c9229a44e43df815b02be228c5f68795009641140118c6c8fe305ec1838ccd2242087c05081a7011e1d9c1748893048a092c12c918f054a468c064913902b6057c3f88413077e2fa48228c68a347058c3b3808f054a05ec0449129187a313461d834103ae1bfc37a8c47189e135434580870f161ebc867822ca31f33340bd830701420ba4449824b22420414395871f0732087c0d381630122023c3b787690e4e1d9c8c79129187a30dc8aa82c9187605d43f883330dae313c602868b1eaa1e2c3318aa4a31f05ec05082e91126092c0d38091011e1da43b380c9229a44e43e2815b110a1fc43d884130666021c36b83bf0292415454a86b5152d33361838163043e02840478c3919020324666913917ce056c0ae8c071f52463c8cbc3bf18f90c1e1bb8306a31f0aac8b182c718fe319c16f825d00460c4c0249027a0721fea666c1631872087c050817b011e1d9c0af81ad0fb60efc4428c7d0f4e0a94155801f00b9087e050810502f602241fc821f06de0fc4666837f204e2aa48c78cbf0ef2007400f8023004a2fb46368cb900ea41142579177197a094416e84cf2027404c028477982c630fc06480a102f602443b4876700961e5445187790f7e003408484170aaa126465e841d08ba32ea8c7c163187e03240d38105034a02840bd80910ed21d9c8c7804b0f2a228c3bc87bf001a042420b85550932178465e85eb232d463e044801d003e00945f6918f1971465e0b18c3f014205ec02587950f32228c44b87790fb200340d7841b232e32e2554c08f0ece07440eb8aa8a32f02240ae815f181a2fb401c918f897201d2813c0a102f6056c8c781af0fb2225c3cc9026a31f069c0b1836f07e20dfc61f80c9020a06940bd87690bd617842aa81090f7e228c3ca90278ede069c0b1817506de0fc41bf8c3f020a06942e380a100960144011824504a2409c8bb5189821206bc8b0c5550bd61782666c3f9043e0dbc1f8830786e6320210fc3f9014204140b1817b043e1fc461c914d0f7e1f1445188850f421e543d88ccd010e0c1c63390f9804609840244307814202241838049003a007c5f3904500e631fc16390f8860f058c61c83f9014202240478245060e31fc822833f17ce0aac891c01f22453336048808f0ed21cac393871f0ece1e7c3c18c91191a1b6c0d18399190246542028a0508de31fc64391611eaa197a3f8c0a102c605ec0488089011e1dbc3b4876d0ece333489087f1187a44a41148c3722aa30ec1718893048a09641a28c4d0dfe1bd46279189180908a6050816302f6024404787670496074c449906f05d6218c62787e904511fc60bd9121199a02848a687bf0f8a228c44287950f621f9c3f88beb0442007c1258048a243028412882dd11251fc60bd914d0f8a22143f387bf11461e543d08ccd0142024404787670fe24484449804905d6000c0119055045308a48bac6310db544860508089011e09141258259067e0d14155917522420bac82a86f51946455463c5175811e1d9c0e8800305522fa4891c15f00b944863d8817b010e1f9c048808f0ed21d9c11686310db6415435c8b990292251282acca522aa31ea3f8c17b229a1f1444287f10fce1ec405080910112023c3b381d705c6021c449822d048a18c419f86db05560a748ba86b9077e068c6634ccd814205ec044808f199a45343df87c5114622143ca87b10fce1fc4667824504a2092c12c822122c60cfc1a29121055631a463c81d705c61bd414e8087045a1ae463d422182f60244047876722de075c1718087045a40dc31886db196d087e1fc821f0ede069c0b1817502f633348a687bf11461e543e288850fce333c1258251048a1f0c44b87cd0192056c0478221029e166c813916f19660a3c0d19156a04f023c8b1912118ea31a40d183bf18d9333e050817b0122023c3b3889300920b7417182eb0006008c8b7822922c618c436d8ca4999b02840b1817b011e0f9c44982dd05c630f48b18c3a87cf058c047824504a2092c1f2422182b602840b1817b0ed21d9c11088850f8a1f6c8a6810f035e31142aa85eb1eaa1784621856518950886050879b0442012a1f2d123187908863f387b10ede069c0b18175014205ec048808f0ed21d9c01282211eaa12547ec84af00e2332466682a509a2325c17180868443008c001808f18e20f9412282510441) (ReplayFast.packedGroup 6 0x158c2ae8f0aa36f13840bd80870f5e225c3f287ab11461e8404787670c82460415482a522c645540e882ab044e092c8918be4a3031da464d859b1725457e048808f0ed21d9c23384990032105c1548c7d20fe4382841c4e1131a05ec04387af112e20bc3d588a30f421ea40c9819f01221da43b390831eaa125424c849b082e457c21184f91fb246048c1907f17de057c86d518399062f9c012815f00bd457e04887690ece1ea40cf819309c205ec04390830932105c7aa87af112e20bc8af918198a641fc62d515f8f521d9c3b48091033e13840bd80872106125424d87ab114621141df8cbf0be213f2841c7690ece0efc8448cbc9f9b0dec785499f877e31624c6c7a90326067c0b1808f0142028c04c8c3518b246f462b47a98442087c0bd808f0ece307461787a92302263460f82a90032077c60d824b133e30cc1758fcd140e028c04c918318413f3604886310c82117c613499f843e058c60b8221185e02443b48767011e263460f82a900321264614859b183a077c60d824b054a46043d4817b0ede1b6c36b86312106281c17482dd1846308436086f7065e3064615860b0be2267a503cfcd044d263610f8221185e460460e87a902f60244047876705c6263461986db0dae18c450382270fd2218c3d980872107028c0528c210dee30aa503c25104b230843f88c30931b087c60e82e3044230bc8c08163182e1da43b3898d211230a24e2c68b173126363d480910ed21d9c7aa8499184e105c320844d1066218c3f48255044d088610f8163034606846118c17183a0884128824b1842306c8aa846a8fe30244047876722bd088610f81a10346308c0cb8c19080608821f3c4cf010d088610f81a1183a1ea40b18c170346308c174819718320284395871f073205ec048808f0ed21d9c11082270c621fc436d8c21186619046138f551852136c04387ab11461e841f347f18f5230640508c2302f60c142098a11234630cc35c91ac8f53023c3b381d103ae0aa460f4221843e06840d18c2302c6305c60e81971832028411082e90e561c7c1cc817b0122023c3b387e90fc2218c45187b30fee1ea48bb84130636284436e8ef50dae30ca3d4c1a1043e058c60b81a318461fa443187a907cf0f9c235c3bf183d0f9e0b181a1182e065c60c80a1011e1d9c15291630556448c5ef422185d205ec048808f0ed21d9c50387e90fc2218c45187b30fee021c1df8c1f05520a9400c82ab09320c4c6148c2109b6133c235421f8e561c7c082821f04420f9c4c683e106fe0e6412a89c5210646dc04c87f1237146f65f1916323770efc62a51b987c204140b181a506fe0ba40478767077e207c11281d103a60aa48b78c6917d241140db8a6c903f05ec40f51b786fe0954174817b112546363b4876709b6137c8c85083843e08841f3898d06fe09544e282e9014646c484187f1231a33da3f8c37f04aa1fc44e2518d85d225340bd8091011e1da43b382a9054a006415584991f72136c671508385d20dfc12a80a3236227140b1817b011e420c8c68767119a45b415582a4a363024404787670db61b5c31886dd232b465411549c585d2058c0bd808f063a207e3f28897103e0faa4c6c22104aa058c4c68c3f04420414395871f138946b617580a3010e1eac3d788a3112e1fdc3f2831b044e1acc7e751a385ba024404787670db61b5c31886dd044e46567a7831a931b023c082821f224e2694110816301221d9c3608c3504aa26348ca82dd05c60bac62b8c5518ca3f1c19986d6a32b058c61a8377210542161548c5487cf087c0828163011e0f9c8939085187e1b0461a5127832e068c62c5085844209540478105043e0f9c4d283f904421cac38f898d138b0e641bb89c4912322ac4488712938b2aa40bd90850122023c3b787690eda1d9c16e82e305d6329c64a8cc705520a948b186d700322fb437b832f093232fc2638cbd093e258a4c6c0c90442087c0828091011e1dbc3b4876d0ece1b041f8836f138a31742cd908305ba0b8c1758c5718aa31947e391630dae2f8c37b832f18be131c24f898ca10705ec8419058938b05ec048808f0ed21d9c7aa849918b600642b282a9022231543e282e3138a3f024d2ccc30d8231821f3c221043e04140b1817b0e561c7c1f082e906fe0e648ca83e70b961fc44d291271966463e0518892a24f26941bf82e9011e1d9c1df814919420aa4152916303a20aac5fc82250132007c4fbc05d224e1fa24d2c251049632cc63a9155129b0efc65047f186fe0ba40bd8197229a1f1444287e720b209441258c57077e45fa3bdc7c32299172e625819718690f9e502837f232a0ba41f083f9020a058c2e381a50ef6058c0bd808f0ed21db43b3894d0ab215942e485cb1892310c54f8f550fe21814622808708da1ebc54388971e7a1f941f3831c929b171c082816302f61dbc3b4871f0eda1d9c3948a910ae615dc7aa8c4509b211b454387f1010e1dfc3d78007112e1f94112822d07ce18c42648f1b098d1fc63b387691eaa058c0488089011e028c04c80a5187a2f8462391630c0a301428c86f7189d1dee1f0810502c6171c0d29195029206d447d430787c64652114c76915c9088610f8c53011e04143608c8102c630e48cb821f18a6065c646808f020a1b04640872b0e3e0e640b18c3901221da43b382a900321264643859b06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x326464d81a304d6135c4c68b9498f31db410f82230e1244f47b382d31fb2024404787670db619543d486dd02c605ec16d9043034631e47d384051886311426b8318a087087c048808f0ece1b6c32a822302f6088466c8ce309ae2e527d3c2db0dba0efc63c4f67843e1b740d3913d1096104c4c68c79080a275a63cc21f0446331413583170ffe0144431879c8f53069c10f913d02c60244047876f0eda1d9c3d484d309c2136426e902f1f4e438436d82230caa1c2466a8fd9214605d416988a782be0ac446447a98dba087c89e817b114e1e144c682670f51318e38b872b03ba3d9c10948a7843e44f40bd82230442229c3d4898da36a0b7c64a4973810e2e543d588a30fee469464a82ad18d9229e394821f0122023c3b386db0caa1c7c2e3819f0aee069c1118221227a229c20a83f106de263416d8c1f193215942048972931b087c0bd80870f561ebc45188970f2a20bc83890428f53021c3d588a30fee102418d4221808e268210fc16302f60244047876704421ea40cf8193131a1b5c36e821f18c630e46298c81191a1e0c0508c7918fe101418c82ab054a465a63cc7a90326318c62980a1043e05ec1108c8d0f06021c3d588a3108a02443b3808f131a1b5c36e86f717023222631c21f0122023c3b3898d0db618c43d481930442457c6318c61014246dc8cc91b9196610148d181d103ae31e28dcc0910ece023c36b86db0ed21c9c38f87f10dee197c6748f55099e338a8dbcc63131a0884128825919661fc467a519982f6021c3d788970fca023c3b38a070f82466263cc2a91941318e10f8091011e1d9c4c686db0c621ea40c9816302f6318c63c8c35014240bc8c882a903a2281a8c8cc3b03ae281a817c7690ece136426e902e98f3318c10f8091011e1d9c4c686db0c621b5c3d4819302f61da463c8fb5210a281c26c84dd2321421605180a518ae1bdc62f4fb5811e1d9c0e881d7210931e6631915f043e02440478767131a1b6c31886d702f61da4393871f014231e4332865f08923d547da81d10006075c15490e109b2406a8b7cfdd0f553ed636e8a07044e134c26c87e119be228c37b87f7234a32b263cc0a118c6457c10f8091011e1d9c4c686db0c621b5c0bd8c7903a6281c26991b70fe21bdc6754c798142318c8af821f01221d9c047898d0dae1b740bd8c79236e45bc04384051f6a0c6a8dbc091011e1d9c36d84d909ba32d420291a303a2075c15490e0996b32d43258caa98c7457c0488767011e263436b86b10f52064c0b182510496096463191ad18f232d405086f322de134c657516f82c626348d687a903261ac40488767011e1b5c631821f02f640848b751ad987a1fc46264c6398c6315a8b7c0910ece023c4c686d70dba31e465a86f3170232ba63cc7f118f245541df8ca2a2bf087c048808f0ece263436d86310f52064c0cf822102f631645548cc3014244c4503825104b2329c3f88cc4a2631da43b384d909ba32f47aa8cba843f02443b3808f131a1b5c3d48193033e088410f81630ede44c417482dd05c6214462c8cc3192a329c15287f122c61bdc1978cc502ea2fb43058cbf04b2448a898c0910ece023c4c686d70f52064c0cf822102c61dbc61c8c531902323417282df18fa31fc15287f122c6455437b832f191e05d45f38c670c163224132912382be17c4460498d8f52067c4c69083a1060bac1768c80a10732441748cc6931b26343d4819f044205ec0478767210632446638cf71f4e021c3d588a30f2a448c65282a903be333c63d512382c60efc6275083931a1ea40cf822102c6420c6468cc31896448c4a65073a0e6338a891c17b0122023c3b48767055200640e881df093231d4671824b09b6281c318864108be3362841c98d0f52064c0cf817b0ed213848918413210644c404387af112e20bc8af916f18a6320464391ad18fd45fe2028ae4a2df023c8db917f04a2092c8b751b7833e064c209808f0ed21d9c0e881d315520aa48b78c55193646b6202859b15c945fe270817b010e1ec444288610f5e225c3f2819f0326104c50382250c820dbc8db917f235a31742cd8306a36f18c4270817b0122023c3b38cbd197632542cd82a9003211942aa85d0a2ff46b4202917f060d46b6270876915ca46b48bfc59b195944c63d4819f0326104c270816302f6023c3b38c39187e30d461e8c3b04a2101415481d12359420e3d4819f0326448c20984e102c605ec8418c39187e30d461e81d704a210148d6512389c226340b1817b01221da43b39123225230e48bf8c3b180a021c3458f5509321ebc3c58c43082e44c28bfc16302f6024404787670552455400c81d1186e092c50386310c82117c621512389c226343d4819302f6021c3d588a30f2a420c8918c53199e45fa891c4e1131a05ec04387af112e20bc841915f0f62221443087ab11461e543d087a90326058c0478767236e46e48de859b19360a948b182ab22462fc28dec98d0f52064c0bd809101121c9c38f85d10b9e15542f585f1237a326464e84630a321bfc32d51bd82c6023c3b7876922c645540ba893902be333c5f251b98ede1da46438c7d0b36458c0ba8be702be24e28dbc4e1131a05ec04387af112e20bc841915f0f62221443087ad114a20e43d4819f0ed21c9c38f84490cc646dc6408c870b36107423c85d11726185c1de83b70abb) (q (ReplayFast.packedGroup 6 0x32842b2859b0ba1422617291a89deb159c005821f227a05ec048808f0ed21d9c24a849909523bd46528c9705da2dec0434ef58ace058c10f817b011e0b940438b7b077e31025bdc7af112e20bc3d588a30f2a105c00c8025009a113412291868f5345e462045678016087c89e816309be313c652821b07d30efc663400b8442087c89e81630122023c3b386d70dee002c26e84d119d2327462381a3077e32fa005c22101221d9c04786d70dee1b7436d8631043e088c89e817b0ed2002c1f48ca319d60b9404387a90f5e13fc44b849b105e1254226841d19c90fa600580910ece023c36d863102c6087c89e876916f6159c1f48451089a159420b841d093230a40c98c5c87d305ec4178831112e22143d787c5010e0b9462a8c3b0326307c064856507d204422b3c09102f6087c89e808f0ece1b6c318800b0f52088436b86f70dba3bd40cb8ca10ace33a277acb7b012205ec10f913d011e1d9c36d863100161ea411086d70dee1b7462a8c5f0acf0b9428180870bd61ed48b2856696f702440bd821f227a058c04787670db618c400587a90dae1b743b48b7b1dea140c2f58567105e20c444b88850f5e1f1404382e5187632840d085e1183e3f3e2aa80c90211159e3b48451089a155420e85e10acd3bd6005822101221d9c04786d70dee058c10f913d193a0efc6234b7b812205ec10f913d011e1d9c36d863100161ea411086d70dee1b745c08c9d05ca09b484e47a98ed21d9c424884d112e209441787b5089a021c20b841d05ca126464d47799876311c17283798be2456a005c0910ece023c36d8631043e088c0b1913d02f6002c8948c3b189a09b414c909c801702443b3808f0db618c410f822302f6002c662819f034630c43d48cf4801702443b3808f0db618c40bd800b0caa0de462c81930f52308a1bcc17b032a067c60c826d019215940288379021119568938cc3032a3182005c22101221d9c04786d70dee1b7436d863102f61da432a85c70346318c65f80c90016113441588311146221442287c50a064584084400b800a002c3bc46558122023c3b386db0c62195413680510f2a228c415844d083a159a32ac22101221d9c04786d70dee1b7436d863102f62dec0cf86550f5303243d44b7b81221da43b38cbf0be2140c4248897105e113420b841d16f5195611080910ece023c36b86f70dba30ac2f8826d0a06014481c88488443087c0b1817b0122023c3b38221187a1954653819f03461e146108cb30db60e0c06486311956268626e87a98aca44cc0844655843e44f41108c9302c60efc61e43838ece438a110c21f02f6024404787690ece08841c186db044618c432a87a905be26840c981971dea021c3d78897105e3f3c8078cf5186241a42b28ce508a6105c24c500f84d642727e7c163043e44f47e74ef5843e44f40b18ef51f9f310c1df8c989deb087c89e816309ba25342e549a18f52087c1108163227a3f3a3d4c383043e024404787670db619543188221227a05ec89387a918aa316462d8c6105b6067c26e8c19010e15948b347a98442449c1c1821f0122023c3b386db0caa18c489e817b03260654611898d1976330c2b284dd215e11421c1c22102c6087c89e87690ece1e144c687a9043e44f411081631dea0e0c4d08fcfa37630d21c1c4db070526860b1821f227a064c4d08c1f077e305a4d0c21f227a1e144c6817b010e1ec4442882113420dcc1f54ef582c6087c89e916c9343058c10f82210f0a44f44c684011341159e04887690ece338c7aa849919b2105c22643838ed21d9c8c684e11de90df61c1837d1e15157e2cd86870ba20ef42b3855f1e153bd626f819720e533367aa8ce2934344f43b487670f53449c62c8c3f198e3254661819318460324844831982f644c404387af112e20bc3b48767197a403c7aa836f19760c2e2b2877e853b087c89e8c9501221da43b3802303aa003414e84170d162dea110c4090442087c0488767011e1b5c3c281a708260c64185913d131a058c4d0916d02f61ea24d0c17b198e1ea63bd82671f711dee3b386b515e90c2e0488767011e1b5c10f913d06160c243bd8cc7192a1b844bb82ad198a09d4636477b86163f3c184830b01221d9c04786d702c6087c89e817b22da0a5477a86e112ee1eac6518275114631a43ca8ccc8633087c0488767011e088436b8785034e104c2048af68443058c10f913d02f6023c3b686dd0f5208843c287050e0626344d082ab05a20b4c0ee82751fb208f411d864f06de42c404383190f5e101444b8c3f0ef6318a858d0b119ba135c6734c639986068461149a18dba087c89e8c631341410e0af8f67880a2432631c02304ba01243cc88970ff60c5c8d282ad1929268610f913d02c626840d08c6318da30dc63cc3bf18d1318e10f808f0e561c7c0ee8275072608ea4d0cc7504ea318a110c7a9043e05ec3b682230e1231e47b382db056226840d1822117f201447ec879519c6228c8d590278f56021a4d0c21f0446011c4d0805118f23d9c15882db0eda087c11187090122023c3b386db0dba069c0bd87950f32228c44b87ab0ff6021c8d391a509ae2fb47d3cfd919793d9e10f82230f521b7489e80471942328c0d1826b131a32548d2902721e931e63b6821f04461c24048808f0ece1b6c32a87a90dba44f40bd8f6705a63f6463c8ca11946) (ReplayFast.packedGroup 6 0x20e40ae819f043640b40a780090192309c60f8f5521f140b60bd80870f5a229441c831904421da43b391bd237e3d548168009019243e68af8c28a05b1d9c3b491bf1eaa08848de817b010e1ebc44b87c30f5a229441c8319205a306462e915f021215548e0502d8ece1da47aa815b02f6021c3d788970f861eb445288390f56228c3ca83190442057c87c81090aaa47048af8bf1208a40b463851c18122105c22e51bf82b6002c110817b18b6057c5f79045205a31ba8dec15b043e44f40bd8c5502be2fa4822902d18d105763d8888510c21eb445288390f9605ec04880890ed21d9c0d2815d029e00242e783bf1976331c7aa915f1979173e3d8888510c21eb4452883921c2315465084730936173c2f585f10a2a32720aec17b01121da43b3815b236e0fa41df8cbb18b23d540ae815f197a30345f6868b007211dc24d8074a36f1da462a8ef51942173c0d58aed15c90c66005821f227a0c640ca8197028a46ae1df80caa1c730bc2cd8c289f9733dc2cd84788633002c10f8091011e1da43b3831903463f5c7e590e321ea3d541c19199877e44728c4cc3309b630a287ac1a30016087c89e8cdaa1c744f464c838313e13f5e7eb82e505ce32ec1c18cc69faf44f464a8c99070642227e5c17b010e0c640a48fa50f5e225c3e187ab11461f540d185c702f61da40a683bf1f9631627d2c7af112e1f0c3d588a30faa068c10f913d192a43d462a4cdb993233361df8cba96eb225c3c049f1a1c2136c6524849a11246223ccc21f227a05ec04387af112e1f0c60f919f22990c66005822102c6087c89e817b0196159c4f881a50446086c17380870f561ebc45188970faa1f0c0a48319185e309463043198292087c89e800b0196058c4f881a50446086c17382210ace05ec3b487670b360c647aa8c5d1fae30a218cc00b02f6316c7eb8c268447088410f800b0ace0244047822307060c6466d884904da225c3cc805093e3087c005913d0196067c1df81448acf024404787690ece159c8be8cd9235633322b3c7670dae0e0c37b8cd909a6335a23cc7690ece3e9218cc00b0442087c048808f0ece1b5c1c186dd0dee336462d8b8119ad05163b487671976330c7aa859b1979032e870859b1941002e0b1821f227a05ec00585670196313c61d847905ce021a065c0cb02890a760648c1e81970c64065800b0892087c89e87690e3e1d9c39481a7032a065c32a8c95198e0a7461185770aca32f4345859b16e905160a283190196159c0058163043e44f40bd89f121c6021c8cc84490ed21c7c3948577034a46dc10d50e382f61eac3d688a3114a1e543e5814f0002012a4f8c1450632032c2b3800b043e44f40bd814d13e2021c87191998346462664a82e7198d438e10f913d02c605ec04887690ece069410d82e7183e32842b2859b0212326c3e28499110a105c418844a93e3032c0bd87690f561ebc45188970faa1f0c4f885c70346449c7e5d18918c527c63d788970f861eac45187d50632032c0b1817b034a438c4f88c25835a3f2c8a649f18632159c10f8091011e1da43b38c2f0b3630a424c8b7b0846309218cc0cb0ace002c10f913d02f604140cf8c63192a331c17380870f5a229441c829d13e232f214ec21f227a159c0bd80cb0016331c64a82e7010e024404787690ece12645bd842319710516065800b0892087c89e87690e3e1d9c3948149028a0a740d38193032a065c32a8c230aee3254663856505ce2dd43458318853b0a740d1800b053a086c0cf8449043e44f43b4871f0e5215dc8cc91b785ce46a660f8ca1234f15945bb5199853a067c110815b0196159c0bd80870f561ebc45188970f2a1f0c871815f21f204242b28bf9208a31d4816c261205943e65ef904521f2306a871c17b0caa30643f7c56502110a760ad80cb0ace002c110821f227a05ec64a8cc718b20b9c0ae815f010e30345f687ad208a3ea44528c6d05561df43f7829c8197159c005821f227a05ec84480870f5e1ec444b8885105e218423c80cb032e064c10f913d01221da43b383bf21c6307c6508c9b0aca126420b844a80f30244044876f0ed21db43b3807300f2004c01e8499098111e62b3800b043e058c048808f0ed21d9c8b3849916f6108c62040cb8196087c89e856702f6002c84480870f62221443087af112e1f0c3d588a30faa11e41df8c9d18aa466487a8ca10be2173a8ccc4790196087c89e856702f6002c84480870f5e225c3e187ab114621143ea80910ed21d9c64e8c5521ea32842cd85f1193613f48c3c49b092944ce01e80729deb31540ae8c0888f30efc0ad821f227a159c0bd800b2112021c3d588a30f2a088462a815f17d2411487c8c6883e7126c27e40cb843e44f42b3817b0016422404387b1110a21843d788970f861eb445288390f961eac45187d51dea459c8c38ca5193610748718c55226607cc87a8ca10b3611e40a785d10d0e0ef41db80cb0ac7158c78541f3883a1eb445288390efa1eac45187950ace088410f913d0112056c0ae9045181231a401c802300ea126c239804d028e07cc006518780163bd41df9167843e44f40b19165a2523014627515f8d1611e287ac163043e44f461d817b21e944ce10f913d18aa058c61d817b0ede2fa40ba815f1272328487ac1a1183e45341f181ac92731da42cd8938a1c705ec0c98197183e))) (q (ReplayFast.packedGroup 6 0x335416d84dd201d019e4cf876f0ed21db43b388c309de125424c849b082e108c265805900ce0b64180829d138a0512033c76d0ece230c3b484ef092a1dbc24c84230996105c0098019093633347aa899f0b360a5c0a6814b00161b6c04a863100d202c40338aab042a23c47ca8fa918e632fc4d08cae9f2b05146378cab13430ab442548f1a1c2268460f48c3933e166c14b814d0292052c00590e3197a337c18083f707ea134c1b783f9227231743608ffd227a32b464d82db20e10a5e0a681490296002c3b382970f02330c18083f707ea0dbc1c483f9191a095447884e90dae1b6c36e86f70c62230c65948f184aa002c18083f706de0fd43b787690eda1d9c67480a51f2a23c46714f9599d2133c7ca8ca105c6434a7cacce9099e119c0a0876f0eda1d9c15290dd1966458c7fe832b17f2131c0ba849f11791e06005876d0ece0efc650913d05f60a9466682a9191a338c0e881df05d231d412580230f0233a42748fa48f031d9c05284cf140e021c31887ad0db62294279877d21f6336214bc00b0ed21d9c2cd899f052e051418083f707ea0dbc1c483f90f0213a47ff8f950dae1b6c7aa8ce50dba1bdc3188c8704b232b4461c0a305ba46523c0c99f052e0514180800b07ea166c0a5876f0ed21db43b38781118623c627784950932025436b8423067a3e6c26548c399be134c7d34781852e267c2cd81490296230c06584d3199a337a14bc99f0b3605340a4814b00161da43b3844909ba23c47e884f909d23ffc14e8cbd0132007c24a84990936105c02f87a50f46225c45287810f5a003414b80869fff13a4393871f0ece0c047ca83f70db60e2432f4fd1829605242cd899f08921374478876f0ed21db43b38fa709de125424c849b082e108c26580591fa20b6418089c505393f463b687670296166c26e8fa70ed213bc24a876f0932108c26584170936002c04a80b100ce3ea47cd8cbe9f53052480389c49f4f002c65e8cdf060202941fb836f0712321c17189af83ae09547e8808691e3002c3b48767118613a46128c9b192a125418086d70a1f143c04a48c380161dbc3b4876d0ece230c2778495199a126464a84230602132c04a80b11f35230e0a0800b0ede1db43b38c9b197a337c17c913d054a0fd405282a9190e0aac0e8825511e232b48b183331ffa0cac0ba84c71186182c46084fb1179267e2cd814b00161db43b383bf133e032c89e82fb054a0aa40e881df199a33544d784e51f4b1b5c04a86f719b702cc16b4ccd8ece0bec15480190ed213bc24c49af8ece335466f8c8718e213cc05284d305d2092c36d8631140d267e1df859b0292052c00587690ece112426e899f135e13e405e84e9184a326c11184950132007c04a849b00be0b648ae49af89ba166c005876f0ed21db43b387cd09de125424c849b0032105c21184cb135e02bc4e2809505f632723e6c7671936337c89e82fb014a1f324cfc4dd0892166c3b48767133e13e42748c251936315411184950142007c24d90bd05b20b7c11086d6984b13a4393871f0ece44f417d86d70db61bcc32f499f89ba166c005876f0ed21db43b3899f09de125424c849b0032105c21184cb00b226bc4e2822317330bec15449c5814a3ffa4d7c76705b20b7c04a82a90162324a4cfc76718ba326c050913d05f61f361548c8703be0ba40b1cc7102bb021c125802322dd002e3b3808f0122058c00580a3013202940ae8c3d17c2311c7ec8aa722cd1e662aa810882bb057435bc7691661159e3b386d7070632ac37b8cd68abf33dc2b28c32843f1ca438f84490aee1da48d4415d82ba065c0ca800b014a026410f913d04460efc14e43e997f23f64674431997fa3f64676429d998632fc5f6859b1f4d088e6508be9193a166c7ec8c9a8443324c37b8c9c82bb002c05280990142087c89e87690ece31545f18c5f1fb231740ae8c650d1608841f090870ca9088600580a1043e44f44cf8c5482bb002c0508091011e1d9c84286d68017087c0b18091011e1da43b3800b02ba310c7aa838322cd05760058221043e44f40bd8091011e0c640ae8193032a065c7eb8567010e1eb43d888a5110a1f2c4308cdb0706088c0a787990539088e3b3876919b63d5411183e9077e271465e42238ed21d9c64a90e1183e32846528b9907a6157a0aec3190016087c0bd8091011e1da43b3815d034606847eb82230d6e43d47aa87cd0f321f2c45287ad2332021a3ccc14f01921e623e6c08f0122087c00581a31fae44f40bd89f11f4a021a35bc22302ba068c00580910ed21d9c35b87cd135e3d548cc49af99ba316c85884d502be428a3e6c6b70446023c048821f001605740d18fd7063205ec3b48767010e1eac3d688a3114a1e5441c83e9199a3d541df8cbd22be00140254799877e308a35bc223011e024410f800b02ba068c7eb81a1227a27c43cc4223811e024410f815d070643d20aec3190016087c89e817b0122023c111815d1fae067c10d82e718aa307c4d786b7029e1f343e58897114a1f0c3eb8c248d6f087c89e815d0446023c048800b1fae086c1738c55033e307c11090e10ace0c640bd80890ed2056c77a815f17d2411401c8fa918d201d40118261093601243ca88a30f7e20dc8a6847706de1adc1f8833317390576111821f0442002c2b3831902c644f40bd87690ece021c3d688a50f96) (q (ReplayFast.packedGroup 6 0x32ac0a190869f2b019c8be818907d6331c44a82e7010e1ebc44b87e50ece1da40b18f55001618f4852818905ce021c3d588a30faa16640a483c107723e547d350a599b6335a7cac7ab11461f540058f95199732ec6658ffd0be2316a7d3c00b19020fd47fe83f9035a314a7cac7af112e20bc320841e9e5b0dbc1fb4cdb85ce002c6448cbf03ae19041fb836f0459332e65d83f51ffa0fe40d88c5a998f0efc1f549c5884602c4265463d89c612be05f809487d7019c00583eb095e44f464a82fd07ee0fd43c2836f07120fe47fe8c1f18aa03242b1c149227112be03383eb112a45f40c48563095e0b6417c82ef028a320465386410146094484e44af8ac6019c1f5889502c60504005876f0ed21d9c81682a5055200640ef849909c612bc84182e105d60fd463f8c6719120cac8b18ffd17ce182c0ba8c5304c2448a257c7690ece0aa400c84970936126427181df054a0aac38f8f550e4e198c8be8189010e1eac45187a121a63cb425791630c79225610d8cc68ac70fac3b3876902c63d54033917d0312329463e8c9505d6225481690a50ac522560338ca518fa0bac1f58c950196058c3b4876701260bcc24a84990936105c4e28f948ac71f94175800b07ee0dbc12a90d487d7058c033917d03121da43b6876707d6024c16c84950932126c00c8013082e108c2b1913d05e2032c64b8c93138a00940518223010e01643d582d311461e843ca8061009a0ae412282148ac7058c3b4876707d6024c24c801905b2158c17782a7112a028c0528b7b9f363f6465748958556019c38f87670ed2058c7aa87270cc6126421184950b3245f40c480870f56228c3ca86390c7a13e47ec80870f56228c3d087670ed2125424d8149077a0edc03190db17ce2fac320825103b518f63b7876d09961c1403881490ece3e9a31ccc91196e334c12891168ac7058c3b4876707d6024c24c8417092a126c16c8067019632944e285630132088a1f5c16300ce45f40c487690ece40b4665913d0196422404383eb1e22138c64b8b7b09310fae89e90890b32166c3b48767193a0fac0468cda87d744f464e917d0312422404387b1110a20843d78897105e1eac4518845194a1db43b383bd076e107c31886390c7a18cc3898ca3112a223443f83eb0e0a324c371869317610fae3b4876704f2090411e836f00320fac24b83f909360d1436e84fea05b002c04b80a301320294111809509c632bc8b18bf29997019c1f090830ece1da40b18f5522fa062404387ab11461e846658563054a0aa400c81df0932125c27181492059434e00f8060a05b126c15580870f56228c3d0871f0e4e198c3b6876700c63cb48b180710e0a3e9e4a389450d66250a796cbe717de2f94320824b2139158e033917d03120f8484180870f5e225c4178599019631f432083bd076e107e2268451083e158a665c00b0ed21d9c65282a505520aac00c81df092e31ec24d8f2d004601845fe41638b36019c8be818902c6332c64d8fa7197a0bf417990d111e2434a7d3c59b1186332e033917d0312058c16c859b05de32b405180870f56228c3ca913d190e094467382f9197a3e9c2cc83bd076e076c318830d1e36445c66541db810e1ebc44b87e5140e08ac0ed83811e1523c605080a311e231720b1c0670b36339c0b18c9b05ce45f40c4902d010e02840518c5d195a3ff4842c3bf197940b6033859b19ce058c64d82e70312002c3d788970f861f941df902d1979058e2cd816301460264656916317e13e9e033859b0b3245f40c48cdf014a3e9c8428c9b077e32f417e82f321a2434e6438cad210f094486f5085a2fa062466f80a505b2021c3d98863110e339c17c913d05de32f46438cad0dc61afc1de83b7203718fc31d8f0a9f4f166c66f80a500ce339c8be8189001642148438c9b05ce021c3d788970f861f9480d83bf197a0fdc1b78fa6a0370b9c0058c87077e32f41fb836f2035421e3b3913d0552321c00c81d103be0bac638824b140e18c422f830ca10b166c66f80a500ce339c8be8189001613dc224816319360b9c04387af112e1f0c3f283bf028a40b61fb836f20363e9c643501b84aa3f02807c371190d058e033859b19ce45f40c48767227a0aa464381df05d6058a803c4ef0ece1ffe3ff86d69fa3134405287670dae1b6c36e863109fe3cac2264fa98146135c8074f4f84a20c6c7a78fc097f7133c5fd4fa787124534871415d8ece44f41548c8d03be0ba40ae8c749f4b137484d4f9b814602645f54f958b3606241118c9321c231f404c801f09ba094480d4cdb892a126424d841713892d9e42284fe9557075c4d0c251140d267e00583f706de1db43848cad0c9a0b6c64381d716cd23c67fe8cac91870efc64d47ff8ed21d9c47847818eda1d9c15282a9012a077c66d429789a6029428185c908a1019e0a58149029a0a5c03387ff06021e0466147ff985e002c3b3878119860fdc1fa836f07f244e463089a51ffa44f46598ca10146099c16d906f20e2218c26687ff0dae1b7418d40678292052c4cf806709f2230c16c82f506020bec14e8c952262329c04c801f0562457402e48c380ce13a400587690ece1b5c46188f18a1e1252461c06709d21d9c36d86310dae1bcc37b899f0b360a5c0a681490296002c8718cbd195a33941fb83f501460dbc1fc913918ba1b0489e83831936) (ReplayFast.packedGroup 6 0x21c3d788970f861eac45187f707c2002c3b4872b0e3e1d9c3c080930bd2155463789410ad20e647db82511f1e0a9c1558313062e0ff450286b3140e07640ed4f8f8f5e225c3f2801903a2089c3188f8e9f6f45dc0878c2098df1eac45187f70f2a1d9c65582510fba0aac15381df199e31ba3eec2ed0ed20c4c18b84050dc6316c78a8cd68f03002c3b787690eda1d9c15282a9055607440ef82d70fba13c42f485e5012a1e042b480af0c1d1f763d788970fca1eac45187f70fba0bb46558c6f04a2008c1008227062608941a483d520353e561768187010e1ebc44b87e50f56228c3ca8449053a321c1868cad04a242aa14ec0870f5e225c417800b0ed2107414e8c7f1f2a024c7d2c5e90aaa112a7cac7ab11461e543b382a903be319c011825d00910a7620e80870f5e225c417800b0ed21d9c3208bfb08a615542f4809309ce0aa465781d11341051e043806700161d9c17791550c760a9415482ab03a2051c2b1829d19a9158e3b7876909e217a42f280950ad202fc05d860e853b1eb4452877d0f56228c3d08c6f17de008c14e4147810e1eb4452877d0f56228c3d0856300462f946438be7083a051a5f2c6410496281a2b1c7ad114a1df43d588a30f4231c45f2841d003e051e0a3805c87d30bb40c380870f5e225c417800b0ed2326c63e83e91932250427883eb183d0fa60058769083a19042298bfb0aaa327427385e8877b019c11083e100161da4395871f194a339c89e8c91077a42c4267846f128233b41cc8c331e2a2814064837f0ac631921decca5227a32441f09083030e002c3b480870f561ebc45188970f2a20bc1de8cb704a20fa466e894109e230cc1f5c5e901920dfc2aa877e87d3107400587690ece112c0268555003e008c2f48bfd18f6024c84c43bd8f56228c3ca8ca5227a324466790548443061c00587690ece13d42f285eb077a44f417f83830dae32644d786dd07d220ac41788a3112e21143d78503010e0b7c11043bd801613d40c383bd0f9a0fac4d7894108d231f46498c1f190709445bdc37f112526be4d78cd51932133c6128cd6935f112426b84d11936309466f47cd85be0ba463f43eb80160ef427a81870ece021c3d78897105e1f941f4863f19320fac17d91748c7f1da427a85e90aaa061c4a0846918fa058c60f44698eda1d9c17d86d70db6192c3c0870887d71d9c6428c9919560bec154825103a2089a1f4c769001613d42f4855507d2107422543e98892326c61287cc877b1da427a85e90bca1dbc393871f0ece0bd436b86db0dee1bd432f85690c1e02ec04a4163819205761bf877e80cf1da43b3806702c60ef47aa8cd902ba0fa41df8cc3029633dc17384df0016021c3d788970f860fac64682fd07ee0dbc1c4914d185d0fae17384df03ae11a4320863f140d0fa604c80a507d10576033816319ee1d9c3b483bd1eaa336426f8ca1227a32341758641135e0fac661818702b926be0b18ca1077a028c81682ef1965057689e8c8d0ece1da47aa8cd902ba427431fc25119650576177815c877b058c1de80a1014602646308cb317f23ff4661894d0c770bbc8b143bd80ce058c67b8ce309b6050400583bd19860fac65082e70d1618ec64682fd07ee0dbc1c4903f20c6438a31dc06702c633dc1f58ca105ce1d9c2348cb3028609444d8446980160bcc7fe83f718c20dbc0be89ae87d7002c3b3913d05f23f1c64682a907ee0fd415582eb03a2077c1b783f918ea092c11287e90fc2218c45187b30fee021c189817d19663ff463043bd82c60ef489e894c877b058c4a68163191a019c67b84db030e0bb4043859d07d632cc128818705da0ef41db901b03b5107e17680870f5e225c3f287ab11461fdc3b3831b172a0ff415582a703a2281c112863f0c763f321f5c7ad114a1df43d588a30f42058c3b382ef22c60a941548bf90556074400f829da1a601742348147828e00320b1c0670016058c1f58b7b077e107c0508099014a0a7417e8f110f09107e1f5806702c62dec1df889505ce45f40c487690ece021c3d587af0f66228c44b88630f4221144178887083e1e146538145199632fc641829c99971b8c2cc86bc883f019c8be83eb02c62dec1df841f112916663b4876703e61acc7ca41f38ed21d9c0f9441f80160bc431e818905ce021c3d588a30faa16640a483c10772107c65f83f520163c4220fc2f1010e1eac45187d50ece1da47aa800b1996021c3d588a3108a1ebc44b882f0ed21d9c20f8cdb1f2b140c27f85c90936112c20b849699b71d9c663c6b31691107e04387af112e20bc20f41f3889a114420b85c903e6125a641c2b109c6461c8694b7b87d6058c66383bf1906028c04c80a5053a0bcc5bd4c8380ce058c1f58cc7077e22543b4876701261264211841705b23d548be8189010e1eac3d788a3112e1e544178cdb05e642947d2864118fe320c01282670099336e0338895028a41fc6404cc782c6002c6638cdb0142028c04c80a5053a2dec788c63d1ffa317a66dc3eb00ce331c44a82e70ece1da40b18f5522fa062400580870f561ebc45188970f421f947ca90a51f6e336c7ec8f1109c6125424c849b082e025489780bd0c82460c6294fb7a2fa062444a82e7010e1ebc44b882f0b323edc32083c10772107a7dbc76d09f21c1444a82e70ece31fc3718bb104ce3eda852ccbb190a)))) (q (q (ReplayFast.packedGroup 6 0x1bdc796c58b0c1d3cae0a682f100161da403381470bca332489e85eb0bd215540ec84d10c7222547958cbd19363ff41fb82e718ba0dbc1c4817d1ff630a2795c1d9028e019c3b4800b0bd215542f285eb029a0bc431c889509a21074225882b105e228c44b88450f5e13f424f90c7227a0b9c5f48f1181623eda31cc4d10ece1b5c36d86dd0c6218e266dc2f31e210fae3b48f151ffa32fa0a6c1d90892051c1f4889509be002c0a683eb00ce076c654c82f112e1ebc86341db89be11243b4800b0bd215540ed8417083a12bc1868450895f1da43b3849887d70b6417584af1911076e26f83ea829b0764224814707d2225426f876900ce002c2f285eb0bd215540ed848f029a19046548c8105ce3ff4043817d18a505360a380670ed2002c2f485550bca17ac0ec844907d222540ed848f09be1144415814b0292228c04387d5029932a622487690ece0c34320849918fa006489f463988a23cac281448f89be11243b487670f561ebc4518897108a20bc27e844b08a2126c20b848f0619076e0ec8449028e0fa444a84df0ed2019c00585e90aaa1074225882b105e228c44b87d50f5e052c0a48087029b0b641758fa6828f0764033876d09ce13c427a8895029a32ec7e6814719561c143c281430dc6321412889b4828f002c04981d900ce13c40a68cbb07ee0dbc27a8895099a3ff462d817d028e44f41c48c990c72309a0a3c06709e205340ec8cbb1ffa316c0be809300160fdc1b784f5112a13b42668c8505d609540a38087195243520a6c1d900ce13d444a84f109ce1c9c38f814d197e076c657878502863224331864104a226b20edc00b0126076403384e7029a32fc1fb836f09ea22542668ffd18be05f40ed913d07123274615863985ce418a0edc14d00ce139c0ec8cbf1ffa317c0be84f5112a13b42668c8905d6190412a8147140e075c64e414d83b2019c27a889509da139c3b6876703b6053438286390f0a32f4653868b222118e603384f509ce1db40a6870503b222540ed82e709da13c426681410e4e1c7c3318639053a431a31cc00b195a321c186825120f50a763d78897105e1eac45188450ed210745fd844b0c82155463f85e10dc618e20a6c29d00ce13b404981d9001605240a68cdb197a0fdc1fa8ffd06de0e241fc8c5d227230a266dc4cd03b2019c27a889503b60b9c0a580870f5e225c41787ab114621143b4841d17f6112c2aa85e10bd6336c281429d83b2019c27a889503b60b9c27684cd0126002c0a58149010e1eac3d788a3112e1f5441787e51f4e075c3208bfb045a3cb465e41db80ce13d40ec81db053a44f43c28c94853b019c27a84e70eda076c38281d9112a13b427884cd01260504393871f0ece198c7e782a50556052c805829d195a321c12886e31729402e17082eb18fd3f3e0238c9318fa0944320909e83b7019c27684cd011a024c0ec800b1f9e44f464d8c95083a0fdc1fa8ffd06de0e241fc8c5521d2307c0649139020e056c0af8ef50f7e1f145f480391146221403a88451062126c0ed4fcf83b2019c27a8895099a0234049800b029605248058f951f9e18ec64a8c7d1ffa0bac7fa8c549f9f076403384f5112a13b42668be91f9e2f9a805c1d900ce13d444a84ed099a326c6438fcf85d6051a7cac01f083a127c02f87a50f46225c452882f108e076a0ecc06703b202840518099014a3e941df8f949f9b139c2788cd69f6f0bc404a4fa58ed2315c78a8cae9f2b1da47c78f1518aa18ec5f14f8f97e618ec64e4f67994a18ec5fe43e98e4e1c7c3b383e883b30efc0ec4cd38eda1d9c27c84d508f21e0617f87810dad33263b487670932108c24a876d05e218f404a80b11e6d0e0e17f838298df072c20943198e4e1c7c3b382f50dae1b6c2b1831893e3430c61549bd8c62281c12882591969208666e89411865058e0c381628fbb13c427a8cdc8f031b6c32687088c7317ac28143e985ea1b5c36d83198dea197a110c4e709ea33b20edc7690896458427e41d9830e019c3b4876703b2119c7aa84ed092a126424d80190846076c110913d199a0aa415382ef05560c6423c8c851956332426a8251004a428c83387dc8633137c2688cd3063218e401283bda29e0182110c7690016119c1f081410ede438426f84d1194a32747ec90071e2a2fa40ba82f518aa104c0af8f671925076e3b4800b09da17a42aa87670932108c20b80191eaa0f840ed913d199a0aa484182ef010e1eac3d788a3112e1e544178639089631bc64241db8ed2002c27685e50bd61d9c24c8417092a126c23390e107d620ac41788a3112e21143d784fd010e327416c9007211107660c3806700161da411083bd03b2137c85884d509b627c44a08cdf227a462478a879f06fe31748908cad05de158a0ecc3bd05da061c033800b0ed2021c3d587af0f62228c44b8885108a20bc3e1882103b244f464d83e91932250427881db183d0fa689e8769083a0fac27383e9193a324c37183fd8a06458422543eb80161da47d243e985e2107489e82ed0ed202342738c9d17f6112c31886330aaa328c2f082790bd60904281836f137907661de82ed030e021c3d788970f86019c005876907d2051c7ca83fd03b233544a084f107d630a20ecc067030e0bb404387af112e1f0c1fe859d03b10ff60058769190a25042788c1d03b73f3c2f441d985da) (q (ReplayFast.packedGroup 6 0xaac1e351318dc6448a3c0c76d0ece1e02897ccb30aca3082891c7691739402e841900b13f14026049876705520a940e882ab2011448614a90ec9993445c26682f10892135c26e8cc90c7a2a9c8584cc98ed233a466f8cc90bc9445e266876909a213542678fd708f217941c18cc919a9444687c83bf21f732fc2728cbaa1eb43d467684e519b943e664e84e5193143d627484f319ad437e27a84e919d1123e00587690bd217942aa85eb091d436e2e3909ca0bf417c0d950d5883a457a863cca109e23262861c021009542960c381891985427627c876f034e17c4305909ca14720ac136909f91461e54028509d8ed22e3284cc2f3043645f426f84db218618f4858894119c532a626684f909a232a47eb507b80160fd43b38f5f0dad41e63d587af1146225c3ca87e504aa01240018224a0cf17c45c6503da316021a816c18902fa318280dc2e31f812a9e3b382f5154d404e1bf8a9aa00f02fc7ef493982be24e27ffc7670c6218dc36986f519d5159e3b487270e3e11242b34ffb914a20e27efc2ef01293f5e3b4876709a6133c8394fcf86e208b27d3c2551f4b021c3d588a30f2a01340018a069deb1d9c1528335012927c601e8074914f31f431d8be68d6f11242258451082e1074257830d19cd159e33183eb8c822e4a0edcbed0c763252033c0670d6d07660ec8637191a159460e41d999ea159461841478e561c7c0a38391023d051e0c380930ece005406180cd0552053c1df8ef480cf002c03381d9028e025c05080a3014a18e47d282f31ffa317c0a6c4e70129051e033800b0ece051c453814d1f9e0bf43c283f50db6193487f8414829b229c0ed814d0ed2019c00581470bca17a40ec804705e20fac2b383f7071227c42fe813c93e31dbc66b85690c1d159e1828147029a229c0ed82f10ace002c3b480670bca33240ec911d1fad229e0ed814d0ed2019c00581470bca17a42e388a71f4e3fec4f88f150bfa3f7c4a090789fbf002c38f87290aea04647ef49f18d62050c00587690ece32246578cd713e209447aa818519be136c86f90dd19393fee7d3876900ce002c0a385e90e561c7c1798f8307ed3e9e45386b1029a07643b4876719763e9c7aa911c914f076c0a6876900ce002c0a385e50bd2076444a88a71f9e28046448caf05ba113a500c8950602002c1fa876914013f3e03381d9028e1da400585e90bca076c0a685eb0aaa32ec31c894102fa308c06481090f7e228c3ea8149035d229e3b7876707d20bd41f585690dae1bdc30741db829a1da4033800b028e17942f481d903b63f3c44a84d51ff61e1465382e1114d3fee0ec814700ce1da400585e90bca05340ed8fcf112a135489e84f90aaa1dbc1788fff07ee3ff41b78389205a183c2b48c99184e0b9c7fd4fff83b2051c0338769001617a42f2814d03b63f3c44a84d51faf3f5c4534fcf80161c7c39482ff070632ec1fb83891f9b162c2ba41db89f205343b480670016051c2f285eb0bd215540ec81db112a13547d38ca92016050c7e689411f9e052c37184d522b53f3e0a08c7f207a308406483770efd3f3627c876d0e0a321465582510dc626d27d3d083114d32a63b485e50bd21dbc395871f05e63ff41fb860f0ad60e52453c14d00ce1da400581470bd215540ec8cbb1282308c41ac0c9030a0a7604390530211076e27c814d028e019c3b6876703b60a7416c86d70db61c24332864b196a0b74642429d80ce07640a381db09f205343b48767089e32ec14e8f55099e32f2227c00b0eda1d9c18083f507ee1b5c36d83f906de1b7438486310cca192c65a8c8504a2465214ec14d00ce002c0ec8c811976329c12889411846061480941db80160c620a6c0670ed2002c0a385e90aaa07640a6829d03b6113c44a878509be329c31c82e102fa021c3d587af1146225c3ca882f1003012c002844a889f11243b48067001617942f481d90e3e1db43b3872905fe1b5c36d8fcf0c62193438490ff200e17f481685751ffe329c8da8cc51f5232f20edc14d028e0764033844f112a137c0ed900b195118e63b48638889f051c224814d053a20d47d384d700ce1da400585e90aaa07640a0876f0eda113c18082fb197e329c65e8c951fb23c545f682d302ea229c62c444f889220d400587270e3e1d9c36b86db0dba18c432f86f3197e32246578fcd07ea094422783f9100120d6393871f0ece0b6436b86db0cbe1bcc64482dd195d200641a831b104a20027e6c417083a12bc66f4fa7829a019c3b4800b028e17a42aa814b010e1eac3d788a3112e1e54417844b082e001420e84af009a32b41288c868c7332fc78a8c58853b05343b480670016051c2f285eb0bd215540ec84d1053a44f424788950f0a325465382e70dc6140c42688250f6a431a247c2ff0c710a76268814d0ed2019c00581470bca17ac2f4855503b23cac44a900b0296021c14e848e9e57134431c82d906020bec64a8c81194e075c1288f2b0896105c20e84af19793cae3b3882b1066228c43188450fd2140c11386dd0c621b420a6c4490ed2019c00581470bca17a40ec871f0e52053466482f11e560fac7d3889521623f3c173902d010e406c65e8fcd19bd40b60a0817d207631641c483f6a03710742aa87af112e45aa7e7d13d0ed217942f4871f0e52327464a8fcd8bfa0fdc1c485749f4f0bc43b787670dae) (ReplayFast.packedGroup 6 0x1de632c8279043f0e4c7cf406381261d9c3b4800b02b2005415480c31f9244a4395871f0732018c276821f0d13062c6198c290b331a2c60f421fa11202942669129043e0ed404387af112e1f0c3f1864118660f961bf8106843f112438f87270cc602942669195190e057614b8c2880c73f24395871f07321124393866301261d9c3b4800b02b2005415490890186005c7f1815b014a13e42668067225246a427b849709360eec0ae821f010e1eac45187a1108a13fc27e85f1052a018c1f286b3091f319480a8bfc87cb1da45c943bb88921c7c393866319ee32346178641052d057684480a52252021c3d587af1146225c422882f09fa16642e48c3302ba32421dacca50c8231f218ccc7d183e0a5e1bf8aa483e7029426680672252313c17681f3227a30ec602868909da46a462580870f561ebc3d888a3112e2214422882f10c216642e883b5077615720f9c067189e0bb422480a5099a44a43b487270e3e198c61c864104ca301427681f31725099603391550c7630dc5f0824b216507ce0338c4f1872190422482ed014a13e426691a909ee312c04387ab0f5e228c44b8845105e07ca0ecc06700161dbc3b482f5154e46fc0ec8c3f1fc60564067831900ce214461f9109099a13bc27a84f3197a330c65d841d2395076655382f500ce002c3b7876903b23e9c0ec82f5001609941f283e9052e158c7eb43e58ece0bd436b806700160e0c7db8f5f188602ec19d833502a90a5e3b382f503b21b5c37a86db0c620a5c55391bf00ce002c395871f07d2158c77a8f5f235208a41cc8fc9187231341748259232109963b382f50dae2a9c8df844909a20fa42478067235244f436e91bf00163edc7af80bb06760cd40aa8c4b0ef230d20ecc297154e019c3b4871f0e5213d427983e503b2311c86f8fc904ca30aa1f2c06709ea46a427984cd154e46fc17a800b0ed2470c62182e51f9205640438c2701861eac3d788a3112e1e543e1810723a20dfc64241d980ce13d427984ef052e1da438f872903b231146718fc9185209962bb91a683b3076489e806709ea46a42668aa7237e0bd4005876904ca3f240ac801501860c2c3188bfb232a20c417288851942307c3e287ee86171cac38f8393048509960ec913d00ce13d48d484cd011a2a9c8df82f5060a1d9c61d82e516ce4654043849b093a127c31887ab18822f8436988a3007a01dc37a8795065e0ccc626912507ca099402641d980ce13d48d484ef099a2a9c8df800b0ed207646438c4519c60ba418541d980ce13d48d484cd05ea002c3b48767230e3f240ac80150552076417291bd85d231f20ecc41d154e46fc17a8767232a021c31887af0da6225c37a882f03b2112a8c3c06709ea46a42668aa7237e0bd43b38c3905d2465431886370da63ffe37a8c4c852f2a9c8df82f500ce002c3b78769052e30fc7f18159019e0c640338851187e442489484cd09de13d42798cbd1986473465d4297954e46fc17a806700161dbc3b48fff052e3e9e6238f8f9fc605640678319a39e025214bcaa7237e3ffc033800b0ede1da414b83190706310c7f181591f6e033c8e743198ece1da455391bf1ffe0fa47aa829705ea1b5c36d86311f1e0b94033800b063246a47eb80870f56228c42291871f4e321a8c3c6dd154e46fc894846d09fd0a5e3b382f5154e46fc7ff86d70dba1b6c3188f8f05ca019c3b4844909a20fa424791a9010e46f43d587af1146225c422882f052e13fc8c38ce2a37f019c00580a10132029462f8bf3202a311a7ffc06709ea46a427984ef099a3e3c1728aa705ea002c3b480870f561ebc45188970f2a1f0c7ff91d12382311c86f8fc902b246fc61551d180ce002c3b48c431f92056461380150186033c60780210092041c122836f1f3d4706033800b0ed246f46228ce31f92056461491bf81861fba7ffcf8f05ca019c27a91a9099a021c3d688a50efa13cc2778aa705ea46fc88b8c891ffe337a8dfc0672252002c3b48c43190a33540ac81d708e2030c067800d0042303a88bc06709ea46a427784cd00161da48de8c4519c6321c185cfc902b230a4061837f06153e3e55382f500ce002c3b787691f1e470489e8c9d1876445c7f18159019e46fc7db91cf816202ec0bc51bf80ce30ec7e48c1f0ed2002c0ac80cf1812008489484ef09ea13cc8df8ca12386473623891cb8aca472602591c7889647168008794954f13a4553507d80ce002c3b48767187e41f464a51c19f1e0bd4033800b0ece47041f486db0dae11243188ef521c2327463e84cf05d2158c8d48fa6a3833e3c17a806709de13d427991c1238646fc8d482e91ffd3e3e04c80a51f1d3ffe26682f500ce021c3d78897105e46f462390df1ffe3f248348c2aa387019c00587690ece310c83e8c98a383019c00587690ece30e483e8c7ca37f019c00587690ece311464d907da0fa05628ded12908da2d9a8d4c18b031e30bc7e48c4a96cf1d9c8ca80870c621eac36988a30dba2d9a8cccc9b22aa31c28cad0af17f5462e64088950ed21c9c38f87670cc632ec3208b8ea31332b426c8cb2a30744ac2078229860e08a2839c7690ece41ca8b7c769112a33dc78a841318ca459e2028228a06f40dc65b5163899a333423489aea013094480447e38fc632428afc2a705562e528adc4691929428e851844ca03b1da43b3901c878f))) (q (q (ReplayFast.packedGroup 6 0x1da43b38c3d188a0b7c125878105fe1b6c318864d189a3ea40c091a91e2a30d2125c41d09ae07640338c3d014630e4128824b0ed2002c2f485550896427c415424b80ce30e4128824b05f630ec0eb84d705be028c89487672352021c50387ab0c62228c36887f70dba422a125c41d0892019c89487690e4e1c7c3b386db0dae440432f86f3188e3f44236897e83e70764033800b0ed21d9c04984cd09d213d427991bf235207cc7e48159002a030c06782a90c7a092c6558c27181e008404387ab0f5e228c44b87950f8640940248107190a09141b7823a8497076404987670ed2002c0f98159002a0aa431e80cf1f92019c27a91a909d2092c18586310c9a148a31ed1b5131a324a291d0b319d6337c7d48cae887746fc8618c0884971da400581d903e60564067806709ea46a427491bf099a1f3404387ab11461e541bd824b195a321c8128c1086f746fc6448c13204a32ba125c41d099a07643e6806709ea46a427491bf01261d9c3b4800b03e6056400a82a91f92030c0679053010e1ebc44b882f0e561c7c1cc91292166445c2258631060e448489741f380ce13d48d484e9237e13cc266808d012630f46228c4718860b7c5b391950936127424f863118822f8401e80770556100487641d980ce44a400587690ece07640f98c3f10a222540ac9109002e092c173868b197a126426684e309da46fc661818d1ea1092e0f9907d05de32520f9c1d900161dbc3b4876d0ece07cc125913d05e21de431e86bf09f2125424c89c51f6d092e0f9806700161da43b3837b04963d5424c8c43002e0562125c37b03b2420c0f9912900161da4395871f04963f240ac87790732005c06182ef087617a42aa86b70fba1a2c6438cd51852075c1bf852302191f767e48c9b183e062c1dd46b7986632946488cdd03160dfc0eb91250a471f1444287e7045a18c422f443b85de1da4005815901863f24033912923520e041dd90e1190e30a40eb837f020e0a543e289cb110a0c8c3f38aad0d6608b21ddc769001605640618fc92252136c3458c7d183e0dfc08387c5110a1ec404380a10132315480a8be88703019c8d48769001605640618fc919ee44948be87c5110a1ec47c780868497019c894800b0ece310c6278c39188a1afc26d91550c760bbc1528ef50ac630dc5f080952352074c1258099065a281c35989b486f7076484181f300ce002c3b48767077617a42aa86b708ce125424c849b0032005c20b84231f2231046278c390f16009426f8453105620b441988a3114a218c414877d0fd210ec89f80672252185461d81d70f824364006825904960e041bd8523216d1ade0f9876900160eec2f485550bca11240ec90830e3e1ca435b8fc91f991ade22490b100ce313c61c8c450d7e190420e915508a630dc41981d30496218c3f482268777076484181f300ce002c3b4876723520eec2338499002e105c7c88c4f0f16137c226882f112e1ebc0438099237e3f645f043bb8e3e076439384490cc6420c0f9912900161cac39490b107761adc7e48779073215dc1778319200e1a2c1868ce30fba30a2803c769001605640618fc900ce46a4619855f19220dfc3bf8f8f8142026424746b780ce002c62390070d7d0eee0ec84492162019c8d4908303e644a400587690e561c7c0528f8f1f9205643bc839901860bbc18c83bb010e1ebc44b882f0f861adc892856520453e3e05284492162019c6278c39188a19048ca47798ede1da47c746bf80ce45920f9d12900161da43b3809303e61afc89e877921ea43e434590bb19aa139466f47798126076489e863d1f921da40058159002a0c2c39587270e3e11243bc4c05983e44e462a463d80ce44a40058c47189e18f460246bf80ce07cc5f291a901260764894800b0ed21d9c84186bf21ea41447e48159002a030c15490f90d16417485dcf550c7a335a82ed187237e139466a5051988e13946214be58126019c894800b0ed21d9c273822109da311c66f81590d1600541548c9c8d7f1c7c0ec87270892198c0f9809300ce002c39486bf0c7a33b46238c8919d219047e48c2b0aee1f762b28b828d7f019c8d481d92106024c894800b0ed21cac38f87670d7e3f240ac8399002a030c15491870142026418c848f0d16317480a8bf086331c7c39384490cc60ed418c46bf899a024c03391290ece313c61c8c0522aa18ec1548c3717c2074404c8be483e7133404981d900ce002c3b487270e3e1d9c05281f30fba46a4828913d211242ec7e48159002a030c067830b0d7e3d54613865904f2021c7cf87af06de417235fc631227a422403391a9014a13e4266912909ee193c8d380870f561ecc45188630f2a221c8e0868b19ca1b7c35f51c1814a430c60a51a78eda13e43808ca519461b7c5a6505180ce07cc3ee91a903b2420c82847dd812644a400587dd0ac613b48e1868b19a9414605284cd0126002c3b4876721763f240ac801501860aa48c38f55190a309c1bf9050a30f13348949053010e1ebc44b87c3224a1a2c64383e51851449661983e51921414e2668c7d183e0dfc0439053219942ee05284cd0126019c89487690ece310c6278f55180a31148aa863b054a30dc5f082ab010e008c24f90bb00c142ce05284cd232a3e9e60887e380423d420f9c72b0e3e07640f98fc900c61da40058159002a1c9c22480930616) (ReplayFast.packedGroup 6 0x1f3404b846700ce313c61e8c390f16137c05182511f49025e3b387691eaa019c00584ef199a12bc00b84231f22310461e8c43187230ec01280a304a201343ca88a30f561f8404387c109a218c431b8c470da21bcc6264003a252025c001913d0d7e3f243448097000644f435f87690016056406780c3002e00540ec883b1f9242240f98047049633546148c11004209ac04384cd19a645f466f837b19c509ae3d587af1146225c3ca87c30092042408382450aaa0dbc135424b812e000c89e86bf0ed2002c0ac80cf0186005c00a81d910763f248948259211207cc023824b010e133485884d909b6133c67b8ced06f717a478a8569026d092e894913d07021eac3d788a3112e1e543e1824b0d16326460490cd00420dbc0248109048a1554135c23b01261172125c7af112e1f0c3d588a30f2a305466e802100920424135855519f2193c230400383e6025c0ec806700161da4841837b1f923f8c001818b030246a46138c1909e23f12001c1d9012e07cc841837b10763f24001897f2039000e04b908303b207cc1bd8fc910761da40058159002a030c125872b0e3e0e6489483bb000640dc26c84db08de133c8b78cec800744641558769001605640618fe302b620ec7e480870f561ebc45188970f421e543e1912507ca000c8cd805d17ce012416390f28007021c3d788970fca1eac45187f70f420aac8948251062e3ee43598307140e08ac236800303a60dfc0308c1b058e2f7a1f2cc2107ca31fa1ddc7690016056406180171f920eec35b437b80ce002c62786bf187a31146218c3909b60dec0c591a91282305a1bdc2510146019c8948767010e1eac3d788a3112e1e543f2837b182e0dfc81e82250d6607448af437b84a2028c033837b019a4094600437b80ce333c0248c37003a00940ef801b084231020f9c09703b244a40f9913d0d7e3f2441d82590d121afc3b4800b02b2033c844844921620dec7d38769001605640618fc9211244a41c080870f5e225c3e183f30f3217a21f9d089010e1eac45187d50f2a44a43b4800b02b2033c7f1815b09ce2f9421d8f950d16123c20281ac86f71afc3b4800b02b2030c7e48449216244a41bd80870f5e225c3e1838107e61a2c2af810887e71fbc65043818b3230ca1bdcc2919c6159414e4259995a324c3458cb683e7112404b81d900ce420c0f98fc904b246a44b2806317c909660ec8097210607cc3b4800b02b2030c00a871f1f9220ec224872904961f7404b908303b207cc7e4883b0ed2002c0ac80150186092c22490b1010e1ebc44b87c307e6025c0ec908303e63f243b4800b02b2030c395871f073220ec22490b104b20dec88c82ab04a2401c7dc864107c640f21bdd177184244bc3bf425983e63f2441d87690016056400a80c304961124858882906320e0465681d7061a2682125c76701260aa48c341f388921c7c39386632162019c3b4876d189e30f461c864103e606048d48c351e2a1c1485a8c4683e719040338c3d04a2028c1b8903c812f0764033800b0ed207cc04b824b0f020bfc1c18c431fc6056404a80cf1319092e04b81f303b2002c3b4824b1f923f8c0ac883b02b6033c5b382fb04b2062c0c08c2117fe307c60c8021202a2f7c158915084b307640f9809704963f24005883b0ed2056406780c30f9a11942f4855504b2307464381090f7e1f1445188850f2a1ec41bd808684b307cc3b4800b03b2025c1258fc91076056400b87cd04b21e0c128845f181d1e0e22f8caa84b307cc3b4800b08ca17a42aa81d9012e092c7e48fe3107605640678b6705f6030c3e6863104b209444e287c103ae1fa44de88630f3a1f1c1bd8c2908d30dfc088437b8e561c7c1cc81d922521da4267846f06f608a478a841284b307648bb8c21196a0964449446583b207cc04b824b001620ec3b48159002e1f342328c7f190a466c646845f0f06192c0438c8f0f5609ac7ee446583b207cc04b824b1f92002c7f1883b0ed205640678b6705f6030c00b87cd08ca09444e28c0f08be11a45bd8c28981f2dec613446983ae18c44de87c109b21fa4617886306fe41ba232c1d9195645dc61091890efe11a42aa846496cf1f34005876d0ece1b6c36b8095131a1c24332864b196a32144b28aab9906309a4c6c76f131927165bd8c1e88d3324c8c481d71379092e3e6806700161da461e8c431872028c128824b0bd215bc60b818b16f5092e033800b188611a461d81d7225230f412880a30ece46a4625902f137a1b4436e9048812f07cc0ec800b0ede1da41258fe302b2033c04b878105fe02544c6c0bd016605e204bc1f30892092c7e4896503b220ec395871f0f9a0e6404b82fb105232b44bfcc87190630a24b2c06700161da438f8729031606048d48c190bd217942ff85749077002c05080a310763e6a414c41d09ae1f343b4800b02b2030c7e480870f561eb43d788a3114a225c3ca877d0f861f94291882907e730741f9810890531da40058159019e030c7e481d7001a00846058bff04a20dfc7e045238ed2002c0ac80cf192630248128c7c812f1da40058159002a3f2422487270e3e1d9c39486db0dae440404a82a90c62197c04b86f30a461f762f48fcd0bc9148e3e6844900ce1c7c39491a90aee148c6568c871852338c128856506fe2592291c4d7232a32746448aab195d092e0f981d900ce)) (q (ReplayFast.packedGroup 6 0x1dbc3b487670d620c041fa83f70d820fe41b790e902f2235413284f5140217942f486d7089e17ac2aa86dd1e563d3c64442658ed2002c0ac80c31fc6056c7e4804704ca44e40c68c6084cb30640c18c2e83b3018c023807d0106000c033800b0ece30e461e825103b23f1c17c82a905560fd41fb81d11fed07661288067188a011c03e80830006002c3b386bf18760c041fa83f707f20dbc7a78fc30dba1fa436b86d310c613a427986311066311c5fd8c4280c7011c042807d0106000c033800b0e561c7c1798ffd00c60fdc1ca8fc9187230d40c18c4b1282310c04b821b0d7e1904132409789ea0fa2023c0030016011c0ec809704d607ce0f9878484d7000c02381d9012e002c17e83f707120dbc1fa83f9227a1da47fe829b1fc60564135877902b6030c2778c0505ce086a14dc00b008e000c0ec809705fa0fdc1c4836f227a1d9c3b48f5500ce44a46218c3b182e33248d987ab0f5e228c44b87950f8641b402541d98006002c05080a503b2336c41d4097808e002c3b4876700c6025c0ac80170932024c26684ef20160eea04bc04700c61d9c3b48f550006019c61c8c43187a094416e80970436137c32090dd2321018e001806700161cac38f82f307ee0dbc1ca8fc918720954028879511461f8418e82e305d630ec6668c4e808f000c894800b0ed2018c89e82fd07ea0fdc1fc836f0712011c8df88f103b23f8c0ac883b02b6030c7fe8aa7180a1a2c10d40478006018c00582fd07ea44f414d83bd1fc6407c1de800b00060fdc0238ffd22750ef60339129053230ea14dc00300c6002c17e83f50ed20ef47f18159018609ac20a81c3012a1334043800300160bf41fb836f0f561ebc45188970f2a1f0c083800300160bf41fb838900ce011c14d8c2120824042135c7690016056406180151fc6056c00190ef05fa0fdc1c48ffd0ef202342668ff5010e3064601802104d50ef6001806300160bf41fb838906de44f40338c450d7e305c1de8c3d20e2133426b838318850ef6005800307ee0dbc1fa83f900ce1da47fe8aa7186a311c26780870f561ebc45188970faa1f0c0d9810f0bd617c4896406380061cac38f806303b23f2441d82d9872a45ca0ecc0a30142000c033910f1869018e001800b0e561c7c03182d907ee07647e4839483b3000c0338c4518720b7417182eb187a30ec62791550c763f1c5538c3717c20aac6238023199e127c1de40638006002c3b4876703b2056400a89c70876018c0019129008e119410d825909be136c3cf86b90d6a43841288295214d119621d84cd0ed20764005815901863f8c0ad800321de3f24031876706021b6c36b83f507ee1b0404a83f906de2634602844f09ae267c614443ba252018c00181d907760be418082590436434404387ab11461e54291868b210e321a1ddc769001605640618fe302b63f2400183f507ee1b041fc836f010e1eac3d788a3112e1f543e181ad020e30620ecc06300060f840338c3d188a30e40ec84d909b6133c6258a01188d076612880670006002c04390dd0f5e1afc61d889706021f9481483f680c7000c033800b0e561c7c17983f706de0e547e48c3920f2021c2668ca920f64262001c06700161da43b381d9000630fc65388511f92056441d8015002e030c0318cbd1eaa126424b8cbb0126133427784e309da126c1548849112a330c0c6843a80c7019c0018851187e1da40058159018600540ec883b221244a40318c81227a325431e868b112a0bfc1bd83bb031a05fc6618c5907cb13d478a8780877709ac043437b899a135c1c18cba84d71eac3d788a3112e1e543e18fbf0091018e033800310a230fc3b4800b02b2033c6068fe302b6076441d9109194e40943cb88a50f46018c0c6817f1986316431c901517da127c02f406383b2000c653806710a230fc3b4800b02b2033c606883b204a1e5445187bf0f560b7406180870212133426c85550bd2330a001c1d900ce002c3b4876700063d54031913d0c7a07cc135807d010a06048d484ed0bd21794257849512ca155420b849b1f9230f46218c4f186a18042258c4710563ca41f9426b8ece1da47aa846700ce002c38f876d0e5209ac23c901d1886028c7e48159002e126424b84cd09c613b424d808719ae1c1483985770f561b8c89888a3170e21142e4850084d71d9c3b48f5500161c7c394837b04d63f8c0ac883b002e030c0678499092e133427184ed093615dc1dd83e50877021c3d587af1146225c42287c307e630ac3f78ce887e71b8c27f43e58fc630521ddc15b225244bc6058c9300420a548a889f300e22faa135c06700161da461e8c17189e028c26f80870f561ebc3d988a3112e218c422882f110e09ac2578417089615542b285e918950dee0338fc9187a313c05184df010e1eac3d787b31146225c4318795108a20bc443826b095e108c3d4426b80ce313c26f8c3d01461db427184ed188e1c146258ccb226107ce3b384ef05fe1ffc3c040638ece1da40018f5503b2019c005806300fa02148d484ed0bd212bc4b28555082e108c7e48c41187a310c61c802504a2471c026406383b21f343b3876900063d54233806700c640746218c8501463f24555406383b2000c3e680970ece1da47aa800b0e561c7c39481f31f9205641cc80170932018c27184ed18563224674857706fe092e2b28a9083e7) (ReplayFast.packedGroup 6 0x438c6158bdf093e2d5a2e8c003091e2f32135c0150e561c7c394839104d6047a247c00317862f3c5e08bb705d200a424f809f076b4574030400b8016011c8b28187030a429465e8c95112a308c4a0868b0296462a023c3b5187e062c8d48047182d0ed60c38185214a308c023c941012d002e03380030e561c7c0058399008e45941da848f077e2f2465e8c81112a308c05b868b06ee1742300c003179211243b48767028a015c019803121722f7449a45d18192000c5e484490ed21d9c54a8149028a23e427885e92172155408887c5110a1f9c7e085cf848a015a2ccc3710a45159e2cd90e306fe3232247c3b5008e1cac38f800b07321c9c3b38663091e32f46408cbb112a308c320868b2101123e023848f0769148e1b98c1c88cb0a0c02b43b5808e4594395871f00160e6403380030ed22f1464a8c9b18fa307c65280b701920dfc26d81f30892092c27885e90aaa058c08887c5110a1f9c1da8f1518aa026c5f4803100ae3cc4122844f98d2074c11243b58ed213c42f485690bca000c5e280b70ede1c9c38f876d193a183c04f8be900620ed42608f8d077b015c141865a876b00c405b81c100e9092e3b480cb153507ce393871f1932198c1da8aa4808f1cac38f800b0732000c17a8047187e2ef405b80851872305c1bf871f0e52025c62185770496312a023c00b008e07cc27983bc83e71cac38f83990ed21ca404b8577077e32f46408cbb1986308c2b2859b06ee2a32023c2f50e561c7c1cc8003178a325464d8c7d183e02dc1bf8047010b13cc04a4047983e1da438f8729012e32642bb8ca10aca166c546400b8016011c8b28085024e002c0239165089e11944a08449010a02dc3b48767091e32f462c8145112a1a2c04a8feb03e624d40af8bec895f330c62c876f0ed21d9c3058cbf0be22e22247c3bf22c9119638f87270cc602143b383bf08ca32f2227c00b010a049c227447986e23242227c00b008e1334033844f1282139c23c8cbd190e335414d8ce7010e1ebc44b87e5201e436223cc71f008e1c9c0058085089e25043318767077e11966408cbb112a1904345918b02923fac49f444f889e112427290850ede182c23287690ece166c88883bf18b222542f8868b1711113e842844f08cb0efc661444f8b360efc8c5868b112910ee14186ff0cfd011e02380030876049c5de443b808e002c093808580060efc5e44047954e0bd40338003008e2ef46238c35016e0212023c00b008e0ef21f2c2570152281a1dec2f500060efc5e4831d816e0252023caa70016019c02383bf04c90a6e66f80a918b909ae095857084cb32fc0548c588423000c5df80a9179d002e0018bc5024e002a0f4c6df15450766393871f1932198c1da91808017326c0ec8ca509b6000c5e280b71876019c62a800b03d2021c04d8be9012a07ce01880b71fd6015c18f89f483d3329426d87690f5e225c41781e9128217a464c8555083a0ed422941e98f62221443087ad114a1f2c65284db00062f1405b8c7d1942166c8db814f0ace00242e7400b98aa326c65284db00ce1c9c38f800b010e02a464e90f909ce13941da8ca10cc64602005cca509b61ebc44b882f0016431c20e83b50899002e3d8888510c21eb445287cb09b632542cd800b0ba107660018bc5024e2a9c64e82f500062f1405b806718aa021605480470129019e03382e505c63202033d1bd1929011e27a84cd154e021c023841100ce02148898c3e810b133427980870f5e225c3f284f50006021412281471792320465d82830f8218dc662414786de08a4807859b06e23232042c4cd010e1eac451884509ea023455382f5068a1b741df8cbf18b22e046614067899a13cc04387af112e1f9404682f500ce30e4621831d03ae08b412286371ffe0d12033c4cd010e1ebc44b87e509ea1cac38f839100ce09147e08c81190e32342cd822880cf13cc04682f5068a1bd41df8c81197633140eb86370459018e87b86d2808f1ec444288610f5a22943e584cd192a326c61d8c9d194231542cd85f10b9a002e2aa81468007002c001804700c60bf41fa83f707f20dbc1c48067010a3ff481d826509da1de2042c06700c6000c00581f280cf000c031800b05fa0fd489e8067010a105480a8fe503b2212c0f489c9057107660318003010a1e14005806705fa3f8c1fa83f7082a070c04a84f50712011c610818d19650216033800300c6002c17e83f707120dbc1fa83f9227a3ff43bc829b04ca13d410d40678006018c00582fd07ee0e2489e80470ed240ec81f86bf1ffa0f92031c00300161da43b381d900c63f240ac80170932024c27683f507ee1b041fc836f04c9018e0ec8063008e01f4041800300ce002c3b48767187230f40428c3b05f20fd41fb82a907f20dbc00c9009093102160318067187a30e412887670ed207647aa8c4308ce011c042807d0106000c108821b0f1642a43e04211808e01f4041800300161d9c18084ef07ea0fdc36b83f906de1b747a741d98006002c3b4876703b2056400a89c70ed207640058159001e00547e48063000644a4135821b0286096414d90151fca212c15c821106b20ef434582b117e10ef63b4800b02b2030c7f1815b000643bc031804700fa302429180210f710eee44287bc8537011c89490e90d1643aa135c00321de002c7f18fc900c6011c03e808307c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76c8aa8c6d005200343be88a50f5a20b40439069013619520ecc15d18461cac38f8399190202441f488951976190439386630ece42020aecc8101220fa444a8cbb0c821c7c39386630ede1da4082819318c631642cd918b0d1632540ed863b02be05d449941478e3e002c04883e90e4e198c3958147190e339c186815d01220fa4673830d0e3e1c9c331876f0ed2064c5c983bf0292326c4a1863b02e9051e0a3800b01220fa4841871f0e4e198c858817b011e1dbc395876703b20e64135819707d607cc14791550c760a94154817505560744235843b190a307462988a718ce1074064815f0052026c00686b500b910ee001837f1776309c60c8c1b17be10ec320809b18620934503446b8006157c2358c85178618cc21d8c8e88d7157c235843b174d157e3b48a93029223da235c00317962edc5df864102be23da0f9c1f308d6465a1f5c71f0e4e198c001876f0ed22f6c6488c3319ba10ec1bf8cf90c6e2a4c8b681490c7605d447b426b8e561c7c0ec8399028e002c04883e90e4e198c1f581a50876157c2b381b9045107660a3871f001602441f487270cc61cac0c981a107d610ec1c884110452166c64683710f31051e38f800b01220fa439386630e56051c6438ce7061a07640aec39902b9076666f876f0326068462e860b19c617c45cf4147801602441f490830e3e1cac0a3839903b2065c13580590c7607cc23583bf114d11ae1bf846a83e70efc0f9429780060efc5e2426b8e3e1c9c33190b10ede1db4263817504d60a5c6448be718a6127c0af8924852f1db43b784c70f7a1ea43c5426b877e09aa0ecc72b0e3e051c1cc800b01220fa43938663011e1dbc3b68767077e076431d82a50552131c34482ab03a21adc1b9879c828f002c04883e9210642c4395871f032606841df81d922aa0e4420882290b3631d46748c610c76051c5fc41d983b23282135cced1ece41546328147893e027c023c0292179002e001876f0eda1d9c005863b05de0aa40088047028e31145de8c39189e2f8405b809504d6112435f87e30fc241442638c4d093e18d45ae426b828e011c6278c39187e1cac393871f0cc6310c320826b07320a5c60b426b8e3e011c3938663028e313c61c8c45187e002c177863b0ede1cac3b686b90f060e4426383710f39051e023800b0ece0bbc15480030eda051c5e48895016e025413584490ac61afc3f1814521f61c0466286df224509ae005828f028e076c8aa8c6d00523204023911d112a32f4841876705de0aa40e88cbb083a19041358c2301920614006877d114a1eb4416808720d2027c04d8639198509ae6408047112a32ec320871f0e4e198c0018bc900160a3c0ed8cbd0ece0bbc154863b0ede1db41358783098e32fc0918127093e05dc5ee891e828f011c005876705de0aa400882a5055618ec8aa828f0e561c7c3b681870ba211242b186bf0f96051c1cc87e10fc61c043ee8ce5190e339c66f86df0c6a2eaa3eec76d0e021dbc26386890fba1fbc2b3837f2246322436f8c8e8fdf1e2c86586b315591f76648837f0fb91f8e05b801108c91f8605b83bd8e4e1c7c1de47dd8ed233b47b38fcb093e2a0a3e5c003091e2f3235fc0bf09ca02520a3c00b05de17442b1863b0ede1cac38f83910246049c0bb841117ba051c47d448f80062f6c26d848e8ba3061c023908300161d9c177863b0ede1da439587270e3e1db485886630ba20e6435f85c70f06131c3e58c871852339c1868cdf17e20dfc5498aa1150a027c1db81630a4a167a3e5c76d0ede18ec26382ef0ece0a9415582a90e3e1c9c33181d1051e1adc3ce85230f7b1db43b784c706fe30ac5ef8c27093e1ee63208b5c8f3b18ec147878b0f52229c3ce8c888f171da43b3878b15251ea63208cd717de1e7624f8a868f172a842368a848d6f30cc6768f6720aa337406486b68d7f1cac38f81870ba20e6402387270cc61afc6438c2919ce0c3414b46bf80161d9c17782a922aa18ec15282ab008e061c3c580b70e3e1c9c331809509ee10ec2e8872b073200442af85670d7d157e38f87270cc61da42af8c91190a3234647859b0c662a4a2afc7290e3e15dc3b4879915262a345d3855f19b91e662cd8cf7174e2a923c5d0b100062f34247878307d5174638f80472162002c3b382ef0552005415282ab0c764554147876f0e561db435c8783098e174405b80950722047c091812b024e17640bb8bdd11f60dc44538c8b1912314c2f9891d093e403a3c1c0bf02991ae6023800b0ece0bbc154826b07d71c7c393866300061da45e18bdb17963c741f5404780161d9c17782a90c76000c3b7872b0e3e1db43948aa7098e1ae427a84f3008e312c6218c3f188a2ef461c8c4717c209ac24f8399182e15dc1bf85651501011e00586b909e613d43b6876f0c762a9c263876705de0aa414780030ed21c7c3948047179232f465f81db198632ec135849f0b36308c2bb877f8aca2d4a35cc76705de3bd436b4047808e2a9c3b3800b05de0a9415582a90c7645541478097135e174413586b9190e30a466a8cdf17e2338c174837f01921de62b2809f0efd1ae604b871f0e560e641f4808d0c762a9c3b382ef0552074400882a50556455434480c90d72166c35fd00304511ae66748cd918ea2fe435bc41d0052127c04f8061001a1ad65ba87a48d131db43b784c70ed2) (q (ReplayFast.packedGroup 6 0x94e3e68c9318fa315460f8ca3080a029c1bf82532361088e00584130eda0a5c23580310abe088c384455f8cee015a1f5c00b0826088c03c41b18362230a186c0ab09a6021a0d8c00b07d606c41df87691e2a0c320d8c00b07d6088c1df876909d217942f584130f9a324c62a8405014e460c0c3872b0e3e05240d887db110a1ec4043846f135e28444a083988a4706c448489050fb611bc5d442238016104c23583bf0445123e1258cb28447016427c8223230511ae3b78175077e1da46498be918aa32840af84050b362412224c24b19190fae0058379077e0faa21dc4cf20550fae27a87690bd215543e681871926327405584cf010e18fc3d78c99112e10748b54379877e0c36650824b8b36460a0a3c145195e317c67480a722f505162678087015602a462b4105815a428203cc76f0c161da46498c5519423274023c4050b3617c456f400b80061cac38f87670e52002c0478089012205ec0238c3f188a2ef461c82e900f2459462791550c760a9415484db186e2f841558011005204141da809b0b9630d42e3819302660e6460b8c490ae60dfc2ac8a90820b000c5de849b093e311c78b832f0a2d01e661c82e9188a05ec048808f060a1d9c55386db235a311c31884cf00f2455431d82a9186e2f840e8824d049501e66228aa7188e133c04780910ece1b6c3188305235a30e40018bbd02f6041404f80a917c201e461a410585d2095c8c84047801605ec04780030e4e1c7c3b38147008e2f246408aa9020a420c44a911d028a32540ed9155055231b400c87e30cb633147898635049a32fc125c09f140d05160238105112a002c6408cbd00062f240a3844901121cac393871f0ece1a2c1258399184605140cb9127061a00c4232865b198a18d4840430d8ede1d9c5f6817502be0ddc47c426b997e32f43b7876d0ece2fb42638175093e057c490414598461da43b3814506ee2a52125c8951902000c5e4844901121da4393871f0ece064c0d081450c020a0c32d8cc50c6a2e3a082c04700062f2400580910112023c3b386d7020a0a94154832f03d3004402b4105808e32f45538cbf099e002c04780910ece1b6c31887f1198a3204554817b00ce04140cb826503d104160338047020a002c04780910ece1b6c31887f1198a2a9c65f8c81197a000c5e481a504962fb403cc1b5006202443b3808f0dae2a9c04480788497133c554817b013e07a612b8a06820b011c5538cbf0016051c2248105032606846318c59028a436a065cf991971011e0a3800b011e000c39587270e3e1d9c02380cb179a321c673824b073230a41bf83bf19360aa400c87e30cb63394789863503e607a466f424b8196002c3b78193225631741df8c9b0c762fc40ba815f201e23ea065c0472106051c005808f0ede1cac393871f0ece032c1cc824b032e09ac8aa863b055205d400c830d06f2000c3b4876717862eec5ed8bbf17822edc1bf84db0052057c04d88f9217a11b4479430d8016023c3b3826b0552006415282ab0c76455438f8047028e05ec0488727091e1f8c32d845e84d7002c12581970e561c7c0658399008e420c0a380890e4e0a5c135830d00621194798865b1e360efc6518c690c4a325a186c72b0e3e0e643b78175077e31f45f48c1f18aa0dfc0af88fa84d70a5c0cb808902ba00c423283bf194a31f40ec86351945092e395871f01960e6402381470892002c0bd808f0e4e1d9c125828f22aa18ec15282a905560064135830d06f31f8c32d8f12861b000c3b48bc317763c74809426b88921c9c38f848f0fc6196c3ee424b877e31f460f837f0495032e02381470016023c3b381930342032c7f5830d002200c4154826a861b024404487270e3e015c08b82830cb6118a135c3bf17d2315449c8ca08197000c3b78bd5177e0efc5e2863b02ea24e45db4047828e002c0bd8091011e1cac38f8767154e1fc436d86d70c621b740238c8719ca0ba40658399185203241bf81f303ae413c11641f38ece326c8cc82a5049a0cbc4b540cb99be11240bd81930342317414d8ce31fae0de2023c00b01221d9c04786d70fe21dbc395871f008e0e6406591550c760a94199832f045207cc0cb817504d6148c1bf8c1918622f7c60d815f049a0f8c45c426b8452052447d41f38b36023c04887670db618c43f88aa702f631d45fc8567237232346748cf5049a0ba404f903c81971cac38f80470732002c04780910ece1b6c3188aa700ce032c0cb815d077e076203cc079065e015a0ecc19702f602240018bc5193a315463e8c1f0062133c054837f0b9e40f20aec76f0eda131c0ba83bf193a315463e8be9183e127c0af837f11dd032e395871f008e0e6455381470892002c0d280cb02ba46ac114415d81221d9c04786d7154e06dc199807881971dbc3b68689098e0efc3b48c9d18fa2fa4065849f06fe2a0a023c00b01221d9c04786d7154e02240c981a102ba455431d82a505520cbc008805700062f0c5db8bd5179e2efc1088bc105d2136424f804682bb002c0d08aa70326051c2248067225605740f98c8d03ae07620f9c1930b36104411441d98342064c04780910ece1b6c31887f1154e05ec8dc8c6119d20f9467a415d8ede182c3b48c9d18aa032c8338ca0828f002c0bd809107d242c48418147197a320444a8cbb15521074320815d184603240ec868b192a) (ReplayFast.packedGroup 6 0x1b4431887c0808f002c0018769030e1f34023810b02ba3c540ec8bcd195a339c66f84d50156021c3d788970f86049c614900f22990766023800b0eda1da4085815d1e2a1c14395871f081e092c18382210722100457b86e303b23222110c28f081e1db43b48f150ede1cac38f8c7f0722460c1b88a6d140a0fec236876b115e22343f98a87098e016415e822113950c1e005840f0e561c7c8ab8391077e0c1c63e424b8f9a061c3b38cb7192233b426780ab010e1ebc44b87e522da11e4200824f119a0f1c112415d80161cac38f815d049632b41c8900f06f9092e0ae800b0e561c7c247824b191a0ede1c88307880207661b88a6c82bb002c20741118d662e4a085c04700161f34395871f082604440858c87195a317420280a702ba338c0d08399089230a2085c111011e002c20980470e561c7c3b3810b0b8e06841cc81d9054a0c0c163830718a6315c60c837f06fb1004536430785561cac38f8399045216743e68187060e10140538a1108de0fac34383ff183a29b41db837c87ff3ee41238a6d06fe306a1f5cc9118f6091c7dc43078e561c7c1cc82290b3a31fc8bb8a6d07fe28142cf82218452052447d8071150d0766395871f0732104c8ab91bb080a28441c091690d16112463e410b8016042c183848e82c71a2c67b41118016104c02387cd030e000c3b48111179a321c6568ce718ba101405388c302ba338c0b1805903b217941bc87db110a1ec43fe808721ce1dec12291a483b313341f5416398ba1dbc5f88175028d057662e81870ed245f40438ae50f56052445187d5035904460058413008e0574088830702c607642008c530e561c7c110894107323064224c37f14d908866328c530e4e1c7c33185cb18b507663e681870ed21014053822119221e7c0ec85e51fe20de20eccc910eda139c38281d9191108860538405030e1da411084db010e1eac45187d507d6107e1bc85e487d71d9c04984e7054a0aac163904b1f72091c6394221814e10140c38769044217942f4855506f21f643ed8897110a1f0c3d8808709ae2084064846886f317ac0d942218ece024c11082a505560b1c7d8824718f5058e2e387cd030e1dbc3b481750606024c2f285e90bd615541bc8c5318ca46345f1809d010e058c3d78c19112e2504417908f18b50de60c38405014e0fac5f3815f06f10fae0c3837902be2ff426d8163010e2f7c3d790c1112e1074320882f08a50de63b487670a450c1e0058413008e0c1c1f58379089202b401885672306061c05387cd09b6021c3d588a30fee1f54209824b080a16742e8841f00ae09140d991a50bd61b7478c441f89b6061c67486e30b9e107a2e8c7270e3e198c66c85cb8c822bba2b3c24b19ed0fae0018769177e3c748bf430788261dbc0ba830706f3092c6304307880a092c0a38bf882231f340c380030ede1da45e38c7f18ae40dc65b824b19660c1c01880ad06f217942f485550b16183c1f58567128230848bb8057019209144f781108acf1c7c3948cab0aea190484990971f9d0fae3b381d103a60a9c1638c6a86f3000c5e38c570ece024c27384f1055232bc65581d1015219042e78a06860f061c3b48beb0136021c3d78897105e0c0c04985e90aaa058c610894121210c0e3b687671fb60a920aec00b0826011c3b6830322ae042c14b815d015a02542738705077e094e6528c55193a10140ecc6e315ed0576005841322ae1dbc0ba83bf18aa410c5f4414782be2432085c3bf07d5011e00587cd030e1db43b3815d051e0bec15282a90556077c16b8047015e042c8b1809503b213a46438cad18e2337c123814682171db4005876702ba0bec15282a903be0b5c02380af03a200643e6872b0e4e1c7c39480910326065c36d86d7073218c4085830704a61c2432f81330ae63c3a183c1970326000c5e18f1d217e2eec183822706fe207a0ecc76d00161d9c0ae82fb054a0aa40ef82d7008e02bc155828f0f9a061c8b1809509ea123c8c1859b21be440c0a3c0ab08023ee2023c15d05f61d9c15481df03a20a94155828f00161f340c38047190e32b46388c5d048e10140538fb92346458a023c00b0ece057417d82a50552077c0e880110556011c04480910db61b5c0a381a1021607642af8223850e015a0ecc00317862efc83290bf080a468a085c63103a2006400887cd030e000c393871f0eda2f1c63f8c2122ee157c064822d0e12197c3f48f0f10c615543e3810a828f0224209801900221f340c387270e3e1db40d2814703b2157c384865f022e3c3a0ecc00317aa13640ec41478112006400880030e4e1c7c3b68bc71966157c2cd87090cbe08a408e8f0e808f1db43b382fb054a0aa40ef82d703a20aac14787cd030e000c8b1804709ea025405681d9178d011e20987cd030e1dbc3b481b103b202b404a84e90c16051c6448c53008e32320a3c1870f9a051c3d788970fca1eac45187f70ece3f3c31886d30dba092c6308c75014e091c8d241d980062f0c5df9065217e10147dc41b180061dbc3b48bc718ae32cc056859b012a13a43059067195d057646181b102ba065c005837882bb1d9c0d88091011e1b5c36d80890016088c0ae83bf03b1094e018855e83b306840488767011e1b6c31886d70f9a0764379825282bb002c395871f036202240488767011e1b6c36b822303420e640ae86f3077e))) (q (ReplayFast.packedGroup 6 0xd844518a0f0f6e0524071424b84ee02ec178872b0e3e049c1c981b90482157c8a18fb682bb09dc395871f13aa051e093839281970bc43b3864d22e101e6005913d00061db43b380cb00f22f2465e8ca7192a051c44a868b02ba02e41118057006600d401890b905a20ae45ee88d08447225489e8c95194e000c5e4876d0ece09ec1398703198a31b416886e1055a280a0aec079197a002c89e8c950196051c44a868b18b2329c209876d0ece1c1465f86e308122bc20a3cca718b2029c0be913d0c7a1d9c17f804706f632ec20e80870f5e225c417814709d2467436d414786f631640be8ca7014e44f431e80471976021c3d8888510c2325465f878109ea330c2cd85f1095e173434683b90782157203cc00b227a230c065800b049601e40ae83bf028d07a60ee8214828f02e40c38413227a18f46498ca518aa136c0538405028e00c402b824504f609cc65186e112e5051e62a876f02ea051c5f4415d80f2002c0658413227a0efc0ae41d9899e136c676415d8eda1c141298c9280f3002c065824b030e44f431e876705fe011c03c84e901721b5c36e86f3077e05720d8c0a701362faa0aecc9318aa26bc65180a7010e1eac45187f7234a091412f904718d101e600582ff0196104c125913d0c7a1db43b38781011a024427a846b00f206c4018815d0da61c2413d805682bb44f40238223030e015c122823504e608a40ae8c790b3602ac15690571f71032e00580030e4e1c7c17881d9019607a45e48277052e07a465e800b227a325406588950d16000c5e480b704ee31647f3826a852f0c1c14b86ff0cb208f40088f1683d307a4005913d118507a6005824b03d20efc14d430d9fc2319214dc0b704ee44f462a809b1fce2fa20f4c00b03b2032c125827705e20a6c18380b704ee0bc40f486ff052d0c1e27380b70ede1db402b8013006200dc2b18f0f0992176c28a41e98e4e1c7c32c81e904790a6e00581d90196092c0c383bf04ee44f442482f10eda329464e84db0536326414b87010fc60af6327823c85371da420e80870f561ebc4518897108a20bc14b86dd07f90a5e05b827705e210441a2424ba27a0a5a065c1d900160bc40018767154e13d402386d70db61b74318824b179232f41bd8cbf04ca32ec13b80b7083a113441588a3108a13fc24e80ca8497002c178876703b213d436d86310dae1b740238aa7227a1da40c3824b1936337c14d8cd505ca134404387ab0f5e228c44b8845105e140c8b084508497061c00582f10ece076427a86db0c621b5c36e8047154e44f41108277016e0efc111913d18aa327464c80a9083a113441588a3108a13fc24e8f99192d091e1238c5f013e2f8a123c0a901362fca111c4d7099e335a110c003178a08445e78bcb05ca133c20e909a83b3002c89e8003214a07645e48cbd192a31646618277016e13642cd8221112a212434586011976435441c88a50f5a021c04d8fe717d908866618c59154e427465f41d9801644f4461800b227a10444a6859b077e1da462a840315c905761df8c9c808f13cc1c1400b808e30e40058c3f187a1cac38f840f076d05162379166821718c48c840478016000c3b4876d008e2f2465e8c81194e0b7408581a702ba076478a86390e0a08840a2843a844322540a5913083b305740018bc9016a320438b87690e561c7c661859b04420e44835812d18da0d9c6068361057a283a0aecc81194e0b740018bc903b2093c0ae8185049505763b484f5032e17942f581a70c7202ac2678003179202d421d87ab0f5e228c44b8845105e05745ca850103820aac24f824683b3000c5e480b5194e32043b390a51986103c0ec84e9060e325417d8c2505521b6c325801103be088a183c72b0e3e0e442cd84d91902000c5e487170ed2075c183813319821d8418686f3198a1d6415e8a98861b2a5c57183a317350c1e2748c81049e0b740018bc90ed21d9c36e86d10c62281c1888a67057b0ddc125c1271845076666190a500062f2416e8cbf061a05163d788970f86049c61180c906ee041a085c0471902002c65382dd197a1da462c817d014e042c44a911d010e1eac45187d50fee0514204824f06361b743718cbf06f23c7a0a2cc5902fa329c0538c8105ba447404387ab11461fdc44a8413197a000c5e487690ece330c2cd81450172088483581d918da074c2048a0706361acc5704221912a329c3b68703198a1b8489141459986225462c8ca70ede1da43b68705197e182c2f886e31715042e6538c59014e05f42098c8105ba102412782bd198613d40a2810b010e135c65d822103ae2aa48ad422180062f2465f80b909ea029c16e91a304421b74125410b89ea029c16e87670f56228c3fb831b0dba042c36b82fb192905166538c59014e05143d587af1146225c3fb882f02ba0c6a15ec7690ece13642cd8fb915c20aac14a8f091929092e053817d00062f243b485e50bd225042f585551846032408487bf11461f543fb81af062e056c0af82ab048f27d45f6422189ea05f43b487670dae1b4404786310bd22504113855518461fa406488630f8e04220ecc003179209141238057006a31b2085c7af112e1f943d588a30faa13d4053817d0ed21d9c36e810b0dae023c20f415d899e13d43b487670dba1b9436b86d1198a023c318864b0bd232ec2aa908c82170b743b386dd061e) (q (ReplayFast.packedGroup 6 0x8a4001876f0eda2f0c5e68bbb178a0dfc236868b150e2f6c55384c6800f002c7e481410e561c7c1cc87ed0006032c4288bc9197a320462c817f000e091413e828318da33141bb81d303a20a3c88c82ef03b60cbc04d80632106225488e8635140d07466408067192a3f0434587e9112a218c55387b3197e09941f3400780062f2462c8c81028221447e4872b0e3e0e643b787170ed21d9c39480070c760bbc15480151f22055c0ce817919862bcc0988cc10ec218242b9837712d217bc54e400798b20504428817f19023f24395871f07321fb40338c950d16225417a8aa7197e099426780870f5e225c3e187e506ee001c08340cb801605047e4872b0e3e0e643f6876f0ed21d9c06580b703e6420c14b841103b2446431d82ef05520cbc00a81d11f22055c048817b033a05e410881310c121462108c76f0eda131c1238147190e31748078ce30806208a0a3c1470451076638b800b1f921cac38f839901960a5c141875f0e4e07cc32d827d06ce1044122908303b20844183813904be321c62e8ce718e23044672840306c218d450e425f9f9205043f6876f0e2e1ca41c0824b03160dcc12f850b053605e425c85510b2a155408787c5110a1f9c7e0844e860f1c5c38f875f0e4e196c0a087ed1f921ca40678f9101220674098857308c60934186868b18ba33941838ce0861b1c5c38f875f18ca33e4679830788061d6456042118e4e1c7c06582830cb61cac38b827d06ce091405b8211060e321c6738c71182233941b0863514a90c1e05b82111f9205043f6876f0ed20e04125818b06e6097c14d817900e20d0c0478159002e030c78981071fa6093214dc18b1f921da40ab90d7002e1f147898885049a1f9c7e042118eda441c06782d51f22023c1a141d9a106002c0a08fc90e561c7c1cc87ed0eda084416a910703b243ac62e8c711852403c6088403018a40ca14bc00b1f921cac38f8399019609ae89a825380661dbc3b48f38849b0c6464c424b84520e04236824b150d07661c081d9031609343458c15061a0314129424d831631f462a8ca5193a31a4651837f015218d4126903c84a70e040ec80870f5e225c3e1810704970dfc63e868b192107ce0058fc90e561c7c1cc80cb05ea2a9c0f9824504fa0a0c031832f22320846208800b02823f24395871f07321fb4033821118ba326c807822d880608b2108c2291f9205043f6876f0eda11bc23682110496062c1b98a87098e441c12f8fc10fd2218c129425f86e6062c6298c0718ce456412dc4032065094e3d987c7010e041c0628c030152304a125cc1d1832100c1b8822d852a2702031c76700c5084638b871f0ebe31f462a90e9183e32746348ca306fe02a420181d3140e19a453541f3954e0bd40058fc90e561c7c1cc80cb02821fb43b787690eda1d9c108828f0c760aa426380151f22055c04887f102f21b5c579822903e6051e236814706e62a1a0f9cc87201e07cc672421185ea002c7e4872b0e3e0e6406580b70eda0844208826b067d088e2368a868423002c7e4872b0e3e0e64065815d806a3cc20a3cc1d1832100c1b88a62800f1d9c06180071f2208b40489174819705043f68fc900061da45e18bcd177e2eec174818106fe01e45ed84db0d162f1488c91550c760aac5e08bb7013600a41da846d153501e6001876705ea2a9c5e78211099e021c3d788970fca01e411681d103ae0aa45e2407985ea000c3b386310da61b6c37a84f317b218dc5e5400b80061db4005913d00f230fc6228bbd1876459417f80471886135c20e80cb187a051c0ae8273081e30dc1688401055a275a0aecc3d00062ef461f872b0e3e103c0938401182e0e4c1b9823b12be077412d8c36828f30f461f913d18760b940018bbd186a06040538405028e0914139910d1f71051e89e8c3f186a06040238c4318760b9461e80a7010e1ebc44b882f080a104c17f814703ba467411e4147987a0bfc89e8c3b0eda30dc16882ad129243b412f864d1899032e03c8c45001644f48b280471886107426b82ff187e30ec1728003177a1c5c395871f04ee2a9c0658c47189a051c61a815d186e04cc0968c490ec20d9c600875904c60d844ad41478ece060405480870f561ebc4518897108a20bc22686310da61b6c36e84f51702312a03cc00b227a000c38b87690e561c7c3b6807904962f2465e8c95028e329c14b827b04e61d7c2078c6d05a20d9c156829b0b36330c12988950d16088a14dc9bb13f60ea44e842978496002c03c8147194e44f464a8cbd00062f24395871f0eda1d9c0938393052e2254345829b18da0b44156825b129d0a6e001907517910a5e653913d192a1db417f823b03ba31b416882ad04b625420a3c0031792057413b80b50eda44f40a3826b9fce0b52125c3bf0495094e17f90fe8497002c89e824b0c7a061c03c80030e2e1cac38f876d178a324c64d8253048a09ec139875f081e0b446348367080209ac81a8c0906c228840998c9e84d71da45f482b9013a295c4e8846f1f71094e03c8003001644f45e2824b19261c5c395871f081e10040938c1f072604cc096919f0ec20da4535895f0756282a125c187077e094a0a3c27701760bc4395871f06820cfc1258011028e3e7a129c079001644f400187170ed21cac38f8bc502ba31a40938c1f025a03248cf914d06ce0e4c60487bf005a) (ReplayFast.packedGroup 6 0x32ec44b84f50c6220bc8348cc28103002c0168191202a019c5f68fe302ce3034013814110a2001c653800317921da40ac801502b61cac38f8fc907261db43b38c8106ee093c04080c3192a4464154914105f60a0444a8703198a1b8455640c385ba02747e082b113ed02060338007194e093c005814110a20ddc0018bc90ed200b40c88159001e4054395871f1f920e4c3f6814512ce11b44b14067805a002c0c890150e561c7c7e48393000e103c3b681d900ce44f416980810186032c13982b906e6272a065c00b1f92001c207802d032240540a0872b0e3e0e4c3f68067010207643b48159001e05141b981d08187002c7e48007081e00b40c8901502821cac38f83930fda019c89e808103b202d43b7876d04b20dcc17f81d1012a13a426340818eda44f41698c2117be307c200829280cf002c0a0872b0e3e3f241c987ed000e103c114846f005a07643b4819102b2030c7f190150ede1c5c3b687290b321f340e884c71e2a04cc8d487610ae6070404081070f8a22143d88087019602740338bf6819732cc658855914ca2a3a040c71f0e2e1d846108c2d00cf10045328ac0805b002c0a0872b0e3e3f241c987ed000e103c04080cb048a00b44288c59194e05fc0338c81227a09cc31e8c9518da1a2c156889506f6416a033c409028221440bf87ed0ed20ddc16e8a6708de416c155829522323252016c0cb048a002c003808102821cac38f8fc907261fb4207876d045211bc236802d227a09cc31e82d10302051c7c8808f02aa019c6288c5508020dcc15689c080cf062c31e81410e561c7c7e483930fda06c4883806682ab315c64983730459051e0c5863d02821cac38f8fc907261fb406180cf028e019c6288c0308020dcc819406783160dcc03341478316315c6358c0b06e6096a016c00b02821cac38f8fc907261fb4003840f045211bc065824501021d9c2cc87cd028e00b41408155011e02440bd819d03b607cc10f82211faa019a110c17b18a6300c82c80c5209d019e05384051f72021c3d78295112e30243e18066843f1cac38f800b1f920e4c003840f0ede1db439491070606131c2648131060e15cc88084211e1d07ce62b840314d9076e7e48c191842029c8c241559f9205043f6814704a61dbc38b87690e563f8c0ac8015019e05e41b480710431032e00580070102002c12980cb0112015a0a2c76f0eda3c5c26340cb8016094c3b787691fc605640678f9302f10206395871f1f920e4c207800317922f1c5dd814505be10041b9815512be44f41278bc2805b104c7e4872b0e3e0e640a28245028202043e6822908de11c42368181031600b4047808903b6315c6298c5106fe3ed482c87e910c61ecc3c38087013a46bc06280ca83b7062c3e68fc90362441c0ed80a7080a021c7dc87ab0556228c4fa87d502b606b20d8c1b1060607cc20282b91f7107ce5f58c6b19260ad401483b4805b1f340c0876902b2030c06781f318a63144601837f03a600b4112800d1f5a1fa20f9c76902b2033c7f1815b03161f347e481db014e10147f941db98fe302c635917703a627bc03341819f9230646108c1b0302029c2028fb905560ab488c8c1e828b09140a080811f92000c5e48bc71776076416f818b082641945df8155080a446415581451f7107660c88fe302ce056c80a8fc900061da45e38bbb218a2edc5dc82df0316009c0ec805d0f4622943d6843b010e2f3c26c8f1517a9076600182ab056244645e241559f92000c5e3906517762efc0c5840502aa2ee406281d9033a2f5426c80870f561ebc45188970faa1f0c0d9810702120dbc2e4822883b3000c7e48bbb0ed23f8c0ad81ad0fb21f6c44b88850f861ec408480870aaa133426c85e917a905560018bc5178e1db48838bb705a60a4a033c0c5020d001e0058fc90282000c3b4872b0e3e001c89e8155048a204c138827707262f245e68bbb178a2f04033818b05ca1a2c1b98191202a02ec5ed8fe302b207640b380c307f240cc5dc4155800e002c7e487690e561c7c0aa819102b2005410f41558016000c0aa826b17910556003913d00163f240a0872b0e3e1db4208839302aa1fb44ea8f9f05aa019c00880b100ad019e003913d0016000c5e68bc500ce1a2c5ed416382c63282065c02d0019019e0018bbf03020bc489e8fc90ed21d9c0238aa7044218c436d830b012200540ac400780163f240a080030e2e1da4395871f0732001c0c890151fc605640b380150422019c0f980cb10a22f246408bed181a325413e910b06d231b48a083770445032e3b4819102b2005410880c3002e3f8c0b380bb202a05043f68fc90ede1c5c393871f0eda1ca4065859904fa0a0c8a0825f03b2196c0ed8f1502663c4c2b9854d049a0994264824b18522fc46388ce3056a4132132c017001e11120edc59903b5097e0c88fec84470d844dc42118ece44fa0f9c00b000e06447f180bb202a05047e4872b0e3e0e643f6876f0eda07cc4288cbd19022fb464a868b037e225417a8aa706ee0d1465f84c70dea127c662825712c507ce3b4819102b2003c7f180bb202a05043f68fc900ae032a0edc76f0eda131c1258ce71852337c5f8818b020e135404f906083b31da40ac80c302821fb47e4876f0eda0bd45538095098e133427a84f3235207446148cdf17e2338c3bc8cd483a3088c11440cb837e)))) (q (q (ReplayFast.packedGroup 6 0x3b422b1ced909a23b4a2afc5bf1f0d15762e0877686870bcc1a1437f885a10ac399408786fe27bc0434553832a0fd22a8c4f308bd153e1a78f528a9b13546e7454b833e0252291c01f0946012c8a7805e8a071a9412944fd85ea1bd41a044d78dfa1dda257c099003e012a252c2cb04a61cbc0f1821b042d123e17981a30f05113e0d1844e88f31b6436b861904a511c620c844a88df1b1404a446b819a047a234d0c90fad114e1fd84448217007c0af810a87871e4c1e1445189ea100a227c3011e810e6602e80e307321e92224c6190cbd0ffe1ff901a88770ddc14c44258b7e096a20fc6f90eed05be059816f097601d220ec1e10429101639a877688070c0436c440183c208621ffc7e706060eba042c30101090ff6210844487f7109c212873287d712ec3bb4397817a145218cc31905b10e3e1c78725072d0f9e3c4822a87cb03d479343c7814a13f2084c17f02110f061718a46877b13ec25243b9913a21ba1dbc8ab10810ed644b880a8733225c3dd43839146409a1c0c8a311010df6451883686f7209c40e4379904e20121b6c8270fe90dae41387d286d321a4433436790d2217a18dc86910ad0c664348842862f223443f4311911a21da187c88d10e10a6e45a829a861b22d443c430b904a2132183c863101d0c0e442880c801b229400642e5914a1f7a16fc8b30ed50b66458876a857322bc3b5429b911e1c4a006c77d0019042e050810a8533032480b42978b821612149c7351e7509ae0218f2e84cb1ce41b5425f8ece1a6a12dc7370a9909663b485aa84a71d9c34f42518ed216b2126c7690b51092e39b8552848f1cdc2a7422d8e6e152a114c7370aa1088e3b3869c84431d9c350421f8ece1a6210dc73906d1084639c836c83e71cd43af41db8e6a1d8a0ecc7690b5d002e233800a83af10a47a341d1817241aa001c00317a506c60018bcc8303000c5e5416380062f1a0aac0031789051e0018bb6828b000c5e4411180062f62085d0770091041630f801a819722343f940c38d5a0b4205ac0c9030a0b741bb824f2325025e35684c0810f061c1bf914c8103181428c4079832e17a2031c251231d011e12782551ae900b61b883731bf9002e003872b0e3e002c7e482d8801744a400380471f460bcc1fb80910ece0fc40058fc706661b5c10880111ffa05ec0cf81a322aa18ec155802d077a086c3b48063016900b6001802d1775018e00382f3008e0fdc048876707e2002c7e383330dae086c108801106561dbc7fe863b02ea45540d1819f1f46000c78e8145077a1fbc0318c3906ee305a031c1490101002e894800705e6011c1fb81a3033e05ec04883f11f463ff41f087670016018c018808700f2459436b833900ad021e0038ffd008e0bcc1fb817b033e002c04883f10ed21c9c38f8767010e001c7fe804705e60fdc0bd819f0016018c0188fa300ad01e60bd80910ece11bc2cd89a5191a32840b182e303ae2a9c3f886db19d233d431883e480c7001c179804707ee068c0bd80911ffa0c143b38063187230d46258c3b22ca2f84171902f235a1b6c04d82570215018e3b780071ffa05d402382f307ee05ec0cf800b01220fc43b487270e3e1d9c0318079010f0ce414186d7018501e6023876f000e3ff40ba806305e60fdc0bd819f001602441f88fa30ece01e434589f90dae0ccc043407980f23152043c769052a27f2031c00705e60fdc0d1819f07c21dbc3b6846d21c6166c4d28c8d02c62fe41bb8aa702be131c477400b80062eec5e183770015011e0038ffd05e61dbc38b872b0e3e1d9c1ca819f07ea011c03191550c763f1c108817506560044091814517ba04ac3b089450e561c5c1b3808708da236c49183ab1179021e3b488df117e0eac49b40818b3611b46468c75049222f2031c047000e1c7c39583951ffa0204031876f02ea1d9c091911e81031c7c3958395020a001c0cf82f3016e00c480183f480c7001c38f872b072a067c7fe82f30ede1da4393876d02ea018c4a080970cc6086c8b2868b18fa31545f48c9902be1904499878308da131c48f40638ede001c7fe8175008e1c7c39583950eda018c61a8c4b22ca2f8455384c7188e182c2f8849f123a048c5ee4063800e3ff48168047016e1c7c3958395033e0bcc04a84cd00c6314c6308c5517c60b8c2cd868b13f22a9c279824718be316c043849f083a1ed42398067904a20fa031c0071ffa40b402382f30e3e1cac1ca819f07ea1da4393806701020ce414180630187196c10d80b58222448a040c0070e3e1cac1ca819f05e6011c05b876f1ffa05d403c868b13f22a9c123812317ba0a647fa40798ed231f45f4815f117e095c1248ca320d631a2033c2f3016e3ff4816859b191a32845fc82e302be026c7fa4047800e0bcc38f872b072a067c1fa8ffd00061dbc5de8bbf1786011c8aa863b1f8e2f040ba8bb7065609240af88c4808f001c7fe836f2252000c5de8bbf02fa002a016c003177a2efc78e8bc1176e0324014815f013601740a787a111461f22005c00317862f14171868b00f22f6a003c02d000e32b4207872b0e3e002c7e48393185246841be8cbc805b002c0a0872b0e3e3f241c987ed000e000c3b4802d032240547f1815902b6059c00a806710a22f246538bed181a02d404e8027010244f464a868b0562225402e82ff008e0dec3d280950486) (q (ReplayFast.packedGroup 6 0x16e412d48c18e861cfc5d648bf998e2d0a2b7c7530ade0e5245ec43912f11696333866f1681017600f805c81b303642d248b583a60ba411245cf815a173a459c1df042922c630e801a915f16047c048ab8836127423948a9810601fc0af82b500523fe202ec09900ba0122453c4ed0b4e17921a2c6a50c3e120c10f433f867e1aac1a241b18b7a06c2369c1dd04851b4636880930da522962ab8189215e11c2113c641044d228e2e18178913b16fc11448978a421502449c8a90bf1223e30187768a034084280488d852a3bc23c8c7910eb51f9632087e48ff3374c0af8e3a87871d4c1e142e585ca1fe20d8c6ab0eed002e00581b0910f36442508d0a910b1cb439085748cc31ce4786465d8cc21c8432e48818b7e1ad243fc17f1c3d21f63568071099521e60fe862e90ef1aa4351849290e3184c313486f8b6a1a72434c74b03e5219e28f854090631d340f948018f3620c440046978d2a1a5c32c48638e5a1cc40f747e583a6089e17582268c9f193c3f248618d9a186432c45a58b4a056242fc1e704752176218873290b316d423e85ae90af1ce479a485182ea44542e8484f85720c5c347481b90360d9c2d0484d862e2172424c73d0eb521163a98732908714bc22148418c2a189a41fc5bd0c151f360ca87cc8a7f1c4429f862c877b1854435830d0d1d0c6618c83bc90771ab403882d29073163c3b14837825a1052419c68b1d0120be70d83711c0d20b63098f0a821705f4085482b8e9207ca414ce1706ee3a22413cda706ee37023b5c5931ed116262c4876a904b0ce47c5482383961042410c4390c4d207e18d8540903b170c263481382920f12407c5b90b061ad2406c6150c510de61bc88588c8f191c399480b8f1e1b9a402c2b9061e189a0f6c3d103d91ffe0ae84148ffb05247ce47f5803e012c8a790d28fe706fc20847f19ee622b23f7c76d0a811fb617b81e504791fa613881e88bc70bc40ee827104790f0e08c852b045a15cc2ba84f10bc507b614a83c283d707ac0f687328fcb077413a823c8fc717fc2f347998b6a1e623f0c0f504211f7e05d87dd832a02523edc19701291f5e27984628fab0bbc16087d383be0a823d0c7a11af6095473f47a184d2093c1338d628a9b19bc59f44778c2a18b21c1cdd91bb61a2c6eb437d86fa374426d8dca86fb133c2a6414b89b61a2c173809f093e017c3d0837d08ee052c1c1405da29e01723e6c2f901291f2e352825e8f93035c0ac47c78086006a3e2c61b0ea21cca3e1c08d01161b5a069c19901a6047a3e0c4f108c51e0e2758782821f05fc830810e8f7f02c403b47ab8b8601c40bc466d8e4a1d34336821b079a0f4c1e783d1144626fc3d588e88f7b0bcc1fb47af891e10523d4c4f51e4919b63d483d3079e19b407988e88f5b072c2dc8780891f123c307466d8f520f3c1e988e90f5e1ea43dd83cf01ba1d340df8411082a0bcc1fb809103461eb450983cf07a226fc1a683050e961d24199832b0806291439d8a5114821ef430b87210e2a1c7c3d98a5914ba257442a884f0d4e087c336878f10b61ddc23386eb0b8616dc77684fb16ad1ef628f829b109e1ecc52847bb879e0f3451147a98f5e1d343a5873b0e4a1e9407c8f5303e21ea41e683d307a224044758903118e0d3428f8209117219ac3d847a987a61ea23dbc3731c011ed630986288f67147c2bd85428f531c947a981f101f21e943d780dd0e9a1d2c39d87b30822105417983f70346067c3d483d112621ed449488f5119e147c1a682090666230449d866d0f611ed6496851f0af623ec2a1834d109e184c14d47a98b261d943d4860c8f671ebc09787650cca1c9407c87a5125a1c947a987a50e9a1d2c39d893103e2147c47d834d0f63184c85b47af8e921c941e987af0f4a250a3d7c3cf14a91eb62c985bd0c111eae0df8411082a0bcc198832b07ee066c0cf8171026a01ac02b47a983a204f23d2c0f1043518fe2e0863e8f4703e410d479f8e4a086a3cec5b904591e6629982588f27033c0a9478b8a5a08b23c3c6a30eed1e0e214845e8f03183c3048415091e10423bec22d0e463da23bdc3b910f9111e02084428883110400984468ef30ae43c786ea8edf02cc03b476d86360b623b5c74b1ed11d8e2d9852d04b51d86148886d0c4e1c442a0475f8ece1dda38bc1190e271d4c2bb46f9869e1a7a36ac75307251afe19c87028d7314ac12346b790a6151a35ac52b04b51a861a782648d3f1d4c08c83928d3b1ce43bb469b90a6205a34cc1c508211a4e3a981190b0e15ca346c33908291a2617c83f48d0f08242a746558e2a1dda31fc0f304b518f619984148c770ccc38245cb83be0a8a016c5cb005a0ddc74246398c2a1a4a31bc2f922350e0e26d8382831f16d4128418b892a12642118f36830f061c0c28636830f061c6f3818d1c6d061e0c58187031e37a231bc189030e385a31ad0c91059189605280990146370a300c197017a05322eec619043d17462de81788b9f00c403a45cd85ea1bdc27486d48b9700b470945af8bba14cc12645ad8332034c0a945ab8d5a1322234c08d0116100c30c86d6835f017423481ae88cb035c0a94037816e00dc23245a98a6616c42e9824c8ad7047c2b5813e82cf033c0c8816702a51676109821506a2086a2ccc09f0056128c030458589e610ca2b3c6210209158e2b184d309ba) (ReplayFast.packedGroup 6 0x139c28a49759a4e15946c743bf877e38ea0b4c16902d604fa4acc97512b1283e50d8a0f136e0e9c57c4c3b8ea614dc1ab8732927f24fc5134c3982f205dc0da8158986f2d3c4e8c9d1163530d6038881c95ef04641c74ae981e2084252fc7310721293e5608ab30b022ae23d0c15104a11c4e08e871284d31e84136826904ae354a50dcaf714bd16ae2e185aa934f16dc1264975934e25d45744959949e25641d68a1a98671cf45c1475f8d4e1d7a5fecbfd15a930c679e818b08f63d12617c9db0afa2772541ca83162930b6332876495231d6c1d48a9098571cfc5c34c2981a605ca613c5bd0eed30963928f68984710842304c218c2a1a3a4c3c6730cde261a60fc7510cb530766028f5298371abc3bb4c198d921c122d0c5a11ef5305e7fd8846982b02342f44c138a3e2dda504ca091245304621c8afe8a1b199c35982ae8a0b14342828094909b213477c4c0f8b022902606c74f0e6622c630d88b098172e5400d4c09887a08a2603c01904293016102820d0035300e519839f14fd30061cf896a97ff2b0c511c3a9146524ce499839f075229b24ebc9d714452ff61d48a4097f7297c57c839b155d21ee3a98f8288ef10e45498476856714d43e242af855e1e347bd8a6711120c3437482ad0d210abe157888910da21ec40682b30d212fe63ad8f05101925460fe8950960f10e4583406d80da228a5fbc5c9165125464a889be9737170c5cd4bf384ea07ca3bdc03f03d10ade27d8892855f185437482af056e1dec3484bf181e6164412d46918c2a1a424a0c3d512812fbe7a4884097db28a45f5c1fd13b9225e21c889713ea18ba5bdc43916f52fa62b9857509e217925f3c2ff10bd2f96048851497c713b424a4be18a6a1cca42dc4e30929168642d85a097bf13ec55f4bdd89f62c5a5edc4ed09252f660df868c97ab05cc0bb80af00ed2ce638687ee926328ac4988a2692e30ea41d5897092732ce449c899f16312f4e7708e5b0be23b9a59ccb1116722f3e2be8b1e9743170407985911742096a5e6c57f14512f2e32f865904661b5a511ca2307ae26fa5e4c19502e52f1e17780b106812bde57b8a228be7034c09a45ef8bde3b042f98e568bdf17bc2f68e52978b395475f85f11d892f0e219801a978316443b249d787aa0f6c4eb4a898ea22a225dfc4e90a312ef632f865b177713cc22e4bb9855a1ba254fc39f153d2ede2c682938cf20a4a5d4c1fd07b63d2a5d3c12f08212e8639188a097371aa42024b238afe2c8a5cac7510c3a1cca499c93314452e3e2e080f304512e2e782875a888f16cc29684468f5b163c3d64447845a1d8c2118446971316cc2968043007e08a231dc6ab0c752e0619782d696f7210440fc81f10e52dd621c8b0496cf10e43f74af589c62bd241fc1c1107d2d5e211897e96a710e43b04af7875a257257ac50b09292bce1cf89c295cf07f44f34ae58e2a1c6432c4aa78b762a9a549ca9310e525460fd89508e8b0d243a2829a95c70ce42074ae18ea20e5256fc753023215ca556c3390e092aae7af841495531d3454e4aa78a16181a552c50b0e010cee19d832701292a8e01d807a95431c940f9485d885e217254ec67b03e52a661ef89be952f00ec03a4975875625d24d3c3a9134d2a5657a83a914b12a4e18d854695231cfc56e4a8f8862188a546c28d0b9e0b5a4c7c3a7131d25be1d5896e92ab0eb44aa481789c6205a542c4e309252a0e2be8b228edb1db42a34a818a3e1fc2535c42909d6124a4d3c3a7134d24be2be892e94cf185484a4a6586021c12427c615109d298e3a4866294af1c141978680948f0f4c46c4a218eb6287639f87411521284e3378a2e87933d8c1e4456b838a15aa508c19b07e9255e1d68956941f0ea4505c3ab12ed281e4248a54940b004c10b4413837e104a501c3ab1331280619582d693f714d400d49f98a8e15041b0853e93ef03743d548e5879e23924fac31b10e527be3a8839093ab238c1ec8a1c93a3160459d49cb8b022cd24d8c3ab136127262c08b368f673bb47b087b2938b02f428c49c18b1615c24dec4ef0dad26ee3098667100926e60998414935f0f7448d49a58e9219624d0c1b90821267e2bf8b0c931b14dc399497f808611124b9c1ab0bed205e27787048d6f1adc40b49698b02151a478c8f10279259e3ad873f1489259622e866292c703843f8495f832202524adcba107522b9a473c3d311cd1dee3bd8628929f0f741ea88fc929b22643ad48d7879a0f4c46b49418af62ad249fc57b145124ee199840e927316042bd8b26926f0bec36b49358e82284a499c3a3142524c62c08a3091cb0f4c4724851941a0e8c518456b8b7a21420d7c09b035d06860d0856a914b13744524801814a20021e1c58707850ba6053900c810f0ba4043406385ba018a0b2c3d302c91536334854c8fbf0bcc3ef47e3832e1f8a291c09f0a4522ae26788aa914f0674453487d8b8621f2491c6670f69248604c90d281b3067406c416f807205ba48fc2f71e0d247627a890d85f60252484c4fb0be924162c7860692070f3c15c49018396182247dc1c5107d1df63ba877c91f319e441548f783ba08fa112c377044923d6398839491e709c44ea48f188d604fa112c1d304920892475c4f511bf068c2f248d5807e040a467c3cd07a62402466c3cd07a6240a463c3d3126111de21c84769187))) (q (ReplayFast.packedGroup 6 0x137c83f42c185ea43f2151c1df05820a8a778c6f70a313bb60f582a89db7024404485189da70b041a04ed1833e047a731c35d1e1532f613b840c8fc715a43f147c787f61f1a11ec1dd04e608f265bc4ef18ad0136052804c8c9309cc0f446478c92191a651c06502f106be0af80290be206ba120cca304811916309864499471b4c1464bf1822e04ea08ec11d0ea615ca0a8c5b702a1211e08c85948feb02643fa41d3893a074c3459031108d074e24e8cb6810f074c043444b8846111214ec6c31945002614e90af0012112a131c2631cc609b46a2426384c2098c6b14af595ea20a2362c1bb0c19146e0dd8608835707cc28d81ab0e961c8c2738f430bce2f940ce8cbc8a371d9435187671da61a8c36287010d861c2443485e10a362fc42bc8b1b16862ca4585851f0872184c2a08855061e189c316866b03e2262c554833914fe2b0c0f9839b0e4a3d4c5194ebf87ae0f6446446c58d461c043628ed1033a3afc35187671da53b467688ec49da717ec2024ed183e61d943918591197a1102762c5930b1a178275fc8690bcd06ae2fe876482cb06ac0b24e858d1a0ce411a8e81825a0a2a73fc4fb0bf1395e28f857d0a85394e3568f0c9c671c9439786589c6308d41454e178e9a076a709c76502621e7e3cf81f29c0f35443458d649c07027c84d4e01846a197c39783909bfb08245744de98d561012666c0170a72063c666824c9bcf2e2c4204de5837e03cc3d54ddb88fa17541264dd985aa375e05880749ba31dd43804dcf8cc6075c10f47738ee63cb26e5d14f1241370e23f821e9b4f08d433e4da58cc619f26c7c1cb0b2935d67828922821b198c34040c5818a0432256c4ad0166138c28b4cf9838a182267bd1c5009d12e625c89f0900b184c402414b82c2052a67ac66f169933ce19682d699db075c531455d8e6e1572623c66305ca0e1439942e585fa217a0b1c3d102c50b6e3b0894c855b311c00d425d85ce0b8c16d8e80840306140be8d1683ab028c16d81d500460ab412e831305ca0802675c52b19d31d4c08c857497e31cdc3b48bf0815b1dd41694031806202b23b7c03b0edd1a4e2958692901f203c2dc8583008208b2673c4f519b11f9e30c87e699cb17041144ce38d86177252fc72314bd338617e823a99bf13942314cdd846a0a1a66dc67b0ec9112636b84490db1089e26f81d30832089a66cc3010dad335e0f582a099ab0ac416d831299a7163c09f4ccf869a0f12666c19d02a5332e1c4840c999302dc20a410782fe417c0834cc786e236925e2ce6d0d163a322f7c5ef17890bde0f282f70475330e10981e919830d3c01f821a8beb138426a85f48c8b19a43224cbf8d560b4265ec485031d32ee08c813c997331fc61e887a996f133c27f4cb58d92196a659caa11ea532c6621801b01ce086a63fc61b08b2197a36ac34f18fe1b52657c66f195b3e043859094995707c42a74ca98e621c942b942bb8e720aea653c0f9042132961f6840e9947186432d4ca1871e049c2064817902e1b1410f4c9f83720fbc2064a75891a0932348c615061e0c5c348862890df1da44374a71808631a23d9c4d909a6138476d41918322054a1f9c0ab07e508fe5388a7514e61ecc53b41e783ce08fa0a6c0b90346053264ec2f7012924de34a8936993738c46f285651c6532660a4914a98fb0d2c1e783c498c3102c1454bf18b661dda57ac37306e2380a4a7c72f0e420e52348c69103e20a3c16848d78d560ccc381449580ea0b5a0c5c4950d522bd40c548b59ef2085a400c94f11ad018e1bb80628b8f171c63047e78d4631f2193c677064d16ae03885aa8f1717045f8476b8b661e2a262c74d0ed5129616084a4898713143ba84c28f130dc445a42278c821e2411341098fce1e6c855400190023d3408480090002472264bc3310642025264ac2091ea5324e05f84149923047c1a9821a991f163c4614c8d87a61e3258ac58f1201272e4e58b149917023c04886d68237046c2ba8c550ae5311e61e8c469913044c1ca4327864e1b2c38345f38ea208d45de40ad815a01da0b8c5f302e1321e098828a990b068c1fa451589c61452641c7510cbd320636186cb0551312e0c8815895f30d5c0ac4aaf955e2be2619c5150e0d2f8629a843294731d4c5f048c1918230ca50bc2d505ae0c8c1544a0b94160eb46254a0b941628524c7c98f147125be4b78a1698ff077443d42bb869e1f120b1c29505750556559857d1569051e0b18155028d31f6361825e931b1d3c4c64c7b8ed230f44224c7989ce179a152c2ef05492116299884498eb1ddc8a3817498e70bbc17a825e98e30bbc1504be581122f92425c08f22a505567e3884b05620552636c1df054d31ae0cd815898d3108c00d4c6787a20f3c4df4c6581260a82631c33305ad318626c856298bf11542194c5d885e124262dc731043530560448c148dab046443d86d518b30bf411e4c5786021b6a62ac4f108bd20d62b28834955f0f8c5574c53869e21124b5c3ad074625aa2a8cf130aa21c1a0a8c15104b131465388a770b0229f261fc709187e1c0a627c751187a1cca626cc430f49312e1d4895292e3108462141a1834204d24abc97112ae2862624c08b01120fd2623c7531319311612986c7054103ae075801a98870d441a9801a987b0d5461e4c41822604da61fc4e90a2930f61ab801a9437) (q (ReplayFast.packedGroup 6 0x1c2605f851888e311c40128cf6898f028404c8dae816316ec2858709098e02c4260455988722a4c41045578aae15647084ccd8e4a1cbc32d44c1898e44cc260456f8a4a05242b745db89f61baa08ec5db023929961fa82f314c932fe18083f494db29b41d2897690370524290881b199d31767918c5d0ae9324e02183fc93d3080c105801a92df02644f4479d8a561e72030c09b00c125564b783a912a931fe285870886f3174c553436386f20d8a63dc7250e3a1cac3988eec91cf0f3c47340d581aa3b425ccc72f0e4a1cac39881eb1f662e6432d48e1879e0f4c470402b8056094206bc0d702ad318e1e7878c953f2a7c5154c5381d203dc00d459f8b82167a622c4811999309604e8cd48c8b1cf43224c178396334a1f9c4d507e5205e35188168c8302fc3204c1589a211c22ecc5eb0bb13026356886e978f0b0c5e34649806a19223f1c4f10fc52f0e2df8c08828f3f940a34bad8b62376a5cac333197d2dc62c38cea926f13bc49b478984921e22460c75711812c563558c6282db05b478c484d8d46338a407c52b101d06660cc8fba89731d9c38f87270da2197c27987691eaa336400340bd817a2132059c0b309712c1e3518c44942f1aac50b4aab8e9225924a8c35912a121163b4884494bb0d545ca4a5b884210ac114460589ca1812486c21f04a613cc48649f1815e27c24fac2110436010c39289710ae122ae01f8f74878f136424e85f11156305c1e349b58b76183a1f3c2eb07cd23d639188f49033184c334857d10310b6e21c858105b526ce07c86b492d319a47c04933837e18f240cc81910cd0afe06582be83df08dc0f747af8c22189a34cc5bd0f5e1a62453c58f0c7d16860a485a0912316f467c484d89d2019a3fec34d0ff920664fa862690171d247b447ed8b722c523b9cb9d0292251a3b8c93317f51ace5d68bb50d662eca320c4e91de10f9e26f864107cd1cd654d8cb082a3177c0a8471587be016c78082be8e07091438182690fda1b0c7d946ef8c32187415446ed84a6087c17d86d88d6f16fc11646058c0a0e5a34dc34b079e0d8a323c2850c6f0bf412145a7984a3d4a2b7c46d109a1a3a2a4c0310269127e1f08cce88e70d3444844699ef2153c07a81e8879715fc5fc4263967615fc594415384c6353a05bc4f50346127c5558451016e1c6438a871d0e6a1dc42278153093e0c040ba84f508d20f2c45384790c6e10540d18337192e1a0c48f856f190511a622881a3060213d460a85a708f2105419b8c970d06247c7ad801917790f2e6498772816f0c040d180b707ed0f1621c8b0a833b19bc5a740fd960e2c5a05bc44f0346054c0ba849f02f2033c877814107c213d435880d901fa166c37787770ea206743998347070a0d3c5558415060a0cdc05b8c97078a131434143c5842620c41e283cb04c6261c4d943cb9a9e26d21e2c3cb0dd2222440a83c48797084c1318987131103f60d1815302ea127c0bc80cf18d6113c87784f50ea603f4555845108d221141c28c7f01de31ea07ec15302ea05e487786ed0cca1d4c0d1815302ea127c0bc80cf18d6174c2d380d9089e43bc06e814107c213d4358845119ce11a4325864718a60d1c1c383550aea15e407e80ef1ed604c400d8433086a11cc1478f5b192e030427c85490796202c40c45498a92296c5b886b718f9152652e8ba516e625a434d8c7c88e711cc22043c5878a31f41e889be81fb03f42a48bc28ddf13d4228878718ad127e1808c84833b22c423480330dde1bc4060400189a200020a9c5b70b7a23aa015c15302ae067412640299b12127c6c3401f803e00a40158d469e530dfc22e48bd917a25ea265c6791061126626585b50932130a6d4cda91c4a0ad47114f2787c62b0a026c04d09a2471a78fcdd31dc23b3c2918d9a81a303444fd4cbd997a0e3a78ec1c71f093c6e11883ed15ed302e1a782bb18153c660578039807201d278bc591169d167e5a485b9167616cc2df891b16162cc42c38b290b9214941e9859e9e2719cc4c545738e9e08d47c18af702321cc4395871d0e5e15cc2ba8c4909e2068c22c8095189e0bcc0298f0b0509098e12b82629a9f098c12a82491a9d3c3e2eb81509e1b006415082a705f60d1277ec4bb083d003e00a800f04291b9e27d86e699831aa477e4b818d56082c5c047878ece1e1a363c6ab06661c22237c6c708dd2e3621f889c953733042a749a3869e03d413247df8e1a1fc22ecc73f0e7a1d0439d8b8d16ee2a6c5c98f0d149204642c583ab134608d477d8adf0aea21ec1c785d908b230f40298f0b027a1f7c1424f0d8e761cfc5bb874115361cf45c98f098232162c61a8235046e153c784853508b215d2784cf091e1700fc01a813a9e13006c07388b4986b0d3c43d4c298d5a0b5a5c3c34f0a9e3de42078391007e1fa23eec5b90c1d1f6e27687da8fa317245c346b58b0e1ad23e7d0d107e91f2e35887ca8f4f30a409a477f8e4a1e922cdc1a30bcd11ce2428502829f1ab461a406786021f72002c4d3013e127c2cd814f0fa21f3c03387a708e6001402f45a58b361dfa2a6c54d0b4a2d2a783c6d10db213bc1294f0584fe19fa566c57f0b022b32769c517106a3cd2177c2ef1da53be666188f2810302f437984e9010120d628b85bb0a310b0605f82c08caf137441a42598932124c2da82588ca3194432b87329deb) (ReplayFast.packedGroup 6 0x2d4c4a644c1986202bc260807300263d12523c3cf148d2c9619588bb182909ce139880c95031ab403882d494eb32ac5334a71846a30d252dca7b0cde29f243acabf0cde2b02139c27310e928965ee8b10943b0ea4512483784120cac10888370519285e1e883cd13990e6e1cd8a7e942b1cdc3c3495f9ed62ca235bc3a3158518d629d8a750035141e3548f3688ff10f435b433583be3d6a191c5650c6903ae07d80ea82ef01c43598323066a170c3d5817712be141c0a7847f08fa285c00a8c4a93c308dc60f485190a22b04530839f01e22852428c9e101e221424f0c35907522fea014c0291a0d25c6352890d8b761a72469cb8b0c5d22ee09784149017098412a8e608f47358439ac2491a99169625185a48dbf10d43b546b380e230a2004c56500111a3e07f8c5b19c919ae1ec8a808c7f1a0c2cfc80b0cfd1386355869c8923184c333862681671e8c1088353180a02cc2c8858f0f461cc47bc86df1786138433284910c7e33d42cf463f81663de419c868d15c606e4099828b04660fda270c4e10b3f3c5c05944e18166161c7bc8a1d09c11526792825e89c308441068c150f461cc45e18549016615e427042f5866e0bd2270c68f1f011246332854d09c20ce43468133051502d605a87a30e6203e41088491094a08a2248c0b5016603e43d187310e4a1cbc39586df04221cdc3ba85bf0b66085400984910b3d15d64c4866b1681124650d849109de024c150825e894b010c2ce40b58166161c3d183530e621b7c07c8211041e006c5e180b514b610a42e084a50eea1cbc7bc821101aa143420a81c703722a5c4868703015914360ae8ffd0269129607c87a306a61b7c108820f003602d452d8429182a02cc20784a50b3d11263598eca84d739c412a8d6c816b03e410887a30e561cbc059826b016a0b2c3ea825f0e6e167c3bb40b58e6e1e8c398872b0e4a1cbc45080f90422305405a826b1ef207b447b83530dbe083c20a81c7037e41d4134840f0e62006c5e18a970e5e1124353821f04be12243e6444991ae07c438180ad1b5e10d411e88bb131109ae135833105eb071c20a426b84d603e47bc8211182a1cdc3d187310e561c9439788a1016602d41078587208e0bd406a850d02690bd639b81ed11ee1c9449d84490da213bc252840e84d70c84180840e83db1cbc392872b0e62197c5f38e32816b1a0c340863d1276071c39a8c46816703e410887a30e62091c021897104b616fc3ba863f06a61d8c0ab8c8f0e4a22847bc86df0e6e29c4059826b016a07b460a88d283db010c21a81f10e5e1c9439587310b3a286c0f6840f04fe23cc49e865f07a615347a541ed868e0f8459a81ed13c102d61088f790e621c941a98775008625c41358a71086a1cbc39588d3182a286c15382f5164a02d4093c2751b4902d632c854d0c6e2f940ae8415024e15d405a4be598c204fa592c1f1081e09fc32c854d1e961a3e1e883d311910bd6397872505ea09fc479865f0da10bd617a8fbd081d14360dc83f6816b02d42bf8b2313ba2c842868b2485eb024c17a868e9437087c12982fb19ad234e11e843503e222ee7a583d311760e94476470385f231ea135c04304d6085431e893b0e0606e4619426b86721a3457181c7187e09ac09d8ed10ae2286c2278aac816708441a98a71008625c439787250e561cc47bc80b311a6144c5f2868d15c630ce1cb89f581260fda469c7751ef2234c3468ae3155a06e44c3c30107ed234e60a8725042207c41a9804312e21dd421a872f0e623de446986650a9a38cc32f891f04e2041c129840f0276339c4fa8ed091a730cc46983d11e9502ce02181f101660852381c9870c7902ce21a8989123202cc3818c32930f27c44c347038cca1b1c11e40b381661c0a619c3d31e95261e19986ab0d8e18ec1698c810d011c0e2898f97066618f449d86ab05a602f43818c470d011cd636480668a9303e47bc85c11ede2f540df817901a6152236fc3510f45143e283850e8a7b170412544e18486022c04982ff05e230ca19fc775220a0cfa26dc6df0dca3aca1b6c5b10b7214f2139c36d02c508f64c38b4b0ce2262211dccd313c9085e26a84e109b63b62083c1dd006a09cc11d8057011608f410b81070e6a09cc45ac15d20ea105239ac03500ae31246c34217806a0774139821688131cd410b410784e600d40ee823b024622d2053c0c9014e102408348858ea615d444287290e620ab26d7cef704510ab651c82ac9b131cfc5fc4d878ea2353e1a7839287971cfc1e54d479c1238343458e0a9a2b1da4399853b8a7614e400d4ac9885e0aea4c7c98f1591266e2be85811335134626884d5099e3b5267cc261203133de30781970c0d33ae3a688a0818301540e480c092eb25d46cf487f90fe05f40c28dec90ff21fc6f14201840234a40bf8d1499c7338c6f8817d1bd5338e0c2817f1c41305610482108c6b305431a859899ab066c23247838dfe02fc27e84e91da51a3e2078415038e019a2d7c49d0d1d117e370845f0f06088c3ba85ae99a716044f040b5816a38ea667c183031a37ba11dc057011608ea549c95112bb25740fc81fb137d212e1c48636904329142be8a408dc3187c2468220816b38747588ea7016a3a721cccee30dc23ab204ec027013a0ac41cc4193833e064c208884a8733031c0b0839881af035c2da8c451885))))) (q (q (q (ReplayFast.packedGroup 6 0x404076433b86763c4a12dc5bf0c06096c116843d18a5180e2df852f1dee314c21f824a8be71874396861b18a6096a2dbc7750c061c02275c6a91549110e4078442867733d419d84ea8887110c3ce456d8e5a15b4641433b846a1d44332811910f632e457b833b199a014c36582890aa600fc09a433b8cca0ce47188cdd006a08d43a883570676327c02a88b107da32d404a453587b225ca200c52d080113ae11a875119ea19941ab833b09d60fbc1f683391c6201540298095116232d2275c4eb17fd0cee11a87510cca0e44700838f199a13cc08a86cb012a0cec02a8e3089d708d43a883570cca1ce41a784ad072213ac1ca4531819e055a290c1c900cd03b6076801a89170cdc20644878ea208d41ab8739095a302a1abc357191109362ea824d175a23ec243848b1509100639b876917121002275c19f11621f3c641837f0be50d8e28f80e106c6150a256c20d1345127e1a78f7907ca3d4a23cc96b14d911ce28586b3029e2d5c43e43e78a6a30320e6c1cd07930cdc20a4327944a2bea18cc91707ba28b211dc021169d038e1a980e2804329fc1cf8a33063229fc1d2823b02d20084059891b186e0f4c3a0832687470ce435f87070d520e5a193c98b16762b8c34681a7032a0fdc4b48893168613e41934319804208ec53f83a5104a262a0e2c6a918fd06c62c1879c8343142c4da4169804208ec53f83a517b2262a071c5bd038217440d88cc10ede00c40d0860a807b1aa43304021969e300c01080b314fe11e401080b314fe00f4071802102d2207c07c8579038a0e8c47e83191571071639b85b91186092c39187290e6214c41d183a504ca25b410287c682d329fc3a0803d0eb622641d18c7a807b008453f803d074602cc43a403d94fe008407f85c101c607142bc825b0a7a00f46258729097e1a72071c16901c50eee01e8071189505a601083cd01662b0a010cb4f0042300a09bc32b1f15038e1e78a3280432d3c071813700420eec2bc8b1b186e15f42d8823b02d22ca211dc6b714fd04de09b819c82d3174c4804137969e00842db83cd07a20f242bc8137033206fc078821102f205cc0b483e70476276a1f3c0f11bfa328c82341378af2055409b8a4e87930f445a68b1b13ce19bc6048b0a826f070407885d30b521744256860c80432d3c07183c9026e00841dd8a7f166230dc48d81491ef62ebc24f8822879304dc0cec3d3123504de0718b4f026e00840ce83bb94fe07163a08f80826f00840ce8137169d06762bc81bf01e22ba43ff813e8333071434c8890826f29fc3a083a50eb622641e88137129625ec5a981bf01e21eac4bc413787a204dc58789df0ec20cac10486b3182104de58d829116a614847b6847301ba185460a821b13c6276439586a50cc10086010836717ca04dc53f83a3156e1ff447e413794fa2cbc3fe89188213323444c4021804204242bc8851026e293c62883a3186504261b383f1004208f434183c90e723b1c2c581090c9229f46198ac08213331450b83e71ca60f345ee40218042038e0ce8b4c804300842bc8851186e031e2de81c102e6066409c402187920d9c1f8802109d63b1a010c24502b60f241b383f106b219f4318886110a23774108821b04ea0a0413f8e8717e235fc75582dd0f92008405181091c6a0eec06380e290c30f24275c4eb0b162d3c324ca7f07461d0455988af157113ae6fe8a1687cf0f3455943c987ce0f245a78155075a22044b043c987ce1a0c11e864906ce0fc41e48ec7127203c409b43c981e20f221f3c4eb07ce21841b383f114423b1a1f3c3e70cca1924510ca7f11022d3a488cc3f122122061d181548c932f94324486187ce15e45f2864909d713ac52d46498f1a22645108b4e8bbb110421945a38b76215a236c6cd0d9e02521f3c36707e211b40788ae90f4a0d4c1f389390b2a29fc5e48b4f05020e8c43a8ec687cf1e941a98ae9041a37f407882450b7a07046218173082e06640ac81350122322c3248281199a15342318e191d963a2c75d837707cd0d9e1b38f2714c104de2de81c10ba205cc8728199026d0f262ca85bd038217440b990e5079111b607883f115d21e941a9846d127216545e4828114fe3c9c76384eb969e11e61d1887488db1e941a98ae9040a08346fe80f10b7a070461c8cb102e606643e48135011e024401887d30d4a120c23c834487c71b3443084eb0bb90d9e1f18a7e869b0d3414a836683d707ac15343c9833204d21b3c46d0a4a05241e485a2816b0cdc1928094816703e405980b486330b641b38c8d111203e43b18ab719322ad44d988810d721dd455884350dce0c6423688050d62119c55e85dd157532ae07c8f788f5f1ebc3994c81863e0cb404a4c7b991a23f2625c5c10ec6096c2988c38910f159c11040298052221c24e84a31a1100f62e0876304b6092c298852f088600f461c4bc9827e04ec0da811e8f4f0a043d3498383362f2206cc5c1114e03cc2c781c10c1203640b946738ce619a44c14c3f923215f44894a9987ba2a62619c3a1131130a61ea8a2a983f3afc47e83df13992fee56083d514612f9e0eb866294d729ac0ec4be5879a0f4c47e481988722062504c6130e86282240fc3a3157d19be3378439103e25325eecab11582293c43a82db1571287650e8ab097171ce41a78f2885b710e416d881f8e161c3440f8626929b) (q (ReplayFast.packedGroup 6 0x2c941d980731012201c8648fab200a009c7a9854f04220d44153812f024a2e9c4f3863719aa264c21d84631236016c0304027876a1fec4038fab20021f8417a8b2500e623e412283f906b209fc13a8415081e04bc0948f5704363de40cd8353132610ec602846313a6275420b8027094636146c68ef51aad009e013809f10220c2c40490c900be058469c83f31a61035e1fc8041088a108c00c844111f21b4412283590b260bd459283b300e6201c40883b51f560c2c3ec87fb03663d4c2a782110c8e035c42f8f0d025e049413c89b3087627244f0891b0be2057c69b41b380820bd45928073088a108c220849b11f2308c3ae824507f21ce413f8275082a103c0a381b9025e04a419a83fb08ca272421d84d1013e275427f88bf1236058469c407f814206ca024c3b3100e0c0c802879b203201244b7807f1b56368c1128dac93c308041d988071f5626cc21d809b0365191e323840e93bf051c20740438f360c0c1d940418082010c10849d59a1e309468849d39aee34d46b4809d1a25273e14087e58b4e04c410841d185ea3b6c0e8827f0a9e08443de8ba683a33b6c20a840f025e3de40e84061887626cc00f809b00c2017c0af8da91a7234cc3f28d2a887733ec681843b19f927266cc8d910d1635a24e2cd971ada1a2c6d049b39a2e34f421d8d288dc73bac754868b1db90f2681a83c900e503b621e80ec87330e647748eb10dc63b823e8c7d11749268e3978432933f2dec585499b9f1613142c985a702ba236225ac4b7096a10124cac709138a10523e8c7d11739264e0498b9690bf1ffc5d3840f043608443928f0503e51ffe0d189f50b35139609687fe83a327d428c40819db6074408f81350102271404984e510be198a3e1c41508221ef417987c28ab3199c309855892f3272458b406b81e601aa4b9c7c51162313a4b8c73d0e7e2b6a4a4c7df1f01244639f857f1f01130624e84a31b99060e27d86e71cfe242437585f505c2060c7f441a18d52068207dc46501f50de62df89b2837b06f465141a18b1616ec0d0850b06f2130455343d1929216041e683d0914f1d5c48848438846269a035c1c10b7a05e403587ab114e163c421853c87a30f444e940ed81da086a4b6c7690b621382339c87d18d2053a178c2f1048503b639880ec81c73df407142db8b020b6a2bac6730ae925ae38e8b98906b0ccc41a4001814200024b4c76712e1258e30e89e08a0f142c2834961804633e2493c5b5188903561c380d491a314bc5e1474f8e9e3c22465c7531971074e26781d283131ce460540058312001241ac27f1df110ae462842b02d202cc010834f046a1a1c2a78f791efa21ec0f880dd119620d440688730636395c46347dd8fba16042bf892691970f4c1e888ca906b0f441e988d082d310ac3ab8835183e3df40b44949879a0f444e748ff879a0f4c47f492f992a3054104832b01863ecc3818285025a103218fc233063e0a12215c42b106b1a1c01046cb8d5a01a4679465f88661c8c32f448795021acc18f82a88857121c33b802108563a147bc46c58cee1b2a243c359048a2314243802106de1d441a7823510f60e5421583f90a9e3de40598c6d024a1b147c5827f120a153c0f8892e8d8b30ac5b08f80885710ac010451b8d8a20d428d492f918a1a865338a82890f00841a7823510f610ac2a780b303e2245c657442b869e1d4411a8391072a067c21586a12292048c142442b869e1d4411a8391072a067c3e78357095a121c60288b1085632fc3314929918a2d246c48b28922f2ca42be8b1a920f03e462d8c8e897f12fc2e840ed86a203b45c68c42920b3a9c1ff8e9c802b310c00a44db88f62f2a1ccc4db0731240607985c102e523f61e683cf143d22365b78ad5111a27b200accb1002a30723dfc2c90f7d23660e58823117323c40cf813c8fc308343f040e181c2395a45bc1cb027d22be4ea83dd07aa241a066c13f019a04f23fecf6d1cae2dda3e4c7fd0b022f3a24ac06b17010046008820309291e4e35587c9172907b638e81ec8483090414543d7915e22e41eb88b68da70ce4146828b0da60bf4207419b99aa066c07dc793043503ae07d820d040a03aa46bc0a90a0103ee7a9821101f6310a075cc4301d6086a464c7c905a11d8e1288762918b0cec010455f8d5a157a35ac5870a5616fc23f8c530d69230e54c88c907b62362457c3df07b225221b1c3dd06c522462d8802a910316c434e40e38e721e940788ae90e56038a365cae307e21a3441281b907ee024c36583a280431d5c0104875881e10440dc8f5e90c70cb402a828c823714dc08d47818eea072c3c0448f8822123c30447c381120d0230bc3ab14a5180e4cd860282c71f0c5df40cb82c6032c42a456f8c2e15ba430cc53191d21462dc84f5120906ee0dd81348a131444284854a903f23141ec897682030fbc08041b787de06da407c0e518811ff64cf8b688fcf2b3456c857d159d1f76497892882371d4c08d47c9952e0b4a3e3c8d70d8e02f449d41cf811a02440e7479d90c636ba3b7c3dd12c51d867ae8c3a8e830ea452146698b621dda19dc33b0cd22d0a389c121071d054629981508d6f163c0e587dc8a5b2c8c59a41b7836e1042128c52d0b6600ac06782508d331f9c361829d11ae247a2efc5330bbe1c4a324c1290729180e4c9857f1329040608a838e81db) (ReplayFast.packedGroup 6 0xa1a0eac185042203d42a7812d1992015c1228131024623143ab83f906b209dc1958325054a134449c882309c60fda0c2c8c50eae0fe41ac803502ba041c7c589390b2a3a74758824f116a08240c28015002e0754763837118da24120eace9d1eae3b4448283771c39061608383f906b20dbc7bc890502463d5c1c740a3850222d2043c0270146153c010406387f2072c0978167024224e471d8e1d1b3639a40c28261010e3ac40ea80631d4e0bdc74e408788163e7c76380871d390bbe7c5840d0b2a22e2151c9390b2a366c72d8e691d3a22e44b08ec70f2a40143c441e189fe009a0e6c3f31a89047e0ce8f8081f70dbc7ab83891d3a095448240d39172064c20640a3804e23143ab83f906b213fc06981b9038e072c49c859501060914215820d040a082403984b50f360c0c1d7836f002a005c08f8e1d06ee0dcc74e86371d8d020e0e585951272366c0dc83f906b2073475882670106003c051811f1e1638740f488b3098d028e1fc835906de2a6c66188b31209020e75880a304ce06e41fc83590556020c07d8e9d05ba0c4c3fd9039076a40441d78de106ee048470e40fb9f420bdc07d40838146099c1fc835906de3de41d78121076a0c1c70e87fb20de020c18941cd8396165449c81c70372102c17780fb9d8e3a9c07d83be81a7009c27f88c506b207842158205039a04f415189171b36034c72d42a38516212c20640d3848a0fe48228271064a374c151810b120a38ec1b780d2839b07841048205041a009c2158245118a13fc08881f10eae0fe439c83590b2a17ac7c58823208a03547ab8365024a07342208453089624342dd84b70c16339c3aa836f075e066c1da83030fb21e6c25e816119c507363ab85951f160c940e6842b048a00843ab8595104603540928579118a13fc08883f906b20dbc1f786d107fe1134357869d0b62146a1ffc3ff075d11362618cb108f602521ffc3030f360ed43ec85eb0bfa2b5c3718ccf0979078601388c509fe044439c8559027a04fc066803f07fe3e2c41188d905e60e342268215068200640f080bf06da42b2226cf8b118a13fc08881f10b460b2c34e85b1122e146a1ffc559027e00fc066813d004e13fc462875707f20d6449c8d9b089a22cc0f48ea71d3a09541ff836f06e23b44763444d804e231427f87571272366c09e83f906b2081c226840d1d6222e4133836f19960fb41548904889b0aac01388c509fe1d5c49c8d9b208a374c226844109361fd22ccced115d9113649c8dd31b3611347678797219216644908ee10936144a2acc02703e215e4494451b918a060227fc7570cfa10ac34144e39326068c28d44d19c3a131e74e8377120912f64e2896f00fe36d225acd9b12de374a232cb4b16322d042ac8b08889b24e42ca8dd3095e366a013c027169d10ee1088033025a0fee664805684d70dfc00d4193827a064c478408184d61132013c027061602040f987251ea620c441588f707f610ea226c9c504ae035a21dc6d102c2262c6d082571ac909ae136825504d63a843458e9487f71b440b0898b04da0954750430b916a1f92040c027010219fa112c26104aa38fc6db8e5f1cba388c0af85228103020410885a70a9e2e9c185822487e7016c6968d511a0622a469e430b93263362112c0810422169c7a98027174e1c0c4cd8f530e4a1ce439787310e56311c0eb854f05ca33543ff81d913160894137cb3117ee2cea112c80b0e6a035a0c0cb1b1616225c598408186161d247b481f10cca009c39c899b044a0c140c089a108222e9c10d8f7901f61cc4395872f06a623cc040826f0d620fcc44486e9169909be82287490cc6075c64987e3098607642e2877705961aba0c0c22506161d247b48665004e102c17980d506ca04940c0864d19161aea0c0c40b01aa039c07a88b10302023419881e9042a006455541818816035407380f5116207c44c5836505e6411418287490e720d041038181012a0fbc7d0866303ae002c794418181aa03d407387490c620fe439c83590122133400d88b1082e115c53183f7043a0dbc1d88807060640043cd844d0302114c1f987eb04de12bc26391791b8d0ef61de880c87e721b440640d58436035409a422586161d247b480270e721054207812f04363de4398872b0e5e1c0c7d0899319b2311c0eb83f3044a262a1f9c0d71316093c023c0471afa1a2c6b340ad8882215c25e80ac866b3e842ce80131326019c555430b804e19fa02dcd031aba027c02d422584ce09540e8ce6b106639da0d9cf77069e1d3432441ad9ad636743458d9280b7346c6968d590cae3582013c02703e61c947a9821b09ca016a0b0c8bf1699035e7038d5a80eb35941768d5480c30a2c31b840e80b7009c41b81f30e4a3d4c106821b07920814418876511f209144cd812f024a2e9c20a8637064a016c76d83f680b70fe41ac83b306061e6c02d84af00a202940508db080b7016c20a405f8cce2c0a02dc3f906b20ecc1da87d9100e3eac36887bd033605ec21d89b301362d340d688bf02be34e2013c9cf004e013e47c8cdf13361f840e88513132a3da427187230e3e1c8400a84b50865009e013824507f20d643f082f507660c0c3cd84af009e0144011805b00ea24bc039405b814a189413f8db8804f199401385a71ed207c43368a66804f035c47c86d1048a0fe41ac87e105ea))) (q (ReplayFast.packedGroup 6 0x25d4171809b06ee043a004c0270012028c00ec211006604b434683fa8013009c00483390cee00742a78f5306a2191a00ec00903e2009c33d8825127224a45a74009803a153c004823a803b002400e8f8b082a16540dc802900773de417b4029801200747c585951272000c013840f082a071c39c803f018a077417e8c590552193410a863b0d560b4c77e8792803b002400e8f7904360d4c0438823082216540dc82f6803b009c41a83330012199400e80290242012a014c19b082100760138333007e07841b280e701ba0ca42e588350dfe1bd418281f100121ce400e812502421044069838d0052075c0058b8b06fe13c4455802d0c1a3cfc49c8b490b2e06b412a803a8053009c199801d024a04840698411071a00fc0f080e701ba0ca42e58835208a1bfc37a830503e2002436e83f90e7201d42f590ad0c1a141c79085b1005a2f8c023836d082e016c12a802916122c1457d8afd0afa06b202dc07d00b6035c1528d5e80fb01f403f817d1c8e390c7288e4903a6390203fce291c4e38bc71281d31c5501d619988350dea1ce449c8003008e1cb40864047807e107200ec027066600fc0f080dd0652172c41a90450dfe1bd437d830503e2002433286dd07f2012c09e801d0b2a075c2f5850700161a7401685b1008e09540148b0513b2243c57f8295029234ba023c87f008e016e0128e471c8639446d68e491c82106c04c81d28097072c205812f12720e3c04e8a7d138623b453b8a7307be244200ec027066600fc0f083290b9620d482286fb001204f42ca8507003a012c3b488808097301c24b402d930a252c4be897b1312032c72b401d804e002409e85950a0e17ac20886ff0dea1bec36e83f900161a742fd85b109ee3d7c1f7802d02f6262c12a801c805b21fc0168025008f035c0148b04805b391470f8ded1c9a390c6d68e490b4a391a012c0a100fe1f6481c84af009600946df401d803a00a40168cff1a8634fc10b809f0a0100b600e8201005a0ddc6908d231a4a136446b402d805a23bc1be82170f66057c71e403b9abe3a3c7258e971d260f1c74d402d8402007401d802d1a2e34a469f809f20c500ee1008cff19fa33ec68580a920c500b604d8fee803b0b8c1758d6e8013199401383f90e72266c33a80090a9e3d4c10885a70e621cac392835306a203d40978ba7024a079c00d863d082a1c0c66a8305067a1bd437f80731692003c4c587ff003a1104211892704de202c01680d6803b0074016c255049234641bb8272803b08940e6400f9326118a004cb49004e19d439c800f0af23ddc7b480570e3e1c9410d803f0012105420781c70242007410a81e1116640d400c8461131600b4379844f00ce13bc01d824f0986095468e802906ee29ba01dc4c300ea39e47398e751bea39dc24e855b15f900b633a803b008e00b438286a9049e09546b88d771ae635f468284a30f71011e1278255008d00ee36e803b005a1c14354887717b6133402d807584ce355c6818d611aba356468d8d5105620c8a02dce791ce6354c6dd8df51cd639f405285ed094609740c68500805b00b420f403b81ae099c0e8402d89562a1200ec40f0af23da420a81c703721c7c7bb8739003900262bc8f690e4a086c01f8f7700ae07c433a8665060a0ccc37a86ff03264114205821503c222cc09088750032059c230827300120dc41bb898b04aa347a004c4cd007600b4276818715ea002403a805a801300241b98cc71bc620bc6fc8dfb01320bb445240099cda3a34173800880772f141b9882f0d1637ca007c1f1004e003c7bb8f6900ae1c9410d803b01a6048405680c59316031412782551af103166af82671cf502b63328305081609cc04ec09d06ee0dc470a409d8f6e3a1a01dcf7700061ce431e893b0372071c00ec9f50d560ccc3e6806705a6232477e863a801f009c33a899b0eae0fe41ac875d015a003c0c2805703c6086c2ce8c6d0e62004c01d8461003a105420781b9025206443ff83f71326096418081d904de0274062824f131502766ea8e7d1c5a370404e8e6e818b0e0c6a383770762201c7d582991936031200ec0270cea02b40f1859d0026118401d801d043612941a3872b18da1d740c28057001e07c44cd8665060a1bec37a86ff010e1a7443a8411025206441ff827303aa21bc186829b09da00b45e28373198e378c4178df3029637fa14dc4cd09ee119c14d8b1a861b0ddc1b88e0f1a3e095445e429b95ea061c30a880d077a21ac186863905ce016c00483750536147c59440099b7a37dc74180990011075676281d484e709cc4e143ff87fe2c6c4cf851f08ee2bf21ffc5b509863b14137846715ea08fa0f1c0270eba19d4056818500ae07c4332803f025e0d945d3821503c2105400c81e30df61bfc82283050e72264c24c849300161ccc28e899f04e6276a056c027066618f4103820f0d5624ec0e3812f1962086c398872b0e5e1c0c6f48793015a0b4c25d84b10c760fce3eb8432877f22d421d430b8616273c709430384121f8412283f906b20dbc7bc83af06061e6c25a8073206a411478e8ccb051503ee07d8d9a85ef324409d42a595062eca0f0cc07088907561378af4804f009c5a441859ef20d3c66181250729021e768850c80af23cc7d0840e804f009c04381e1030a3d4c2a7821106a203d40968cc900ae10ac0ea840d0c6e) (q (ReplayFast.packedGroup 6 0x365423a83b3060e20f2013c61f004e075c025c7d71eb60882023c62500a1009e391861f07c210cc00ec467091a09bc11f866d12362c6c40d8b30800b002400087e104fe105413a81b3002a187c104840f11f219941028579025e086c398800f1eb60014220844b0a050016004861f03e210cc2468483030100061df800500121a8c3b383f90e72018c02580f50002153c0408f5319660074069841508221cc4392872f06a2066c2ca833d1f3e1a6450d8cb112d201cc0a98575084622f403a4001800a018c02580e701ea00243518001038e06e43e3846f004d000600280630096039c07a80090d4618f420a8411067a0004013846f07de08ea000c005082a411419e806300960d9407380090e721e1c0d58831133607cc02b85990e42011c37b807d0faa262c051805b000213742698ed68147016c6cf82551d3d011e3518701008e087a031c0090e7200143c386a300c63d4c108872f06a60d4407a8cb10146071c0e581b908de087c1a280a9891a1712051c6a30c7a105437a8c710159018e05187390f0e018c0e381cb0372363c01d803f01ce02a434086a30d8602ec42640a98d460ccc37a802681471a8c0518f530422169c3978351025e105431e86f518e2097a051c99b0e721e1c3518063038e06e4054812f1ed21c8405140bb808e1c12054c7390f0e1a8c10d872f014711bc10f825f008e1f5438240638d461054016863d0dea00fc0738027916602b2002c0270a9e00241fc83591ea608441a880f5000a028c11e806305de3e7c0a982a312d2208c2208dd7117a066c03a40a38d0600160138f530e4a07cc33f80270422169c5d3812f082a0bcc7a9872503e60d443978009000a075c325821f04421a9c1504005804e08442d38ba7025e10541798f5306a2153c670819b024a266c39281f301ea0d4c397873100121d9c39c86630f061b342cd83f70f8605ec15586a70036028c12981d9178e262c137880b0f4602a41248d491a3234ac69d8d01000a352a054cd451a7a340c69681af1ab9028e35389370906376203ec07d0fad0016064815f0009027e010891916121c544f2409b9e0e097a041c2fb0541009e013809b013e08f40414027882a028c09e85ad0136027c00490450faa04fc01f80cd047a009c06981e903c2085400c8621015202ec6398f07015902ee35287810a2624e478f87f91cb5009e3ea803f0d4e081c1908027016302b40828f06804f00fc1b287670e72009c4b9823a8147026c04f8595005a037400489690af208f405184651182047a056c56704bd028e016803f1f161f5430c80a303d2085400c87c301531d445de40a38ece0f9401382bb0475027e004876503e620ac41887250e42086c0978411082a1f0c4c987d50d4e152204dc6830e723ccc04d809f001219fc30c840f038e04bc7bc821b13260cd43e686a7041e232412984831885027e00487d50d0602ec0dc809f025e167a04fcf79043623cc397809f09fa0884676867e813f1a9c12f867f0d9a325a04dc4150c7e1a0c3ea80090ece1ce43ae802d0cfe0d9430c8733004e06143e140278c321a9c1f2842f04a5009633b8646803b1b1c58a816f09c100260138009004a007404cc15d116a13947c58415081e3de40dc8099130e1c1a04cc0bd13ea0e8a012c009004a153c043cf530e4a07cc11d4081838e3d4c1a8804b01ea153c658872503e61cac398873906b2018c2ba81ed08ae21d41728067199901d672c8e391b92042c6c54025804e00240258025104a1a3419c8205025e1d9449c807500c201fe18188c5169d01d619c8e310d89012e10d872503e600b40dc81cb0b2a00ea016c0d5082100960048027007e009409781210eca1f1c016840f0fd20e3c11d402d804e0024012812f0eca072c090803f06b21f1c7ab840b12720fe40f4826909a223144db402586ca039c01f8009004e0fe439c863d082a104419480250eca04f4069802d009624e403a85cd18ae13d430640758eca24e403a8dd1215901d6284893880971d941ac857501f500b61c6838906520cf4025865b0e4e00b2025c6c90a9500b632e896304d500960138415208a104431e8f5701ba07c409280250ef6012c04086b10fae1bc465b8739004e01d44cd83050c7a002400580b10d3a17ec2d8802d00fe23145a08b47164e2464584856f165d020639c8027082a0094004863d08221dec03a804b133615e40f884eb0b6e182c0d185751ebe17540c040758a161bf4447876910b6002a025c027001218f420a8411004a1dec4cd8125208a0c147ab8365007e03740f88739009601d436486f100fa0fa4660869d0bf616c4016818b1ebe0fbc03f88c514fa2d1c593891913ca2c2459783d3069901fe00085c70ac6133c772407d83ae2eec329800b06fd01d632e85b70c1613c410a801908b9012e37e86f7111e19740eb800a804b04940138411082a411419e863d1eae00fc00483f90e7216540f9882b0e3e178c4c58b49009600943eb844f18ae1334000805b84da095c014cd3d1ab2346c6ae91451ac1000601482551d323a4474f8e4f1c0a159400040258e02078410a801908c2009413682571a7a35646ab8d651a06346c6a88d5d0832135431982e702fe380a012c6a901022f6c43b84cd0052095474c8e9f1c9e17c466780248097135c37b8081008f12ac28a40299ac635b46a08d0d1a4e) (ReplayFast.packedGroup 6 0x5844f388ad10a60abc04040a9851a0bc414440a391f208ea040cb7301fa151a025c04b00af02bc3b382111ea603d439887250e5e028a025c04b047602047b58293016602842208019002e187c00780a9017607c411d8cdb052600040ab85e1183e0fc405e80571c6e1dcc3338b42817b22b41dc87b5168502a611d85a70103012c11d858d0142110400087390032187c04088f9001e02a405dc48d0a7210ca054c579183e0b641b48b4d167609bc4848b0a8103187c00c808101521e1a059c00106cd02c64938cb0815f083410280290106187c65840838d4a140c041821e815b15a453540a38e7200a43528a1a814303e410d8725114208ea04fc66f11fd026e3b486688133111c12840878c26425203ecc431e1a01f2040c6a3160e087a007c46318ca003a03fc62f0f6a10e45ad407d8e5e018c6214075924e006a02bc0570fa101ce150809a80cf123444840638906140a030c61f0441016e3da8baa80af013c3338b930b922e0a027c667173d011e34b843280030004027854f09ca3de2000c04f1efa0002005cb2b1622225c58040018016072c023800b0002162c65d40478002002c2c4823a8087160c0d884210885002e0008f6b009e011c395821b0ed20004005805700860ccc31e893b00123f940b680af07de0fb4340805b012a116c7c4404380ae1cac7a9821b007e0182005c0470086013c023872b04363d4c01f86870792277c3b487270ece09c4005827f1eaa0444641854c80af1cac10d8f53007e08241e48339028e2b8a028cf6b0475010e3418042808f00047b5823b0a9e011c103868700022a6c36a834f0e720acc2044047800208ec54d854f00c2014411d8001069e2a6c7bc854f008e1ce410280570df230d408c83ef033609c43a982ad01a22a3c0c788bb17d1015e000834f0e722a6c2a78205055a187c00a4051847600043a98a9b0a9e014402b806183d230d202bc34f0d1a19dc11a805680a308ec1a78a9b0a9e000439c805103d208543418ae10ada297202dc6a911d63c54382404780023dac000804f0a9e3de454d8047069e1d4c39c837f00b5011e027854f0002011c36a8001009e0d3c54d8f790a9e1ce4159805b986a039c0ee801a808f013c7bc80dd00022a6c2a780470e72081402880b30232016c2bc888480b715342328b430e7a047a02bcc61072101465388000800b29ec476800507a61de2002ca7b000a29ba027c23b1ed60002024c0490aed012e0258205041a32c2025c2111ea603d46214049824a15c2023c0011ed600040238339066608ec3a98b8708161d4c2a781851975011e0008739082a103c11d854f1ef22a6c1a7811907da04bc3a9839503ba2214068864f06fe19442a84043847a044201dc4e70a2d00d6049808d068100764c683e70035000601a801d000208440ae901e806b03c4000402d81fe03b2013c5c10b86110200ec001037e03c4016400181660002007c1d7004d00263e3863c800b13ec53b4001800a0004185854f047500060028001041243c41028281020e057401a800906163e2c04c85951272003c2898441003a0054246826f0bc23abc76f8ecd1dce1b9407e401d9f16144c185801d0a9a3b8476784c11615007602a801d0029003e140809902ba3e2c02a8209040a00d400f802909861114207861f09ca003c7bc89928053120c00a401f8a3213a41a28014803b186432f8457081e003e7ad822100ce1052002c001000a153c7a98351001e0ce43628646801f0004002854f1ea60d44007828d050a007417781c7037219f411980951326103a00ec8f90c8d003e002854f010e00142a7823b000a169c0028211024a04bc000827906561f8419b80731ea60d44638854f18860d4c3978731048a00241ac804f11f2266c208800f003a007c21984890805007e2208c690a0500763ab80dd07f20d1411086e10882119c244859b047e09bc413801f009200a41bb8d24800b000400480050d461a3417a81b9003a11bc35f401d8d1a06e417a882506721a8c3f0867b0b2a00ec073801508de159c5568345102e0e5a002c001040a1f840048005003a3e2c14580430b2a24e402382ef038e06e400a840f0c3e0bf431b809508da115c2448659068a1c8c2ee4047840a010c718804a808720c447c8060803b00140008271003a010c02381cb0372102c49c803b06ca0484028809d004229f2028c9ef0097153418140478002010c066813d064a0cdc10482050fc20024208819f1eb6011c4b4804b215a18343ba85b1015a02c436685e88097145c2748ad7110d011e0008043082222e400e8005127201fa021c001003a0c1410481f1001216546c78969104600b42208365024a027c1928271066e082410287e102020e5447a8ae11eb61c8400a8095091210cc013c7d7044100760009045066e001410482050fc20914004868507f20d643ab883111f2266c0f987650e461c9439080150436105c06e812f174e0074013844109361a941a2886f0dda113c13784cd0086015c028896f014236ca013c04b086500761f0801c800b000413a827f1f16001433e8595082a06e401d836502422b8411d4005800209fc7c58275041208143f0824500121a141fc83590eae013c47c841503660bd420781b900e6005420b861f000a3da401d80dd004e1104225849b0d4a21bc3768f43099a09bc021804700af)))) (q (q (ReplayFast.packedGroup 6 0x3c3c04a400b9216027c46740078952111a002c005000e038c00280eb0016028c00380050e72003c2c480130a72026c00a801f182a086c357872509023da44d3803d0bfe12fa00fc0f10009005601587c1134d004e0078007000a03c42c980c6801f028c00586d1000200841f88aaf0101002e00287a50146001c00280eb0026002c6fe80f115d2070400780570ba21efc03b80310095002e00280eb00261c9439880070b7a002c574836504120d4c61c807d17aa01dc0448158801f16f40788ae903821e9a005c5a90ba603ac21489c0800f00140758005000e00a411d40078016001c002800f014602cc00083f1068a00840408aa10f49003e000800b000e0d140028019001e199450b801f15d20012007c209090d001e05180070842001434780010032002c00780b31bfa0a9c01b400f8146001c216800500560064005821f0d4e01440074007800a005400083f1005a001c0238739004d012e0458240808f00b4002803d0f49009e013844101fe305460d403d8e62268a01bc3f10a26058401b8ec31d6e3a9458d8b75093a0a544ec402d801610c411d802d000a108c3478015000237f4233803786ce0fc450b81611636213c5ba8eb6803f07c403340158026005c00c800b000a187c00a821f00c21dd435382a10116023c0498077006e14e431a84330bce08ec14b8440802b005411d8005003e15e43bf81da803f005411d800508461a3c6fe8001142e007c06e879e802b002c30f823b005a108c33280050d1e000457481f10412285c00a401f96360b6418d801e805b19e44d2400b801608ec27988f91ed6118a015c42901d5002e00083f1000a002c0158007007a00b2020c2b90eda1fbc187853e805b00ac0058005047600b447c86d0805b011c020802d088a006400b84270106082433986410d65011e2d580eb0c3e3c34031402b80160014015823b17361c7c54e402b800a03ac24180210902005c27786d70da20bfc023802b0cf21d2403d402b80020fc4557802b0cc1011e2e184b3006f03c461c402b8e5612e40a282811ea500a63bf8a9c801708ec00580050fc21e94398872f0f1611042198c4c801700143d2872504763da4002823b01e21e7c11d858d0af200146fe87a50e4a2a740008ae903e203c407584230d1e004c27786650cf20a0436c86d10116123403b8171034e285c005826f0bed008e02a81c90279005658d8f490029007e30f87f10eda3db428e8433091a304200ac62f00fe248c21c8b02800b012c104823b0b4e012c64a872504762a7400f80150da21f8400283510412029c058800107e2163476280a0802b007c3f0804b000a1ab400a8417182a32541a882090476029c058853100021c9454e872f0e620fc4318867905262edc03d896b025e04c40928ec501860b5414481a51e22133422b8e330866058c21a836716922f941378bef1b023ae476080a52145007e3f0804b000a1ab400a8c15192a0d44104823b014e02c42988ca70d9600043928a9d0e5e1cc41f8802900c6007c1a2829f11f202ec3768eef086a0ff404881cf09ea0124235802303b604f401b83670bde027459b802b0aae20a453b402b96f223344dd402387e22f940ea8b4d137629e2002c04b041208ec2d38001009608246538c1501ba3254392823b153a029c3f0804711f20d9c1a983510e620fc41228579026204940028023082e0052002c13101521994092858d03ae118c049808d048600e41428305000a0aa43ba82d4800b16341f8802b03aa0012011c6d10a2605845f28e671b063b0c75e8e1b00460c9c02685610fe1029e2c985a6808f1f8402582090d4e02bc60a8c950e621c943978ca7047600540238eef053e2a7400083f108820d9c05381db0176087c2468429091203142e7828305ad03161228285065a3f7c06285e104de399475c8eb51d92089c74440c5822e317205dc72f0e621a542c286d8814f1a9c64a872f0e561cc42c6869d0b8a12341f9821e808f19e41498bb702621104144804703ae2df410f409d9c6a395470a8eab013a029a057cdd905a1020633e854d0891019e5338b4880bf005429d801700cd012e02f804b0002307c11d85a70eca07c433280bc80bf012c149823a8097012c2c9823a8097000411d804b00be020433d8cdb153a1aa4434871f0e4a10147a985b518da3b141f8836704de2d24751829513cd0206025823b0002020414986d1183e0fc415c878f06ce058405781f1169230b453340af912a1ce47a989e71cce1cc439281eb03b62d34752866517710206025823b0002017c47c86d10b1a0fc40408205041a02c42f080a186ce09bc0b08ec8810308ec0258001183e0b7c1bd88ad10a6028402f858d0af208447a980dd01ce03d41a8807501021fc47b68c1281032234545407b8c363d5426d405f8476012c0508001183e0fc403d81f11546020466d829306ce1b4422082b9062e05845a48dc51d6e308453384a100be03f2040c23b01022a74392821b01ba15e403d81f1009602845a48b0b08ee2c6a040c04b0142000405186d1183e0d9c289844107e20ae40b08b49062e3b0c75b86150b5e2c2a03dc23b009600041f8873904223d4c07a87310e561c9403d81eb153a020414983670da205844f38e671d4a0ad46e2408184763d4c3928a9d00020d4410880dd0142012c60f85790262028c05486651692) (q (ReplayFast.packedGroup 6 0x49e00289ff03fa2a7c08bc1170179024658a85cf172a0ce431e893b00120a140b6867703ca212c09d405d867200940198af313ba045c64f80a4807b00f41e7811a807b231401280330236049c195803d16b20ae41cf8f8112220c3c543870b16aa189c64f85870dbe028a01ec127055600cc1fc805d1676091415c82d90f1a1e3c1b48091169a0adc0d4803c8123060c4a3405d865600943558b150d1a0024048816d0cee01744608f80825307f46564127824e046a01ec8651112176c37385f50079049e5738cac82370014519410986561a9c5464025804a33d401989d10236009409383dd128e04244924127995a032c5a883611291032e06580c31635047e65681fd01a5046e012800514260014019808d94a2290416d8a3a804b00cc3ab8c37118a02341e78033118a023419c8757004a327c65681fd01a61aac5ca8b1515c618f417c82f50b9e05b404a8011050a271c1c4846f102e04ec31d872d0b2a18143008716804b00cc462808d067232b40fe80d30d562c5400482f50049023601980050eae24c40468033000a1d5c19c893102360bd446186ab162a0024012c0110b9e009208dc0050066046c046c117011a281a08dc005126a3e02071c005148219bc51d408d9132038c04641098cde24b2019c7ad006502a64b3810911d1027e4a88cac806700cc010854f00760eac1e78099067622f448b80a88077291c01d8099815e3e2a019c021104a00cc04c809f026e153c461833b122e02e67c0870b0e7e2fac84a409983961adc3f6858f09ce02e409e8c17022a02642f4409f826e209401080330a9e230c01dc33b10423dfc4b340338396153c3a9858b013e32ec7c5803304ee00ec1ab8102822f0ce433b8cdc821f015419b828c817302e428b410d86960d8a00bc0170235042e00286d4814f187405340638c3e018a082c52f08fd03fe093868281f70f4c2d040f186661e4a076c955131d03ae11480450f39033e3ba82cd02ea05e40678c6a81c7226407182db11c23dfa06bc0d7146d038e64688da81b72e8c16d8b6e801f16f4126800e81af293416d8a3e81ab28d421c8a3c81a727fc4f582db13d9032e21c8b1a819320047c040c794d20ea404140c58b720f0a061c78d11322ce43ad40bf8e7e1cf43a08970817704642c5813a81671f9c1d68602816309dc09e403b8fda1adc05f803a815f072c08c809f0b1644dc09e40ad827e211c09a40a985b23e0418d870d0a82280c52040a786aa07ba00ec01d00361cc422c8576814b0f0c2d980a38a56161c3a9811917d102866508284813f072c2c581190271027644c881518fa28ca04dc579127206fc65d409185ae27c420a408d991a2372045c08b07563002045c953074a2832044c609081a068c2f44083979a28aa040cdcb12dd01fe0aa83a9104101f6002807b933215f44ce40778002001423c4073935a26644c888191339019e6a58d4d0be234ea030c395024a3de202fc53b031101762c386b8809b18646e7404b9b3601746e940478a523d6201bc5051e7900c62e1853b0902063c4d387a102d631e440e40279422154c0ba401f898a2d3a002c047000a00c400f874d17e61d341a78395024a3dda00fcb4f003e1a1c002401f8002007c013867702d200143a88235053900a63ad889910da2fe43da8b3c804f012c02683790002007c002833b0052012c0268037004e0f4453a89ca806f3df40d04027800a3df439c8005069e00a4025804d186a08bc01b8001183e009a026c04d0009012e0028cab000a3df4002804b005200c4551820500021ce437c8c35023208c413881070aa6051c09a87610ea60d3c0008739095a1be408c8c85055a034400d842d0aed015e237825e80530014014804d9956012a014c34f00021be461a8119005208c407385371422036a025c0051efa000460f88c10676245c7c0403d85c2416a014c4ad0ece0d3c39c8c35045e00f200fc005195600a4002801f046a0d3c43d8916806f249c3118844803f0014256801f0da200a42bc834f00021ce402587530df230d408c803718920d0c11788850036050c1bf404b8002001419d8029003e3df460f803103e21a8201bc34f01ce00dc132401f8ece00141a78739095a00c4102804701ce007c01ec5670559007e02380e7006208140f8801f000a12b47be80290af20cec00087c900ae012c3ba803d09f2013400d4051958a10e4568404d99ee181c2f4809309ea12243e9806080971f240f8857906761d5c2b38073011e024c1188c730bd200f427c860d0cfa3a02023cf79000900f660f88ad077200f43da8aee807b22b41dc87b5007a01fc5b5403d8f1a22247798c2e803f00140148757003e00c410284ad1efa017c49c403782260d5c083813a8053001465580288063153c0024029800a3df4014402d8c26190a014c005069e00040148751046a27bc570816910f631240cf87670c3211b41fa866301262e2a014c02d0002307c002833b05be3e041bd80290e1e230439e85d90df2250c1f08812805b000460f8005003e2304015c33b1f0100a60008c1f000a0004013c33b069e1e3444c88490eb61c2c38688ad05be0ee4429836b004e037413281f10c51009e2a1892b16c62b440b28b64803f000437c8c350a6608c448f83f5190a284404885df15be1e6436c845f0159005622387628027216424286ec801f) (ReplayFast.packedGroup 6 0x170c356807100ae000c1958883082606fc6f28a010b2a1eac03681750406203c63580310035000e0108063000a1d5c014807f0006009c1978472804f1d5c01080630d5a00a4002807f000607043d580e501ba01b402b80710b860cec33e8751046a22c40608027113202a4436880300b21acc18f813517ce00da02cc00503e2203434d8a58800700a402b80710936091415585950006394c5fa808117a1015e14182810d65009e0478115004e0e3a014c6ad0b861cdc07987ab11a206d4014832f02ee20ec13a89e902261a241c740298cfa01943bb402180c604fc031800506760084035807f0182226400280288043008419d8005018e030444c8a1d16a62ff2014c7bb0f1900863ab80210cee001406382350ea2018c19d80f30b8200a402b8059009a019404182850182157444c82c5059a21b40bc80eb034e10d4317884114b20ea44ad835d158e0adc5784083846a014c02c80f3077604ac0998ae1071e23d44808c3d1ee22e3c4218af880cb1cac3e78a8880b31704079811513060e3a02bc005067607c4101820b1b5e10d4317830f113e0302014c5c101e606f2010c063000a1d5c33e86ab065e12540418057004209d413d8231045e0b4416b805900ca0aa4355913d184e1c6438d80930b7a04b4220833b102e118c64e811501920e4c07281a3003620fc21984f908ce01fc05f875b11320edc2538a1c80431aac04985bd025a070424a8005065e0cec010802903e20a141688395072204ac17c85090c1d024e395871d184d00a603f80bf005100862de86ab025a0d5c3c385670e3a0e541c8811514ca1444010850880af020c002807f017e0cec3ad8899143a253402b8c6301a5020e03187570cfa0cbc35580d90b8228540418275046208bc15482d08107001406380f3017e0cec54a8bf91bce07c421a8285171e14f409588f4809b1a9c236804c80f3239409c8bf880c701e41958757026e020c35680e100c6024c082832b046a1ab414282d101421c0c5c88ae0820b1d5c49c81048127165411a875106ae327c002804d012611b414281c711aa02b2031c079010604841958c9f01c21d4411a8357026e1ab42df80630676041414282d101421c0c570812b0246092c21a8b491bce2fbc09cc73f118d0416002833b03e20412090c13704c5018e356804d08da1b2c03189e881c31ab41958c9f026e001419d87570cfa2304571863d05ea0fb42878aad0d6211bc07b80e312721d6c44c889f05221a4452c8b8516de03844a240e38d5a16fc2af812d01c503de13a8fb31729038e39587290d8219240908424810701e409b833b0eae00540f88203041609d406680831272038c6564083802a09d43ab82030416033433e875106ae04dc19d80f70d4e00540f88005010503de09b8005067603dc00a81f10107020c082ccad11c223941e588c6810700540f880830a5a299c47083dd0afe244a07bc7370ea20054105820303e20cac64f833b0ece01344f48ef708da1f140e3848b070e3c742bc819d195903361958c9f0d562b8c17a88c907da02544e388170e420d5c2b340a98d5a013436786cd0151030654889668153141404a8c8100d2030203cc00500f201fc19d80a8812708d43a88357000a0154029846d0206024a064c1150375024e08a8139032a0e3a03cc00500f20324066858f020a16fc11a87510be603dc04983f50aa6045409e409381260c044b2413d846a2b8409e811f80a630f207bc2351512297c1aa88608153200405440cd9002031c19d80a981523dfc54840c9800a0cec06485b90b1e0054105820303e2001419d8ef7045a10d44008f4a8193200400a81f1018e32b203cc7570cfa1aac08f80c90a16032c2c78aa7136a214429080cd00f21b6c41c82310e25011603780f7087e0112064c005018e02fc19d80c880c716fc031843d09060b1c264411f8eae19f4002833b002a07c408f880102ae2b0c1d48a6714b1055e2dc8a14823f0cec063801503e202fc3ad889910da047a0a9c35d1159053e5d6809482970d740a3414986761d6c44c886d0f6a1e341e988e2828f0a4443687b50c521e3438883dd06be150c495411f8f6a22bc65640e3800a239c08f83cf01c5047e1e987dc81a70f3450c408d81a602341ed811e828b170c451817501ca31aa0a1c15110b202d2009c6a5002504fe195901e826b322c16089bd029d04b638f865480db03bc03641278d4a17947d78dc28237006450240db81b62d7a045c08b16b9045e6ba8848821326642c089a8804b009441640cd8e6e16ec3c340cb8a16295c27540bd90ba10ca048caeb07b224f2045cb9f05b62db203bc0cd11a90176117887a804b0d6c84a4015804a153c00a40578eae24e4065401594460054561404380862dc2012c01508f200543ab80050ee1005600a80250a9e00f64c583ab146500ce4ae8cac804b005403b808a80431a8c04782f900ad005601e8759002a0014523401580ba0cac019803d0af20094131801500410176019803d00ba15e4012800504c615540488a3280bb046c4d7805d0eae042408d8ae70179005664f8014821319f407dc32b02120a3414385cf1f660b3a048c021046a040404889dd002b00540514091915a0ee40fe8879212a10d4388876b0146244c58e826f01f5017601e8579012200144618033007a046c093857f00ba0e7c0fe811714fd))) (q (q (ReplayFast.packedGroup 6 0x21b43c7802d019e175447d84f90dd6005c07e8870805b11042de802921ca04443bb8cd118ee2f5c13088bc80432ffc0098137000600240e5841107de3e2c190833b0d5a16ec24780af192e14142bc88c10c161d6c3d484ed11323cf404b886d058610d442082230039006e5ff8013039610441f78f8b06420cc409b811b05960b243d68021003600a62de856b18ea1c6c00740218a0a25fc79b401b813200ec1d58072802f185c4d54013807a000c5ff83f906760dbc122832b193e01d40098751046a33747188ca103e2082c02a83ed002e232c31882ab0eae24e42ca804d1d623a7415482dd1d4e08ac1e090cf17f220343fd873f10e60c4c1748b7f06d202ac2fc401797fe0cac00180131c6208d402a8cdd03e21d440048c9f06760084026813f002e30ac473801b17f22ec200dca670a59005e1318079195d004e0018bff065601d464f8009067600a40258013005a0a34029801b1372005a00dc9790882035c07e801b1d9e0d840988dde805b00a40048979067607c400d8bab03e23c6c1958c9f07f20aac19d86130e7a21245fc8899113e21b4188862b086a00b408c875300aa041c04a835711ea253c034847b18bd00b639e8555048a0cec145821d0c8a00b426f84711af60b8418a87f707021af200bcf1b02323c7400b88590129006e4bc801b01fa234a009cbff00963c6c08c8003065601d464f807f0026218c146809500a621644dc80178ea6005c4fd8be8802701fc5ff804b1e36000c014832b00ea1d5c0048c9f067607c4105805b022e01f40df8413107601c43d58145055203942b3801280ff2ffc0258003005201fc09f80fa80ff0cec00d87570656327c0f8805b0eb6226443689230c5e318c06a405b9e3604642bc80171e3a016c083813b0136235202dc11910f623d46548ce918aa115404a404b80062ffc014875700120cac12283f905560cec1b788c1127216543ad8eb1113e226c188804b00b60a1c734821d175600b417083150ff60ed40a983ae80b7012c0018bff0052002419d81f10eae230449c805a8097000c5ff807f0d5a00a43ab833b118224e43ad889f0622226444d8595065633c4677804b03e20a1c16b86b3043a020401686b107d60e62040c8ad02962952025c00317fe01fc3ab833b118200a449c875b113221b42ca832b193e0914155862f086a02040ad841300e216ac43e83ed0096015456b408186761d6c44c8147029101fe19580290eae24e419d85950012144c2208ecf01fa01fc1cc81bf082611445e98b3a80530cac64f80a501020cec460832b00ea096c2bc875b113221b4195807504b616fc3568737010600a4143828d05a23bdc89e812b026204cc1148cbd086a0e2c1c287ae81070cac03a825b0e6e07c410586290c5e3bdc3088435113a04bc0988c8701d2314c206811107160e1413580bc81030cac64f80a511820cec04081bf082603cc2e0817307c205041dd8579013a1d6a040c32b193e02944608009067600540f8807f04c6016e3ad889910da016a03fc01503e2230419d82630eb622644368923002a07c403ec319195d01d61178203050d01a64f4887b023e0a2202bc5bf078501163498b7109e2161c05188df032e2bdc0838cba8053014c022402397ca3e02008c095192e3292001c0110006015c2a7874f0215000e02b8001004600a4008805712da153c0f88f7901f203747be80030676127c032802780d2009c42a8791061e1cfc4068b8480d31d5c0aa82a50c2a42541ec88a680cb1d9c564884c80c72b4c1d6899680b305541d6807c80af0044001875700ae3e2c199868280af000c505404991160e52008c011069e3d4c1038f79007e000c02b875302161a7c61a8239057a00040688c850091015e0088f7901ce03e41a78f53040e00fc06e873900060cec01487511162000468a8031806200de39f8add075a2672018c0b30eb6226414880278ffa2b541d689988023000c01186ab006e00440148a0b066618f449d8c9f07da071c2878c1901290046001802306761d5c00883330c7a24ec64f83ed038e407c04a8015004e00c434040378006008c3ab8029006e283c199863d12760fb4071855f0c9a1e1201bc037002a24cc50540378d56282c199863d1276327c1f681c7012a00c480f88c88063077c4e386ef102d00a63ab80030d01009e31e81c701e1008e00187570d0500764d88a588017002c65640118eae03b44ac82db12ad000e0018011003a0cbc33b86ab0eae162c08c8017004600a40628027002a0b4477f80cb154e047448e40298b1607040498cbb04f621ea013c6ab000a082c13a828110f602ec0498102803b004409b87570cfa0044001858b0ae500460018027003a24ec1f783ed0d56046417a80950022143c42c8aad010a3ebc237871701ee23d2008c2f517b21aac19580150022082c13a80cc803b009c00187570cfa08d4195875302323c6c64f8af710f60d5c77d894f0e561c741aa80290d5a00c450086b305a201bc03a8eed024e0072018c67d041627a400e845901fe3ebc2278927038601a405b40298eae19f41958c9f0042110480f832b193e008411a887b06aa1c743958119129e1d4c1ab8f1b000a1d5c00a820b050227a446a801d015a11640e387db17c1008678d81190b0e2dc478e8020804f00145ff402188b6025200dc73d0115000e03187570042) (ReplayFast.packedGroup 6 0x22241478bdf0c221ba455887cb1579003e0438aba800f1d3400488310cca3dac450800f203e1fcc0db83ed002a00747b28001163628cc5948b430696001a00ec3050002084c7b580350e12166c18e8b3b037e019c0ad800118ce28cc5a689e70ef2240c5d48523057d0056000801180122a4a007c009001e3ddc3a688a10af220c400088c30cca28cc84a871112361dbc58d400f80022a4a006c0091315001e28f80068013000c00f8009001a0014007813f148d003e0028c66801b000c00a8003001a3dac5a7400d8006002400280270656327c0108b4f1eee04fc17a84150af200440d3802b169a003449e8b1f1456147c3b7400d806210d41e285f7112609bc27c85b508fa025a004c00f001200143dd400980123dac006401b93ce07f4519400d8042007400d800d000a2d340118b43004a2ca2011c49b16da2c340118a26804f00845a6800500560ae41878b4312462fb4012c6670a3e1d0c51986130049008e33386130e86425401781f706b620b429380468043132c004401d80423dac00e800d0042001401184cb004e00a459d849110e60c6c002802d128224fa016c8670a8e0d7c5144029800a00a200ec0211ed6008401584cb003a00b4018c9bb05b20c6c018851f164100c62a0857b16410076006802109960072016c04f100a2cca015c00d163500860018021000a2fea010c003004200ac4dd8b40805700340018b19001a001400182b9115a0c3c429802b13f228c2015c5790ae624e2010c0031769006e006801b078a2c6a00dc009000a006c26580230052199c248886d111200846148ab8804300842038ac280532aec1ea8a2c804f2b541ea8a408047001447e401b801200342658f6b003a008c7a580270af2006a011c005057222b44dd830f10a6008c0138579162627e45164023915a214c15c830f1376189c3888029162615141b080228053189c38885411625007600282b9115a0c3c4298b3f10e2009c2bc801c804f199470b854c804724fc52540218bb62c2a00ecb1713f228ba00dc2b9061e01043168613162500565548b4e801f2aa4004400d99d600260018b4e800f1d0c3d840038012000401e80030012003c00d80070396008c0068579003a16ec20a801504fa008200ec1cb0c1242b4273801d02323c6c65d814d1979008e0018009001e006c00381cb0b6200342bc8609215a17542eb80b518de0fb4282814d002a008603b88b6801b006c0018009001e001c12283f90019002e086891a800f1adc3f6800b0b1e16e42738007003b072c04485e90202045405840078d6e163c3b580070ec5006e00d8023003a04241d58020803b000c00d800f0676230c00e401b8036008c4e8401b80460914007800907f2000c006c33b06de230c656801b148226fc1d788e9018607fc0fa8809086e003406f8948803732b400d8f8106c21f7c4f640238006008c00582628047000c005800f0676230c014800f0006230c005833b004627fc48889f280470cec00d400f801e00f2010cc0f14a1007604f8032801f0024001833b001e06642bc858b18ce02e4519400f804627443ab8009037e008c001833b011a01b4010800f18ce08646568027003a22b44298a3300360d847b689ec804f3c6c0df868d02a221640a180268043000c010402994a224445224027812a01540878da70509008e00180090f5a3dbc010c33b04c628cc00d89e6803b27f4524801b87b604a2004c00900062ffc61a8013800a11a2007c35500b9002e00580570d6a0d5411b887a80173dbc655875300860054200804480132ffc0048f7d001e055400280030676002c4bb400f97fe0014004800f075a01ea007c00317fe00147be83ad07ae009c015400b939a07e460f8cac801332ac5ff4003801e00242a7873900060cec005801b0002004a00dccc1038a0574088401380120cec0018f790a9e081c00980270e7200fc00780e70016001400e801b03e20374010801700b2008a013c005006d008e3c88bf900c63db45964021918201645fc8b3d022e2d1200ec5bb0ebd002e00480010676000c0048f790a9e081c00980e71efa006c00781f1007e0374002800b004e25b400b801c80170cec00180091ef2153c1038013093e3df400d800b00ca230402c802280170cec00180091ef2153c10380131efa006c0f8800517ca002c0aa83ad117a3d2a00ec005118201643ad889910da18bc07e88bd022e0eb4028401b801e241c004400f8012000400740178ed2017a007c0091ef203e42a7820701ba0014001833b0026003c60480308027039c01f834f0e72042c61a80d1181a041c088400f801e0cec00480050a9e07c47be8f7901f2036c53388cf0122207c16d83ad1595003e00480051ef203e4073854f007e159c24f834f0e721d9c51c80b31efa07c419d8be5195900265ff80030676004c09b8f8b03961044198832107de00243a8801700360054035802d059a0b14067833f014e003c077853a80373e2c19083310396104435685bb1dfe053c3d68c970a0a0f8c30584f1089e13b46188e330cb22b9404b806f0e4e114a00bc0090ea22ffc00981370006072c20883ef1f160c84198833b03e20b2c16487ad192e0f8c014803b079e299c00e400997fe004c09b80030012072c20883ef1f160c8419883050676006c0108015033201ac2bc858b192e23043ad8899113e)) (q (ReplayFast.packedGroup 4 0x1b74004400791f2001a004c009001b000c11d4009801200340008a32801b257c001800d11f2262c1ce8a7e801b2d34004800d0022003c5a187470692199400085911636147c012835d0f6100465a1800d0cfe00245a6800f0cca184c008886b0e8a147c2928b1b16622e843b5891b086a0f7440240119ed21c7c39180010922248c21a81f106ba006c012813f16360bd42af82470efa00e4500400f800629fa006c009000228cc5e08b4d163607cc3a58b290e7620ac001851f14fe2d0c1a486131cc62822004c0091466002e5618003073500260018a7f000a2b0c1d0898a800f336c33d868d02661b4a001c003169e13143a6800b000e3da47bc800101ba3df42bc858d001a002455c400d99562da2004c9150cd62c7a003c74d1ed2001c005854f093e00647bc80f501ce1d3400485790b1a04940068017001e3df413785351235003e0008ac2801b0d3c0248d4e80173dac005800f0019002e6758007001a2c6c7bb857914662ca40fd851f00160f3c5b387f1037e27dc585400f94660e9c5614007800e1d347b4834f0e9a004c0304007800e004400a8f650e9a07cc33280091316275c00e800e802b002400a898115720e9c5154015931600543388a2f074e2afa00ac015003b0e9c5194015957e273418489d714ce1e347818779212a) (ReplayFast.packedGroup 1 0x28a33001600245a680030002001c0064005800a00064c580110002003c1d08ac28023003c1ce8a328013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46578 : (runProg 6 (evenMask 217) (s46578,get4 s46578 0) p46578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h63 h64 h76 h93 h94 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u29 := (R (R (R (R (R Z5531 u36 36) u63 63) u93 93) u100 100) u127 127)
  have u50 := (R (R (R (R (R Z5697 u36 36) u63 63) u100 100) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s46578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,(R (R Z5306 u63 63) u127 127),Z885,Z885⟩,⟨(R u28 Z1611 28),Z6108,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2489,Z7223,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z306 7),Z3818,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1012,Z5455,Z1012,Z1012⟩,⟨Z1902,Z6416,Z1902,Z1902⟩,⟨(R (R Z2716 u100 100) u114 114),Z7587,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨Z486,Z4981,Z486,Z486⟩,⟨(R u71 Z1175 71),(R (R Z5656 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,Z6717,Z2054,Z2054⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z713 7),(R (R Z5131 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1359,Z5807,Z1359,Z1359⟩,⟨Z2254,Z6853,Z2254,Z2254⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z5350,Z922,Z922⟩,⟨(R u65 Z1689 65),Z6192,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z7306,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5499,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1931,Z6484,Z1931,Z1931⟩,⟨Z2771,Z7632,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z573 76),Z5008,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1210,(R (R Z5675 u36 36) u100 100),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z6758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z749 71),Z5168,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1399 28),Z5848,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6883,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u67 67),(R (R Z5381 u63 63) u127 127),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6264,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2632,Z7411,Z2632,Z2632⟩⟩,⟨⟨Z386,Z4914,Z386,Z386⟩,⟨Z1103,(R (R Z5596 u36 36) u100 100),Z1103,Z1103⟩,⟨Z1971,Z6588,Z1971,Z1971⟩,⟨(R Z2851 u63 63),Z7788,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z599,Z5048,Z599,Z599⟩,⟨Z1231,(R (R Z5700 u36 36) u100 100),Z1231,Z1231⟩,⟨(R (R Z2157 u46 46) u58 58),Z6791,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z797 76),Z5209,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u29 Z1464 29),Z5976,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u126 Z2393 126),Z6968,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3424⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3754,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u28 Z984 28),(R (R Z5431 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6340,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2664,Z7498,Z2664,Z2664⟩⟩,⟨⟨Z459,Z4945,Z459,Z459⟩,⟨(R u7 Z1139 7),Z5628,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6660,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,Z7844,Z2885,Z2885⟩⟩,⟨⟨Z657,(R (R Z5090 u36 36) u100 100),Z657,Z657⟩,⟨(R u28 Z1302 28),Z5758,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2204,Z6815,Z2204,Z2204⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u65 Z845 65),(R (R Z5251 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,Z6040,Z1553,Z1553⟩,⟨(R Z2448 u127 127),Z7168,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3582,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z901,(R (R Z5312 u63 63) u127 127),Z901,Z901⟩,⟨(R u28 Z1623 28),Z6124,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2503 u128 128),Z7227,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1020 u92 92),Z5469,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1909,Z6432,Z1909,Z1909⟩,⟨Z2732,Z7602,Z2732,Z2732⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4987,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1195,(R (R Z5661 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2064,Z6725,Z2064,Z2064⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z720 7),(R (R Z5136 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1384,Z5819,Z1384,Z1384⟩,⟨Z2274,Z6858,Z2274,Z2274⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u3 3),(R (R Z5354 u36 36) u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z7326,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3874,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1075 u69 69) u93 93),Z5504,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1951,Z6504,Z1951,Z1951⟩,⟨(R u126 Z2812 126),Z7685,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z579 76),Z5014,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1217,(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),Z1217,Z1217⟩,⟨(R u57 Z2099 57),Z6764,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2959 121)⟩,⟨⟨Z762,(R (R Z5177 u63 63) u127 127),Z762,Z762⟩,⟨(R u28 Z1407 28),(R (R Z5865 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2342,Z6919,Z2342,Z2342⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3691,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u28 Z972 28),(R (R Z5396 u63 63) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1765,Z6280,Z1765,Z1765⟩,⟨Z2644,Z7418,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4925 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,Z5606,Z1114,Z1114⟩,⟨Z1975,Z6604,Z1975,Z1975⟩,⟨Z2857,Z7795,Z2857,Z2857⟩⟩,⟨⟨(R u29 Z609 29),Z5060,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z6800,Z2177,Z2177⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z802 76),Z5218,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5996,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2402,Z7014,Z2402,Z2402⟩,Z3441⟩⟩,⟨⟨⟨Z289,Z3763,Z289,Z289⟩,⟨(R u28 Z988 28),Z5436,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1876,Z6356,Z1876,Z1876⟩,⟨(R u50 Z2668 50),Z7562,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4951 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u7 Z1146 7),Z5636,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z6680,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7851,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z680,Z5095,Z680,Z680⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5773 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2220,Z6824,Z2220,Z2220⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z853 65),Z5264,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u29 Z1564 29),Z6056,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2453 u127 127),Z7185,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3587,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z5323,Z911,Z911⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6148,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z7258,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u29 Z1025 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R Z1919 u69 69),Z6448,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7616,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4992 u36 36) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1202,(R (R Z5665 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2076,Z6737,Z2076,Z2076⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z733 71),(R (R Z5147 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1389 u92 92),Z5829,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2284 76),Z6869,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z948,(R (R Z5361 u36 36) u100 100),Z948,Z948⟩,⟨(R u65 Z1704 65),Z6228,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7346,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z3878,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,(R (R Z5587 u36 36) u100 100),Z1079,Z1079⟩,⟨Z1959,Z6520,Z1959,Z1959⟩,⟨Z2825,Z7728,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5028 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1222,(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z782,(R (R Z5189 u63 63) u127 127),Z782,Z782⟩,⟨(R u28 (R Z1417 u12 12) 28),(R (R Z5870 u63 63) u127 127),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u126 Z2377 126),Z6941,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3386⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),Z3708,(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z976,(R (R Z5402 u63 63) u127 127),Z976,Z976⟩,⟨(R (R Z1790 u3 3) u36 36),Z6296,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2655,Z7422,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z422 65),Z4933,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),Z5612,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z6622,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2872 u127 127),Z7818,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z629,(R (R Z5072 u63 63) u127 127),Z629,Z629⟩,⟨(R u121 Z1270 121),(R (R Z5716 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z6806,Z2187,Z2187⟩,(R u121 Z3059 121)⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6014,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2427 u63 63),Z7030,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3449⟩⟩,⟨⟨⟨Z293,Z3780,Z293,Z293⟩,⟨Z997,(R (R Z5444 u36 36) u100 100),Z997,Z997⟩,⟨Z1888,Z6380,Z1888,Z1888⟩,⟨(R u50 Z2679 50),Z7576,(R u50 Z2679 50),(R u50 Z2679 50)⟩⟩,⟨⟨(R u76 Z478 76),Z4957,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1161 71),Z5647,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z6696,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2908⟩,⟨⟨(R Z699 u94 94),Z5117,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1346 28),Z5786,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2236,Z6831,Z2236,Z2236⟩,(R u126 Z3204 126)⟩,⟨⟨Z864,Z5281,Z864,Z864⟩,⟨(R (R Z1601 u93 93) u127 127),Z6080,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2463,Z7201,Z2463,Z2463⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3594,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u114 114),Z5342,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1663 1),Z6176,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z7263,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1038 29),Z5486,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1923 u69 69),Z6468,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2766,Z7625,Z2766,Z2766⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5000 u36 36) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1206,(R (R Z5670 u36 36) u100 100),Z1206,Z1206⟩,⟨(R Z2081 u100 100),Z6750,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z742 71),(R (R Z5156 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1393,(R (R Z5834 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2308,Z6877,Z2308,Z2308⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z5371,Z961,Z961⟩,⟨(R u50 Z1729 50),Z6244,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2625,Z7375,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z367 71),Z4908,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1088,(R (R Z5591 u36 36) u100 100),Z1088,Z1088⟩,⟨Z1963,Z6572,Z1963,Z1963⟩,⟨Z2837,Z7779,Z2837,Z2837⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5035 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1226,(R (R Z5691 u36 36) u100 100),Z1226,Z1226⟩,⟨(R u121 Z2126 121),Z6778,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z790 76),Z5193,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u29 Z1455 29),Z5960,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u126 Z2386 126),Z6954,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3413⟩⟩,⟨⟨⟨Z247,Z3715,Z247,Z247⟩,⟨Z980,(R (R Z5414 u63 63) u127 127),Z980,Z980⟩,⟨Z1805,Z6316,Z1805,Z1805⟩,⟨Z2660,Z7466,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4940 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,Z5618,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6644,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u127 127),Z7834,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5081,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1288,(R (R Z5737 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2196,Z6811,Z2196,Z2196⟩,(R u28 Z3091 28)⟩,⟨⟨(R u1 Z825 1),(R (R Z5247 u36 36) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u62 Z1516 62),Z6024,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2432,Z7122,Z2432,Z2432⟩,Z3471⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3801,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1003,(R (R Z5449 u36 36) u100 100),Z1003,Z1003⟩,⟨(R Z1897 u5 5),Z6396,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2701,Z7583,Z2701,Z2701⟩⟩,⟨⟨(R u76 Z482 76),Z4962,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u71 Z1169 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6712,Z2030,Z2030⟩,Z2916⟩,⟨⟨(R Z704 u94 94),(R (R Z5127 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1351 28),Z5797,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2242,Z6835,Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u50 Z877 50),Z5289,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨(R (R Z2480 u46 46) u64 64),Z7219,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z891,Z5307,Z891,Z891⟩,⟨(R u28 Z1612 28),Z6112,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2491,Z7224,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1015,Z5456,Z1015,Z1015⟩,⟨Z1903,Z6420,Z1903,Z1903⟩,⟨(R (R Z2718 u100 100) u114 114),Z7598,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z491,Z4982,Z491,Z491⟩,⟨Z1177,(R (R Z5658 u36 36) u100 100),Z1177,Z1177⟩,⟨(R Z2055 u36 36),Z6718,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z714 7),(R (R Z5133 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1360,(R (R Z5810 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2269,Z6855,Z2269,Z2269⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5351 u63 63) u127 127),Z926,Z926⟩,⟨(R u65 Z1692 65),Z6200,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u114 114),Z7307,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1072 u69 69),Z5500,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1937,Z6488,Z1937,Z1937⟩,⟨(R u126 Z2800 126),Z7657,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z574 76),Z5010,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1212,(R (R Z5676 u36 36) u100 100),Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z6759,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z751 71),(R (R Z5171 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u28 Z1401 28),(R (R Z5849 u63 63) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6902,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u67 67),Z5385,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6268,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2635,Z7415,Z2635,Z2635⟩⟩,⟨⟨Z387,Z4918,Z387,Z387⟩,⟨Z1105,(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127),Z1105,Z1105⟩,⟨Z1972,Z6592,Z1972,Z1972⟩,⟨Z2852,Z7790,Z2852,Z2852⟩⟩,⟨⟨(R u29 Z602 29),(R (R Z5050 u63 63) u127 127),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1232,(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),Z1232,Z1232⟩,⟨(R (R Z2159 u46 46) u58 58),Z6792,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3032 57)⟩,⟨⟨Z798,(R (R Z5210 u36 36) u100 100),Z798,Z798⟩,⟨(R (R u29 Z1469 29) u61 61),Z5980,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u126 Z2394 126),Z6987,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3425⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3756,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u28 Z985 28),Z5432,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6344,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2665,Z7499,Z2665,Z2665⟩⟩,⟨⟨(R Z461 u12 12),Z4947,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1141 7),Z5629,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6664,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,Z7845,Z2888,Z2888⟩⟩,⟨⟨Z663,Z5091,Z663,Z663⟩,⟨(R Z1313 u58 58),Z5763,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2206,Z6816,Z2206,Z2206⟩,(R Z3121 u92 92)⟩,⟨⟨(R u65 Z847 65),(R (R Z5254 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u29 Z1554 29),Z6044,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2450 u127 127),Z7175,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3583,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z5314,Z902,Z902⟩,⟨Z1640,Z6128,Z1640,Z1640⟩,⟨(R Z2504 u128 128),Z7242,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3829,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1021 u92 92),(R (R Z5472 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1911,Z6436,Z1911,Z1911⟩,⟨Z2735,Z7603,Z2735,Z2735⟩⟩,⟨⟨(R Z516 u12 12),Z4988,(R Z516 u12 12),(R Z516 u12 12)⟩,⟨Z1197,(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),Z1197,Z1197⟩,⟨Z2070,Z6726,Z2070,Z2070⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5137 u36 36) u63 63) u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1385,Z5820,Z1385,Z1385⟩,⟨(R u76 Z2275 76),Z6861,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u3 3),(R (R Z5356 u36 36) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u65 Z1700 65),Z6216,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u50 Z2584 50) u58 58),Z7327,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3875,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,(R (R Z5505 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1952,Z6508,Z1952,Z1952⟩,⟨(R u126 Z2813 126),Z7701,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5016,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1219,(R (R Z5680 u36 36) u100 100),Z1219,Z1219⟩,⟨(R u121 Z2112 121),Z6765,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2960 121)⟩,⟨⟨Z774,Z5184,Z774,Z774⟩,⟨(R u28 Z1409 28),(R (R Z5867 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2344,Z6932,Z2344,Z2344⟩,Z3382⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z3694,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z973,Z5398,Z973,Z973⟩,⟨(R (R Z1787 u3 3) u36 36),Z6284,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2645,Z7419,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z405 1),Z4927,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1115,(R (R Z5607 u63 63) u127 127),Z1115,Z1115⟩,⟨Z1976,Z6608,Z1976,Z1976⟩,⟨Z2858,Z7796,Z2858,Z2858⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z5061 u36 36) u100 100),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5705 u36 36) u100 100),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2183,Z6801,Z2183,Z2183⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z803 76),(R (R Z5221 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R u29 Z1473 29) u61 61),Z6004,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2412,Z7022,Z2412,Z2412⟩,Z3443⟩⟩,⟨⟨⟨Z290,Z3775,Z290,Z290⟩,⟨Z989,Z5441,Z989,Z989⟩,⟨Z1877,Z6360,Z1877,Z1877⟩,⟨(R u50 Z2670 50),Z7567,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨Z472,Z4953,Z472,Z472⟩,⟨(R u7 Z1148 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z6684,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7852,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z683,(R (R Z5101 u63 63) u127 127),Z683,Z683⟩,⟨(R Z1339 u94 94),Z5780,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2222,Z6825,Z2222,Z2222⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z854 65),(R (R Z5267 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1578 u63 63),Z6060,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2454,Z7187,Z2454,Z2454⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z912 u114 114),(R (R Z5326 u63 63) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6152,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7259,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1027,Z5483,Z1027,Z1027⟩,⟨(R Z1920 u69 69),Z6452,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7619,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4993 u36 36) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1203,(R (R Z5667 u36 36) u100 100),Z1203,Z1203⟩,⟨(R Z2077 u100 100),Z6743,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z736 71),Z5148,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1390 u92 92),(R (R Z5831 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2287 76),Z6870,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z950,(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127),Z950,Z950⟩,⟨Z1706,Z6232,Z1706,Z1706⟩,⟨Z2619,Z7350,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z364 71),Z3879,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1081,(R (R Z5588 u36 36) u100 100),Z1081,Z1081⟩,⟨Z1960,Z6524,Z1960,Z1960⟩,⟨Z2826,Z7729,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z590 76),Z5031,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1223,(R (R Z5688 u36 36) u100 100),Z1223,Z1223⟩,⟨(R u121 Z2121 121),Z6772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2964 121)⟩,⟨⟨(R Z783 u12 12),Z5190,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5871 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 Z2380 126),Z6943,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3388⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3710,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z977,Z5409,Z977,Z977⟩,⟨(R Z1791 u3 3),Z6300,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2656,Z7456,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),Z5613,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z6628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2873 u127 127),Z7820,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5076 u36 36) u100 100),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u121 Z1271 121),Z5717,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z6807,Z2188,Z2188⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6016,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2428,Z7032,Z2428,Z2428⟩,Z3458⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3782,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z999,(R (R Z5445 u36 36) u100 100),Z999,Z999⟩,⟨(R Z1893 u5 5),Z6384,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u50 Z2681 50),Z7580,(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨(R u76 Z479 76),Z4958,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1163 71),Z5648,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6700,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2910⟩,⟨⟨(R Z701 u94 94),Z5118,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1347 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2238,Z6832,Z2238,Z2238⟩,(R u126 Z3205 126)⟩,⟨⟨(R u50 Z868 50),(R (R Z5284 u63 63) u127 127),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6084,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2472,Z7215,Z2472,Z2472⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3595,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z916 u114 114),Z5345,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u1 Z1666 1),Z6180,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7264,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u29 Z1041 29),(R (R Z5487 u63 63) u127 127),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1924,Z6472,Z1924,Z1924⟩,⟨Z2767,Z7627,Z2767,Z2767⟩⟩,⟨⟨Z535,(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127),Z535,Z535⟩,⟨Z1207,(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),Z1207,Z1207⟩,⟨(R Z2082 u100 100),Z6751,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z745 71),Z5158,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1395 28),Z5835,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2310,Z6879,Z2310,Z2310⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u67 67),(R (R Z5372 u63 63) u127 127),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1734 u36 36),Z6248,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2626,Z7393,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4909 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1098 u54 54),(R (R Z5593 u36 36) u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1965,Z6576,Z1965,Z1965⟩,⟨Z2848,Z7780,Z2848,Z2848⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5039,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1227,(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),Z1227,Z1227⟩,⟨(R u121 Z2128 121),Z6779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3018⟩,⟨⟨(R u76 Z791 76),Z5200,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u29 Z1458 29),Z5964,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u126 Z2388 126),Z6960,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3415⟩⟩,⟨⟨⟨Z267,Z3733,Z267,Z267⟩,⟨(R u28 Z981 28),Z5415,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1808,Z6324,Z1808,Z1808⟩,⟨Z2661,Z7484,Z2661,Z2661⟩⟩,⟨⟨Z436,Z4941,Z436,Z436⟩,⟨(R u7 Z1132 7),Z5620,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6648,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2877 u127 127),Z7836,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z652,Z5086,Z652,Z652⟩,⟨(R u28 Z1290 28),Z5744,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2198,Z6812,Z2198,Z2198⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u1 Z827 1),(R (R Z5248 u36 36) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u62 Z1518 62),Z6028,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2434,Z7127,Z2434,Z2434⟩,Z3472⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3803,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1006,(R (R Z5451 u36 36) u100 100),Z1006,Z1006⟩,⟨Z1898,Z6400,Z1898,Z1898⟩,⟨Z2710,Z7584,Z2710,Z2710⟩⟩,⟨⟨Z483,(R (R Z4965 u63 63) u127 127),Z483,Z483⟩,⟨(R u71 Z1171 71),(R (R Z5653 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6714,Z2044,Z2044⟩,Z2917⟩,⟨⟨Z705,(R (R Z5128 u36 36) u100 100),Z705,Z705⟩,⟨Z1352,Z5798,Z1352,Z1352⟩,⟨Z2243,Z6837,Z2243,Z2243⟩,Z3318⟩,⟨⟨(R u50 Z879 50),Z5290,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u28 Z1607 28),Z6096,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2481,Z7220,Z2481,Z2481⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z892,(R (R Z5309 u63 63) u127 127),Z892,Z892⟩,⟨Z1614,Z6116,Z1614,Z1614⟩,⟨Z2498,Z7225,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z315 7),Z3823,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1017 u92 92),Z5459,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1905,Z6424,Z1905,Z1905⟩,⟨Z2719,Z7599,Z2719,Z2719⟩⟩,⟨⟨Z493,Z4983,Z493,Z493⟩,⟨Z1182,(R (R Z5659 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2058,Z6720,Z2058,Z2058⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z716 7),(R (R Z5134 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1378,(R (R Z5813 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2271,Z6856,Z2271,Z2271⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u3 3),(R (R Z5352 u36 36) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u65 Z1694 65),Z6204,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u50 Z2576 50),Z7320,(R u50 Z2576 50),(R u50 Z2576 50)⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R Z5502 u63 63) u127 127),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6492,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7659,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5011 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1213,(R (R Z5677 u36 36) u100 100),Z1213,Z1213⟩,⟨(R u57 Z2095 57),Z6761,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121)⟩,⟨⟨Z754,Z5174,Z754,Z754⟩,⟨(R u28 Z1403 28),(R (R Z5851 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2334,Z6904,Z2334,Z2334⟩,Z3375⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,⟨Z970,(R (R Z5389 u63 63) u127 127),Z970,Z970⟩,⟨(R (R Z1762 u100 100) u114 114),Z6272,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2637,Z7416,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4920 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1106,Z5603,Z1106,Z1106⟩,⟨Z1973,Z6596,Z1973,Z1973⟩,⟨Z2854,Z7791,Z2854,Z2854⟩⟩,⟨⟨(R u29 Z605 29),(R (R Z5053 u63 63) u127 127),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1233,(R (R Z5702 u36 36) u100 100),Z1233,Z1233⟩,⟨(R (R Z2161 u46 46) u58 58),Z6793,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3033 57)⟩,⟨⟨Z800,Z5214,Z800,Z800⟩,⟨(R (R u29 Z1470 29) u61 61),Z5984,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2396,Z7008,Z2396,Z2396⟩,Z3427⟩⟩,⟨⟨⟨Z287,Z3759,Z287,Z287⟩,⟨Z986,Z5434,Z986,Z986⟩,⟨(R Z1817 u67 67),Z6348,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2666,Z7536,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z467 76),Z4948,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1143 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6668,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2897,Z7846,Z2897,Z2897⟩⟩,⟨⟨(R Z675 u46 46),Z5093,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1322,Z5769,Z1322,Z1322⟩,⟨Z2207,Z6817,Z2207,Z2207⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z5256 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u29 Z1555 29),Z6048,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2451 u127 127),Z7177,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3585,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z904,(R (R Z5315 u36 36) u100 100),Z904,Z904⟩,⟨(R (R Z1653 u92 92) u94 94),Z6136,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2505 u128 128),Z7247,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3830,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1022 u92 92),Z5473,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1914,Z6440,Z1914,Z1914⟩,⟨Z2738,Z7604,Z2738,Z2738⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4990 u63 63) u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1198,(R (R Z5663 u36 36) u100 100),Z1198,Z1198⟩,⟨Z2071,Z6729,Z2071,Z2071⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z723 7),Z5140,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1386,(R (R Z5822 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u76 Z2278 76),Z6862,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z943 u3 3),(R (R Z5358 u36 36) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u65 Z1701 65),Z6220,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7329,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3876,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,(R (R Z5507 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1954,Z6512,Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z7723,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5020 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1220,(R (R Z5683 u36 36) u100 100),Z1220,Z1220⟩,⟨(R u121 Z2115 121),Z6766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z779 u12 12),(R (R Z5186 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1412 28),(R (R Z5868 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2346,Z6933,Z2346,Z2346⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3696,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z974,Z5400,Z974,Z974⟩,⟨(R (R Z1788 u3 3) u36 36),Z6288,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2646,Z7420,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z415 65),Z4929,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1118,Z5608,Z1118,Z1118⟩,⟨Z1977,Z6612,Z1977,Z1977⟩,⟨Z2863,Z7812,Z2863,Z2863⟩⟩,⟨⟨(R u29 Z618 29),Z5066,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2185,Z6803,Z2185,Z2185⟩,(R u121 Z3048 121)⟩,⟨⟨Z804,(R (R Z5235 u36 36) u100 100),Z804,Z804⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6008,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2423,Z7023,Z2423,Z2423⟩,Z3445⟩⟩,⟨⟨⟨Z291,Z3776,Z291,Z291⟩,⟨(R u28 Z990 28),(R (R Z5442 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1879,Z6368,Z1879,Z1879⟩,⟨Z2673,Z7569,Z2673,Z2673⟩⟩,⟨⟨Z476,(R (R Z4954 u36 36) u100 100),Z476,Z476⟩,⟨(R u7 Z1149 7),Z5643,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z6688,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2905⟩,⟨⟨Z689,(R (R Z5115 u36 36) u100 100),Z689,Z689⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5782 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2230,Z6827,Z2230,Z2230⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z856 65),(R (R Z5276 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1584,Z6068,Z1584,Z1584⟩,⟨Z2459,Z7189,Z2459,Z2459⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u114 114),(R (R Z5340 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6168,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7261,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3839,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u29 Z1032 29),Z5484,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1921 u69 69),Z6460,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2761,Z7621,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4995 u36 36) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1204,(R (R Z5668 u36 36) u100 100),Z1204,Z1204⟩,⟨(R Z2078 u100 100),Z6748,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z739 71),Z5150,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1391 u92 92),Z5832,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2289 u100 100),Z6871,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z952,Z5368,Z952,Z952⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨Z2620,Z7366,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1082,(R (R Z5589 u36 36) u100 100),Z1082,Z1082⟩,⟨Z1961,Z6528,Z1961,Z1961⟩,⟨Z2828,Z7773,Z2828,Z2828⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5032,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1224,(R (R Z5689 u36 36) u100 100),Z1224,Z1224⟩,⟨(R u121 Z2123 121),Z6774,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z785 76),(R (R Z5191 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u29 Z1449 29),(R (R Z5872 u63 63) u127 127),(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨(R u126 Z2382 126),Z6944,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3390⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3712,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z978 28),(R (R Z5411 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1802,Z6304,Z1802,Z1802⟩,⟨Z2658,Z7457,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4936 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z6632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2874,Z7822,Z2874,Z2874⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5077,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u121 Z1276 121),(R (R Z5724 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z817 1),Z5243,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u62 Z1513 62),Z6020,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2429,Z7104,Z2429,Z2429⟩,Z3469⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3783,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1000,(R (R Z5446 u36 36) u100 100),Z1000,Z1000⟩,⟨(R Z1894 u5 5),Z6392,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2697,Z7581,Z2697,Z2697⟩⟩,⟨⟨(R u76 Z480 76),Z4959,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u71 Z1165 71),(R (R Z5649 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6704,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2911⟩,⟨⟨(R Z702 u94 94),Z5120,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1348 28),Z5792,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2239,Z6833,Z2239,Z2239⟩,(R u126 Z3207 126)⟩,⟨⟨(R u50 Z871 50),Z5287,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6086,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7216,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z917,Z5347,Z917,Z917⟩,⟨(R u1 Z1672 1),Z6184,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z7288,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1046 u5 5),Z5492,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1925,Z6476,Z1925,Z1925⟩,⟨Z2769,Z7628,Z2769,Z2769⟩⟩,⟨⟨Z538,Z5005,Z538,Z538⟩,⟨Z1208,(R (R Z5672 u36 36) u100 100),Z1208,Z1208⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z746 71),(R (R Z5164 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 Z1396 28),(R (R Z5836 u63 63) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2313,Z6880,Z2313,Z2313⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u67 67),Z5377,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1743,Z6252,Z1743,Z1743⟩,⟨Z2630,Z7396,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z369 71),Z4910,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1100 u54 54),(R (R Z5594 u36 36) u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1968,Z6580,Z1968,Z1968⟩,⟨(R Z2849 u63 63),Z7781,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5041 u63 63) u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1228,(R (R Z5698 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2131,Z6780,Z2131,Z2131⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z795 76),Z5204,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u29 Z1459 29),Z5968,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u126 Z2390 126),Z6962,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3417⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3738,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z982,(R (R Z5416 u63 63) u127 127),Z982,Z982⟩,⟨(R (R Z1813 u67 67) u100 100),Z6328,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2662,Z7493,Z2662,Z2662⟩⟩,⟨⟨Z440,Z4942,Z440,Z440⟩,⟨(R u7 Z1135 7),(R (R Z5624 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6652,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,Z7840,Z2878,Z2878⟩⟩,⟨⟨Z653,(R (R Z5087 u63 63) u127 127),Z653,Z653⟩,⟨(R u28 Z1299 28),(R (R Z5746 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2200,Z6813,Z2200,Z2200⟩,Z3105⟩,⟨⟨(R u65 Z840 65),(R (R Z5249 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u62 Z1519 62),Z6032,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2438,Z7141,Z2438,Z2438⟩,Z3488⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1008,(R (R Z5452 u36 36) u100 100),Z1008,Z1008⟩,⟨Z1899,Z6404,Z1899,Z1899⟩,⟨(R (R Z2713 u100 100) u114 114),Z7585,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z484,(R (R Z4979 u36 36) u100 100),Z484,Z484⟩,⟨(R u71 Z1172 71),(R (R Z5654 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u36 36),Z6715,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2920⟩,⟨⟨(R u7 Z707 7),(R (R Z5129 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1353,Z5799,Z1353,Z1353⟩,⟨Z2245,Z6838,Z2245,Z2245⟩,Z3319⟩,⟨⟨(R u50 Z882 50),(R (R Z5291 u63 63) u127 127),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1608,Z6100,Z1608,Z1608⟩,⟨Z2485,Z7221,Z2485,Z2485⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R (R Z5311 u63 63) u127 127),Z895,Z895⟩,⟨(R u28 Z1617 28),Z6120,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2501 u128 128),Z7226,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3824,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5463 u63 63) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1908,Z6428,Z1908,Z1908⟩,⟨Z2731,Z7601,Z2731,Z2731⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4986,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1187,(R (R Z5660 u36 36) u100 100),Z1187,Z1187⟩,⟨Z2059,Z6723,Z2059,Z2059⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z719 7),(R (R Z5135 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1379,(R (R Z5815 u63 63) u127 127),Z1379,Z1379⟩,⟨(R u76 Z2272 76),Z6857,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u3 3),(R (R Z5353 u36 36) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7324,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3873,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5503,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6500,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7683,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z577 76),Z5012,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1215,(R (R Z5678 u36 36) u100 100),Z1215,Z1215⟩,⟨(R u57 Z2097 57),Z6762,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2958 121)⟩,⟨⟨Z758,Z5176,Z758,Z758⟩,⟨(R u28 Z1405 28),Z5863,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2336,Z6914,Z2336,Z2336⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z971,Z5393,Z971,Z971⟩,⟨(R (R Z1764 u100 100) u114 114),Z6276,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2640,Z7417,Z2640,Z2640⟩⟩,⟨⟨(R u1 Z392 1),Z4924,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,Z5604,Z1108,Z1108⟩,⟨Z1974,Z6600,Z1974,Z1974⟩,⟨Z2855,Z7792,Z2855,Z2855⟩⟩,⟨⟨Z606,(R (R Z5055 u63 63) u127 127),Z606,Z606⟩,⟨Z1235,(R (R Z5703 u36 36) u100 100),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),Z6798,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z801 76),Z5217,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5988,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2401,Z7009,Z2401,Z2401⟩,Z3428⟩⟩,⟨⟨⟨Z288,Z3762,Z288,Z288⟩,⟨(R u28 Z987 28),Z5435,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨(R u50 Z2667 50),Z7538,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨(R u76 Z469 76),Z4949,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1145 7),Z5634,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z6672,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7849,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z679,Z5094,Z679,Z679⟩,⟨(R (R Z1336 u92 92) u94 94),Z5771,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2208,Z6818,Z2208,Z2208⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1558,Z6052,Z1558,Z1558⟩,⟨(R Z2452 u127 127),Z7179,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z5319,Z907,Z907⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6144,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2506 u128 128),Z7257,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,Z5479,Z1023,Z1023⟩,⟨Z1918,Z6444,Z1918,Z1918⟩,⟨(R (R Z2740 u54 54) u61 61),Z7608,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4991 u36 36) u100 100),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1200,(R (R Z5664 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2072,Z6736,Z2072,Z2072⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z725 7),Z5146,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1388 u92 92),Z5828,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2281 76),Z6867,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,(R (R Z5360 u36 36) u100 100),Z945,Z945⟩,⟨(R u65 Z1703 65),Z6224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7331,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z3877,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1078,(R (R Z5508 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1957,Z6516,Z1957,Z1957⟩,⟨(R Z2821 u114 114),Z7727,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u76 Z585 76),Z5022,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1221,(R (R Z5685 u36 36) u100 100),Z1221,Z1221⟩,⟨(R u121 Z2117 121),Z6767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z780 u12 12),Z5187,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5869,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2347,Z6939,Z2347,Z2347⟩,Z3385⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z3707,(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R u28 Z975 28),Z5401,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1789 u3 3) u36 36),Z6292,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2649,Z7421,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),Z4930,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1123 u94 94),Z5610,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z6620,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2864,Z7813,Z2864,Z2864⟩⟩,⟨⟨(R Z621 u5 5),Z5069,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,Z6804,Z2186,Z2186⟩,(R u121 Z3058 121)⟩,⟨⟨Z808,Z5237,Z808,Z808⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6012,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2425 u63 63),Z7026,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3446⟩⟩,⟨⟨⟨Z292,Z3778,Z292,Z292⟩,⟨Z993,(R (R Z5443 u36 36) u100 100),Z993,Z993⟩,⟨Z1885,Z6376,Z1885,Z1885⟩,⟨(R u50 Z2677 50),Z7575,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨(R u76 Z477 76),Z4955,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1158 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6694,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2907⟩,⟨⟨Z696,Z5116,Z696,Z696⟩,⟨Z1341,(R (R Z5785 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2233,Z6828,Z2233,Z2233⟩,(R u126 Z3198 126)⟩,⟨⟨Z859,Z5277,Z859,Z859⟩,⟨Z1585,Z6076,Z1585,Z1585⟩,⟨Z2461,Z7200,Z2461,Z2461⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z914 u114 114),Z5341,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1659,Z6172,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7262,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u29 Z1034 29),Z5485,(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R Z1922 u69 69),Z6464,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2764,Z7623,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4997 u36 36) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1205,(R (R Z5669 u36 36) u100 100),Z1205,Z1205⟩,⟨(R Z2079 u100 100),Z6749,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z740 71),Z5153,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1392 u92 92),Z5833,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z6872,Z2295,Z2295⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z5370,Z958,Z958⟩,⟨(R u50 Z1720 50),Z6240,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2623,Z7367,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z366 71),Z4904,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1087,(R (R Z5590 u36 36) u100 100),Z1087,Z1087⟩,⟨Z1962,Z6532,Z1962,Z1962⟩,⟨Z2829,Z7775,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z594 76),Z5034,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1225,(R (R Z5690 u36 36) u100 100),Z1225,Z1225⟩,⟨(R u121 Z2125 121),Z6776,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z787,(R (R Z5192 u63 63) u127 127),Z787,Z787⟩,⟨(R u29 Z1450 29),Z5956,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u126 Z2384 126),Z6946,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3412⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3713,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u28 Z979 28),Z5413,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1803,Z6308,Z1803,Z1803⟩,⟨Z2659,Z7458,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z430 65),Z4939,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),Z5617,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z6636,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2875 u127 127),Z7825,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5078,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u121 Z1277 121),(R (R Z5731 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6810,Z2194,Z2194⟩,Z3071⟩,⟨⟨(R u1 Z823 1),(R (R Z5246 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u62 Z1515 62),Z6022,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2431,Z7107,Z2431,Z2431⟩,Z3470⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3789,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1002,(R (R Z5447 u36 36) u100 100),Z1002,Z1002⟩,⟨(R Z1895 u5 5),Z6394,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2699,Z7582,Z2699,Z2699⟩⟩,⟨⟨(R u76 Z481 76),Z4961,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1167 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,Z6708,Z2024,Z2024⟩,Z2914⟩,⟨⟨(R Z703 u94 94),(R (R Z5126 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1349 28),(R (R Z5795 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2241,Z6834,Z2241,Z2241⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u50 Z873 50),Z5288,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6088,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7218,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,Z5349,Z919,Z919⟩,⟨(R u1 Z1675 1),Z6188,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),Z7294,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1053,(R (R Z5493 u63 63) u127 127),Z1053,Z1053⟩,⟨Z1928,Z6480,Z1928,Z1928⟩,⟨Z2770,Z7630,Z2770,Z2770⟩⟩,⟨⟨(R Z545 u67 67),Z5007,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1209,(R (R Z5673 u36 36) u100 100),Z1209,Z1209⟩,⟨(R u57 Z2086 57),Z6755,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z748 71),Z5165,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u28 Z1398 28),(R (R Z5846 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6881,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u67 67),Z5379,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1756,Z6260,Z1756,Z1756⟩,⟨Z2631,Z7398,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z370 71),Z4913,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1102 u54 54),(R (R Z5595 u36 36) u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1969,Z6584,Z1969,Z1969⟩,⟨(R Z2850 u63 63),Z7787,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5047,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1229,(R (R Z5699 u36 36) u100 100),Z1229,Z1229⟩,⟨Z2145,Z6788,Z2145,Z2145⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z796 76),(R (R Z5207 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u29 Z1461 29),Z5972,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2391 126),Z6963,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3422⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3739,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z983,(R (R Z5417 u63 63) u127 127),Z983,Z983⟩,⟨(R (R Z1814 u67 67) u100 100),Z6332,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2663,Z7496,Z2663,Z2663⟩⟩,⟨⟨Z447,Z4944,Z447,Z447⟩,⟨(R u7 Z1137 7),Z5625,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6656,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,Z7843,Z2884,Z2884⟩⟩,⟨⟨Z654,Z5089,Z654,Z654⟩,⟨(R u28 Z1300 28),(R (R Z5749 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2202,Z6814,Z2202,Z2202⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u65 Z843 65),(R (R Z5250 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u62 Z1520 62),Z6036,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2440,Z7150,Z2440,Z2440⟩,Z3489⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3806,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1009,(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127),Z1009,Z1009⟩,⟨Z1900,Z6408,Z1900,Z1900⟩,⟨(R (R Z2715 u100 100) u114 114),Z7586,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z485,Z4980,Z485,Z485⟩,⟨(R u71 Z1174 71),(R (R Z5655 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u36 36),Z6716,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2923⟩,⟨⟨(R u7 Z710 7),(R (R Z5130 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1358,(R (R Z5801 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2248,Z6852,Z2248,Z2248⟩,Z3320⟩,⟨⟨(R u50 Z883 50),(R (R Z5297 u63 63) u127 127),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨Z1609,Z6104,Z1609,Z1609⟩,⟨Z2487,Z7222,Z2487,Z2487⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46578 ok46578)
