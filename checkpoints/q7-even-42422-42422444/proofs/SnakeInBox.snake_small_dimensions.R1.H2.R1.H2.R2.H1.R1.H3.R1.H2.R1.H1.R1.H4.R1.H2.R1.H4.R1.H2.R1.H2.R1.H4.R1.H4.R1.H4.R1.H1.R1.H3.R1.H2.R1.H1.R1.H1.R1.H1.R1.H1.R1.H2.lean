import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25755 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126458467762266) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 119861129461846) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 666607515802435592) (lf 14698586323) (lf 14698586323)) (lf 2056429)) (node (node (lf 1140957193) (lf 9371981903129110954012) (lf 1140957193) (lf 1140957193)) (node (lf 134152566751380) (lf 1130511267736879112) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930377) (lf 7969660049559096819724) (lf 136904298930377) (lf 136904298930377)) (lf 3277089)) (node (node (lf 10404224882845128286226) (lf 7084387493895012302902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362477601) (lf 137998776385558) (lf 4362477601) (lf 4362477601)) (node (lf 1876069) (lf 82469680611350) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 8265006124671624773776) (lf 7896161328929044070458) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502109321) (lf 137999850127398) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485263) (lf 972868785286086694) (lf 140203773485263) (lf 140203773485263)) (lf 128654940913716))) (node (node (node (lf 2483101701) (lf 128658296356966) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 123159932829786) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 882780298319003656) (lf 119311307530437) (lf 119311307530437)) (lf 1040481)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (node (lf 1107986675685277846) (lf 1130494775330652172) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224362949183415074970) (lf 76970511859724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473717)) (node (node (lf 18143888236565) (lf 8412580088802280210486) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 137999446999072) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 7969714100451206758426) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023)) (node (node (lf 6778429477) (lf 8634112156672061128762) (lf 6778429477) (lf 6778429477)) (node (lf 1053962173398221003) (lf 138000521019440) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2056437) (lf 972885277557702724) (lf 2056437) (lf 2056437)) (lf 139650191573046))) (node (node (node (lf 109960827576452) (lf 8412526031313100505116) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 7231916385199915925512) (lf 52232641470535) (lf 52232641470535)) (lf 3260681)) (node (node (lf 10182836931262867980292) (lf 125355869110316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 134700106809364) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 747678904554389524) (lf 69825364451415) (lf 69825364451415)) (lf 3178821)) (node (node (lf 990878240020267148) (lf 119858981978166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342661) (lf 134701314785316) (lf 112713432342661) (lf 112713432342661)) (node (lf 136354878750920) (lf 972870983906312228) (lf 136354878750920) (lf 136354878750920)) (lf 3416479)) (node (node (lf 3288653833) (lf 9371999937318829768768) (lf 3288653833) (lf 3288653833)) (node (lf 1062962225558880396) (lf 138001863180350) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007269) (lf 119860189937736))) (node (node (node (lf 112711552966797) (lf 8486421093999130017820) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130485978969063432) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 882780300064096264) (lf 66526426882121) (lf 66526426882121)) (lf 3277077)) (node (node (lf 47832446984211) (lf 112162266251316) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823350956091) (lf 1103469879702585366) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101296800) (lf 7969786154746709934100) (lf 15101296800) (lf 15101296800)) (lf 3375445)) (node (node (lf 87971601793174) (lf 7527136375461634375738) (lf 87971601793174) (lf 87971601793174)) (node (lf 12027736546106405347394) (lf 16442441764) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15906726093) (lf 6789167522324991524902) (lf 15906726093) (lf 15906726093)) (lf 109962706092076)) (node (node (lf 10994736881380318609451) (lf 136353133035596) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 15973605578) (lf 5460866824533992112136) (lf 15973605578) (lf 15973605578)) (lf 17114783975) (lf 125358553464916)))) (node (node (node (node (lf 548883) (lf 139652607492186) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 8634085150467459645526) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 6124994647185017716744) (lf 14430134419) (lf 14430134419)) (lf 1941725)) (node (node (lf 2214731785) (lf 6715425585324827770924) (lf 2214731785) (lf 2214731785)) (node (lf 34638441930775) (lf 1103500665089097736) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117015867454570696) (lf 6125012663782550487052) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3309863)) (node (node (lf 87421711769747) (lf 7896044233139708969014) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953452704) (lf 137999044345882) (lf 12953452704) (lf 12953452704)) (node (lf 1603336999258325028) (lf 792716002487304214) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 2885984291) (lf 8043744288718243676218) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1130504672948715562) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 96763332050992) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 102266795671606))) (node (node (node (lf 4630618117) (lf 1917034) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 8634112174264247173210) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 74773099216904) (lf 121510599237781) (lf 121510599237781)) (lf 794689)) (node (node (lf 10134659219) (lf 8043699245025388494892) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1103483073171226636) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853197) (lf 675621310382129172) (lf 14832853197) (lf 14832853197)) (lf 3408183)) (node (node (lf 1279039888305635340) (lf 109963377180726) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042054213) (lf 1130500274231050272) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 84668704079898) (lf 16040911015) (lf 16040911015)) (lf 3473779)) (node (node (lf 6912663591) (lf 9371999934020294885434) (lf 6912663591) (lf 6912663591)) (node (lf 5167996997) (lf 1103512762401538096) (lf 5167996997) (lf 5167996997)) (lf 2056439) (lf 123157785346106))) (node (node (node (lf 1155085) (lf 6863008536317934354460) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 139653278580836) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254427492562) (lf 7231952413996934955016) (lf 135254427492562) (lf 135254427492562)) (lf 3244301)) (node (node (lf 117110136283283) (lf 139649520484396) (lf 117110136283283) (lf 117110136283283)) (node (lf 136352328261814) (lf 1130500273425743892) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424395685918) (lf 81368021499924) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162439)) (node (node (lf 2214846487) (lf 9150593966940080570422) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 138000520839204) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 101159230963748) (lf 61030076604459) (lf 61030076604459)) (lf 109961632350236)) (node (node (lf 3825508361) (lf 8043699260418551283784) (lf 3825508361) (lf 3825508361)) (node (lf 1695823) (lf 138004682096702) (lf 1695823) (lf 1695823)) (lf 8523817079) (lf 136352864600136))) (node (node (node (lf 918828892453732493) (lf 8486457122796149047324) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550824099) (lf 134699301502984) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 5534689831825006821388) (lf 66526963769417) (lf 66526963769417)) (lf 3277079)) (node (node (lf 10256777044239291965458) (lf 9150548929844295155764) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 69823216705591) (lf 1130494776001740822) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 7969822183543728963604) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 10625756950164884652048) (lf 8412580091001303466042) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 1130496976098770982) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 828753595062485030) (lf 15906480301) (lf 15906480301)) (lf 128654404042796)) (node (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (node (lf 1513252360850833424) (lf 6272523563778688778248) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 16577781943) (lf 136353669906516)))) (node (node (node (node (lf 1335429) (lf 1835104) (lf 1335429) (lf 1335429)) (node (lf 129754184655018) (lf 126458199326806) (lf 129754184655018) (lf 129754184655018)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (lf 8523735103)) (node (node (lf 270353) (lf 9371756731943835041836) (lf 270353) (lf 270353)) (node (lf 65425170161703) (lf 1103512759717183496) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 720652908609404940) (lf 52232909840411) (lf 52232909840411)) (lf 3260715)) (node (node (lf 120407060603027) (lf 8486340043499488362550) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 1130504671874973722) (lf 4765294659) (lf 4765294659)) (node (lf 15906676933) (lf 82468070211606) (lf 15906676933) (lf 15906676933)) (lf 3359079)) (node (node (lf 15235080355) (lf 8486484160886587736122) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500821782594) (lf 1130514568553513002) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 974947) (lf 909828284765225016) (lf 974947) (lf 974947)) (lf 117659958689846))) (node (node (node (lf 13221568645) (lf 2080894) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 6789149491433807593480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227907)) (node (node (lf 10403111059) (lf 8265105209906579554348) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023607) (lf 1130514566540247052) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 7231817312605183361044) (lf 15101304989) (lf 15101304989)) (lf 3440955)) (node (node (lf 86322065875085) (lf 9150539923744552026166) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1103489671583268896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 765703198936973348) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481)) (node (node (lf 126455515504802) (lf 9371846814931498893376) (lf 126455515504802) (lf 126455515504802)) (node (lf 121509793849541) (lf 1103489673193881656) (lf 121509793849541) (lf 121509793849541)) (lf 2056419) (lf 139650460008506))) (node (node (node (lf 9887797121270329483268) (lf 8486322014807327686684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 9372063008604333998182) (lf 3691421747) (lf 3691421747)) (node (lf 135254427492502) (lf 828737104535552008) (lf 135254427492502) (lf 135254427492502)) (lf 3162383)) (node (node (lf 117110136283269) (lf 8412535051706494795828) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 137998641905684) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 6272640663966070390804) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 16844832804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407546245291) (lf 107756837699620) (lf 131407546245291) (lf 131407546245291)) (lf 125354795368476)) (node (node (lf 1333096279248764936) (lf 119860189937736) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 909391) (lf 138002265882694) (lf 909391) (lf 909391)) (lf 8523800663) (lf 123158993305676))) (node (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869924) (lf 1130496974085505032) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441764553) (lf 6124985642184786214924) (lf 119311441764553) (lf 119311441764553)) (lf 3277083)) (node (node (lf 117659959222418) (lf 123157382692916) (lf 117659959222418) (lf 117659959222418)) (node (lf 96114251527134608588390430) (lf 1103483073842315286) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772459235) (lf 972858889681436692) (lf 15772459235) (lf 15772459235)) (lf 3277145)) (node (node (lf 123705863954589) (lf 9371810782835944980538) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973286983) (lf 1130504672680280102) (lf 5973286983) (lf 5973286983)) (node (lf 61030076833871) (lf 7969822193439333613606) (lf 61030076833871) (lf 61030076833871)) (lf 100067638165556)) (node (node (lf 837765199746654370) (lf 126458065109076) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5839167571) (lf 7453115184498247565320) (lf 5839167571) (lf 5839167571)) (lf 1693419988264353848) (lf 125358687682646)))) (node (node (node (node (lf 1597603) (lf 128658162139236) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 747672307484622856) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140204511772910)) (node (node (lf 11879456909) (lf 7084387488397454164012) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1130485979237498892) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 7969714092754625363980) (lf 121510733373595) (lf 121510733373595)) (lf 3309873)) (node (node (lf 981886983952629915) (lf 7379562420672666271798) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13624713411) (lf 1130514567479771162) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 720660605190799386) (lf 65428391780423) (lf 65428391780423)) (lf 3441003)) (node (node (lf 55528357404707) (lf 123157785346106) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416439491) (lf 134701986070576) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 107758448312382) (lf 811059) (lf 811059)) (lf 126456051843126))) (node (node (node (lf 1122313) (lf 8412490002516081475612) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 7969741112153366380552) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 14161240211) (lf 9150566939844758159404) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 1130485979774369812) (lf 8120639541) (lf 8120639541)) (node (lf 8265136760400524181660) (lf 6125039689778361270292) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277119)) (node (node (lf 121506572181645) (lf 8486466144289054965814) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 134700912590880) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711983305) (lf 91264163037220) (lf 16711983305) (lf 16711983305)) (lf 3473785)) (node (node (lf 3288653861) (lf 123158187999296) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871693) (lf 1130522266074546232) (lf 130305886871693) (lf 130305886871693)) (lf 1859763) (lf 136352327729216))) (node (node (node (lf 112710479126669) (lf 8043618171436002656284) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405347) (lf 1130480481410842632) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603593) (lf 972852292208803848) (lf 48934106603593) (lf 48934106603593)) (lf 3293455)) (node (node (lf 954862087049461892) (lf 9371783757939645825076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 137451504287898) (lf 1103500665894404116) (lf 137451504287898) (lf 137451504287898)) (node (lf 794657) (lf 7231871355800711905300) (lf 794657) (lf 794657)) (lf 3342667)) (node (node (lf 6375858207) (lf 136351656640566) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 16844898340) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023324234498218) (lf 6308806692) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 136349911810076)) (node (node (lf 58827831877675) (lf 116561923440716) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1130534361910591562) (lf 6375989319) (lf 6375989319)) (lf 17114800375) (lf 136353133035596))) (node (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (node (lf 1387139475112755220) (lf 1130504670667014152) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136903762043081) (lf 666609714825691148) (lf 136903762043081) (lf 136903762043081)) (lf 3490077)) (node (node (lf 50029725442067) (lf 128654940913716) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356228129) (lf 1130511268676403222) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504007363) (lf 792716001010810902) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 123708011454609) (lf 8043699252721969889338) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899512329) (lf 134701315047462) (lf 4899512329) (lf 4899512329)) (node (lf 110621361574202983892762670) (lf 882796791127900198) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 119858847760436)) (node (node (lf 1053944579064422562) (lf 139652204838996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839151123) (lf 6124985639985762959368) (lf 5839151123) (lf 5839151123)) (lf 2089211) (lf 136353804124246))))) (node (node (node (node (node (lf 286725) (lf 128657491050586) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 9150566962934502342742) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7969660047360073564168) (lf 14295916739) (lf 14295916739)) (lf 2056413)) (node (node (lf 2214731789) (lf 128653330300956) (lf 2214731789) (lf 2214731789)) (node (lf 134152768102548) (lf 134699301781512) (lf 134152768102548) (lf 134152768102548)) (node (lf 1008925627905638600) (lf 666609716973174796) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326241)) (node (node (lf 10404368998033204142098) (lf 7379535399074901999670) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115288670369) (lf 1103512760656707606) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542276) (lf 6494001593950499291158) (lf 195719848542276) (lf 195719848542276)) (lf 3514795)) (node (node (lf 1008911880453079184) (lf 8043735281518988918842) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495625) (lf 1130534359494672422) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485231) (lf 1071950177185021994) (lf 140203773485231) (lf 140203773485231)) (lf 1474612))) (node (node (node (lf 4630585349) (lf 1884262) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 9150593986731289870426) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 74771488604168) (lf 119311307530389) (lf 119311307530389)) (lf 1040449)) (node (node (lf 1543675923) (lf 9371783753541599313964) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685179542) (lf 1130496974353940492) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1126020317460381850) (lf 972854491231846412) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3506485)) (node (node (lf 18143888236557) (lf 8633941017687197483062) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1103473178908606496) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911075) (lf 972862187813240858) (lf 16040911075) (lf 16040911075)) (lf 3359091)) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173263995074) (lf 1103492971191943216) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2007267) (lf 109963645616186))) (node (node (node (lf 13422895236) (lf 8486313007608072929308) (lf 13422895236) (lf 13422895236)) (node (lf 106114751766673) (lf 136354475212896) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 792708305905909768) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 10182981046450943836164) (lf 9371972904725949218860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184565) (lf 137998641692692) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451407) (lf 765693303332306964) (lf 69825364451407) (lf 69825364451407)) (lf 3195205)) (node (node (lf 990879889489035404) (lf 9150566945342316298294) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377215173) (lf 137999849668644) (lf 125908377215173) (lf 125908377215173)) (node (lf 16644882632) (lf 828759092217905188) (lf 16644882632) (lf 16644882632)) (lf 3383707)) (node (node (lf 3825524745) (lf 136352327729216) (lf 3825524745) (lf 3825524745)) (node (lf 1062970472097464460) (lf 16844898366) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007253) (lf 123158724870216))) (node (node (node (lf 774704907479523460) (lf 7896161312436369653788) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550856883) (lf 1130488177992351752) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 8781532959386884407304) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 1252030385236402194) (lf 116560312827956) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 35738356211759) (lf 1130491477466808342) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101264032) (lf 792714904586289172) (lf 15101264032) (lf 15101264032)) (lf 3391829)) (node (node (lf 1318945) (lf 7896071256936496496698) (lf 1318945) (lf 1318945)) (node (lf 12027736550504451858498) (lf 16845094948) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726061) (lf 6789194543922755797030) (lf 15906726061) (lf 15906726061)) (lf 116559775957036)) (node (node (lf 10994736881380318601250) (lf 139651667968076) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510190665) (lf 5682227753418909384712) (lf 6510190665) (lf 6510190665)) (lf 17114783959) (lf 126458065109076)))) (node (node (node (node (lf 548899) (lf 125359358771296) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 123159664394326) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 6493929528659879837704) (lf 14698569923) (lf 14698569923)) (lf 137455329968348)) (node (node (lf 3288473609) (lf 6862999537914772619308) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 1130522262853320712) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454554312) (lf 7231817308207136849932) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408169)) (node (node (lf 102815008792731) (lf 8043618185729653817398) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115221553312) (lf 1130494776270176282) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848296484) (lf 792716004097916950) (lf 195719848296484) (lf 195719848296484)) (lf 3457381)) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 138000118300714) (lf 50032947060803) (lf 50032947060803)) (node (lf 1144045712696787118) (lf 972874282844225584) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 105565330604086))) (node (node (node (lf 4630683653) (lf 136355146301546) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1071931485487136776) (lf 119311307415701) (lf 119311307415701)) (lf 3162371)) (node (node (lf 10403094675) (lf 112161729380396) (lf 10403094675) (lf 10403094675)) (node (lf 3825655861) (lf 137998105034764) (lf 3825655861) (lf 3825655861)) (node (lf 14832853149) (lf 675621314274443284) (lf 14832853149) (lf 14832853149)) (lf 3424567)) (node (node (lf 1279038238836817932) (lf 9371846809433940754486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 1103483074513403936) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 972865486348124192) (lf 16577781927) (lf 16577781927)) (lf 3506547)) (node (node (lf 10847144912193109418018) (lf 136351925076026) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5167996941) (lf 1130534360165761072) (lf 5167996941) (lf 5167996941)) (lf 2023651) (lf 128655343566906))) (node (node (node (lf 42334217805837) (lf 7084369465202851627036) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 128658296356966) (lf 105564995960976) (lf 105564995960976)) (node (lf 118761685926038) (lf 828737102924939272) (lf 118761685926038) (lf 118761685926038)) (lf 3260685)) (node (node (lf 99516339626117) (lf 9372062976718496792620) (lf 99516339626117) (lf 99516339626117)) (node (lf 136352328261812) (lf 1103483073708097556) (lf 136352328261812) (lf 136352328261812)) (node (lf 105785658223678075989245982) (lf 81368558370836) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211591)) (node (node (lf 4228128799) (lf 9371954895824997842998) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 134702522892324) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 101159767834660) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116558702215196)) (node (node (lf 3825606665) (lf 112163608428616) (lf 3825606665) (lf 3825606665)) (node (lf 647243) (lf 134703328510020) (lf 647243) (lf 647243)) (lf 8121147495) (lf 139651399532616))) (node (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550824083) (lf 137997836386312) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565960) (lf 5682263784414951669772) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326231)) (node (node (lf 118209782145171) (lf 119858847760436) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705583) (lf 1130496975025029142) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 7453367392674450538516) (lf 7181475939) (lf 7181475939)) (lf 3539285)) (node (node (lf 87046201075363972919820304) (lf 8633941019886220738618) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899528773) (lf 1103478676869480486) (lf 4899528773) (lf 4899528773)) (node (lf 1067481769849749676) (lf 7231952430489609371686) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1409068)) (node (node (lf 129204227498147) (lf 9150566961834990714964) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513262256589733904) (lf 6493884492663606050824) (lf 1513262256589733904) (lf 1513262256589733904)) (lf 16577650871) (lf 139652204838996)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 9150621006130030886998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369477) (lf 693629111821877256) (lf 48933972369477) (lf 48933972369477)) (lf 8523604031)) (node (node (lf 401425) (lf 8412535047308448284716) (lf 401425) (lf 401425)) (node (lf 93696104730989123407855654) (lf 1130534357481406472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275530) (lf 6125039685380314759180) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867)) (node (node (lf 120409073885339) (lf 8633913996089433210934) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 137999044558874) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 972859988790198294) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408231)) (node (node (lf 12013887651) (lf 8634058113476532584506) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094859710530) (lf 138000118562858) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 974931) (lf 101161378562104) (lf 974931) (lf 974931)) (lf 119858981978166))) (node (node (node (lf 10000375941) (lf 6641602571436743295004) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 9371999951612480929882) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 7231871349203642138632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3252619)) (node (node (lf 12013723795) (lf 117659287601196) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 1103500665357533196) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 693635711173345300) (lf 14832804045) (lf 14832804045)) (lf 3506491)) (node (node (lf 121506572230805) (lf 9371900852629469298742) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111478853827) (lf 134700912394272) (lf 117111478853827) (lf 117111478853827)) (node (lf 16711999717) (lf 792724797103849508) (lf 16711999717) (lf 16711999717)) (lf 3408249)) (node (node (lf 126456052375714) (lf 8265060184905422045248) (lf 126456052375714) (lf 126456052375714)) (node (lf 130305886871749) (lf 134702523007032) (lf 130305886871749) (lf 130305886871749)) (lf 2056403) (lf 125357211287616))) (node (node (node (lf 9887797121271134814221) (lf 100066027552796) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (node (lf 135254360342678) (lf 8781478916191355863048) (lf 135254360342678) (lf 135254360342678)) (lf 3211535)) (node (node (lf 810733704834072708) (lf 100067638165556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629418) (lf 1103489670777962516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794719) (lf 6494001592850987663380) (lf 794719) (lf 794719)) (lf 3342663)) (node (node (lf 6375596059) (lf 9150620988537844842550) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 134703328296996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962027) (lf 972885277557686308) (lf 131407411962027) (lf 131407411962027)) (lf 126454307012636)) (node (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 16845094982) (lf 5302214727) (lf 5302214727)) (lf 7986798679) (lf 125358016593996))) (node (node (node (lf 1433745) (lf 8486484144393913319452) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869908) (lf 1103478674856214536) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136903762043093) (lf 6272559594774731063308) (lf 136903762043093) (lf 136903762043093)) (lf 3293467)) (node (node (lf 117659959279767) (lf 125356405981236) (lf 117659959279767) (lf 117659959279767)) (node (lf 96114251522628260181950494) (lf 134700241240086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 693636810148102166) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 123708011454623) (lf 7527172404258653405242) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528713) (lf 137999849865254) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324303) (lf 828753597209968678) (lf 69826438324303) (lf 69826438324303)) (lf 105565196386356)) (node (node (lf 1053937981860438178) (lf 9150621005030519259220) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6107603027) (lf 5682263782215928414216) (lf 6107603027) (lf 6107603027)) (lf 16712130745) (lf 126458199326806)))) (node (node (node (node (lf 106663500726404) (lf 1867876) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 9372062999808240975958) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 765686706262540296) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114808566)) (node (node (lf 10805715081) (lf 7527109346167288709164) (lf 10805715081) (lf 10805715081)) (node (lf 135801968320663) (lf 1130488178260787212) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 747674506507878412) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3375413)) (node (node (lf 981886983818403986) (lf 7527136373262611120182) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161584323) (lf 137999044821018) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 6125039693076896153626) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 55528894275619) (lf 9371954898024021098554) (lf 55528894275619) (lf 55528894275619)) (node (lf 129206509461699) (lf 138000520953904) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 118753161953342) (lf 679987) (lf 679987)) (lf 128655075131446))) (node (node (node (lf 1188989885118226436) (lf 94568469331996) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1450033) (lf 9371972933313251541088) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 8781397851398063046664) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 8412724198492798189612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 1130488178797658132) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034775) (lf 7231844334202947633172) (lf 53332690034775) (lf 53332690034775)) (lf 3309887)) (node (node (lf 720662262378037388) (lf 117659958689846) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 137999447474208) (lf 125908377182403) (lf 125908377182403)) (node (lf 136354878750920) (lf 909818389160312868) (lf 136354878750920) (lf 136354878750920)) (lf 3539321)) (node (node (lf 3825524773) (lf 9371954901322555981888) (lf 3825524773) (lf 3825524773)) (node (lf 121509793800333) (lf 138001058086968) (lf 121509793800333) (lf 121509793800333)) (lf 1728691) (lf 112163608428616))) (node (node (node (lf 95118293049477) (lf 8043645193033766928412) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1103463281693196296) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 882780298453483528) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 7822230220957683957892) (lf 8412580087702768582708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 137451504222362) (lf 137998642167828) (lf 137451504222362) (lf 137451504222362)) (node (lf 123709890961569) (lf 747678906701889556) (lf 123709890961569) (lf 123709890961569)) (lf 3178833)) (node (node (lf 10805829787) (lf 139650191573046) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 134703730999332) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224435015574619766954) (lf 130849266253860) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 139648446742556)) (node (node (lf 58827831894059) (lf 117661435084876) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 138003205570648) (lf 7449731143) (lf 7449731143)) (lf 16712130791) (lf 117661971955796))) (node (node (node (lf 1695919) (lf 8486529180390187106332) (lf 1695919) (lf 1695919)) (node (lf 101716973740181) (lf 134699301715976) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622493385) (lf 7231790286609372577804) (lf 123709622493385) (lf 123709622493385)) (lf 3178785)) (node (node (lf 50031738724379) (lf 9150639001836842729524) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 134700241305622) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 828744798566645782) (lf 15504007331) (lf 15504007331)) (lf 3211615)) (node (node (lf 864779649745649808) (lf 8486421110491804434490) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166948361) (lf 137999849930790) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485287) (lf 7969876236634862157862) (lf 140203773485287) (lf 140203773485287)) (lf 123157382692916)) (node (node (lf 1417261) (lf 8265123247394833252438) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 6272559592575707807752) (lf 6107586627) (lf 6107586627)) (lf 2056427) (lf 139652339056726))))) (node (node (node (node (node (lf 548869) (lf 1785946) (lf 548869) (lf 548869)) (node (lf 1351106279510458404) (lf 9371927891819419615318) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 666607517949919240) (lf 14295916691) (lf 14295916691)) (lf 2007277)) (node (node (lf 3288473613) (lf 136349911810076) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 137997836664840) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 8781316788803793485836) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227943)) (node (node (lf 10404369013426501156891) (lf 7527109351664846848054) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953518256) (lf 1130534358420930582) (lf 12953518256) (lf 12953518256)) (node (lf 195719848542244) (lf 6789149499130388987926) (lf 195719848542244) (lf 195719848542244)) (lf 3375461)) (node (node (lf 1008911880453062800) (lf 8486457139288823463994) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564270217) (lf 1103478677137915946) (lf 14564270217) (lf 14564270217)) (node (lf 1144045712696983758) (lf 882802288551772208) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 136351522422836))) (node (node (node (lf 1409392645) (lf 136354877866086) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 9371954915616207143002) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 909801896485879816) (lf 117112149942421) (lf 117112149942421)) (lf 991329)) (node (node (lf 1812111379) (lf 8412580083304722071596) (lf 1812111379) (lf 1812111379)) (node (lf 1107986125593821334) (lf 1103478675124649996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 6789149493632830849036) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 15944730714125) (lf 9150449851752004452406) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 1130494776672829472) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007335) (lf 6789149501329412243482) (lf 15504007335) (lf 15504007335)) (lf 3391859)) (node (node (lf 55528357404677) (lf 9371981919621785370682) (lf 55528357404677) (lf 55528357404677)) (node (lf 1053962173398212802) (lf 1130514568956166192) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2007251) (lf 116560715481146))) (node (node (node (lf 13422952585) (lf 98966515908636) (lf 13422952585) (lf 13422952585)) (node (lf 864788446912544912) (lf 139653010145376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 7969786148149640167432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765)) (node (node (lf 99516339626131) (lf 128654404042796) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 1130494775867523092) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105784551419033653416149022) (lf 792714901499183124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227973)) (node (node (lf 1302559) (lf 9371927874227233570870) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 138000118136868) (lf 117111478853765) (lf 117111478853765)) (node (lf 16644866248) (lf 96761721258020) (lf 16644866248) (lf 16644866248)) (lf 94568469331996)) (node (node (lf 3825606693) (lf 139650862661696) (lf 3825606693) (lf 3825606693)) (node (lf 8707854107422429315212) (lf 138002265882686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007221) (lf 128656283091016))) (node (node (node (lf 918820095555379332) (lf 8043735265026314502172) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282388643) (lf 1103469878763061256) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 972852292208869384) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 1252047977422446610) (lf 8265105214304626065460) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 69823350956087) (lf 134700241027094) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709823844512) (lf 7231952420594004721684) (lf 123709823844512) (lf 123709823844512)) (lf 3424597)) (node (node (lf 53330676293661) (lf 8043645209526441345082) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854519879) (lf 134706147213348) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15906676941) (lf 792724798580326438) (lf 15906676941) (lf 15906676941)) (lf 117659287601196)) (node (node (lf 102816082665643) (lf 117661971955796) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510157841) (lf 5903588682303826657288) (lf 6510157841) (lf 6510157841)) (lf 17114783927) (lf 128657088397396)))) (node (node (node (node (lf 1161964990027153412) (lf 126458870415456) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577741) (lf 9150593984532266614870) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 7231799291609604079624) (lf 14698569875) (lf 14698569875)) (lf 2089087)) (node (node (lf 139273) (lf 7084360466799689891884) (lf 139273) (lf 139273)) (node (lf 34638307680295) (lf 134699301978120) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 693631313126834188) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 120407194837147) (lf 8264979114614571089974) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115221553312) (lf 1130496975293464602) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676963) (lf 7969822184643240591382) (lf 15906676963) (lf 15906676963)) (lf 3506533)) (node (node (lf 11476983971) (lf 9371909862027747311674) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1130511270018580522) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712428351662) (lf 972878680487870520) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 112162400469046))) (node (node (node (lf 9463472261) (lf 139653681234026) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 9150621008329054142554) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 6272640657369000624136) (lf 121510330671253) (lf 121510330671253)) (lf 3187075)) (node (node (lf 12013707411) (lf 8412670155297269645356) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 1130511268005314572) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305045) (lf 693635708891643924) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 88521223397525) (lf 112162400469046) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021381) (lf 134700912328736) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526567) (lf 87967238750240) (lf 131407143526567) (lf 131407143526567)) (lf 3539315)) (node (node (lf 127005875298467) (lf 139650460008506) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 134702522941496) (lf 42336231399437) (lf 42336231399437)) (lf 2023635) (lf 1523770))) (node (node (node (lf 9887652997286160605188) (lf 8264961085922410414108) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105564995944592) (lf 136354877866086) (lf 105564995944592) (lf 105564995944592)) (node (lf 1108004270019068054) (lf 7453313342881852227592) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293453)) (node (node (lf 117108525670533) (lf 6863008549512073887796) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 1130504671472320532) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 972858889278357524) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 6375612447) (lf 125356540198966) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 138001057775652) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 972878680487821348) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 117658213859356)) (node (node (lf 1333096279248781348) (lf 116561655005256) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 647239) (lf 138001863393348) (lf 647239) (lf 647239)) (lf 8121147479) (lf 116561923440716))) (node (node (node (lf 253969) (lf 9150539909450900865052) (lf 253969) (lf 253969)) (node (lf 1482805) (lf 1103473177297993736) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498056) (lf 5903624713299868942348) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3162395)) (node (node (lf 100066162565266) (lf 9150566944242804670516) (lf 100066162565266) (lf 100066162565266)) (node (lf 96111964126363120197550110) (lf 1103478675795738646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 7969876226739257507860) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 10625756967207516225552) (lf 105565599039546) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964805) (lf 1130500274633703462) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 828753595599355942) (lf 1957999) (lf 1957999)) (lf 136350985551916)) (node (node (lf 129205167038635) (lf 123159530176596) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513262256589701136) (lf 7231754255613330292744) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 2039929) (lf 119861129461846)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (node (lf 129753983303820) (lf 128657222615126) (lf 129753983303820) (lf 129753983303820)) (node (lf 46734814781461) (lf 6125012661583527231496) (lf 46734814781461) (lf 46734814781461)) (lf 69826438225983)) (node (node (lf 9731940489) (lf 100067101294636) (lf 9731940489) (lf 9731940489)) (node (lf 93696104703966975552176150) (lf 1103463281961631756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224275482) (lf 7231844329804901122060) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440941)) (node (node (lf 837756402579759250) (lf 102266795671606) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5570617411) (lf 1130511268944838682) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 82469680824342) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 15235113123) (lf 119859250413626) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519692063694914) (lf 1130534359763107882) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 974899) (lf 1071957873766481976) (lf 974899) (lf 974899)) (lf 123157516910646))) (node (node (node (lf 13221601413) (lf 6862963500321660567580) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 747672309632122888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 14161207443) (lf 9150548925446248644652) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 137998105296908) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 7969687075554907602964) (lf 14832803997) (lf 14832803997)) (lf 3211583)) (node (node (lf 121506572230797) (lf 8043744286519220420662) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571876035) (lf 137999447277600) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023753) (lf 828753594659684388) (lf 15504023753) (lf 15504023753)) (lf 3424633)) (node (node (lf 126456052433063) (lf 8265123235300205346880) (lf 126456052433063) (lf 126456052433063)) (node (lf 112713566560397) (lf 1130514569493037112) (lf 112713566560397) (lf 112713566560397)) (lf 2056371) (lf 128655746220096))) (node (node (node (lf 9887797121271134789636) (lf 9371765730346996776988) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3557187619) (lf 139653681234026) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 882780298319216648) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 954848892909928580) (lf 9150404814656219037748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 137998641971220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 6789149498030877360148) (lf 6510338081) (lf 6510338081)) (lf 3195211)) (node (node (lf 4228112407) (lf 9371981917422762115126) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 138001863180324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411765419) (lf 107758448312356) (lf 131407411765419) (lf 131407411765419)) (lf 128653330300956)) (node (node (lf 58827026571307) (lf 126457259802696) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 138004682096710) (lf 6375989323) (lf 6375989323)) (lf 7986798647) (lf 126457528238156))) (node (node (node (lf 1695889) (lf 9371927859933582409756) (lf 1695889) (lf 1695889)) (node (lf 11363446580124630417428) (lf 1130500272620437512) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123709622509769) (lf 6493920523659648335884) (lf 123709622509769) (lf 123709622509769)) (lf 3326235)) (node (node (lf 963870386419851410) (lf 9150611980239078457396) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 137998776123414) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 693636812295585814) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 106113677893777) (lf 8043681238323460374586) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964745) (lf 1103489671985922086) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 8781478932684030279718) (lf 69826438291535) (lf 69826438291535)) (lf 109963242962996)) (node (node (lf 1053944579064430763) (lf 128657088397396) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6107619411) (lf 5903624711100845686792) (lf 6107619411) (lf 6107619411)) (lf 16711884985) (lf 128657222615126)))) (node (node (node (node (lf 872488965) (lf 136354743648356) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 8412724223781565628506) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 792708304429416456) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17114808558)) (node (node (lf 11879456905) (lf 8043618180232095678508) (lf 11879456905) (lf 11879456905)) (node (lf 828762948696850582) (lf 1130491476795719692) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020867820241050) (lf 792710503452672012) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3391797)) (node (node (lf 981886983952621714) (lf 8043645207327418089526) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15235326147) (lf 1130534358689366042) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 7231844337501482516506) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 3557138469) (lf 125356808634426) (lf 3557138469) (lf 3557138469)) (node (lf 981897982156300482) (lf 1103489672657010736) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1666396739890462770) (lf 6308806718) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1490998))) (node (node (node (lf 9664798852) (lf 6715425576528734748700) (lf 9664798852) (lf 9664798852)) (node (lf 4362477613) (lf 126458870415456) (lf 4362477613) (lf 4362477613)) (node (lf 52232775720983) (lf 6494019600652427411464) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1103469879568367636) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701915) (lf 720657308937617428) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 9150548930943806783542) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747322053) (lf 1103512761327796256) (lf 117111747322053) (lf 117111747322053)) (node (lf 16644882660) (lf 972868784883023908) (lf 16644882660) (lf 16644882660)) (lf 3187075)) (node (node (lf 2617548809) (lf 9371972915721065496640) (lf 2617548809) (lf 2617548809)) (node (lf 1062970472097464516) (lf 1130534360702631992) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9224480056518695862450) (lf 116561655005256))) (node (node (node (lf 112710479093893) (lf 9371810766343270563868) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550840499) (lf 1130484879457419272) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 7453367386077380771848) (lf 53332287348809) (lf 53332287348809)) (lf 3195157)) (node (node (lf 954862087519248516) (lf 109963242962996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1126002723126591642) (lf 1130534358286712852) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101296856) (lf 7969741118750436147220) (lf 15101296856) (lf 15101296856)) (lf 3244369)) (node (node (lf 10805829783) (lf 9372062982216054931510) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 138002265882660) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224444022773874507946) (lf 972888576092618788) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 98967589650476)) (node (node (lf 10994520702001000833058) (lf 123158993305676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 7449862223) (lf 1130534362850115672) (lf 7449862223) (lf 7449862223)) (lf 16712130775) (lf 119860995244116))) (node (node (node (lf 113261375897744) (lf 8634112140179386712092) (lf 113261375897744) (lf 113261375897744)) (node (lf 134152768102578) (lf 137997836599304) (lf 134152768102578) (lf 134152768102578)) (node (lf 136904298930389) (lf 666609715362562060) (lf 136904298930389) (lf 136904298930389)) (lf 3211553)) (node (node (lf 50031738740763) (lf 136351522422836) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592305) (lf 137998776188950) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 82467533127702) (lf 15772442787) (lf 15772442787)) (lf 3277151)) (node (node (lf 1008894837821505680) (lf 112162668904506) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973286921) (lf 1130514568285077542) (lf 5973286921) (lf 5973286921)) (node (lf 131407411994831) (lf 972868784883286054) (lf 131407411994831) (lf 131407411994831)) (lf 125356405981236)) (node (node (lf 26941055131685) (lf 8412697199984778100822) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 6493920521460625080328) (lf 6107586579) (lf 6107586579)) (lf 2056411) (lf 123159932829786))))) (node (node (node (node (node (lf 286739) (lf 136354072559706) (lf 286739) (lf 286739)) (node (lf 1351104630041640972) (lf 8412724221582542372950) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 675614713312362504) (lf 14698602707) (lf 14698602707)) (lf 2007261)) (node (node (lf 139277) (lf 139648446742556) (lf 139277) (lf 139277)) (node (lf 34638441930791) (lf 1130514566271811592) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018962530504) (lf 693631310845132812) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3260711)) (node (node (lf 10404369013426501148690) (lf 7822257256844736544822) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953518240) (lf 1130491477735243802) (lf 12953518240) (lf 12953518240)) (node (lf 1603336999258325028) (lf 7969741119849947774998) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (node (lf 118760746287240) (lf 1130500274902138922) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144045712696983726) (lf 882802288686039088) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 139650057355316))) (node (node (node (lf 2483134469) (lf 139653412798566) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 9371972930014716657754) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 972852292208590856) (lf 121510599237829) (lf 121510599237829)) (lf 991297)) (node (node (lf 1812127763) (lf 9371810775139363586092) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 1130500272888872972) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 7453250294686092181516) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 18143888187405) (lf 9371810780636921724982) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 1130496975696117792) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577847527) (lf 828746998529589274) (lf 16577847527) (lf 16577847527)) (lf 3424627)) (node (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 138000521216048) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 117660227125306))) (node (node (node (lf 109960827576452) (lf 9371756723147742019612) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995961004) (lf 136354743648356) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311441748119) (lf 828737102388068360) (lf 119311441748119) (lf 119311441748119)) (lf 3195149)) (node (node (lf 117108525670547) (lf 136350985551916) (lf 117108525670547) (lf 117108525670547)) (node (lf 136351858475188) (lf 1130496974890811412) (lf 136351858475188) (lf 136351858475188)) (node (lf 105785658228184424664121374) (lf 828743699055018004) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342661)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 134701985955876) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 972874282441244708) (lf 1925227) (lf 1925227)) (lf 100066027552796)) (node (node (lf 3288637449) (lf 9372062987713613070400) (lf 3288637449) (lf 3288637449)) (node (lf 1062970472097415308) (lf 16845094974) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023543) (lf 1638472))) (node (node (node (lf 918828891648401540) (lf 8265096193911231774748) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 1130491476527284232) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 972852292611670024) (lf 66526426865737) (lf 66526426865737)) (lf 3227927)) (node (node (lf 1252047979033116695) (lf 117659824472116) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638576148527) (lf 137998775910422) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 828743699994705940) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 10625612834976808796176) (lf 8265006138411358617658) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027736550504854511682) (lf 138004682096676) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906676909) (lf 7969786164642314584102) (lf 15906676909) (lf 15906676909)) (lf 125355869110316)) (node (node (lf 129204361732267) (lf 9150548947436481200212) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644405983100600336) (lf 630578717038575624) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 16577781975) (lf 1736788)))) (node (node (node (node (lf 1204357) (lf 128657893703776) (lf 1204357) (lf 1204357)) (node (lf 96768634470540) (lf 9371972927815693402198) (lf 96768634470540) (lf 96768634470540)) (node (lf 8043744303020015894674) (lf 675614715594063880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523735135)) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 137997836861448) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 7969687071156861091852) (lf 52232909905947) (lf 52232909905947)) (lf 3195179)) (node (node (lf 102814874558611) (lf 8412553067204515938358) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 1130500273828397082) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 8781478923887937257494) (lf 15369789637) (lf 15369789637)) (lf 3539301)) (node (node (lf 12013854883) (lf 8265123232001670463546) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 138000118366250) (lf 58829979607107) (lf 58829979607107)) (node (lf 9372022478413690945710) (lf 882806686732550200) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 116560447045686))) (node (node (node (lf 10000343173) (lf 2031736) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 9371981937213971415130) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 6494001586253917896712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195139)) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 137998105100300) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 6125012668180596998164) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 88521223397517) (lf 116560447045686) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 137999447212064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 6789149504627947126816) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 100067236438178) (lf 9372062984415078187066) (lf 100067236438178) (lf 100067236438178)) (node (lf 5167947789) (lf 138001057824824) (lf 5167947789) (lf 5167947789)) (lf 2023603) (lf 136351925076026))) (node (node (node (lf 9887797112474236461060) (lf 8412535038512355262492) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 7969822176946659196936) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326221)) (node (node (lf 117110136348821) (lf 7896026217641687826484) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115739) (lf 134700107022356) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338137) (lf 81370168983572) (lf 6510338137) (lf 6510338137)) (lf 3260743)) (node (node (lf 2080595991) (lf 9371972910223507357750) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 16442179620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407546245323) (lf 118753161887780) (lf 131407546245323) (lf 131407546245323)) (lf 119857237147676)) (node (node (lf 1333096278577676296) (lf 117661166649416) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 778319) (lf 1130534361507938372) (lf 778319) (lf 778319)) (lf 8121147447) (lf 117661435084876))) (node (node (node (lf 1216014783430770704) (lf 8043744272225569259548) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 31339638464533) (lf 1130494775062216712) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 666609713080860684) (lf 123709622509781) (lf 123709622509781)) (lf 3195163)) (node (node (lf 117658348609682) (lf 9371927873127721943092) (lf 117658348609682) (lf 117658348609682)) (node (lf 96114251527134608856825886) (lf 1130500273559961622) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 81370169262100) (lf 15504023779) (lf 15504023779)) (lf 3178841)) (node (node (lf 106113677910173) (lf 9150449853951027707962) (lf 106113677910173) (lf 106113677910173)) (node (lf 40136939708425) (lf 1103483074916057126) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 7453313359374526644262) (lf 69826438324327) (lf 69826438324327)) (lf 139649520484396)) (node (node (lf 129205167022243) (lf 9150593983432754987092) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 630578719320277000) (lf 1728595) (lf 1728595)) (lf 8120901689) (lf 123159664394326)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (node (lf 129754184654988) (lf 136353804124246) (lf 129754184654988) (lf 129754184654988)) (node (lf 48933972254741) (lf 6789095448238279049224) (lf 48933972254741) (lf 48933972254741)) (lf 140204511772910)) (node (node (lf 10805715085) (lf 9150404810258172526636) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 1130484879725854732) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 720652910891106316) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457325)) (node (node (lf 981871590655615122) (lf 9150422830154240180278) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 6644359235) (lf 137999044624410) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 882787995034877974) (lf 61029808365639) (lf 61029808365639)) (lf 3391851)) (node (node (lf 1017911383730471075) (lf 9371927876426256826426) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 129207314784459) (lf 1103483075587145776) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 107756837699646) (lf 811091) (lf 811091)) (lf 125356540198966))) (node (node (node (lf 13221666949) (lf 7527046286976412385308) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 7453232278088559411208) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3318163)) (node (node (lf 12013756563) (lf 119858310889516) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 1130534357749841932) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832738461) (lf 720657306655916052) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 88521223348365) (lf 8265105215404137693238) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 1130514567882424352) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999689) (lf 91263626166308) (lf 16711999689) (lf 16711999689)) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 9371927879724791709760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793849485) (lf 1103500668310323256) (lf 121509793849485) (lf 121509793849485)) (lf 1859795) (lf 1572928))) (node (node (node (lf 95118293082253) (lf 7527109337371195686940) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 139654620758136) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 74771488817160) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 954862087519248530) (lf 102266661453876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 137451504287914) (lf 1130514567077117972) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510288929) (lf 747678906165018644) (lf 6510288929) (lf 6510288929)) (lf 3244363)) (node (node (lf 6375596055) (lf 9371999931821271629878) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 16442245156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234498250) (lf 118753161953316) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1277980)) (node (node (lf 58826892337187) (lf 139651399532616) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 138002266046538) (lf 7449731147) (lf 7449731147)) (lf 7986667575) (lf 1671244))) (node (node (node (lf 1433759) (lf 8486511165991677591580) (lf 1433759) (lf 1433759)) (node (lf 1387137825643986964) (lf 1103483072902791176) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930391) (lf 6789068428839538032652) (lf 136904298930391) (lf 136904298930391)) (lf 3375389)) (node (node (lf 1269787) (lf 9371972909123995729972) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 1103489670912180246) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772475619) (lf 747680004066017302) (lf 15772475619) (lf 15772475619)) (lf 3440987)) (node (node (lf 123708011454621) (lf 9371846811632964010042) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286981) (lf 1130511269750145062) (lf 5973286981) (lf 5973286981)) (node (lf 13503584176538181550126) (lf 972868784883220518) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 117659824472116)) (node (node (lf 1053944578930204834) (lf 136353669906516) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5839151171) (lf 666607514057605128) (lf 5839151171) (lf 5839151171)) (lf 1121531563521802424) (lf 1753174)))) (node (node (node (node (lf 1409359877) (lf 139653278580836) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 8634085152666482901082) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 828737101985251336) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1040505)) (node (node (lf 11879587985) (lf 8412553061706957799468) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277862) (lf 137998104821772) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126020867820175514) (lf 882782497342259212) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3424565)) (node (node (lf 1286173) (lf 8265006136212335362102) (lf 1286173) (lf 1286173)) (node (lf 1017928978064244931) (lf 134700912115744) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13208400242012121219110) (lf 720660607472500762) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935)) (node (node (lf 6778363941) (lf 9371972912422530613306) (lf 6778363941) (lf 6778363941)) (node (lf 1053955576194228418) (lf 134701986136112) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2023669) (lf 118753564753982) (lf 2023669) (lf 2023669)) (lf 136351656640566))) (node (node (node (lf 109960827576452) (lf 7527082315773431414812) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 9150621011627589025888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 6789194527430081380360) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 46732801187861) (lf 9150593961442522431532) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 1130491477332590612) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 7969714097152671875092) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 990879889489084556) (lf 9371909859828724056118) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840344261) (lf 1130534359092019232) (lf 125907840344261) (lf 125907840344261)) (node (lf 15436906696) (lf 1071947978161569828) (lf 15436906696) (lf 15436906696)) (lf 3219847)) (node (node (lf 3825606695) (lf 128655746220096) (lf 3825606695) (lf 3825606695)) (node (lf 990904631520952460) (lf 134703328297022) (lf 990904631520952460) (lf 990904631520952460)) (lf 2040053) (lf 117661166649416))) (node (node (node (lf 112711552835717) (lf 7527172387765978988572) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 1103464381204840456) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 7969876220142187741192) (lf 66526963769431) (lf 66526963769431)) (lf 3227925)) (node (node (lf 1237015) (lf 9371846808334429126708) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 1130488178931875862) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844512) (lf 747678908312502292) (lf 123709823844512) (lf 123709823844512)) (lf 3342673)) (node (node (lf 10671579287) (lf 7379562422871689527354) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512367419458) (lf 134704670638116) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15906726117) (lf 118753564753956) (lf 15906726117) (lf 15906726117)) (lf 100067101294636)) (node (node (lf 10994736874783114616866) (lf 126457528238156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 16040714443) (lf 138004682096734) (lf 16040714443) (lf 16040714443)) (lf 16712130743) (lf 123159530176596))) (node (node (node (lf 1187857) (lf 9150620974244193681436) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 1103489669972656136) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762026697) (lf 7453151215494289850380) (lf 136903762026697) (lf 136903762026697)) (lf 3244321)) (node (node (lf 50031738707987) (lf 139650057355316) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592289) (lf 1130514567211335702) (lf 4362592289) (lf 4362592289)) (node (lf 8634112179769926238370) (lf 972859988789985302) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163)) (node (node (lf 1008911880453079196) (lf 9371864826031473524794) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564270277) (lf 134701315244070) (lf 14564270277) (lf 14564270277)) (node (lf 131407411994799) (lf 91265773912102) (lf 131407411994799) (lf 131407411994799)) (lf 126455917625396)) (node (node (lf 26941055131661) (lf 8634058128869695373398) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 6789068426640514777096) (lf 14430150867) (lf 14430150867)) (lf 2056379) (lf 125358956118106))))))
set_option maxRecDepth 524288 in
private def p25755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c0374e1d85a201bc70e810088a301bc1f684510ca13a760448081164a3a745504ed9814a028c5858e0b15d13b5e5c382d117353b4e0408ed29dab007c5614ed3809a00ec768c63f0c913b3e16881dc9d9b0fd425d84949d9712ec51d41cd839a1a3439c4ec19c0602ac0a14eb18c0217ec2ff8ea1842e085411781f89c7b17ec2ff8ebe95772cec30a882d8b162cfa3dac61f10591eae40187b51d621eaa357c7410d5d23e6044814902ce038c71e867e8d231c7434847ab8f56382c40185b50b520a823d5cec111f22c4c18487aa91f323e455d8ea114c63b260178dc89c6f14a411c8e369d8323e455d89c114c63a8676088030b6a16a42fc85fb1d420a841608ebc9d433b044018ea105322c440e48b089d4317ec2fc882d100616d42d4829f05823a82763c09f04953b1636f8ec38d7a193a760cb130f5717e42fd85ff0f55193634986ff0c9923e647c87b58bf217ec41686230f691eae41687ab05c21ed275fc18d046a07e247cc80311f23ac61608eb09d7b3a8441647558f021f9405f875491f3200c05e8ebd162223e41378b089d7b16842da82bd04fd3aee580861516093ae611881ae8d1b1c843464eb786e638260378e0900753ad6007802d1d57050c08d48039d56200c2fc85fb0f360ba44164eb380e2390a756c1c716113aae2ff85fb0f55200e2fd879b1d56200c2fd87b4900716842fe85b50bfe200c5898baf060e056c756811d015609fa401ceb31d4a0b1c06f8803178d3ace1618eb19d5217ec7504eaf8a5206d2756c5fb05561e0237ac7410de923e62fd88f89d5317e42fd882c900717f42d485f90bf616cc4168803097a13044078ea90fe93aae2fc85fb0c4620b2754c47708991cd639b87349d4f19640374ea59626382c57a46e38e821b8a6dfc25304e5270604e8e4292af07e45c5492385ea17ec2ff89231d4a36fa491c5f90bf6248c16f82e91381248e2fc85fb12ae0b844914ea585ca244a751c25304e13a7e2fd85ff1d3d3a8630f882a9d3f07dc0fa801500ee380a74ec15b1c49382e0af8e0a9d3317f42ff8e989d3717f42ff801d003e2aac5688e99815604c408d4e33812e38ca74bcb0d0a922c626dbcdb714c53a562fc85fb0a52161a749c31300193a461ec8b7a9d1f071c5a14e8d812a398a745c5f90bf6162a703c0711c0d3a267448e8b152e048454d4e8b824e048c55d4e89957e2c1c0928a9c9d0301d42c54e378bf217ec2c345759c6e195c343806f0aea06aa70dc06f1c361a3a73ace811cea2a8a743c18b0a3606aa742c08b010a2962741c1b9038229aa740c20303fe2d1273fc67f0c7f1cbc31f4e7d89222e0273dc06f1c7603a273cc44317011ab63a186ac9cef023c0458a669ceb07f454f4e7396fa146c5e84e718e7e191a737cb0b0a362c5a736c5051c23167470887048c1f183c5194e6b8e7e1a3a734c1770619399e037804f1ccb194439e86449cc700b40314e61807e397e301802d005e050272ec3d707b62f4231cc6d300de18e432d4e5b8caa01ba72cc06f06c2195472bc72f0d9939561898e5388860d9a728c51b06c1393e00a81f89c9b38945944e4b87b62e82724c549062612441ca4e47904620c42b788288d331a6403746338c66391633380e29c8700bc01e4e41805e375a71fce3b00dd38e671c806e9c7b1cbc3334e3b8cce1cbc32a4e398cae38de6e980e28d33196411f86378c6e1a6271ac54915fd38ce09b8e068cc71cf43314e099c1218ea718c71d0ce12d565aa8a6b06de2d62717c51506cd38b617a81669c5711240774e29835e0a140714e27829e038a712c12f1c2d388e39f866e9c4338145ef4e1f874e0ed45ea8bcf06220dac3168bde8d931cf4364462d879a054c03786510caa18b431986db0d9a0f9c25d835e9c3b19bc70dc73f0ca538660b3806f1c1219ea70bc5ff0bfa046270ac0950079384e05480ec8cbb1cfc32e4e118e861c8a344c6370d11383e016803c8e2f1d0438b4e0b8bfe17f47054e0d8702010a705c0b10239382639e86509c0f00cc0314e0587b22f52701c5ff0bfa0472700c61f119137fe2e1833d096610ba6facdf50d5937f60c781910b79016602c83c69bf71ccc34ec7410d3937e62e2825b04fd37de2ef85bf058217da353c7430d4d37d63a1869a8e4f0fcc20d46f38e4e1672372c7370dc919de37987430ced18662fc85d90c3137ce37c87030d6537c63a186f29bdf05dc2724ded892a167437b87370e4d37ae2ff82d905b609a40f9469f8e6e1a7a6f4c3f50929379e0ca823703e5379611a81f287fb0fcc1fe832f001a1b0439e862a9bc711646f0c3f10831377e007801706a1377605480d285bb17fc16e4ddb8bf2182a6ecc07500f205f26ebc09b007d37563678dd38e3a19a26e8c25d04f9373e04d815d02f533be2d585b7089932ae6788cab087e33ba6e6c3cb07d5372e04d815d02f9372604d803c9b8f026c1c0803e9b8b02a406a4185895e0f1a0bfc18500e205fa6e1c5690c1537062df85d90bed36fe2fc85fb0bfe26a26dec09f1b770c0c1254db987ce1b24228c73d0db5112e22885ad089536de5438491151d36d62dd85a504f936ce2b485b30b4a36c625b860a9b5f08dc0fa4dad831a07c2383c7410e0d36ae1c68496817302e408b4da79b4e27b46d4c45b1415369e22f846513c9369620184050035368e0c68235036d) (q (ReplayFast.packedGroup 6 0x7724abc28f0bf2247417087a0923b17fc3c4467d81be075403c80770bfa16d42d485f90bf617fc2d98b0b054a2dcc5c0867d11f212445be83a516f6114c00c844303f22da4168890905ca263247cc5fd0bf217fc55d82df05ca265a33ec07700f217e42fd867d11f11ec62fe85f90bfe24744db82e912c919f65c08b7303aa2c2c2fc85ff0c2a19f45b482d10f6119f60b08b25170201dc06f8b730c2a16d42d482a503aa2c2c03c85fd0bf217ec2ff81f900320e945a18b7d092226dc4a2828916e20c0c33e48f98b162e0a416c1fb1c0d1ade16882ec8d0f01e403b8e8a8b1f01dc2fd85ff030e062c4ab416182c6037c0ea816085c7007417145718a2a163a171c123009907560a280770bfa16d42d485fb0bfe382c0ad857115c60b8c0ea82a51d3a2dcc5c08b251c0a2ddc5b48e9f03f207ec00a811b023e1a1c17d8abb16da1adc770871d1542192c02646879c0a3a740b388f90d023b6438e8ac50c963a640268aa083ab20b457c8e3d05c62b8c0ad814503aa2e2c59380891c5a01bc32a86870e5e00047224e2d9c7a01e403b85f90bf608b42c58b948d0f2b8c0ad8e3d164e02245c582e3028a01c403b85fd0bfe194432a873d0e5e191433d866701c638b405082f505f6046c5c3811f048a1a1c0fd804c83ab02341718ae3028a07540008e9b01c6089471f41d5811a20b41718ae3028a01e403b85fd0bf617fc0ea811b002a005c05083a501c619a438e86570d9e01bc11281b1178a145472a8bc283ab056c01c81d51de6075455f811f105a0b8c57180f70f56056c0a2806f0ca2195432b86870e7a1cbc38e8e910cf6199c35c81ff03b2039c5948b9b02d212fc1794abf844a086c5cd41d5823e051403c80770bf217ec0ea808d0d0e01bc11282270b162f22343c2e315c6056c0a286510caa1cf4397867b0cce038c05186871c5a18a40b44687953a3a6455f41d5823e38f407b87ab02b6051402480811d220754100806f0ca21cf433d86869d23020441682e315c6051402686490c8e1cbc39f86670ca6039c03784431c4308945e1482d9c7a0b8c571815b028a01c403b85fd0bfe2f1c59d8b9301120894416806f0ca2195439e872f0c8a19ec3338e2d01c60bd417d80a10002028c5d3811b15b6091408f8e9903f6013455a482d80f201dc2fc85fb17a60f6c2c58bde85c70b8c1428571170238f45c980f70f5601e403b85fd0bf606bc00c8ef7074a2f7c2a48bd685c715c40ad814500ee17f42fd85ff105a3a745b98b251d2238145bb8b691d3e07e40fd801502362d0c08f82e30e7e191c0268aa11dc219f60e38b6c85c7194c33e806f05c6059a5bbc5711d222b8c5b98e9d01ee1eac0a2807900ee17e42fd822500de195439786cd16ee2df42a48b830b1e145472a8b7a9c0b007400f8aa11d322b125bbc5711d222b8c03c85fd0bf60e945bd830f0632110c1af836f16ed20b64168af987ba3bdc702482d9c7a2be4366872f0caa20b45c58e21044e3bdc5e4482d95f21b3439786551c7a056c0a2882d164e022477b806f1dcf08b45ca482d95f21b34397865501ee1eac0ad814500f201dc2fc85fb044a01bc0448ee70a9220b277ccbc505122ed25aac079007217f42fd8b5d074a2d64187831908862d541af4e2f9c7a2d1257ccaf91dcd06de03c80770bfa17ec5e283a51786006418784431c5e06da773ce3d050a2b8c0ad8e0b028a01e403b85fd0b5217e42fd85ff0b6606bc00a801902360e9408f8b37178a2e44044822500de194439e867b02ce2f4422982e505be110c4c64af99c7a0a1457180f70f5601dc57c8549036a145472a8b8e95f30a145718077036a145472a8ef717a92b8e2b880f70f56056c705814515d22b8c57a8b011c7a02247738aeb044a01bc32a872f0d9a3be41428af915fe152477e4af980f201dc2fe85fb074a2bf400c830f063206dc57c85151e030dbc1b04eff8a2a06c277cce0b16023b9c57a857115d238f4575822502b62b8c044814500de195c38e86b91df22bbc17d82f10c2a3bf677b8b049df713541f64ef99c162c047738af50ae22ba471e8aeb044a056c5718089028a01bc32b871d0d7203dc3d5807900e201dc2fe86010bf617fc77b8b050c2a15241788aff05ea0e841d28245002e0854030811a9def01e403b85f90bf63bd6294858e8ae3382c2b88ee89de7022473b8b288ae315c4778c1c1037a2d22775c3dd1c092aee2fe85f90bfe2514170890a8d6f1a0433481450bfa17fc07180e7014212ec08d811f02d115c603b80710496056c0de8abb1dd6051403c80770bf217ec2ff82f516a208a42b88b4516c607e40c3858b0d6e2d9c30a82f09ddf1c7435c4abb81122c822b8c2291dd603dc3d5815b028a01e403b85f90bf615c438e86690d021ae41788abb1c5b05142fe85ff01c6059c0508e2c9dd73bac14781bd16a13bb617a81fb04893bae7058ee9837a2b9a773c3d915f938b608f811a9c43056c5978089178e05141e7806e92d72e6c1478aee8d0f051403880770c0208545908e2d048915c6111818b0bf217ec32b868700de06ac28a85710b1e3882491c92312d51a4e37f86928d6f17e42fd86b70d761cbc37f86850cb206ac037851507ba3814119858e9dcb2c741688b948d8b1cbc3624ee38d7a1b4a770c5fb0bfe08240fa4edf8466162a76ecdfb1d453996732806e9db7) (ReplayFast.packedGroup 6 0x7ec0ee81e103122b9a556c07900e2180c2fe86010bf6018c0348013006a0e941de41b78b6616a422985f90bfe2b6c55b81b715311d062d985a908a617e42ff8049024a2b6c56e81b7157105c603b8071028a058471e81711baa2d24717806f1cba20b40ae8ed51d22195439786cd0ca61cfc34780790c0617f430085fb0e823bb477b8ef303c207ec7038aad1dd20f0a0f0c1dd03c206245b38b630a922d523a0c07702c205c45a48e3d1baa0514717806f1cba20b40388601009208543a0817304891d060b08e3d0c02012410a837302c238f46ea8145169238bc0378e5d105a195c38e86b90caa1cbc366817100e201dc0bf8e9d05ea1454177836509821d0276ac5b30b52114c2fc85ff172a2bac0db8b929cbb37545a4816103aa01e403b85fd0bf639741d28e2d06322c52416c1611c7a37540a28b491c5e01bc32b871d0dfa20b45ca8b271daa2e4c493c615124d20b641681611c7a37540a28b491c5e01bc329873f0d1e19bc0b8807100ee0b44080800703ba07ec1244f018856122a76ac1611c7a37540a28b491c5e01bc328873d0db601e42fe85fb164e0dcc5c9849109aa2e441f38eb7874e0e82756cb2702422b1a416c82d02c238f46ea8145169238bc03786530e7e1a3c3378eb705a2041c004800703ba07ec1b98eac9d6f058471e8dd5028a2d24717806f0ca21cf431d8373168a2c86010803a905b047c0b08e3d1baa05145a48e2f00de194c39f868f01f62c8475b800300423b545a28a9f105a077275bc1611c7a37540a28b491c5e3ada77ec3a707cd3bde5758a9915ce381c55dc18915752c860918b271642062410081dc9de701e403885fd0bf60e840328ab109222ad2776c1611c7a2d247178dd502e205140388077006e00cc5518e9115593ba618c83a49dcf01c476cc07704913ab60b08e3d1baa05145a48e2f00de195c38e86b90caa1cbc366817100e201dc1b085151d3b06d4122828505ea0bb2748c06f0cae1c7435c86550e5e1b34329873f0d1e0dbc18883610a2a06c40da8187050a077477682ec95b72c0456d8ab5014e04940804e5d82c238f40ea8e518f563a5c58e4e4b8a920e5243ac5fd0bf2185424888749c8b05140ae8aeb1726110c30a8491099538be1128ee69c5b195439786cd061e00641b78eff06c1381614281ae9bab2d241ed83d917bd1d061b083130e81114626a845092db18fc36e417182e225b45cd4a339baa0d924b6c16102e225b47258ef7175526362a48611135125b60b08e3d02e22e1c112814500de195c38e86b903aa05c45878161028a01e403b8ef717562e9c71e8b87044a0b442fe85f90bf617fc30a899705e612441428ba5074a15ce00c81ae836f110c30a898c82e3058477b857303aa058471e85fd0bf217ec5a1896d165e2c4c5e48b8b178e057457a80a702e206da4b6ca3307a228cc4b68615179b071c5b1496d82c238f45a1814500de195c38e86b912da0bbc5e681c71c5d2f360ea82d11d5928ce0e38b6692db07540b085731c7a2d0c17e896c8e8301e42fe85fb17ae0e945e9830f06321d024dfc1fd114525b671e85fd0bf217ec5978b1317922e2c5e3815d15ea029c0db85490922188c51941b7828a0f3c03786550e5e1b340db828517861a662218e7a8ae7058c0b080790bf617e403b858b061238f42ff8573047a27144b689bf03b22e545c58615172515ce0b08e3d00f217ec2fc80770b162d0c0b1830903aa05145e685f90bf617fc34c89c512da26fc2b98ee517912f3617d81c716a12dde72e8bd507a62f625a6c65100dd226617d82d111312d2677b816096872afc10f8b8a82c301e403b85f90bf6162c0b04af985a2263a0b0c16115c72b8c115822d16e52b8e5c18229179105860b0884b970606f45b3416182c20b8e1718b808e833c045e642e3837a2d8a0b0c08d02c205740a285fd0bf20f7417183090e822b8c03786550e5e1b344258ef1164a2dcc5be8b6d0c2a0bec24889b695c70754562474185c607543a08ac59616070458742e383aa0b8c58581d512af06f458442e382c205741718b25037a2c82171c3dd011a051403786550e5e1b343a0884b0cae1c7437e86510e7a191403b85fb0bfe2b1430a895709222e440fa8ee103f60b8c5584ac580ee17ec2ff8b8b03ea3b840fd82e31555255e0a2892789aa131a48ec5fd0bf22e2c5c88615092228ba425c07900ee17f42fd85ff074a0064187831903f22e345b4884b171d1d0604687409097146c780474180f217f42fd816102ba0f740a2806f0cae1c7435c8741074a0c3c32a872f0d9a212c5928b3506e63942425c16102ba180c27085fb0bfa01e41ee814500de195c38e86b90e820e841d386510e7a1b6c2fc85ff1096185416884d51335212e5e184d506e60f9a3a0c1450bfa17e42fd874105fe05c45e242ff8c2a0b4417f82ee8e8317f42fd85ff165e2cdc16885490922264a0b0c1610cfb3ba4574460f8bf2162a0b8c4910a92183a0b0c5b50b52037c0b0867d12ae1d0415281d5037a2c240de8b21037a07040e1828f02e22b145dd8303174d05c62fc891d16922d3418187b1124e03ec25e884b02e2247a3a0c67d02c22cbc0e181c1175e2e6c181874092af255c17a867d03821d06038807704962e6a392c7410e4a16724abc67d01be16d42d482a512ad2b1603880770382092c5d34abb83f6))) (q (ReplayFast.packedGroup 6 0x194c39f868f170203e45c9854905a2062c0f140f980a62e040348bdf07ae0544116806f01f207045d340f98ca61cfc31786510e7a191402985fb0bfe08bc77081f503f22ad40fd8187003a387c026838b01f20032029c08d00d23bac02981d5091e26945e4465986e617f42fd8658934b054c1138bc300de194439e86db0caa1cbc36687298bfa17ec1b983ed07d212ec1d3835f061e0e8a247c15305a2023424786150bf217fc4d646599baa0d9418784bb0c5b3bf41d1448f9dd6089403786550e5e1b34328873d0db617e42ff8bd5091e26b228bc31901320f1a247c3730bfa17ec26084bd06be0f9c18783a70745014e029848f1c7a2e2a247c053091e145c117851996e607045cd4517891e01a40ea808d15c617f42fd85ff03f200641d183a703ea07ec775815300de194439e86450db6387c54f83b50c5a12f41f5448f9716014e0ea85fd0bf6014c03d821907420e941d3830f0a2e38f4247451783aa17f42fd805300f60e9400c85ff0a2e08bc0fb80690bf617f40ea83a506320e8428c86150c5b180c2fc86010bfe0f1c0308e450bf2221a28ccb8303822eaa28bc1d50bfa17ec029807b074a0c3c1d083a70432123e3168b8e80a701a404680531c7a2e3c2478491059f38f45ca86150bf217fc4d68e3d1dd6054c717806f0cb21bfc38f8b950c2a17e42fd82cf0aee145c28c859d0e521c8438d854d14a9014e0348ae30bf617f40ea8eeb02a617e42ff806f0ca21cf432289a50c2a2d8c0fa81f900320e8c0298e4581f626b270fc01d00a1014e1d381fb00de194439e86450bf2014c54f8061110d2a7e55081bd153d2d8e30a80691dd6054c571806f0cb21bfc38f8b8f16d2146c2bb49a58bfa17ec2ff8b9503ea07e40fd801907462d9c1d38e1f0042014455b42ff80ea092a17ec2ff17b10756034849103aa0bf45c88bc509222f642fc85ff05a218544d642ff8b6216a42fc85ff0a6239cc4d242fd9c7a08bc07f41d5892202340348bd91dd6054c5b181d51722089c03786570e3a1ae40b08bc5044e054c168861505fe0bbc59b807d013e0bf45d24b6387c201a60348b6307be39147454b6380d22d8c722c23304722e9c716c1c1170138861e583131bab0dcc1b04b6380d22f5c5e3806917a60dcc18983cb011a17e42fd815105c62e4c112806f0caa1cbc366836116ab14542c342e39c7a0b8a54cc08b01022a9a034c069047208cc10c807b092217f42fd80ff07420e941d3830f0c5a15ce5bd81c1174103fe5d280fd83822df2034cdd50bf217ec70380ff044a2a64248815301fa17e42fd8abb014e02341e7806f0ca2194c32a873d0e7e1cbc36d866f0d1e1b34080858b079e023403a8bd106e615cc03481dc966b2ac4109889983fe226254cc0fd0bf217ec07f82251c0e17e42fd858b092202340a983cf00de195439786cd0ca61cfc347866f0ca21cf436d816100ea2f441b9857303ba01a408080a100120d7c4bfc43901dd15ce0c3800b03160d8477f8b7c80d3047c301860103f615cc0318069006a0ef22b9c3cf0c0617e430085ff07862ac4025897f097a0f9a07fc491155a2d242b98b8e81fb03f407f8b63166a17f42fd8a9907be0e841d283a7061e2d5410c862d17852d562fd8b5515332cd454c4b63978e17ec2ff82d1172638f411b8b4903f22e045eb818704522d8c010808d079601bc329873f0c5e3a4c5e94e0787be162a6eac5fb09222f145aac3df0c1d2cd624882d1166a2e3c5e88b498bfe17ec11b81f9003217f41ef83a4966b0b442b9c49102c2180c2fe86010bf615cc556cb9103ab38f40ea4927846e162a2b9c3df07420e941d38019061e0c641e385730c5b02341b9862c8ae717ec2ff8219043e01f40fc8099170d07565be81bd16b90586046816082e32f7c2218b0482c307540b88b1702e2058471e81450ae6249c0ae8ab9155a01bc329873f0cde2bf45c78bc3014e0b440834aaf800a00ea493c17102c22ae45a4816102e22ab42b98e3d028a01bc329873f0d1e19bc0a28aaf020a249c1688bc2924f195c38e86fd17162c9c5c9892717292abe59a8bc305a22aba59ac5fd0bf22e2c573cb93172a2b6e30a88088cb7196c037457382e205840a2807900ee2f0c55c8aad00de195c38e86b9169215ca4c6c2d10bf217ec2ff898c95772c042488afe8ae738f45c782d10bfa17ec5ea8bd3092218545e882f3074a0a142b94ab99c4238f45c7482d9c5e20b2557c11f166a04840918ad5155e381c55d8b58955b01e403b8e8b1dd62f4a54cc491178905c60ea81611c7a05145a48dd502e22c745868e5d044e01ba416cb8b044e2f220b8c1711baa2d240b08e3d028a2f1c5c58bc9044e01bc329873f0daa20b47248bc4905b058471e8dd5028a05c45a48bc91716089c037807900ee17f42fd8741874a38b418c8bc083c3110c07241719baa2d240ea81611c7a0514717806f0ca6195432b873f0e5e1c74337868f0d9a1bf472e882d02ba06dc0b881e102023b5400380a5014e077455c81fb1c662b9c1008a9883c305740b08e3d03aa01e42fe85fb1dca0b447228aeb17262e441b98443074a0c3c1af41b78bfa17e42ff81b7132e041c0538eba836f3b941688aeb1726185422184ca82e3047c0b08e3d1baa05145a48e2f00de3974416815d0caa1cbc36686530e7e1a3c33780fb1daa05c43a081b7155a) (q (ReplayFast.packedGroup 6 0x14c28c8e3d05e620b41b985fd0bf201bc328873d0db63b8451b499180a6212e2fe85ff13290bce51282f289a72e9c2218aee85e70f7c03d80f50bf217ec26983df0a3238f403d80f50bf217ec5c58b87043e0bca28cc0530b6216a428c8531109605445e489758bfa17e42fd8a37146215bc515484b81ea1464571884b03a6014c4ba8e2d0b5216c429885fd0bfe2db476b8bab0a3626424bac0f500a625d40e08b73036e2e0a4bacb9b036e2eaa425c0f50bf601ec2ff85191daa07e400c806f0ca21cf436d83e106e617f42fd8b628a3328941ef807b01ea14643a0c0f50bf217ec24782f289a72afc179c06f16aa3bca07acaaf01e906de2fe85f90bfe0b4430a899681eb289407a8bd3036e03d455c806f09a6212c5e140f581ea06dc71e874112ea20b40378bc70ca61cfc36a81b71c7a014c5ef8b9305e611045eb49759c9206da3a0c0f5036e08c471e80530bfa17ec269882d00de194c39f86d510962e2c5e484410e822f12425c0f5036e08c40b0884b013e01f2425c6570e3a1bf40db8e3d00a617f42fc85ff155a18544cb84c705a2135459344d3836e08c407a8e8a88830c4c72542cf8bfa17e42ff8997131e12fc4c440f5944a03d45e181b71c7a287c416806f0cae1c7437e80f500a62f542698bd281eb28940db8e3d143e20b407a8bc7036e38f450f882d00de195c38e86b90caa1cbc36686530e7e1a3c33780f500ea08c402982cf05a2041c00480071baa077428a81fb1d390b3e71e8b9281eb0dcc50f81b700a6058403786550e5e1b341678bc9088203d45d781c916a111062fe85a90bf217ec2d9845315ea110c4ff83650ade2812167c06f0ca61cfc33783e106e601d40db823100a617f42fc85fb0bfe0b3c16889971d2225d408281070c2a2f3c08f80a1014a0c6456e83a3006e0cf406a42cf8cae1c7437e8389036e014c425835d08820b3a07ac23105323ae40da80150a2a03d421c83649d2b2f0c5c78e1f17a528960a88153178d287e0db82eb84623a520edc60302c6135427085fd0bf217ec2ff898f144a287c0ed82eb17153bce32a872f0d9a194c39f866f1c4237547798bc4955f0f345574ec397922dcc2fe85b10b5214c47614ef7824621d2761c51b1455387e1688613132d2f762fc85fb16a92d6639f86d48da70dcc3694aaf879e2f4a171c09f02f906de0db82e289a71854265c4d3098d0d7630a84ca85c72dec0de8b58836f014c2fe85b10b5217e41e6837305c603e45718531036e2f1c5b98bc902a6146c0378a2f0ca2195439e872f0db61b341f684bf0da506de17180f915c60dcc1e6805301ee05842fe85fb02a201bc32986550cae1cfc397871d0cde1b3437e86d308722abc04f835d074a005c03e822f01de06da1aec6550e5e1b34329873f0daa16a42d88531079a014c1ae8dd517ba39cc28d83911c960eac5b481d515412f761e680530b5216c4298835d0ca61cfc36a83730bfa17fc5ef8bd9109610ec1c882d117ba0ea44ba837f179d0d762fe85f906260d745eb8bd915f318545174aaf81f2195439786cd0ca21cf436d863b155a0dcc1e68aaf1baa146c5c08efb16492ab630184e100a617f42ff8bdf167e212c26a8af88da70d7c1b2830f06263b947398bd885c70dcc1e680530bfa16c42d485f905c62f1c5b981530da62f2457185310a3601bc51786510caa1cf439786db0d9a0fb425f83648da701ec1e680530bf217ec1ef8bc5062619f45aa8e208cfb1b2c366873f0e5e1b5432a839100de0eac111862d955607545c542e386e60f340b081510da62b8c1f0806f0ca2194c39e873f0db619bc70f843905c619f42fe85fb01de2ab400b84cd0c5919f602981611de90b8e0a8806f0cae1c7437e86530e7e19bc02980f7036e0b8c221867c9c3f195439786cd0ca21cf431d8373079a3ba2369c15100f60f340b085fb0bfe1b4c21c8ef700de08941148b8116d2110c0fc8ae9002a03ba556c0750b6a16a4079818306060a7a369c3df02a201ec1b983cd0bf617fc77e806f044a08a45568b69062607540fa835f154207ec36983ab1d86387a77ec6530caa1cfc397866f0d9a3bcc1af4ef787be01ec1e685f90bf6194c32a873f0e5e19bc3668ef316aa375277ac0ef1d5b054403d85fb0bfe005405080a903f2041c08182d11d593bce0a8805300120c4c08382d1155938ee0378e3b01c93bb603786510caa1cf4397863b0d9a3ba601d800506bd3b7e28d8ede9dcb17f42fd83a49dc318841f64edf8bfe268a76acb871d7707045b44e93846201f272ec37907cd03e62fc80f8953f17e42fd8a9e9c9308c4745406982a201a2722c075179b01ec124484b972a38f44254a9f84723bd24d2c3cd07962f42247c21f04522db207cc5fb1dbd01a6053828f1cf5014e034805301f226945e382f3811a054416882f3179a2e9a179c48f17be2f4c1ed822700de194439e86550e5e1b343428a9f0cae1c7435c86530e7e1a3c36d82311c8a375428a81b1036a061c14281e30ade0bca722c5fd0bf60c3c5b1c3a3074e0fa254fcbdf044e2f4c1ed81611702062c28d81ab06ca0a14147843901e62c024d2c05305c62e4a247c37317a503e604680f887172e045ef85b10b5217ec2ff8bd30a62146c4d041d5845e3b8207cc05317ae2f1c034805317be03e471e898d172503e6034805317be0f5c0a8822d00de) (ReplayFast.packedGroup 6 0x2840fc85750a2e2e8457e806f0caa1cbc33381c101c638145bd4517871e17fc03d85fd02c2132c08e80150a2e18ce29481b08aeb2afc5a18b868a2f0e3c07f83c9071e123c0298991011a01ec4bf44cb80a6264404683c900f62c3c58c8b17043e25fa1c7c0530f5605842fe85fb0bfe0e3c2658b131d4a2f2408e8e9b002e145c1138549178a0e945e183c9011a2f1c1b981571c11145e2658a1f045e2e2a265c38f02c2180c2fe86010bf6132c2ba8e3d04622b5432c83a1074a145c74945758996014c0b085fd0bf617fc2ba8633074a2c5c00b811c8c6715d41c78ae3099605842da85a90da6382c56a82a5045e382c02985f9132218cc3348bd316fa2bfc30a828f12b519a62fe85ff02c204740508e0b00a61eac1eb854916d22bac14780e30cd21c7432b806f011202045938e25154518ce02989910bfa17fc0b0811d0142382c5ef8ab91dd619a438e86570c6601ba369c05312ae2c2a2bac38f15c6132c02981610bfa17ec4c88575074a005c18783191c062c5458e8e6f06de0f6c1b086cd0e5e1954046806e8c6702240408a048aeb0e3c5bb805313222b8c26587ab02c217f42da85a90bfe02345738e0b023a2b5415280a1045e18cc2ba806f0caa1cbc36686670da62ae42218e3495cf02345bb8053163a2c2c58c851b11f12b5630185fd0bfe2b5232cc0531ca118ce2d485b10a622e4c4ba865889970f241c7805302c217f42ff808d099626445738e3d1c5e2abc705811d002a028457e806f1d721954142863295cf014c2658991071e2b8c04683c902c217f42ff8aaf1c1604740508b7b15fa0a3c71c4ab9960a28a45c14aaf80a62c5a265c38f07c2132a556c155160a2bfc518c54915d528a614780e287c317fc03d85fb0bfa058408e801503f238bc00b8373011a0f24029899107c20e8c1d3806f0ca21cf436d83e8940b2cfc7128ab68aeb014c4c885a90b6214c471785f917be2e4c5c08b010a36062c147857512a925d65ca851b16d119662fc8b9516d22bac30a828f12a9132e04683c900a61eac58e822d0cb238f474b8991163601bc30a86510caa195c39e872f0e3a1b6c36686fd0e52132a32cc053163a17f42d885a90bf214c4585851b16362be40298b1d1616146c116808d079226441f08b1b00de194432a873d0e5e1b6c3668658871f014c0b086030bfa17fc119808d071e2c4c70b811d015628c40298ea516263a6c1e483df178a2f1c5e1831315cd0e3e2fd85f90466162c1c7805313220f24046823302c217f42ff8aad162e0894705811d00de2bf405086550e5e199c0718b63051e2dea1c7c05313220f7c1e4838f011a08cc0b085fd0b5217e42ff85b312ea28a458c8bd7044a382c08e8aff08a602842218a0513120ba473d4975955e38f402989910792023411981610bfa17fc4ba8e0b023a005405081b10a2a388447c86cf044a1c745c98aeb0cd207824bacaaf1c7a014c4c883c9011a08cc2fc85fb161a08944ba4aaf80a626441ef83c9011a05842fe85ff15722df458c8bd704522aba55cc05313220f2411981610bfa17ec2ff8b49023a00540fc8ab9044a2f3e1148b689573023455c4b4980a626441e4808d046617e42fd8b0b045225d21c7c08d0466014c0b086030bfa17fc1c78b131c2e04740558a3100a63a945898e9b0f560f241ef8bc5178e2d245e14ad59c2e04740558a31979e01f21c7c08d01f2014c4c883df079228c4112823300de19543978667071e2b545b1c05302c217f42ff8b171c16047457e80150142038c1428eb895ab014c0b085fd0bfe25fc58c8bd71c16047457f80a103c10e3e518822500a626441e4806f0ca61cfc31783df04662d8c02987ab02c217f42ff8b1716f62f4408e818b071e0284055800d003e2b525b1c05313220f7c1e481610bfa17fc4bf8b1917ae2df4557ce0b023a2bfc0508699851e1a62518c23300a6058430185fd0bfe02345188e3d161a2abc70b811d01562d8c7498bcf8132027c0a14b6380a62c347058aeb0bfa17fc0b0811d01562b1c00f87ab07be28a45c98aad16930e3c573c37308862b7601d835f15b71b2431d4a1f80a605842fe85fb0bfe2c4c50f8b8a946303e4046823300a60f7c5188aad1452264411483c9157308cc4bf4aad80a605842fe85fb0bfe2c5c50f8b8e9463014c0b085fd0bf617fc5858a1f16d128a602981610bfa17ec2ff8b191722287e727811c932305540ac8b011c162c6a4bfc5f90bf625d65aa88f98c7238823d8cb73179217f42d885a90bf614c45e1851b1451014e04680528e830bec4b2451991f21ec2029caaf00a50bce168828f121503d62fe85f915b5014e17980530bfa17e42ff80f51c7a3a52220c7250e2503d607a857305e7289428c87411c7a20b402982f306e617f42fd806f0ca2194c39e873f0db61b544ba8bc9171611041f48eb7178925d628c87411c7a014c4ba82d1132125d62fe85f915cd1d0607a851900a616a42d885310e8225d40e08b828e8316a42d885310bfa17e45cd8b6d17562e9c2b8c6150a3628ba28cc2f3153e28941b985190ae2264416881c116e515c607a8abf00de195439786cd0ca61cfc33781d300a6058476b810701420024053835f12fe2bba28cc0f50a3215c4247821d16e515c628c82f30bf217ec0378ebb169208dc2b88ef28a3303d45cd8b87169208dc3a042f3944a)))) (q (q (ReplayFast.packedGroup 6 0x145c0fc465980a60f945434517802200f21f2c05314de29ac52c82290717009c1d5808702e3399402840ff81fe05865128991162503fe0b881611ca216a402985b10bf617fc29880ff14fa2f145b98bc31792027436940ff8b5205842d8853102e239442da80ff054a17fc168838b16fa2bfc5ec8e73051e24421c5c17102c23944179c2d11096124428b8bde82e305842da85a901fe0a945c58b6915d60a3c0b842cf8c2a25120b8cb950b6216a42fc8b8f0a6225d4308895482c316d42d480ff054a05845898b0b15be0a3c2d485f90b662c5c2298b1b0886184c49f416181fe05c411985b50b520a940b085fd0b6603e41e4845305e60b3c5e28b7317862f1c57a83130886124449a828b175e06a41b3867d1b7a15ca167c5b30b52114c07c85ff05a20b3c4258abb07162df45e88bd7051e110c484438b8b6616a422986030c0217ec2ff8abb09222e045e9828f122624241c6843f120a2f6c1e183bd005a371a167c5b30b52114c1e4860309c20b3c55d838b014e2df45e88bd70cb21a62167c5fd0bfe242c1678b81051e2c021c5c3c909222aec5c08b3b014e0a3c0488e3885e716d42d482a500a617f42ff8a6f14c229f46db82f282e316d42d482a517162e445b48aeb051e2bac2fe85a90b662e3c2298b930886124449a40ff82e203fc72883e507161984366c6cd1b9d19862da85a90cc10e2e2d485b10a620f9404e85fb0bfe0e2c5e28b7317862f24369cec30a3615244d080fb10fa397c01e438b8b5216c429882d107162df45e88edf17b10e2e16885f90bf617fc3698549135218541c546d38c062f7c24884e10bfa17fc16881b7131e135459f45178a920e2a1f2c0530bfa17ec2ff8a7d150e2a4c16885491b6e264a07fc0f901fe027c02985b50b5216cc1f286d314c50f9607f809f02e2014c2da85a90bfe16cc37d83e5178e2e0454782d10cd2112428b8303053e2eec14387888df7027c02985b50b5216cc54386d38cd2112428b866186060a7c33080ec8a2f060c6e784751cc10f961e480ff02e2058424885170e7e194c36586fb00de0f943348439098a13346e586cd9cbe3722334c0ef0cc3003c6e443e589220f2404f823300a617f42da85a90bf217fc53e8a8505a20c4c4cb83e5098a10e40798dbb053d0f9625f83e48a2f12441e486d50cc2145c5e1831307220eac1c78aaa8cc3124402985fd0bf217fc70f8a7c81ff05843308b07012203fc07c466181f205c40b080ff0ae6196428b8091167519660488b3687cb0f941af457381222cba28bc4910bfa17e42ff8e1e8997014c0488a6687d717f42fc8615092220221f0cb950b6216a45c7853112ea2472023c031008d05c65c883cb00a629c40b0817100de021c551838f805a38520b8cb91171e0c4c5868b9309220f2c0298a710ca61cfc36a839107520eac5c68aa3006238520b0c161044a088c5b94161979e2e2a07fc3c900de194c32a86570e7e1cbc38e866f0d0a1ae407f816100ea08cc125416180ea014c0b0828502e20e3c531417180ea014c0b88a7d071f00f400780ec82e301d402980ed001e3ab401e8db682c30bd40b886b702c22c2a0b8cb7302c308cc2fc85fb03162d540d540ff8cae1c7437e86530e7e19bc1e48b8b17222c345c98b270922135426284391de903f638e866080a7014c0b085fd0bf617fc1c780fd16263a9408e897f002a005c07f8bc5074a0e8c5e1807b07920f7c1d381f9105a2f1c0ab84ca81ff014c07e8ea5162617f42ff8161023a028400a838f12fe1eac0b88b731c7a2e2c2ba8549179208e407f83e100de195439786671c510f860ab8bc682e30e3c77840ff87aa2f1a07ec38f00a603f407f8e3d0aea05c44c885fb0bfa014c0b085a90bf217fc2d983e117aa2e8458b808b1c16047400b83a507460f241d3806f17a6114c32880f50c2a1cf450c86db09760faa1f0c5fb0bfa05842ff83e1023a25fc00b83a507460f241d384cb80de194439e86db06e60fa21f0c053161e2c7404583db00de194432a873d0e5e1b6c3668053163a0f6c587808b16361ca407a417187be2a7a07fc38f0ae60e3c07e80ff0bf617f40b085ff0a2e047400b83e1074903fe029816107be3b9400b8e03158903f60b88bd101fe03f40b880530f5638f45ea8549171d03f60298991071e05c426580fd1741132e07f8ae3071e05c455784cb07aa0f5c5ef44cb8bfa17fc0b0811d014225fc705806f0caa1cbc33384cb03823a3a265caef14522db20b8c0ff071e014c3d584cb1c7a1964705897f155a38bc32c85fd0bfe058408e80a11c162ddc02987ab0cd201bc32a872f0cce1b4c4ab854902e203924abc1e117251b4e5188b048cd32bfc5eb84431c75134e5d28b870a922eaa265c053132203fc571838f0a2e382c4bf85fd0bfe058408e80a116ee01bc32a872f0cce255c07f838f15c6145c70585fd0bfe058408e80a112fe2ddc0e0896b15de134c73d40ff89962a7c1c7857309962a7c2658669140a0e3c4bf8e8b046e1b4c07f4a0580a626424bfc1610112022c7268a988da70c4c1e9848f0bfa17fc0b0811d0142382c03786530caa1cfc397862f0cce3b54369895795d239e407246d38bfa17fc0b0811d015602840c5800d003e0704564466989962a7c369451780a62b12265c38f00a605842fe85fb0bfe01ec1e4808d1322132c705811d002a) (q (ReplayFast.packedGroup 6 0xf14092826f075a20fa0b2c2eb01e9058610a824481f3027c01e403f807e2f1407c8164807f03e418480f51c7a014c0b08a87174a2cdc5c8858f05f60b4401f416181ea03e41848e3d02c103e607a8a2501f22f145e38491178e0f540298a7d013a2cbc71e85731786076c189806f0ca61cfc36a839107522f040c1c031007905ae70d81e281f303d471e80f9013a08c471e8601049203fe707821481f3014c07f8a7081eb03d407c8b0b161e06e458440f581f203d45b98b9b03722d420b2cb2f17362f1c24883090c0617f427084d5060226d2082c5fb0bfe0b441f040f582d6130c07c805301ea2a1c5ec8bd70c2a0d7408240f581ea05ac26180f900a60b3c0b281b703062a3c1aec09b0bf617fc269803c83070f5c24781510b6a16a424886150a320a940ae86cd00a60d7404b817b0306047c09b84cd14ba131c052870102061af433a435d8c5a3a14039806f0306195c266871d0dfa131a0dbc0f9098605ac167838b00a629c46db81b7151d05960b283ea859f0f945d540f581f203d45be8ba503722d72082cb5d174a17e430085ff1722084416889be81eb03e40b584c3020a184417a82cf05e6014c6db80f5151d0b3e1eb8165091e054430085fb0bfe18b40398077059e085c28b81f6859f014c6db8a8f1d0a185403786570e3a1ae437e82f106ba0a1421c80f3059d18461f2816580a617ec2ff8a7501360594269c011005a3ac40fb416580a600f453a4105820a03e40b584c30b6a16a4300807102ba05bc1528165059e084473143eb80a60e2c53a43e5970606e45b342fd8bf617fc2698ed7124505ae07c83090986123c17e8ba5166e0bec0478bd7166e2f640a885fd0bf217fc775861500de26dc4b8865101f61cf433d84d502d50bf607c84c307ca196407c830909860bf41c780530bfa17e45498a671b6e2a3c17d8615136d0bf61848603027e18b403983eb0c0604fc17e8b3f167621d47218e8887d717e417d866107d62ad4091861110b919862fe8bdf156e1244091885a85fb014c5498a6705fa2a3a32ccbab07d62e9a316c6010bf617fc10b81f48b170b44347898d03ba07fc55b44c38c0203e42fd84c3046e17fc0fa81f9042e00442c58e1500a63a0c537458b80a6385453a44c38bf617e426184df80f201dc2c5416581f20592261c0f9091e05440298105150e2df45c8818b05a2137c17984c28c1f0bdc48044c397222e942fe85f90c0217fc1098ab103fe021444e81dd11461a3c39f865300de130c5eb44df97220b440298a87174a0c2459b82fb0b1e00fe04a802d0bfa17fc4b285f912e2014c543860317ae130425e896312ce00fc26f458f97222e9430085ff166915c632b806e87cb03e4184816182c20e3c30186010bfe084c09f83e505a215c42c784911676226455a458f8bfa17fc4b2889d05f607fc54e45718bfa17fc5948aa7174e048c248885887cb17f45c38aa3164e2e4c09182fb0922216a0b0c0530bfa17fc5388a7514ce36dc1688740820b03e40b0810516d20b441f282f316da2da430186010bfe084c1e18aa1075607fc44d43e5820a2da416880f916da17f42ff8309164a0bec73e8964820b03e40b0810507170594179c02d1b910596301860104260f0c0b282d105e6180410985fd0bfe2a9c55a84911cea2272179c5fd0bfe0eac44d897903fe12445d341658c02084c2fe8b8715462e4c24883ab1cea22a2082c0f902c2123c184810502c900fe23a803e820b02540a882f305a2062c1f286530e7e19bc34781dd03f6398c1c5811f020a04040538aba87cb0f2c037809301222ca21c5c02d012a180c2d486010b66398c033813d1cc20ef405483811c550bce30184e10bfa2e1c5938b9305f6124426a89b482cb03e418486030c020f0c09f86010426180c2fe85ff09c20e2c16882f3092221644bc898f12ca2274025816515390e2e30184e1170e2a8c5938b9307560bec26a89b282c3123c0a8805314de29c453a809307960b440c5806f0ca61cfc34781dd03fa29aa07fc2d102c103e62fd85ff01fe01dc0a280f916262c6458582290d0e394458e81d503ea0f5c5848a9b03f60e2a1f0c54912450b3e02985fd0bf229bc5308a931b6e2a3c14782ce85fb3bdc52c42f38bfe2ad459d81230756215a0b0c60309c2014c2fe85ff1b6e2a3c53384d5131d03e607f807901f22ddc0b08bc516e62f245e1858f0626146c1798af5014e0bf42a4862d16a2009c006862f0e7e1b2c72a8bc685fb01e407c87b109222f1a179cb7300f203e45e48bc30a3616a42d885310c0617f40ae8bc7165e12443d88549171618b40ea8123027e21ca0b0c5a901fe01e407c85b10a6216d40b08b7d17b239cc1f0807901f22f6473985a90b6214c430185fd0bf205745eb861505fa28bc16880fb172222040ea813e82c303fc03c80f900e201dc2fd85ff05e615c4330816087c30a9457f828f12a105861f08b9281ff03fc029860f14c503fe07f80530c1e29f207fc1610bfe03fc2fd822f03ea07ec0ea81510c1e014c1f28a868c1f03fc2ff85fb045e183c0fc43e580a62a4c1eb83e48c1f027428b45718b5216c429880530bfa17e45378a93150a36dc2b88a8e82c303fc30780750bfe17ec11781f900a6058428b8a7c8c1f17ec117860e82c305842fd80ff045e17fc0fa81fb03aa269432c80f900ea17fc2fd822f0cc3) (ReplayFast.packedGroup 6 0x16b424d472388de1372390c1ed09411c7e0f682d68e3b094c16a471b8e6a1c6238ac4eb0a991c461f984968883110428f470b806a0192384c3a1074a0c640c247038e12053c38147098e1233cc0ab8d288e1305540a8815919e91c0e0a981511a291c0673886ca8dff049c02646fd89ee0d7237dc4b102851be6011836f06c22b6c01d46f3805a0192378c09d03051bb60af80ec8dd302ac0ad812d022901460438029075e0142347c55f0d1d1b7e181809f1c6604dc019820d00ca1a9c36cc4b30b86182a36ac4b50c151b4e1128e1c82d70894168816a8927194437b84928d9b096c13e46c7879e18b2361c09904951afe00a80d28d7b178c24d46bb803a0de41d7803b0d733b4402746b78466092235ac07702f51aae1138e5a8d4f035406e80ad04f91a9623883ff1bfd1a6626b83e68d2f0c441af46918ac60852347c4f1086d1a1e12982d28d0b0ebc027468189ae05a233ec5f50a8919ee00c83528cf316fc30540e9888603a233ac4170185003607e800c8ce3144c34d466f86220d82336c31d063616f2333c1530c590ff62f1849c85471a9c34d429d853a16bc15143fb87f60ff2330c3d311f103e611280f88cbf023472e4659879e3bea034c22900d1195e1ea8e548cab05240724653879a3752328c7370de5191e39b86ec8c6b1cdc35546318e6e1c22269c72f09a518be397865e8c5b1cf45a644c78e7a131a315c6bf0d49187638186f88c371c0c37446178e0619e2309c7210e35184639087148c1f1c8438545138e86144a2fbc7430e21167635e87008b1f1af436f458b8d7a1b1a2bac6ff0e3d15ce38e86fc8abb1c74378455b8e3a1a02265c73f0995156639f86c28aaf1cb42ce45198e561672289c7230b39003631a800c89a718c400644cb8c5e0032263c62b0019130e1688151044a0bb2251c0a71c4d0a062e28280894317ec2ac449f8bf2187216cc5ff05b112762fc8616893717e430d44318b8610c2247c5fd093910de2fd855a886b17f424f44338bfa1282217c5fd09350fae2e0851287cb170c21b43e18b8610ca1e2c5c3085d0ef62e18434871717ec2ae435d8bf6155a13fc5c504fd0a0e2e2828284fb171413e43018b7e17da16dc5ff05b50b5e2ff82d685fb17f425142fb8b8a3742175c0311b8d014e0298a8e859f014c545426f80a62a12122c053150107560298a78836f014c537417f80a629820b8c05314b905960ae8e1282c31c8434b410582ba03b207cc15105a203e408040ff8ad20ef207cc1e30d2219c207ac6ff0d7501be35e86d8807f1cf43364027804e00fc02985fd0bfe01bc0ad811d001e37245438a7d02b6385c096811f1c4a382c0298a7514c23a1452c8a5d043e055401280f5009a191c39f865302c903d602981fb03fe3a7c538406f807e014c082803f00a603fc01380f51c7a15d4184803f01f2382c0298a751cee2984533815505f6058452e80a3151e0f5403786510caa1cf4397867b0cce05b407180e5050a12ec28c416580de0f54547416180a629c453a85f90c023a6452c821303fe229c3098a8e820b03e453e40ff81f22a1a07ac03f004e03d407cc10501fe180c01e8e1500e203e2082c0ab1d66380a07ac05314de3a0c53a4027804e08c401f8e0b0bfa16d42d485ff01ea056c04f811d002a3ae46dd82a081eb00fc0298105007e03d40138e3d00a62a1c53882eb15262a3c30a85491d51009e2fe85ff007e009c0ad811d001e027c70585b50b520a940298161007a29f20b0c5fd0bfe056c08e800f013e389407b88031c1600f402986030bfa18045378a8714c20a3c3c9838d07861e32013c03f004e014c082c0f514f903fe01786030bfa17fc75a40f98286385a013c03f1c1616d42d482a5004e03d604e86030bfa17fc01e8e0f001e00bc755402781ee200c70580530bfa17e45378a8714ce2984114814b051e03d454983d70a9229c474f81d503f629ac52c8083004e05c41c689450c2a2a3a07ac0530bf617fc11984cb079601bc32a872f0d0a03d40d58187031607e453840f584662f7201fc0f51c7a00fc71b8e50807f03e407a803f01fe2e6c0298a7d013638f45c58bc50c06180401e8b51042200bc0168e5f006207f45688aab02c22f0207fc05314fa026c71e860101fd03e60b282d101f200fc07a8e3d0b6a16a42ff81b7048a05fc36682a1059e0bf4180810504de2bfa180c5ff177a2c1417b828912010b3e11c85b50b520a84757426f976a3be4307417f8136180c2d085b5008a00f40178e5f050205fc165848109b9091601f81b70136059416880f51c7a03e42ba81510b4216d430085ff05ea0c14022803d04220044017802d1cbe0a04122826f050a1adc35a873f059e2e9456b8ab11cea049441a42cf931a2eac5b381890b1509be1638537036509160db80f5007e076e04d803d002208e431941b782ca0b4407c80f51c7a014c53a85fd0c0217fc535821103fa36dc44e416581f203d471e803f00a629c404d8b91170e180c300803d042200bc0168e5f00622b1c5518e75171a05861e28125075a20da07cc03f01ea38f4300809f02ca03e40b080ff81fe027c118824882c3014c543898d152503e601f809f01ea38f40298a711c1e03d401f8e3d013e08c4300816101ea38f4551805314e22e4401f86030b4216d4300830317122d1413e80f9005e397c0188ac7171a))) (q (q (ReplayFast.packedGroup 6 0x126a531ca630895323e2fc85e30b7932362ed8530988b179c29849fd897e27f2608cdf305a92fd64f68be58c4a27da5f1c9f90c3e27da5efc9f90c4227b25eeca5714872f6c30f8a4297b7291452bc6210c4a295a5ecc07901d92f5e478862111fd26e64dc86270c52290a4dcc9c30c4a26e25eac017002603625e9c5e708912f462ee8448979f186c3864bc9846e127a388c0fb0e212f1e232846713a52f161508bc382be02c408b459b8e661a7437182730b36106a4eac56f13a92f062b78a3c977b15bc4f84bbb817e1d6a5dac4090b792ebe121821697431c746fa8ea28a3b0d6c28e47198ca21c642a649c5938a18a45d049c5938a18844dc4bab8652378a1a0c341078d2e9e15689a8974b0d2c1f54ba1948a188c4dc4b139626107a5cdc49f093617845a44b95858e0c1a47ec8ff0c3e23f25c9c46308ae1efa0c0c15b03012e4630f8786971f119422b88e88e371c6c2a64003843e000a369c1510da505ae0a8816a955f02345574b8d813601125c5c08902d124761e7891c8cc302343304b3b8ac62cea58dc0a516352ae60e18ab89547054c5514a818b862a02491c3db12451a1604386848dff009437f46bb810e1aea5c4c2251d9d19660488658970f089c7434b83803a3b4a4dbc4ad136d2d762538b5c852f063c14b4aef896e2bba5c0c2331b792df60ae80ee8ddb02c43764b7b8bfa17fc08d80170bf6046403c83a5004d2dde12e82d68e7f157c39f4b378a4a2cda2a9c5531bcd2dce11a8dac96db16bc16b4b698346081a5b3c47b09b92d8e0bb8a6a96bb044c58e4b5588fa0c02531ca6302c911c623883c496a308c40da41cf839e2174383868a852f0a5c0d9464d8c9a12825a6c25d05b10d8e188836296930f7c11b85550b112a760c58a9c9653178c203844892ab2ca44aa8d20968b12b42184b4390361f5c19587e6967f027412546f3812a1bca58ec401091d2b4627d801a908306346f2483995a2070458e483381362ad22c3c5871066068441c4587833a067c42045858b0a01ec2c34b3b83da084259bc5ab0b4616c42db8dfd046206c259ac09d15692cbe097806488330fcc20c4b29824e04846474b278762182a592c5110c1507860ab81e0963b06f46a24743896a1d0a58dc025024a030a58cc5b707792c5e30484e08b3b30d41b58c32898b13142ce866a962b0da42a24b138dd618ac13c4b0f8cd616742644b0d859e182a585c9b30a152c262bd849c960f098c16c4b058b822c062b28db095ff17c4289873095fb15142a184ef07d52be634e827895eb2bd468f8125192d2bd6093812119191ec61ff84b30f612bbe2b48061078d2bae189839095d32ba45fa8be102462fca574cae917ca04946084ae9824e04845f14ae789d2140a571c4a912c52b7e380804e95af159c3054ad5887e33da37cc3110df12b4669c81c71ac92b261b8837d186919c63388270958f06e40de8c44958b20fc42e4abf84a20684274885d0baa384255dc4ab0c152ae60e081bd1a852ade2b3883704f92ad61c28044956300f400881ae955f190436783731dd12ab62db85bb032d2aae188836d06bd2a9e25a83c4953700b454d467380623832325c3b503bb0c641ce404d82960be470c4007814a0494081400385a207fc00181010002001c0ee40038ce638c4349864b1d9e000c0264aa38922041a0eec21b03b92a86056801104be034a54fc319006e006a54ec22303552a6e04a8040953303bc1524a938b9a173c35e8a6712752a3e315873b0be12a2e3be8751017e1f82543cccb199a10fc654475f8ebe012c3a3467784ae03ec6f641298cee04a2542c5ff0c152a061ff8a7d8bd616f253cc02f008529d623f8dfe94e3166413a4a6f8652263627585028b27164c2ca898c94d712c42704a678bca126a531c5eb0891298613080c90501297619a83470035296601a806a946330c46b5836f1ad928be2758505107f20fc3874289851234da514c5d90935289623b8956943f0cac28cc519140b186c20c49bf8c3614621e1c4b7078526de23d83c4936b14144d9c60f0d4126a61288272934b179c22749a1895a11bc3a149978aee15d47534993996e048c6374991833e25924c7c2490611263620d897f84e625d631586ea8a47148c2de49718c1e140a4b5c19f10b92596275850492c7171430549578bba0c024aac1251931251611a818d036124fe01a80668327064c0ca85bc9247146c1b2491d899e1322489c0990412019a485c22f0491240630f89d691f3187c3f548a989d61422453c3ab075231ea326c38b0ac20e720eec1ff009a19340ee48a3829e029c0804675805619d244ec0a3014e31aa44dc21b031207f40ef4899829238fc07342bf8bbe0afc180488188de11d41a8424d841a02640334247849a01cc123487d84c60b5a43ac4b700c2050a439cd710512341a42ec4e90a091c161f88457083517de2fb870490b713a47364859895a0f1242bc407091d0376055811481af037400780d686b310041e2434f869e004c1ac484b806a0ed418c8350907f18ac13848378b720faa41ac4a7080210c2416c6e30e0e140c2cb84189007097414047b186920ef23d5c5eb05411e261ff83e08e870ffc218474186920faa39fc4f106b91cf60bb8306872f12a41cb842e8e6f13d4279801a8e5f1004217472d8b560faa395c0cf050104ae05f812a8e53) (ReplayFast.packedGroup 6 0x1fea521cd63157230fa3dcc785056a1ee248bc2e505c2245a504c5df1411288e05680af0b79286e2b185fb0c152826133829e938b02cc227416b831605aa4dcc40d091d042e0f68b6d05b6042c4e242db8b82286a109c5ed137104d60308214821707b42788563086e12841ef85c103da158c50482db021601f42fd8241042604d43054a1b8ac617ec50cc4b10c15282602b824304251f2e3f587cb08b21fea3f6c7dd08b61fb24fdc40b073d2376473846111b9275e3db8623106124de3f2845b0fe923b647687e891f7119c3ed48ed8f9211643fc48e9961609c2472c61f0f41235660683731a2d232e00688bf896237ba45cca930be117262e485cd143122c62e485cf12b522a60bb8b94912f187c418469587e60fc4500462984a238b2313c7330be112fe31387b688eb11d4272444585860c1a207c5c51c2509b61f983f513cd044e25a8430801b00344eb81131471065615c877c82271894089800d84da29041368e35148611140ca84b504da0034131824f0b7638d425f8629081e2f6c1de83210aa6068c45e4553915209c225fc26d001a097447844459c6a09b4409440f84c6097411b812d172909b671a800d0b5e126c52b400d888a29040ca85c3088a38d42a98445112e22f4006840f088a2f6c20784451b9e00340d184eb032a18a425a826d1c6a0b5c0e988b1097e1a54102823b116b0b1c18248b187de0c8c4a3440f832a170c2228e35081e154e1ff85531485103e00684451c6a22fc0d1819516ba288c2758a0d07ea22c44a485d7081d22c622288979c6a22e4521440f84a2103a2cac5950a091b5e2f385bd0ce313e456846518dc2106a006c00d088a1cac478400d888a38d400644458c4a38d40ca84450b860ffc2a98a56897f18c434f827904e202f42cc84bf077911163288e351b6e111445c887d160e210407b810b153217a43108a1b1196294476686f70c6225aa222c6511c6a111416c878501ee285c76686f710560fd427586d712b1154e2f1855307f9194671a819516ba201a222c72b032900360068a42881f155c3158d28832b38d40068a431c6a295c006c9d7001a28e4312800d0227275c71a881c81c33b141f3400d8d7a08dc08988b9001a03842078dcf032a111450488b111ca24dc4fd84eb0346094415683f30ce111160068a41001a0384207819511e20fc422d88b91b9e13ac4a38251055a2bfa196c7310be1065645c800d081e373c07082370226171412e8b77179206546d482fb05020a9c05e85f10e661b8c196440f801a38d4409432d88360fcc70d432384a20ab433840e18fbe003645c8237022603dc71a811f0c4a2f94207800d0ff208dc08980f710560fc42758a351d9a1bdc31886d7112d003647488ed11f623545c783f109763b3427585d71c1a111437b8323065a03843728651001a1c12207c237021e044c07b8e350bfe171412e8b77179200642078281032602f42f087f90e0a1b9c370860f1be222d4766896b1459292651c8621149138f64ba841c9c6b38d440849cb86560ca44e54e3786521f1a71aca290c4220c2454c9b31151111622284948c5318a44084bc19782291236bc2510bae1942269c0f702790e4626983d70dae0e42448c1a1112138be274872488e712d423944bf8642142225ec4bd097e1fb2716c1a3145d191e04d81428a3f06a428f44458c8e1112715c019081d384e2b5860a9c1b384c7064e29979e142a713c5e109353896164827e9c3f04f409f8e1d8066036228cc3f10a31154e2ff85529c2b38543de4e179c2e1f0a70dc3ef07e2323c4fd4bc996ee2f240f94e19816a03c232ec65d0d95385e22c87ee9c2b11743ed4e138dee1b9420c4e0f84a2067469442598c4a23c2006c259001a0302033c3eb0c12019a706c3f30929019e09e8141012e019a705c3f31b553796008801906a1118e19c83ea8563204c3e484630fd10aa615487710ee60ac43c2426b84d60b5a3c5c7cb0c3e1f22154c78b05523792704c0ef053938161ef86189c07173c2e688ce9beb07cc16b4df384d60b626f6c45f08d21efa6f5c26b003636de08782d891732c1c08788b897b31f0c23087ee91732c1c6db810b01dd22d645c8ecd116909ae134826b003508de16c85af046d275e4eb8a291bcd0ade1d08bd908a50aa615b82a89bcf2044312882e85530aa43cf4de585562492314c6290f6d378e76687928f170ab415b878a9bab08bc0f942379bd60b6c11b849c9b9f17342e789369b6f098c2f28db70549154e16b85530b792f6e156879493af373c6e88bdb0a7220544f183e313ad374631088109533098c54c447387fe11cc1e24dcf8b8215946904bd186320e8a5cdc3ff17a1191e32386f6907f2e6c5b645958b2a20fa4fec4bd13f92f462398bd09b8f005c00980d29b7713ec2de40638132018a6dbc84105ad281e2608a069b5b16e416b4d65894e10041e28835063234e601b835294df179c2de49b5936a09e2502c60f12d51c361948a6f140a1c32501c3f11405016625b80589a6f13d41f54d29855609c2690c5ff1b6120b6195882c9a3f110c641497f81da114a20fc97f083d341e2ef82c1053d33d6195850299e71a84307885c999709442ea8512912f225c0d189648a3b13b42b7851c9953094413842a38c5609da149c293054626a25d3c69d174d32660d0885c992f0cac6f04b6d96da)) (q (ReplayFast.packedGroup 6 0x20cc63a8b35190231e464181590c2a2472419cc8507b63b9404d818318f60c44770835f1cae1b74419809319020fb42678c829dcb10e468f8c690cd305743344dd7801e375a770c37306e20dac5f08c8105d631ea76fc1b918dd317e1b48042978f25146394b93816231ac0a98c82937b053464149698a360c441ed83668a47149c29149678a6a159c57e495d86d60dcc62f42b18562253e5c98bc708d21f7a490c4d7099e34b248fc94f137a0b7c4cf4917922e24841748968922f0b94170890e8fd7245c4ae4787923e0ba44b3476f8ede187c3b6475d80e200f22f5c7870fd511362f5844c8e8b1d8c3a280bf0eb90436255810c9daf0ebc1d48c7e9dab13842454ed3829210fc0734ed1879a135c1b883ec955316fc2e282cb05762aa2739c0350b82170c7394b87850a2e1a06dc03701b539ce18c8e729d9f16fc2e282cb05762b2a736c08d06fa0fb44b6803a9b63251410a4d198b7e171416582bb14ed32de71d8639177700241af478797761e1a486c2e105ca2432659c41706da1ef2481c2e51205324e04e804494df0ffc53743238b9e0c8a4aac3f108b6106a091c955024532461a18470987b11ec5a24c3b857a0a825f5c5691b61264e4c98cac97d3324468c8125196d2bd60928c9283ff2bd465941fd97d207fc5f381fd17d507fe0ff8201183930b62528432983730b42a48c3a8caf053c05384430cae39b43674be997d2306c1018c3c963312cc1a48b190e8136ee2fc85e11b753b362b3834d07d52cee0f68b3b1d8b0854761c09900c93b0631289469d771dc43c780bf0e8d3ade2e085bf0a892b7e08f8ade917706840ce88ba8b3316641384e119c223ad62df882e9c23115475a85c30c4a38443ef4eb588ca204422a8e1095b72b6c5c54e118c0e1372281ce110a051b0636486c09b730f346dc8b8a9ce70ed41ab4adf810e2e2c1d58ade8cab023432a481588ca2042404c02b1ce512f625e88091029147e2ea851e9d6713dc2bd84a08dab170c36a4eaf83420aac756c251145d2c262f08b088cf7004433d4eab813605f2754c4b306920f126adc3cd07a2356a752c609027d3a7e2e185fd094e182a73bc4a50962045a44fc4b51ced222e44f81a1111504f609e8319004d3a764d084ad08de00dc1e242d385d2095c1694d1d806e034a65fc0ab015e123a65ec4b5077911c61ff84709913049c0908c888ffb16b43fe4cbb8296024432d4cb98936161264ac4b307c9322e645812502423252645cc8b024e3472659ccb318f932d647a8c708247320465a8123197d32c66588123197532ce65e8123196523d66578123197123460ce819f11e9224e74e88d1033a224a74ec1a1033e222274dc61f103d039605380e49d33288c0694e978292059a74ac18d0c653a4629285bc99ef187c67b4e8f803a00ea730ce6102d93a2e21f87be9d13012c3b64cf79192012c4f1464f99f60a1c67b458b8b16193a340c0910d013a1e0c68235035d3a166fe81b5016a01dc0764da9816236a2741c02f01b11a661b886989cdf157c737457987ba15e2740c4a5091d39f605480f09cf708e40da4595817e26a22c8c5910b29386e2dd8e1a9cf317ec2b086789cef36941e24df9857a37e273ac2bd0d992b8e2fe8ae29bfb37f40d94e158206385401d4aab87b22aaa5c5c3d306260d7a268c4d1029a2e2a074c15701d139ce188836d082e0cba737c4f109412c762538b1c9b1b0a3c6c647059b7e25d43824e6d9ba60392732c555073d398e07d8ecc82cf02240b38e619cfe00ea72ec5c30b7a108c1404dad8e661b8c6f04ba58ace2c641f547218e4207b46d647218ac61c82557c3cd155d2b762b48ba48e8315943a046ff81061bfa42bc4a510ad0446255811086b3129c1ac477381522df2391c4ad0e450f062ff8772877f0f0430483be8cab0de4011803a80032abc1b98dd30caa00240008adc9cab2a3c6df4e51894a1382727c0371bbe0352726c02f0081392e07d84949c9300dc1a84e3f84c209fa71ac0b7022d2ebe10b8215048207e202bc057175d38b60398e8096e712845b985309c3716bc2264003810a000a70ace230c7914be29785bc8df705dc37d496f869a25ba709c3a3004d311e0ad811c938f00dc06c495d92ba271a3dccd69037a311a15dc7b902130aec0844d4380860b3a102c1d904092ed61658d4288070cec20183bc9373179c5da4111822226e20fac22f03e938363058ec1027d37b611782330941373e11781f09b6f00c40214da982be03ba342c0290d092f9630f8be49a532c1c5a682c69a2f189440a4c3f827e050c3b980ab006e009c606c31900352f9615c878697b72f6c3bd4a7d874613cc18c83ea935f028c07241df8a92077a3b9c019002a17f408e8079027b3b94013410985721dca05dc109027a057405d495d935e0b7c4ae4a0384b629f2136c26d140627aa086c10d091d24962f482650b79245e48b892492070b844814ab9803e00ea521ca43183e2ae469a4bd99bda2f625e4c0c500352e56164827c96bb097c130801a92df0cec4b7426584ca2e52223c4470b79290e5ae8a42972b099c00d4b938f7a11943e1496f819e2e3a492c96f05d224925c7ca610502097c00d4b5d838e06e46184ad1819e0a0a54cc4b51b4a006c063843094af01841e147fd8b760a7a25ec4bd0ffa13043f74a5197263852404c8090976) (ReplayFast.packedGroup 6 0x347c0ed8c6d03c631a4348823518ea086c11c8c81070a0f340a48cb706d636dc63d4239879a05241b8843f196d08d604e8235190a08e4022423583b631b4034823508a108e63788c7b03b631b42648c8283c7076c63689bd0472078c641423983b6114463641e383c631d40348235190a078c63a86f118f602740ed8c6d0992011211ac3df04660bb20f1cc7d03c6087463d41e3879a086c348836b0622002c03480ef08721ada08ac11518d505ae1e6836b0cdd01360448285001601a40b58c771dd601320d5cc6f02d6072463b416b850a0a6463480e318f103d627883ea8117002c03480ec801731f4772800b190501be26683e680171a440058c6905e2055c63e8443014238ea005c00b00de3214119800f00e631d411c8c7103820d82037cb9305e201bc77886911db501be0588c6b001601bc63a8c79045e31cc168823118e2062c5c9807b05e2028400b8e6b1c46078c08385470a9212341d28c7e80df31f40588c6b00163b7c6388c79046a31cc1688b9301160bc41ed85711dde01bc63b82f71de60bba037c0b3016a005414c86330365002e63c80b118d602cc17880a1002a05440058691051a38c407a83c907be196c63e8c8318fe01bc2488aa306260b440d5839481eb002c34880b118d60bc40a880f518e2005c05980b51dd6196c037828d1c62028400a8c8302d631fc2488aa305a231cc1338547072a0c4c63e416b98d605ac1d2839f0952123a0b5c5470aaa05ac639428d8d2202c4635815105e23bac2b8400b8d22002a0d5c54704ce31ca005cc85016231ac0a880f518e20bc414d8ef11d4e396c3448e5705ba10e463e851b12d2248c1b38c7b06d2002c18b831503560a1c148828d1b6e31dc2898be10e620dd42f88c810bea209216ec0b118d60bc40a880f518e23bc475385750d12320c16e851b18f90b7630a80f518e202cc05882f1002a01a42bc854704ce31cc54e828501e50a6e034829b0bce17a4079429b990a02c4635815101ea31c405a80b3002a2a5c54a85bd09ee13bc1338c7305ba062c168829b171231bc0cf8c83093a18544cf429b85e239ac7788eda84cf0b640fc40f5816231ac05a80b305e22a5c54a852d050a0a6c14c85bd18f231dc0a88c7d0a5e145c27b8c8504ce3afc1ed8c730d223a9c07a84c305ea0bdc17c8c751d8e31b2319ca95152e01a407985e71d210bc677b82f1190914be00a81b08a5b00540d7426784ce02c416c42f185e2086400a86328a2f14b429740e382aa1a4428b88990c7618fc364866301c6002463e83cd0ca63ba428a8bc691331a4401d837318f9132626a814d18fa0f341c28c810992185463c4227811200ea074c0e902b231e2074c3730d220f6c11385710cb6374c7718899113a146c6388b51050a2e046348443177603a244ec22707b622643488ea70d12196c771837300d23bd41b28c6908722e046388b8701e52266348865b1dc60dcc03485151dea0d946348439106603ca0efc22703bd1ade31c835e8d230234048869080d301a463e42f198e208a463c406985e231c4034860d97c216360de8c6e80d301a435b457386d61a5a034c3cd00d231a40a282f118e20574636809118f208a42b885731cb6395c641807900ee0da41c28c81087624741b289230c1a14542c68c8480d3347c0348c6d079a02440008be1113232040388ab480d30f341788c7103b6056c5f08c6b190631e4046844300d122661e682f118e210fc44c8c6d03b6056c5f08c6b18f20234034489981222264335858f1da122661788c711dc23b4a35bc0710089023e0c981f88117023c045869198da076c5f04517804231ba178c07100ee1a4455886910a2e31a414c8c7718de07141788c748a2f1adc28b86908d6f01dc0d7801100e200f434845178a2e14a46428c7d050a076c6368091113231e228bc07100ee145a348c14500ee2f8477c8945036a31bc3488c73050a3a54642822718d21adc6368eeb011a056c44e8e389df32f840a285150a52321463e83db1df231a40ae8c79190631b411686150112265a77ccbe100e201dc63781c718ea092c5f081c918ee071c63a83030d6e31b277bc22d18f11a4663781c70d2231d2264c43b155613242b986ce9deb110c1b246b797c2022463c814500ee1adc1428e87036a31bc639852918fa32141ed8ee90c7e0dcc59046b797c2022463c8c6f038e31d43488c85113231f2348c07900e201dc29486b70b1225143484899845a0f6c68f889886c300f45f042f18de231ec14c8c7703b631b463c82f9137a0a141b082f106d631f21b0c09d0462145a178c5150a5231f464283cd062208b41b086cf1dde3bcc1784b81846206d4419ce9518dd076e63e81db18e220cc6428c6f037606e463b8b8118e93bce30a8c829de30f746414eeb879e320a228cc7f08a231f2176c09d00f9013617c814b044a15c40268eef023e130c1768c6b059a0452774c2251cb53a560e481bd18ee0a646384c5f838e31ba228cc5f1d2a114463a4e9599061bc44538091079613541f386dd1cae2e2c21d8b35190111461e580910436320c0a68450843b0e0c6db421b8432086c10e822118e631c474a8c8498bf0dac63d803118bd063e0c7818d05ad3b961ec8c8283b720cc0ed8c848a2f145c0d848338ada20ca770c28f18f120ce642809b030631ec1888ee507b63b841af86cf0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac06a495f87e638f46df492b88de25c248cc0cf19022d12481c061096e04fa480c4af18f123365e489008aff15f42bf807c8a5b233448c88cd0a5a257a466c8cd05be240c495449784ae076424b4cbd897619da65bc19303ed30461fa8abe8e33076438c4ac584a22b1224bc38d07ea03ec6088496825304a424b4c979972127236bc3ff0dad257665f895c97e30574079424d896a0f940a180350499183630683a9075e2fc22c4c589093d1ad635a8140990f047409f472f9aca1cba642cdaf093932060678c80990716dc2984c818b76389263ecc7d0e9131fe2bc828098fb02fc3ba4c7b9b520a8263cc56912c527ee74089fb086931de2b48dda98eb0f3c1f34627905a189a639c5690cf126fe27689be96e713dc5b94c71896e39e25e4ca290a8904d62b481348ca302f43284a59802a38aa32dc3f50cb520fe52c80f4885f126c2d684a5107e10ba35acc470285193e0658bc8846b027c11a460d8c1a2fb2144c6b50512193c67e432f86220cba636c56518d931be2b08c6d895e258a635c25104e931a61f8859897d32fa4140472b819e1cac2dd8cbc98cf033c39585bb086131966af8c67037a360262fc1b914d92ff66698bfd037a331262ec4ad1bb5316e2408df68a3313a428c4c3f837a340a60ec3cd06bd2fa62dd83bc97c3159c36a4b2f965e34525eac061053501b6036803a837f06fc60e4bcf8bb60c0247dc32b11f52d9e2568b66979b12b426e4bc788b637825e0c1c718712e4e5978d129713100405c49d38c4a274a5c3c3df0939264e25a83e4824304844c940ff8de63a3425780fe82432fa40938121190d2e0609d800d023928e61d7802906d60c440b586c1066128ce51980e68aef189451c43d187a208842bb423d847a231a39cc9650c1e1ce445c440d8622103259bc43f087a3622597cb2f088610f46cd4b2f9b3a10fc6cf440d87b63962205c5fd0b7a1034205801a95d70f441f64a3387b628ca06dc0db07d50a8e0d082a30cb52b5e1dd870a956311843fb4aab8ac613f40f584a095472f045204a3b88b61f9a380c3df1cc901462b9870100a1141e27481a10a0d281e5038a3a953b3b742f8428985160a22448c19f11212a5e3ab80bf0f052a563c7879f08b61e42540cbd90f9129c621d843d1a2129be1ef81dc880b101406949779d5216dc3a04975867e150a466c90312ed1bf62bd86fc84cb099400d84fd150121260d086528fbb233442480bf120d1de63ee80bf0ef125c61ff8858923f1fa43ac80bf0f091ece48f87b2856b1edc15a878284ef25d413b491f856a1df248bc917123d18ce3128a0a823718cc21940b7816e046a363c6c712e1145e011851694af170c5374a51894a1372501c5ff187d000e0a88002939b0f4c57542f9895e0be2264c5fb099115ce1e68572939715a457149bd81023a3a4dac43b15551cbe253872e872b04dc1ca4447825a111a4d8c3ff1d39267e2e28a0291db1efc47644c5898a26ba04bc0970e15265e04b8b2e92bb034c06b803706b103960a780e486a700d418c83b506a518560ac8615132d092e125837112b9092e125837706fa316a125c24b1b4123ee274845b11f51ade27486b7179e33d24b8c00d0ad23482238c4b508e123ee47d8de092d312bc6ed44d3817a134a491c56915092476274851e91f725c4373485d83462172479c19d033e23ca3dfc7bf08c223ea3dfc7bd08b61efa3efca511c2e1f7a0f7c1ef032d23a60d0889d99e609e244cc5110a7d20de161827d0b5e0c02419c4c11c951dfe1ff84488d8f158469040f58abe03d22ccc2570e490fa61e683e88b1700a4197858b009d14160d187070d3a166428246b788ae325a35acd351a920a3c67d469393962734348c32713b11a262f68bdc8cdf37444184001879a000232dc4e90ba6155a329c25311d1192e2948e7a8c6710bc08d460d875631722c6c03717aa0d522bcc011002a03522b8c0730d6914ee3a987e3017e1dfa297c3d91ca514b616f82e91361145e1bd84d11cfe089a264c5630cf1130e39b81aa88a302ac08b44478156056c08b4395812e0d9e019806486c306844da41e38c12078c18bc83705010c5621b821507be192a17cc59f0b52370a16ec1a105ba09e217bc56303da0852178c7070d3a29c428242ef8196200a176cb5d05010b764d98506853715a410b429182b63aaa146cda710261fa422b87f884cf170456b424b92ba0de4632423989ee13c429d42258b7e177c6fb8d0705420c1459b84471b51086e1ff8ea883c70cec1a6842d171d031613080c50501076e19e8c948357159c1f5418f83b20b4a09cc45b192d0456068828081d315a452b40e384fa0a0c05680330272019425980d481170f3c0ac862c80d30244363404d81320824485400b9dd6076c5f0800b0b1a31c2005c06918f2076c5f08c6f0042002c0268c6902aa01fc7438c731dd218fc44c406998f2078c63881db17c20134634828501c501360ed8be11066022a005c00b03b6317c5f0400b98ea002c0348e930435002e63e800b04362f343048db10a5232140ed8be1190603a463981ab1d0d002e03d8249079201ec0ed8be1001601a40fd8239041631cc6378189037a07246388c771b7a31b40a18c790112052c02682251d4e3ae4349818f1712045211cca97152a182a11ac22f0495086e63881e38c1a076e63e81e318d2) (q (ReplayFast.packedGroup 6 0xc642a1855f047223b424389391cea17ec2e28eb90c160ec472782810b5e14c42be839d09321bf22bfc445090e138c2bf46fd82461d5a2bfc18f088a15142af85430dfa2f72222c9391cea063c161883704fa368424185b901ea14fc222817902e615fc5e0cc8d1d720c125dec3731ad92b1e12587c6954306a42e649c99d720c224b9c973158e309c0e08d4692e7359c5e08d3c925300dc67e48e5984e0dcc6ab4873806e0d523e4c8e50f3d0dbe4e987c8840334d465282011ac10a2e1b78c38850f21cc1438d8d1a190a1e14582871a2521ce4398d76845730e41b98d7c8447088c11582291b0516765de859c90bf1894407418f831e20a2374c3c707411b7e00b801301a91a9e24d88968a93182426e418f831e17b42a18e27112d0dbe6bd836f1af90a2603982888397072c183428980ee05f20e5c09f1db205f20c7c82f031e0a9c28e818f054e09f42d782890a7e32e42a441c3839607240e18d328a9314040c782a704fa097c36681b3106e16bc2da85bb05060bec2e28445060a1b7c374809f1d2a120c3538249196e136c0098037091e01ec1d285490a3606ec550465786d6315a28dcc2318562f9c60c8c210a3628e2306cc2306d63082144c837031e0a9c13e85bb05060bec36685150906346c353803700662fb42948445060a28a426d86e90466381c24783bf0cae0a240e481bb0c1a305442f897301f62722144c2891251195e5e48657037616725f6c18f054e1b3413e825f0b7216bc1828eb90a61195e6038c131846309432b8c288a9307240e18d3f1a62152469d4be9854e0c125e4c1c3177b0de41b98d789773007c00e800a956f2fb41b58bee9543306c61b49d5895a15141a4851112c63a7c5e880269027063c12d882e8f9729e46db8be88ba309141b5826e8b0b204c22e87f88a3b29e414144f994f236dc14085bb07c1096e12d8455106d096e27c825a89bf38b426f817d088913e6161847d17723a4212dc837058628a428e85db088a0c1404f817d09be057427c825b191a15be75c827d15420a0a28ec2c3088a0c1404f817d00ee092427dcab70a7d13e62dc84f909f60afe640827e831f063c22a88ed057e0b0c68d83011b8216bc2ed87cb04fe161453c851d13aa343c7458d948a3b14747148c528a3b2ef42b784591421063e41787c714521fdc5e487e707e20b0c418879d0e1a147440d87131d2a1abc17d876b031e1eb228ec5d107e21c3428e881b0a66208a714c3751b2926fe12b89be97570ca47148baa9d3b151455bcab708562dda74acab71b4336841414e9185860c042ed85ad095a216444c896297930b0c3664abb8bfa2aea46fcbc911bd378622d8de09c6738cc2724e8f894a376a2cbc59708392b7622d862688c715a41408add0b72118a56ec28105da16e456e43178e4e106405e8321062d147e276856f0a3d172e27683f30b9539fe27683f319952aee2b385c1157539962e08e598bfa2aea6f0ce591bc1100e2018be9069a2e3a378ca9b0de2085a72fcab704fa0cd41a38b5c9cb3255419080bd035616e41404b7783c62ddc1408403069a2d72729c56712c5392e2b28afc9c7f031414085b904be29740d54cb5996a1f1a3a5c74b08b61d3271dc34316ed104e209898c9c73389455b4e2b834232a252bc4ef14ad38966c4827c846b2f5411a81348c8f011454d8a790c8d385e19d8b5c9b7b06cc0088042818f0334063873681d32bbc60680e8911b06840cf888c952f2a5c3f340bb81e203cc05980ba99e71d046798b1896ef298426181ab0b720452575c4a516ed25be0498aea8d33024434c400181120002395c96f0e5533ee2d7849a98df109467d4a038bf631ba35ac60314050c5672f800f16f6180c2ff85fd005a00bc35a42c1862a1282112c2c104490d8615c836080d305340344b3b8ac62cea6d7cc3b10491a661e686989b4300dc3534d1b9cfa38fc07847a7819e1d0a3d2c7a508b61e9a641c5ad190533162dc85af0b760c7c70385308d230ca434846718bc217e4338466d8b7a19b42128e4895eb2bd44db46718ce2331265ac4670fcd32261fa8598987b1154272828c95eb0d141998c811b4a30f237dc17709621bec055813e923311ec45f891894770acc3ce4a0794761fda4fec251122925fe4fe8a068b9b32d46448af51a35172e1c687188223172c2e6410d821a101c088897e9b3f16ec224464f8c9e0a0263fc16f06112dde0b984e08ebf0acc3d046158ebe1e321eec3dd0c2907ce03b81f316ed24e612f8c7e909b1894426471984ae1c622e6c5cd0b9e24e243bc62510ed319e25a8c669b3b15a436c48b1952622c2234c4691021362619d825f19011b5e2e186d69acb07640258ca69a4317042b2896884ef094c13b4d1f8c3e18944a54d1582ee0032688c4ad09111a3e737868f1a0716041ce41b1928a06c267eca2301a9205640a87e699f702bc4e34cf58ace085a679c4f309ea32020d8c1b10462084263ccc790fe130ee3f1845b0fe52a661998a98943b12943054a07940e2872086c407021910ce0b7830684b7096c61d411b823602ac2194cc59b4a16f2200c5c30bfa10042de43bd805e0ef2640c0d1190131ee1318c7b05b1172654985c8997f189451e4bc584c62f1458348798c4a21e222fc81108be1fda132c5fb04c93206064801a98f3116c3f0427787e202fc13b841a92e3) (ReplayFast.packedGroup 6 0x251a117c6251021023e0478045013608ba047ce75011d02de5128542811f02dc141827d0b5e16ec0478239060d04f630185fd0c0217ec013813d0dd108e60b2845283e708e414540cf8fa218943ec40b7816e2d8c0f9827b016e0b0c04782b70916033c3d8867c856f1e9c15882ce84f707cc05b8b0506dd07ce05b8b63031d02de16182bd011e07cc18180b70b6617ec2d485fd0c06009c13d84490a8a0adc1a48ed4856f16c430083ea84f70adc00b83a283fb206c19487e683c70ba43ad40b786de09ec0f1828103e60c0c16185c50732122c0fe85110c1602dc04c8ad6816f0b0c15e81f306060dbc13d880303c60a0412f89c90732122c0fe85c50a22182c25280b707420c7c3ab43a195d21d5a0fec5b903f90e6613d82810b5e367c0474355863e2ba213dc36f0586023c13d839912720e84636848b06a90e8604782c303e60dbc13d83990606393c1d0848b162e2bf21d0c36f011e0b0c13d83991c9e2b1a1ccca570a850cde0d4875284473b5c4538cea83e7023c111836f03e631b42b28cf30b6616a42d885b507d60a041a580d50152114a0f9c2c3057a023c2a185e703e60a042dd826106120414229425b97ee06e45fc41fd962e0faa0f9c36f0586088c12d854309de023c2f3846f1272171413d8e4f01ea0fac4b386010b7a33f4203803303e607dc35e878b0ede07f41bc83731b0e071c6a8425b857a023c12d828104c20cda12dc22306de096c161854309de393c2a483ea84b7023c256825b12550d562e28e4b06720d2c5ae801b050202a467789b90a850cee00b835484470b0c111833b09160dbc0f1c1e308050dbe16185448677088c1408261057a023c19bc309020a386a111c2c3011e09ec111848b1e022984068854315fa180436b4223857a0b0c19b82b11272088c4b94337811e0ffc53080d1066e1cdc19d85110612376404783ff066e29840688737067604f4216896286770f1430483ea866f023c16185410bce1dfa047c08f00d60afe0228175045f0274184408f80d62d8c035822f0586023c5688482845f01ac0478487091205dc25a84e0811f20dc047418f857e1f1a047c06b0a8a319c47682cf160a1f1c035854518ce2b1c28885c511da0b3c50c82be80d7063c04782c300d613e468887ca8447272414481ae83e7097416c81f308a101ae04782c3044601ac1b78bcd031d088e04782c300d6150c111818f002200645c7825f0b8a108c6dd878a80d7063c0478223003200445c7806b085610b416185450a22096c120822e84b70b0c2a2851112c617ec4ea422f8b8a2c32035c24b011e0b0c2a280f5066e063c67982230022150c4b3806b15fa180428a850d0a0200645c7825f0b8a108c72e85231b7614ac0cb825b045e1674124807f0676103c55b433b837a103c6ad8ca10df2327a12dc25b06e620e212dc59d156e146c0dc8c411472310a111c08f031e096c111431f824206f42e6425b858615141a6833b19022e3a111c18f14c2023c16185c50a8a150c57e86090806034413d86710f16023c16185430b8a063c2a28afd0c12100c13d86010a1a03446d285bd0a560f142448a6119020c7c2918cf312ce01ac338851501ea0af4078859d04b610a4270822306f22adc32b828f0c29088e0b9817901e2096c1878223022e0e6410c83a1156e31546308c63010e0f721d0c3a1051e07040de861519390e860e08d848447096c6948b1d0e0607dc1d082230792126462a8c61051e0ec224cc08d1cb6395c24c828f0f9112666cc852f1b2d10a618184e0881f33dc3ab4337811e0a9c4098828811f1474047430b9b520a7215fc5311021023e0478283031e0afc2a28e2501e90afe0c7828301a209f412f8e750bf620dc185842b085203d433c853f057e16e42dd831f0a9e3232071ce870c9639ba047c283031e023c13e840f1b12038c25685b512c6034412f82bf066e15aa1cccaeb073201f2207c27d0b5e126c071818f04fa16ec42c847d112e20ba185c56f06090bee5de8c3084b723541bc825a81c7063c13e825f0506034404782bf0b6a038c6c4842d066e103a071c27d0b76063c0718837078a182457e40e384fa063c12f828301a2023c73a82fb091217142da84290c16038c0fb830b0ad601ac29981b309321d840e581c303f912662ce8bc903761832185c18f091233cc29f827d04be39d42dc8bc11452137a12dc36b181d090624c8a80811f063c04784fb106e150a047c18f04fa16d404784ad04ce15f412d408f831e023c2b3825b04820c1212dc8370a89090613e825f1cea063c75c8241050603442d7842b057e126c66240e384b6063a047c27d04be16bc2da85bb05f617145d780e30422023c144830a81c709f414180d10b7216d41218ec301c61d0463985448afb11f474e42bf96ba0afa298c3e30fad12665ec8584888b12b430543b18f221e84260879284730df41bb8c32831f08e40c7851d1b6e0b0c07a8544847311144768487031e17ec2e285450a8608e42af80f51b4214c424c830312c60ec414085af0afa118c293c09719e90ec62fd89291c9e149c1d8835c8a6317ec2e288031252393c2938b2706b912660c784450a8a150c07a855f11da121c2bf884b0932085c29882810b5e15f65b9852912e514c60c784450a8a03d411c85430bf617144948e4f0bc2280c5ee4499831e11142a280f51096))) (q (q (ReplayFast.packedGroup 6 0x34671380d08487160c2c0807c8223097c5ca40d1905e034429e410d96a20c22068c0d104f61cac12185f90956258c2af810d04c228ec31281111416251c4f68a3d14820fc4136410d8bc6043213dc0d116c6034412182c919f6128413f4243905e389c06882430bf22c1429e42439c4e14f428e808f0a6a147404780d104861cac13d82831c7e02f464b85e307610a0e13d824301a21cac0cb427b84860344395827b102a0a0a176c62511790a0e3128a21128e0acc2af88b90e661b8c18b427b81a2090c3958bf48487034428e86bd011e24642fc85c51432157c0888567096205dc13d8243149625444f88c3b056622e439986e30dea1a5451589df0836134c6d5424384860a0c3cd892d09da2a5444a8941147607641c6871b11710a0e15988290d2a09b2121c9d9125e27d427689e513d2090c457427b92fa1af44c389150bf2171450c855f096205dc15989a7132a262c22d88b90e661b8c37a895509a6382a121c38d07ea1c62068c6bd01a1065e76085cf0c4a217c5fa88bd147a266451085cb13b904e622a84dc823712e443183f510c903761ac845310690346713882f04f6065c6d3827b1d82065c08d827b01ba03441308bf502220acc12b81390be215a45718731093a10d206ec24f032e046c06885f90ace394c242828d01ba24e45d7838f12e6090c56b872d192d09ee29e85f901a2046c0cb824f011e1eb448081110b8a159c72f83a1054e09ec14182ed152a17c439986e31bc20c5c49a42ed85da36bc3f683f304d90bb62b385f10e661b8c6f0831714010a0e50381110be21ccc37a89e90a56148a13dc567022224dc2f887330dc61f9418b8de113fd09b627685990e66281c45c424f99f62e520cbc0d10a7a01ae5bb8e3b00d60b2471c411b81a2065c207811b0b8a158c747828c823709b412784970b8a03442b181971d1e103c08d89590b8a158c74789cb04ae2fd45238a4d142e09ec28c426d9356093e20780d1032e17142b18e8f1b4e03440cb85c50ac63a3c76082b3049e0444068840f032e17142b18e8f023609b44e581398be21ccc3718577105a04e44ed84e918d109b62e285631d1e2fd2127c5c501a2158c0cb8e8f04c1046e2b185c509e2046c07a8543068e0cd41e482ed16ba07ac05e840b0b8e20bc14685431cbe0a9c1ce4197881e03441278499032e207414689ab086e09b426f82a7110a256424b82570a0628fc27485130ca20a0a26fc88509be1aa43898959092e28d427d8503942e125c51a84bb0cee13a452644fb84ae28fc50681a909d2148414a84430ced137e24b86f509f613a42cc893d1286398c4a44437892e09b44f989ef10da24c44f3854113d5065e207824f1b4e0344207824f093210dc2bb8197093b04442f8873317ea127443b84e90972166442644b987e60fc4437449d822217c439986f50d2a12742cc89471282398c49d449d89d232fa24cc5630b8a046c25c8dda886f093c130c6251331093e20785c50932098412787af103a1e7c24b826d04ae137c6d784e904f6140a127c2610b8a12642078111049e206c21b8a95147624bc313892c886f281c15982570be21ccc371843702721a5471744378dc604e44f4849d13c9093e2e28499133a093c4838909122223ec482424f8222171424c85270566093c3d284370be21ccc29883f30c4e1c94274897a8a63261429889808a4f149c153827c8a4f1e9408885c5093217c43998987105a25f221bc98313122b744bc42618b8a034424c84f101ea10dc0f58261011e397c1bf84e30606149a130c0f5172a098452e8542881f0344207853c8a630fd4717452f887a0a5224ec4e91911103e71d806b0592103c13e4497892e24f42e98952892f17542eb8a12886b1ffc1f98513103213b440b40d199f60342207c40f01e90ec6088862510be2fd47608281133228f434a89be873b17c439986e3050318cc4aa8bf4832f0acc76040d181a209f208dc97501e903765a885310369034629e8de70502171469082c901a2065c36f82a70a1a037408d852f092d046e252811b13f610d42d68b86832f15e436f8d210abe0e841ce40d1811e171453080d118ba0ec41a187370abe26dc2d68c85032e39ec24e454189d232f2298c2890611143603b850c8a5f10a408885f10e661bd42918829100a0e343eb452b93ea0e344ec45238fce20143d687110ead147625f882e8a372d34228850d80f2162227dc87f142628b47318a3e8943128472844f9864a1f4a08dc11b073e01e406e848e84f709ec4f044e1991632c400544df89be1e7a250c12d0942126a26fc7af04ae1e7c3ec88250ff21fa42ea84e907e2287a24bca5313c2256450b88c7110a28d424b89aa894316b4740439b873616041ae44378ac60f2421b84a10026340a1cec68f03e2160c24f42bd857a0e72185c30b05b104e64ef8a11027227c21cbc729072d12662b0896886df15841b742df85be24343c3448980ee37d2229c333190110a6503882e876303441d84423931a2b9c410440f869a385a170c2e105d20b944b042e1920a0b8448d44038f221e3c3cc878d0f2e1adc3ca41338bfe0b6416b81330aa2182a16fc99b13760b7c4a543c99d8a08421d8cda515e90e862fe8a1c873331641b98d9a86df17ec36c431f88ba1e5215ec581093d0ade4fc846514890a2e7658a2684f70cac4fb42398c42) (ReplayFast.packedGroup 6 0x2c1c4a28bc3053904ee0ae829c8097012c5338896821705dc25886fb190d015e1bf84e4809707c41df879d0096015c140810b096a0c5c648845e8217065c140804b0216015c14a813b0ace29f40138be0818f12d40d580c71749065e14080570bda065c22a835906862f645948bdc832f015c02585fd05020a545f0813b87c60bb2085c5ed0096015c15680f50686150c5848bdc80af015c117810b08aa012c25f829504a217b445f894f1b4e14d45fa85cf08ca29045108a3d07e606a427684410ada0ff4551410b8096015c0cb85670b8208bc53e85cf0be2009c50c87330dc61a240858321035616ac2778c96821717b43128bf50832288202bc19700960b6c40a85ed03e2012c0cb82db0ace03d408580e300ae0b1415485430de22c2416f824e80af08bc0f8804b032e159c27880f50582042c14a80570b9e17c439986e30d5e079c0e9832104be0a0c16980f704e6395405e813b02de090c03e835d07360af209dc13b04120c22139ca37083227e212fc9950832261a117c1971576012a0cbc25f045e0b2416a82950bda0bb40cb83e30a6a253a117c25f00960b2425f8295045e09cc1f1422f82ee12c409c85cf0be21ccc37186f5045d097e14a825f05de0f8c22a861f056e2ca46d342ef85da097e025825f097d0b562f681f100960b2425f88a9001908be46288ab115e08bc45b42c980960ab407a8321052a0b5440a82c885ab157c73242c98b9e17c41f187330dc622bc20c88b6855b157c2fd85c114310a560f882590503012c25f81f10bda22a2139c455117d097e0bb8e50845f382c2698726809708bc02581f105ed08be159804a840f02fc2c9859b0be1012e3ce822f04be07c42e085ed0502238c4ec88f917ea012c2b383a113d214ac10389f10a6a32d454b8272840f09444fa85cf035213b435e89e507ea081c665832c840f0fd439284930d5214ba025c86b13ea22bc707804b033a1a840b0820703a607644c38e27046e10bc16b850d1c690a060f8878304be20a4117825f05021d5c30f82950b9e1654315873b0be202fc351861b12aa0944156853505920b5435e88b30d2a28440ce84ed06450b565278a3709da0fcc2ab42c988aa2942156c4670bda1e2c35e87be852b173c14a82ad14a90a562e785950c561cec2f884670b82159c1d082950d360ab45278e7f146d0ab62e08567074216543158251055a06ac273840f0aad0ab62e0856707420c8420e86bd0d290a5627785350356274419083f308390a0611781f110f209642f68595017e1894351861f148a186c35e828084bf07c41df80f50642157c11781f10b82097c4698853125e02fc3128947052a0b541d0891512be250214ac25f01ea08bc0f888d3125e187c4ad8853017e0c8444a819d1626116c35e893a84bf03d412f837f064208bc0f885ed0c4a0a545fa8bdd10f223c41ce841d1b4e0fcc5948a20852b187c2e780f504be0dfc29a83470642157c278822f03e2170415683b105aa0f241d081d303d6297414a82c9083a221c177887108b636b42f8441d817e38f42ca42c987de0fcc34a82c9146d0a5612885cf13e221ac47c898713d206a417780fb13ca0a0c1fa86b10d661cd431a861d0be20a5421e84948763097c156861f01ea0dfc29a832101c608bc41f83b1083a20ec44383e308b61af4438441d817e1654351861b083a2944207c3f310090ec64f889d9115e21ac0d4819d0096326a156c0f506fe0d1c190855f09e208bc0f885c10bda23f442288e3055a0b541e483a111ae074c0f588eb14ba03ec177828311ce1ac43728bc6855b2384422883f111e012c1d8425f8bda150c12f861f1612256a12fc5ed0a8608bc0f885cf161217b45f1878b11fa119c156422f84be08ba205c09d042d0f8e2e78a8f1c1d097e12f8343136e16b4353425f895a170412f856704ce0e842fd8a7d004d097e51d825e877f0acc17bc2b90ee1097e0f885c10bda0efc649825f09de22c416381d507c618ac39d85f105ee26c44d085e71d310f8e3b587831c1e1e721dfc1f1097e17b445a433584a6245218bc46913a50ab630f8317110e256c39980bf174d09ce12882ad066a09ca1d8c0d7152e002a1cecec1055a22e439988790d3a0ab42f6859517e90cd66fd88b8862f187c2f8895b055a23fa17bcab10f8d0b863128bda85bf14b416f83e305c2278a177c40905910b5659d803505ed0aa607a837f07060b1415480e31a9a35c40de8c4e8593178c4e28c8e85071c7416a825711a507e61e4836700e607e213dc5b909e613d4327425f8bda150a0f8c5ed03e1097666b8c01037a3322127c7b91a9108f60ab84c483e320bc068889683cb39bc39f81f100f60772099c4f70af63112087c38f077d037625784dc81a3299c03540c9900e0e343ec406b8d7a034412e82d705b201ac08780c905de07a46f5849b0bc2097c29e40c981a2097403585c50192003424f8133100503261278b6300d70344401825d049e0b5c11e81e905b2023c0f2806b01ba25c401b80c91c4e14f2064c1ab0b56126a035c0d1047a200c0f2842f04ba0b5c0f4848500d603220f2c25d05ae07940f68e270a3508f6068825d049e200c11e8de684db20e461a81b9188508f616c842f08a2111c03b8071131d0326064853c822b08f44e140c984ba171408a80c90ce1098616c84890171097e26183350a85)) (q (ReplayFast.packedGroup 6 0x35b41ec8d72816f01040c183bc80bf115445f828c8087090c021805f02161ecc29c82ba80bf06fc0218a6718b62f944174043816e0a9c0df8a2505761cf408582a7037e02dc51281c302e6299c2e085670742065c0d8824501ae0aec2b385c1095e017c305804304be05c20d8c567043626844d8822f01a600540e940b7816e06fc15381b105761cf405b81b1057605cc153810b038606fc0e4821311da121c11b824583e220ba11bc5670b8212bc02f8d430c15084e08581c30b82159c15381c90bd208bc2228245046e0f242da8212846f16d42f48b1901a602a415041b1821604ee299881a816f06fc15380b70a860ad415381bf0a7e05cc2b381b1039604ea0d8c567054e08dc12b8de5027706c409d425784ae36c409d426389c20dac0ff412389c2048c1b681fe83f307e4183425f8506247a12bc3b50776009c639405f8ace00441a5805f01ea2eba122c567069a2bf20e5c5671a6d070e0ca881c82f317f42548c72818f0d24063417394ce2f9415a882f04d2072c1538a2502e605e40e1421b88de086a11bc5df16a9072e12282370395091631281ca846f0ae43bd41cb905e0ad415381cb060d083625b85651c19072e15381cb041a14e421985bf02ea2fa47228e931a0e16d4580818e841b299c106413b82760c1a112cdd10bd508360858a48832f065c2f48bc483f30b8c182410b846e042c41741c984c631ec43e85e9128a0c2a085c2a70d9a0ad40df82a70bbe0c04240810b094a11f422a8a25038a07e42648b630fce07243bb877504ae1e020fcc2a7037e177c1808481038a11f45128b630fce11540cf81c90eee2eac3ba410b854e1b340df81f9054e177c180847d0902115451285bf0a02089415a8a67038a097c2198e690216083459a8061069e1a4c122425f8d2a2a5c20d86e11be2072412f88ea839306840e4425f91ce23fc46b8833108908960df82a70bbe0c0423e87e683f3090c15381f90e7a0ad20fcc2a70bbe0c04240847d08aa28940cf8a970fce1a5420d86e70c1e38dc28541c98fee1eb413b8756838b17fc11241bf94ce19ba09dc13b04bd06ee0dd81be83870c1412f8e451d2506fe0e181bf183106ee0e281bb039230ba0cfc19f03f1072e15381cb17d109a6153830684cb12f4029422584c60894583425f9412382212cc0eb04c9095e1f884590e19093e360832e846f08dc121c2a70d9908de5338be484273afc14f42079532227a0f6cdff080a076a02ec4b700ba0d020f5c06b097d079e0358212834b01842b084b7046a04d443a813f03d602ac1e18a9f078d01ae28081e700d506664e383c6830b0dfc577413995122e0c559406b8bda01ac5ee41338152387a035cb630272187c09985ed00d61d7a09cc3bf026712fc09985ed00d6225a099c1f1026604e42e184b3030a06942b48ddb03323abc68f41a5830a04cc0cc86251d8218a445e419984b206160f881390966170c09985470c3e06142b484451bb6248c1d0819903e2170c25985691bb609a20cccb7b0bda211c46c88ef01f60b1c58841858266151c2f68199046e04cc139818483330614099861f12b618a446441858266151c2f68b91046e07c430f813302722e44391850116ce237c0c28e0309d60e9c44788e711ba235c45c873903b2095c39981a503321c9438b83f707f20fd42a583910e2906167018889119e11840c24139826617b409c820717ea3abc0f64207827209620f6c4eb03da213209cc1f10486081c09c81330c3e3abc499420783e2081c121c24303e20b4c09c4207827204cc30f82071d5e2152103c61f040e1e8209cc1f102722e4421782c884870be424d420784a2173c2758595040e1a8434d860f0826144a0f6c0bf06c104e609981391d5e1e7209cc13309d6234c5c886bd11c6173c46b813911cd06162f887330e0e264209cc257049d04ce0f885ed026615a409c85c30966376c75e813906de07c209cc133030a07b442f81f1095e27d44418139040d07b644b81ed112e1af450388b904be1cca0c2c78104b20b540f841338266061415b885f0d1207c425985c30ac22a1417681a30c4a0af45848242856f09640c2c1330a021e0c0c287b50e462d9c46688c50a0a1ccc50a8461117106160f884b30b86187c2b08a85030a1dac0d182c104e21a84584860f056d06160f88e010ac212cc28281a305b61ccc4d685f10ca611541908c951c66061216dc1a30b2104ce16d82df03e217b442f862510f22f745fa8561040e090c6d38eb31d0e04ca16fc25905b707c416d82d385be0b4c457820710750b7e0f884af0a0a1ccc45881390be10b6e0f8878105ab2e441cb82c985920b4e2578138859322e447188eb0e660fcc3718a9708350b0612989fc84d317b44ad8eaf1d7907be13481ee83a7074c75042438bde3b0445e824314790af64cc8a9305c22a7215bc82310ba1daa0f7c4fd03dd0ab61558e2a81a328a406842a9845a0f7214ec4a712ba20d214ac61f0bd62b62141c61f0bd50836085820d14310a062428bb684e706847578335145d097e0d0869d05e23a8c71587dc83cf389c0f341ed83da2db20f8c8971c4e07c2121c1a3158908de217823704863b9c08b8015001e005c6ea826a849f116c1f88afe8487034445a422f8b8617ec2b1844483f3068444741f18096079e2f6853c83a700cc0fc41ab907209b4611419790fa) (ReplayFast.packedGroup 6 0xf3407040a7823e1aec6184029937a020435c40059ae600146b88069028e047c7218c31005234bc0a2843b1ad900a601480df1a0a02a40538d6b006e059436680d8828b13442ad8aaf1ad9037e0028d71087a037c2678144828f00146b884cf014e35ac01b80291b8a341421e814588961fba083c09101cb1b7431f8b211a69029e0028d7100d235cc26783cf014e34bc7218c310caa145c321811f0b1e04c432f40cf805e0af2002c069019e0bfc0728d6b1a5e024400283690caa190c2c78107026235cc26a8c74826301a41d383af06ce3292083c0e51ad61954320855b1a5e024408f86bb194a04c4692814702d213546b940e586fe0012067c005014e02de1bf8d6a814f029c7648c30814f00a4034808d0caa18ec331803f016e035c0be8d73028a05740ad83cf1a0a34945a68d6901ca029c251866705ce1ea425d8106816f047c09b80ce800b00a403480051ad602dc7268c31090610e432a863b03031b242b98d6c81ab18ec364810b0d2d033e35d8ca4816f35c401482b112ae35c401487de800b02dc01480050fbe35c205bc0050052120a002c0b7034a063c6188d6d06e600146978d7309aa1f0a002cd6d08722abc6e9808d06e60f3406780370052001406a8ee3026e190c4de8ca4816f10e46b68d71030230c41ba81c3074e2abc6e983cd0332023469780051cae1b7412783e6800b0e9c0678d6d006e00a40348b8b06be35bc187800510960ecc60688730076329427a863d016e39c4692804f01ca047c6e28d0483330f341ba86990dba395c31f819906bd070e6b68375005201a472483191ade0bbc5c58ca50d9e0e54385855b1a5e047c2688d72830300dc0348040819f35b401480a90156377c6828d25074e033c21c80e50cd6374c2c781811ae22abc6188e410d3234ba0c0c0cf0052070c2458b6f16e2177406dc50f1445033e01480a91a0a35b401b80cf090635c2067c069087e273c1ba82f0816f02ac0968181011e036a014c029019e35c403482f906ee0df46b58c31084a10b405b42f9819e35c40148d73099e1f0a014c0cf1ae235b40658d6d005235ac1b480cf1ae210442b982f90d9d00a60148369019e35c4208833d070630c46b68301194a0e5469784d701961fba180c0cb137a0be4320402986d2033c6b8841100d210e46b6802908e2060c1804029819e35b4352843906d235c4208806906ce32940148d6b07060c066188aaf05f31574235824f899e35ca014c57300520ebc12740cf882201a42158d6b019e0e9c17c82ff9c8630c217cc2f70046195431e8559065e35b217bc36b1ad9033e0c7847f019e10ac6b58069075e32941ca803306ce34bc08f81311a4a0bdc01e8c3085ef051c04886550c82156c26c816885e3010461842ef86ea2b6c4de42ed9d9234ba057c0d701a602bc1e242e38de6370c74642e1805a0af216fc06903050b6e618801d006e10e45b8831b063a0c644cf8d6f1ada0bec56f8ddc85ab2df468242bd80d200f213ec3af0b1509ee03481831ad636a421c8385166a35b454d8d351ac632941018050846b35c4113c38500d201120e5cd73088635b2070c3af01c21a120d2c38114f106563398d70831b135c7304111879635ba03fc4390ae501a60348d7309aa01fa034cd73034a3294034807f9a5e027c04d81ba80d306341e7813500fe01d40a6819500d2396c76d86db039639ac1f38c31074e0eac1d7809d1ade35ac0888d62832b089c618809d0329089e1e7813500fe072c36e83ec843f35bc1d5821f07cd06366ba818d1ac60274618809f1a5e04d432c821f83961b72106c48d03b9072e09a863f1379063609a807f044206344b741a5813202540dd4199800a089a0cacd63043e35a20c6c6db0283022c6b4413d86e235b209ac36905f635b41b58db71ad5044618c8701073e35842a3889b1a6903a65c580cb887635ca063c04300d60652062c537011d01e60e585391bc9006e2e0806100362fac10680790279006e11a801b096e01845ea80c7018a032a00dc4b70b8231dc00d8539011d032e43a89030156018425b8567033103162b385c10c160c0c2d985a90b6216d475883c104fa0af400a89c70281006e03085670b82118c0628cf5026a09ec1f580cb067e0ce404785430036069411a82130222063449386b51906249202ec56900ba03a2169c5090593186c2cb425987fe096422642bd8b820fac30085bc857311242258409020908be1cc837d045d0ade63e87bc836306c44b94237846e2e4a15ac59f093508ae00886be82eb2b24115402782ea01f200cc5c10a79004e3e38013056a005c00c8027181a174215aca9b008207a603a813c801b07a400642a191ca0df41b88c2284732ee401d414384721e8209fc143027e02ac741428b911a236c0ce88a4837706ec5214277989a31442488c1684af095c4bf8a0e84e71db40ec87ae84db0f2c1d4865e84d30dac1f4425f8cc61b2422183d91776078212bc97f051503c607880f3001e1d72122cd8b166e342c21d8d08836306c41228257037209b421f8c0884af308c21f8c06848b20e40e381c115a9090e6af8d8b037236020d8c1b1087e33e461f8c0a846f29c4597422f86e2315a10dc0450136138a109c07b05fd074e19b874683933a1c5a8820e8387003c19d41bf871e102c02241b184da35120cbce7b0c3105ce468876c8217)))) (q (q (ReplayFast.packedGroup 6 0x1542658d6303f6061c0eb8dd51ac1020600e8d2f02b60da46eb811680fb35b4682800519aa028c070406d800a335405180e50d9d00d66828d6d000e35bc0028cd51862007c03682fb006a2e2a036c1cb1a0901962218d72805300a468240358d9e3b8c6e9864300da26ba014c3a7000e35bc00e8d2f07560ea46528d6b006a025c4cb811f1a4a053c0028cd50146001c6b7807d0cca388c08184911ae500760348d73029a030c04884d5194a00746b58065074e1c2c08f8169005219fa032c081005300a40618ca51ada019454d82fa80cb001c6b783130c7e395c048800519aa30740328ab9186102066b984d50122001c6b786dd1b9901f60028cd5014635cc0f08d6c803b00a40618ca51ae613540038d6f007e0072014cd6d06d2030c6528d7309aa02440a680071ade01a4189807d1ad60dfc6b8843b183a1b3c72b855b0dba00a4340407d800e35bc1898d7309aa02441ea83a9007e0f9c61886dd00ca395c60e40659ae610ec11a4029823e00a4385402d8312077a00eca9b1861001e00e8d2f000e030c6524007800e0ee41db8b6f16e2182a003c01d1a5e02440038d6b1ae6053426a802d02d2047c3798c3106f2041c32c402d800e35ac33f863f0caa30c4113802c803b00746b64041891a0e9200ec0071ad6010461886550c86163c31f808d00ca007465280811a0a2df4023815d001e349406583cd000e35ac0348e5b043201f41ef8d750d5608846b082691ac60e9c489408180ca01bc0038d6b008230c432a863b0cc60382037c00519aa028405182d480cb001c6b580650c7619540208c3080cb10e400381811ad5010600e82e1194900760038d6b000a335400e8439008235b40048087075e15cc1e6836b023e049472b8d250dba01bc1484041803a01246188081186210e40038d6b000a35b451880d5047100760028cd5003a34940928008803b011c6828d73000a335405180071ad635b41b583cd03c2110c3358ee30d2d001e016800519aa010465280071ada00240438127024a34bc69282eb18620bec11c863b008e0074682404781622df2020c02d06fe00d403483b500ca24fc18c8b7106a22f841a9402d80823294053802d1ae635c40028cd500d235b421d804700ca0e9c1da8d6b0ae61b0440440479ae635c46b6843b014e001466a808b1a4a02940208ca5023e020c6b58047027a02da045cd73008232946b884cf011603040978d2f029a02440b486830b1e04f432c40c18116010465280c11ae2133c0028cd50de60ed41db8d6b192a105c26e88668117010465280c11ae2133c1e7811f0de60e9c1da8d6b06ee033c1f386dd1cae022a067cd710082329408f838901821bcc1da8d6b06ee001466a802b074e3a3426783cf01ee02440498d2f1ac6033c1048d051ac234d421e8189047a0fec09440418082030c69740418082029e0608d72808335c46b68371014d00c66b8800519aa01a40ae8041001e00c40778d6b0f1232ca053cd6d1ae2001466a8009023e049469280cf1a0a35cc267843f079a055c12f80a70dde187c23640cf82b6372c0588e7709b9030e0028cd5024e0022060cd71000a3354618801f099e0f3c736408b936a35b203fcadb00750026004807f18620bec5c1407f83f6012403481bb12160802004c2df1ad60bdc6b586850c9218bc72b800519aa0094004841500fe03046b686850c921b1472b8645075e0c442b9816b0662131c2e9819b04aa216a03fc00519aa028c0528d051a4a36a403f8d6c80131a14324862f010e009413e80090185011e02383b500d21c2c002874300d2001406f8035076a0c641ab8539009620ba023c3b5006a0c64440837f031d001e1bf8007008e30c2003c087019e35b41e6800519aa009421c8aaf007603f4718863b0c7a1b24738835f001235cc0458d2502a6049458d8007009e2e0c0808411091a0e9c0fd82cd17a237941a78a6f03c9022e21c8d6d019e021c0028cd5004a00ec1e6863b0d920d7c00480e91a0a057c6b9806901160f7c03e82190281022e0028cd5004a021c01d863b1aea35a4116808a81d32abc072cdd301c307846b940df876a1c2c3a1884a808f01a402340cf9ada0dc40ca82fa8197054c6b940a78146110c58781e0810726d432e8674807f19544b6826c800b00146b6401d84be35ca002c0051ad601a41e6803f05fd00166b680831ae200740348371000a1b7431f80df1ade029c65289bd05fd029e1da8366800b35b40418d7106e20f3400284cd019e30c404680a707ce32941d389bd0c8215740f880cb08d9037e0418d7106e2395c07440b78706273a053c01d00d20d9c0418d71000a1334046837d0051020e03480051c8630c42668d6d01060bec1e6808d007e35ac21580a7074e03941f340a7807e35ac046801d000a1334034870b1c92329418c821e810735b40348e4318620f3405b803f803a001426681310caa25b432f4029874e0ed408883e6803b0074652813714d6001200ec00514d6029c618801d010635ac01b811f000a04b4692803f1a0a02a40b2877310ae0b6c17d8029074e0eac4408d6f074609645318db501b100fe618808101be042c01f40df986218ec17d89bc807f053c331803f0c5a128c45182e71ad1029e1768005010635ac0d284b102c61392041c0a70102020c1768c30814f047c00284cd00d2029c7268d6d06d2) (q (ReplayFast.packedGroup 6 0x6cc0da801500ee033a01bc033002200dc05c8df7016217741618083015202fc22485b70896028c0b88df701da01dc04c853f0492099c2b38ad707d502fe2ee80be817337dc05885dd0586020c05480b90606112420381d306aa03565e1844a817f102422440b9889617746fb84490812041418440a99b6e2a6c02280710136112420380b90f8e048c0e9408b83c61d1a01bc0330bba004405882c30b7e00dc6db81b7011602a468e408b9b6e2fe466e837d0f8d00de01b81f30f8d020e3bf80d6806f324c54d8a7919a6002c0648203198100ce6fb80b1054e1e443f985d505861e0c0d480bf011600dc4e7803303e629e406a40378f22065c6d182970ff60b5c06d403381620a9c1618783002237dc3c880bf13521a84308860f0fe617540d4808b0642141c3f88033032e038c3fd851f0fe900ce0588db71bee1e444e782c3036e020c0198bf906ea336a019cdc701ae10b401b803301a61fec05582e91be61eb2041c5bf19ba035c2f98349010502fe3f98df701621e440d480110e9a0b0c3c189cf017a02fc3ed80d91bee02c43c889cf02ea065c6d182970ff60b5c11780db85d21eb206ccdb7153601141f0807101362e2413140d599ba0ddc66c40c39b6e29e41f2406783420cac13a86a10d46183c169401180ce02d40618010819f03b422540cb83422922061c8bf0a6614dc05882a70b7e01e436380cb08e60c84061881a81971b1c3e3881b03fa030e42487ac80f314dc0c740118022208a036ceaf101d019e03380110a6e1fca033c0b105860a9c6fb806718e201e403685bf096e191c72c86790bf2099203cc067096e37ba036c5690aca1e0c3c887650fe218a43fa4067939e004405882c31bee1fcc29987830f221f3c03287f08037094403740118fee01b400885bf1bee14542ee80c31bfa0afc065401180da006c6fb8515016214fc5cd82c30b6616dc2048407160a01e40678d15188e0afc06a80cb036600446f2806681ab145406c80110366032a067c515019e01e405885dd0a7e16cc5828407081216ec2db8b9b058616fc06a866d1c3a0fac75288cb023903566fb8515021a033c03c8407081222fc5c0838f0195033e7738c7e80f3145429f85b71bee038c2af85150a7e0fac10e80ca8037145429f8df71736006c03c81b30ace06fc06540c38b66030a065c0cb03521e72065c1750f8d01b605a806d0a721dac6fb879d1c1e1a84307896b103503260058cdb00a23362036c0b501620a9c6fb85f30a721fdc05d881b01921e740d085151686194c03687ad0ada1c8430c8e46819336cc22440c7871e085a061c5a9089102a60548cef144503063018647059d02ee2ee877e816b02c41618782816320dc3c180b11bee1e72058cdf7179e02c405a40b7855631aa05acbcf104502c60d482ab000a02be5a88304814f02fc3a6404b8096029c40d404b940e115402540a78c3e20c453381ea814b136c13340a397fa096c0e381c11981025e3ce82af0f6d024640b875115421e5a045c2510525021e05783e4810b068413c82dd05921a8a025c9770095020e01b8dc701a6036c69c4081843a043a03fc0c70211004e2fd85fd0026384a015c1a309d6094c0ec8ea31742154c350869b0056058430986ad16d208142a5854d0d0e021409283ad045a0f5c0a88e6680fb2a6c6db83c680df068428589b304e9019619381a116160ab202ac6a10c1e108c524404f8f0609e43fb880510460b04315865a806700cc22a88bf009e1af45148240809f0d0c39483c48067170c01985f9164900ce22a897707ca0d641e28dc7015e16dc2dd80111d9a00cc017804b01ea0e8c13081f700ca20ac027805504e6329a032c0f508aa0d641e285bb04c207dc29c824b0e9201943d187610f7635943e2406d923a17dc573406997e20c22032c7c10f8a0e343dd4055819220aa027c7d91d121d62023c8911186067447b4009833e002201fc60b0b4e0b5a01ac2cb053d00c673e8e19017500a602183bf0f0a0aac3cf4025999e337c0de8c04803b15c476340098ece06743be4007897e091c08a817305762ed2002c135004a0074697811f00123294002808d006100160038d6f005235b45c58ee30c86009400e8d2f023e0024652800519aa2ae4018c2f31861009601480251ada007469780071ade001466a80311b9630c417d801f011a01fa018c029003a34bc0128d6d000e35bc0028cd516de2dc42668035007e32940048087075636e409283691a4a09ec018403f8de60b8c1dd80fe806b001c6b78d6d07a630c417d803e80530074697802502ba01a4014817d006a00a421c801d1a5e00940ae80f30ffa011a01fc01d1a5e001c6b7800519aa007c046803f007635ac321858f07ce0e9c1d580971949011e0028b451ae20074697815d000e3354034817b01e636a45838df71bf23494616891f0e961fb407d87a4806b00a421c801d1a5e00940ae80071ade001466a806916fa011c00780b5016605f4692827f1ae60bf46e4849105f61f043a7847b0ef100a621c801d1a5e00940038d6f000a335408f80291862007c03780471a4a35cc17d81530922023470a4029887200746978669004b35b46828065006a00a40028cd51a0a028c0038d6f1ada0c4c1e9801d1a5e01b45c5807d0cca2d6473889cd072612342a38d7309223494040811f025e3294012804f010a) (ReplayFast.packedGroup 6 0x138a008c00f0f8e086c125400f8006002c21c80b105860a9c6fb853709ba182425884ad094a035c00d8039071e03c429c8011043a005c0158a8b0012003c10a82231c0a1c242aa8618805706843c1401781ae005a008c4dd0a7237dc00584390162006c0788039058612b425880d7094a14dc1538011002e1e0c0d0881f09821ffa00dc4e309ba129425684b10c0614dc0058439016237dc2df801b03660a5c0c88a590be616f200dc0b11bee002c18182c301ae028c29c803d0f05005e5438ebb0a762a2c0d481ce800702c416180030f05004606b8a971955000e06e802b0a6e006c0088003002e14e40268df701622d44161800b001210e41538ee701e6014c6668d4f1a7a33fc1478eba809b00ac29c85370036004400180171bee02c4161800b00120a9c026805380a63aec02c4053902232a422b86a10fc21d8c50287e2809b002c05882c3054e37dc026819d0e8a33840dc8cdd0a72020c033402b803600440018017001610e405882c31bee1f7c015805300de333429d82b706b6355a037c19d0e8a33840e381b9180636f466e40538a660024026ca97199900ae00d80b10586324c015853300d900ae001801b001610e405880170fbe004464982c31bee2d443e382a102ea06740de87451805006e0bc85690022000c00b800b087202c41618df700360e3c07881bf042a14e40268537005600f65458ebb007a2afc29d402b801610e40158cab0342095a026c619010214dc5a4401b8ad205e40088003002e002c21c8df7003614cc29c87df145200947438b51042100960058439097a319200dca290036002c21c80b1058637dc026802b0342095c67880250fbe192c29b8aab0365013621c8a8b1d76068401e8abf0a7614dc3ef804c807b10e41fa87790235006e514800b087202c416182a71bee006c01581a104ae33c460280250fbe071c29b8b5119c500ae0058439097a333a00dca8b1d761d540d08eac802b014c167843d02fd004600180b1002221d41818bd48023005c00884b71bee02c40058439006216fc3638c7100060b0c153801500121eb4129801b0ece28bc3b4401b8f5a206c0158828802b019c5434003802e002c0018a291022115c5ef400381620b0c00b80d7096e005401e8369002216fc36380bd00160a9c00d800318e6019a00ac0d7071e3b2409f400381620b0c06b84b7003619e46398c71023e309c00189c70766005405080ab1aba07dc691808d079635043698d4e80cf06740d088bb11161c14456403d802e02c416180d7002212dc00584390fbe163453c82cf18e600246138d5306f2000a008c00b0872004429c87de802f25dc058806f002e12cc00582c31bee16fc3e38085034200243cb8a1b00ce00f2048c00b016237dc1818289035e06c2042c7c70966030c150406f816212cc00b80c3058610c41f285b3069231cc036c7c700120a82033c45d00da202a031c31f0f8d005e259800b01620a9c6fb85390a6e076c6ff80bd07de16cc639801718e2018c02c85d704a202dc350869b0c1e144c033881712ca2082033c251054613b440c4063833a068446040039aa602c400584391bee39f467f811f05ea309c0118e971a560c0c09b812d1a9e25cc6a38ca31a463a1c0018d40802f02c416181db067a005c1c340598f2e22743cc404d897a357a01ecd9d0b660b3c53a8a78806707d4184401b8c020b3c18a821d00b200f2008cb050a720302005c0b5001604ec005801b0022176c29985370efe02c415387c705862a5c3f381fd0109006e005853701620a9c6fb89cf016a006c01981a10f22094413880650d421f3c307850b06420ca464a87da8067002c29987f0803737dc05882a7001614cc05a80bd00660c843c8801b0fe100ce058800b0a6614dc53c80bd016a273c1538df7009a00cc3c887f104a20de4037404d801602d4299803783421fc2019cc2706ee308200bc0d7005e07b2005c7f70176002a007c78303421f4a005c037006614e42ee801101620b0c6fb85bf01ae033c22586ed00160e3c026800f002e2b0c742404d8066002c058821d071e37dc22586ed019e0b0c00880d7006e14e41538066802f026405c8752801f02e42c3400b816237dc22586ed019e02a4161801101ae00dc01985390bba16fc0b88e850016028c773825d01da00540078017014210240598dcf0b7a032427f80bf0a8e062c02680f900c60d52026cbf3037a32b2005c5bf016237dc2ee844b006e0b0c00880d702e23a1437680cf015200cc29c82a7061228a4005804d0092097406480910f0503266578cd105a21eb2048c091019225441748826819336fc3518617035224bc4a68853025606841688cc2812302444d1400b80161eb2048c1a911d2243a005c0b105861e0c05882c301ae37dc29c81fb0b7e17740b88e850dda0da41538dbf0d421a3404881a10192002c0908b8281930a9c06440918dda035c04840c983a208ec18440bf97f606f46614067801607ec0e480c9017e019c0d4883d11d2213a067c5dd1bee0ae2054c0110151019e01c886910f6214442181a115f20944345806703a2218411d829a817f07fc02884e08173002409040a98bba11242dd840701aa0b6204cc00b0132330409081d28133161c44981a911e9020e6d1829705ad00de0088082806700440198037010702c41618b9b152d00de0198df7006e))) (q (q (ReplayFast.packedGroup 6 0x190417a855b02da052c56740318b86003c2e28282804b170c2df882f001e171406b8001090a0a3414a40218c0e170c2e28da9026500660bb805f0501000600080078b8a17042df807f105d000600080190a2a10e42e0859f0b4e16fc0038021053e0c0c01880330a8a0da41bf8035011200940de8b7916fe2dd41ec86f8806b2c8c5998b2d16722cc4114815907b2023431c8362804b00cc2e080210b7e00642a2837f06d2145421c8b4116c22d5c5a78b5307b208a40128362806300c4019c0190b4a2f4a018c001000e169c010859f053e0c0c00c8515087217042df8b35151a29b45328a8314f60f64114854506d20d94012cee31975008600c8007035a069c11d85c10b7e1714010829901d620bc3c180170342002401881f100ba1512010c0190a52001c14280010a2a10e42e085a70b7e16944d28035004200cc01c8a5f15222a0c0a48024807317042df83850a89008600381a7047616fc0108017905e073400b40218b4e00040038035004200ca01ac3030f5500ce00c8529000e0a1428a84390b8216fc5998b3d15c22cb40aa80258a8a0da45194021803214a421c85c10b7e02240108afb16060f6c579814b045a15141b48eec804302240108007050a10e42e085bf0292039c6e98641162a00ea003c0010b820ad40128eb48003006471385c50b7e0aec00082c5175a001c10986050032181c2e085a30b4e00cc6f6871f1d8e1fac48b81e708ea3ada019c5c50b7e0aec1628bad0c0e168c2d08605097e1fac01f8e87124e3112003c5c50b7e0b1415d85c1169605cc1458893001e011c1728bac8003167c2d385bf0b8a0004118803480033b1c00c85c10b7e171400386c3167e07ec2a280430a2a10e42df85c30b8a0da41658d1915522cac5d983cd00a200041b28bb115e21b2c0758e71138e1bfc76740198b7e0062018c6070b82170c30285c51516035c005402b8b8a00aa017c00f145220ba007c4bf093617942f185ed001d006e30f8046802f010c30f80170b92012c2f840178d7a20c200ac0170f060054159882f003600a6047800309020344337402580d63a6a00dc043012d005e155801580861e72009c47d000500462fa8002801f034416385e10bb214f42ec882f002217e418285e10bca0c1c5f880af0bb2003c0688015014a004c0258286802b027c1248233093d004e0bb80a504ce12b454a80d71d7633a2008c5d9105e189400785e10bca02bc00880050352251a008c5e10bb232fc412400f81a228a4014400d8f0636fc3d6400b95962b3430540038036000c007800b0a72063a005c0b105861e0c6fb800b0006003c0068823103610e464c870f0c560ab4201400d803600340098011132603346e48015070e14fa006c00f000601e400880131326033405882c3113e005405e83591bee002c21c84b5054e043400684c903de0024027881a801b00440098aa71326033444f8df7021a2ab4007800d0022004c5538993019a227c6fb810d155a16cc36a803304160c2200ac013002214e425a80c3158d004e0088df7001610e425a8031043a004c28880150da9004e6fb80b1005e192c74385f30642003c15380130a6e0ccc14b8197010606cc0da819100f6100432680b501960092009cdf7005e192c00180171d0e004433d81b3035e2724292807b00261b5439781dd071615ac107805b026e3694089402f801e000c03c80b1043a17cc19080111bee002c21c84b50062003c00182c3054e16fc00a81b10daa0c0c288824d113202f40668c6f0666081c0c9826b005e002450d8c9717ae1eb402a8dbe805f1e0c3d68653103500963d680551d45004605882c3053a003c00584391bee0bd45148011097a00e473e802f004a013401e8539158d01366808d5f1aaa34b461480890292008c1bd818c805f08ac1c78e43138200bc53c8ec900e6021c29c81af0c12085c12180091242204201cc29d087212f41f283e10c1216dc70c83eb007200f60658782807334046af843f1ab1009605882c30456002c21c8df71cfa003c04840119452003c05882c3053a002c21c82a71bee0c8400d80250a720d1400880bd085a034c05680ab05b21e0c3d68dbf00aa1324004804f1491004610e8df70162000c0088017060600941a28ec300160b0c14e8a29003614e4007878300720d5407b8439097a0c8402686f700a600f4350860f1bd21ffc283880080a7003c0058df71bc61e52026c7830d3e18c401e87970a0e1e6201ec783055a206a01cc7510e9e1d4c6088746804b006c6fb80b10006004400b821d14520b0c14e800f001610e46fb8025097a1f1c031845d101a0d6c0d48d7e8037000c0078078802f2d4475c85330a6e19ea008c21d145202c4161829d000637dc00880171d0e17cc00d85330a6e19ec0d780730e16083c036401b9bee02c40058439002a003c00182c30b7e37f40da808318de01cc03b8289046e046438584bd0f5a09140458ae9038e048200bc011043a06c40054011801610e46fb8068801f2f3445f800f0006002c05882c31bee0044299834f01ae1e0c3e380170072006c3c7403988b233b434884f880371f3403287e0802f1e0c5458ebb03422eac03287cc802302c4161800f0006002c1538df7002214ec3c187c70faa1e643f18251064a116420f40118162003c001800b1bee00446db8de503661f1c1ad81ab0606) (ReplayFast.packedGroup 5 0x349c2488d908043008462480231b1d008601580211895009e0b78026805b00b400b80068063008c6a5402d805a023c5b18a9680230044183402d8026001a015c36b0f8d00961b887c680470dcc3e3402186f21f1a00fc35b0f8d00762478804803702540f44019802a0752003c007105d005e2408002801f11e4001400b9182223c42488a080030004305400980021b1a003c00f112d000675b8007070a38440048007000217042df86050b8a2d7c06381728013001c004809b000e181c302838f03060f1c0f840098012001c303860500fa07c2004c00f0c0e002430f84e51a2d00261c28007800e00240058a6903822d02005c1c718bd00260008a73168e06f45b540078b8216fc29e85c10b8a001c005800914d1002e00d800b0032005a00dc5c10b7e2c5200cc7c706fe167c2df85c50b4a00540e38b4b16be00642278299058d00662df85c30851005e00585290a2a17042df854506d200640e38b5716a605ac3688e570aea1b741e8862112dd001e0fd800b0a2a00042e085bf0c0a169400385290a8a2a4400a8a77002e0dfc5348211151200ac7438a4705322694025401784422a0c0498a7f02d61b4431b8575047e188c1e840078016001c0e38b56800f14a400585150b8216fc2a28369002e00641e6808d0016145400a80070df22ec2003c5bf0b8a0b1c1e68299000e1be457b4007879a001c1108155055210345e540178002181410b82111ce6005c00cc1c716c9005e74380430442071c5ad8b4b0cc20a645a7815515c9002e28a80010c0a29cc294808d173e2ea41b9800b154a00641088e8700862e5c14c8b9915da08b40aa840d0cc2005c5ce4019800214545398b9f0a522ea40058aa5168e17042d185bf0c0a17140b981f1074e006400d8b9d1ce62e8c1ae8e2110821b2c5c28e6b0059006e046816b1cae1b7413440198b8a1704479400b80022d1c2e085bf0c0a171402482170015005e7398ba28003000475b400b82e6003c00d400794f61be45df40018c0e170c30285c5000e005c00080d7003a0c0c54b800a8003005c00085bf0a39000600380010b7e170c1818018802f181c2e185c50046005c1c7813e802f008c08f800706d2000411d859f0b4e16fc2e2802505960b1c17a8031163e29a45a7814b002e059c0d3801f054a008456040318046000408f83690b8216fc2e185c5105e1e0c00481f1034206740c2806118f204e2012c0070b8216fc2e2882f0f06003c5a581a11d35008e01185c30b8a035c54b80010c0e16fc2e18a5b013a2ad461e8ad88047170c2e280d7000e0da430385bf0c0a20bc01284cd00ae00c455e800b15a60224011803b0596)) (q (ReplayFast.packedGroup 4 0x240008a97000e003c00d83f10012005400c802f0026004400184550016106c375862b001a0714057800503a616540a1400b800e002400a80130002035c00b800a8037001c0078009002a004c00080d700321f8c00d8017003e339a00dc001005e2f7a007c001003a2794003800f00360024000802f002600b4112401d800e004c008801d001e029c003801d0a72001c008801d001e002400a80010026035c01b8cc6803b1fdc0038009000200bc009800308ee089400dc0130012000406b80150017002c6db8ce50056339a00cc0070a66206c004800100262a5c06b8015002206846634013800e28a418381770cdd0046004878280172ffc0118ce6801300a40034001800e000c2fa8007000611fc00a800b1b6e0754004842711320002005c0070006002c59a85f50609002e003800308fe17d400a8020801314dc00d80030bea00540108011004a14dc00d80030bea00540098427084200240be8dd902b600740198319008239e410640098006109c29b85330026031400a85f50032006c190802718e600240058031183d002e479800a804f004c03c4025800617d4009807500e201cc0fc8027060d006e00185f5171a2cd418640198a6e009400c801b0089009630185b30a6e17d42188a790bea0b3c29b802504dd00ce13b80231b26) (ReplayFast.packedGroup 0 0x2f13ae001c00185f50026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25755 : (runProg 6 (evenMask 217) (s25755,get4 s25755 0) p25755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  intro h12 h40 h56 h64 h76 h82 h84 h94 h95 h99 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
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
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have good : Claims4 f s25755 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4878 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R (R Z5793 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6739 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z335 7),Z5050,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6000,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2285,Z6897,Z2285,Z2285⟩,Z3472⟩,⟨⟨(R Z620 u5 5),Z5418,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u64 Z1626 64),(R Z6224 u111 111),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2560,(R (R Z7212 u82 82) u111 111),Z2560,Z2560⟩,Z3757⟩,⟨⟨Z808,Z5542,Z808,Z808⟩,⟨Z1859,(R Z6440 u111 111),Z1859,Z1859⟩,⟨Z2865,(R Z7627 u111 111),Z2865,Z2865⟩,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4894 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z6798 u82 82),Z2164,Z2164⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z387,(R (R Z5232 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1390 u95 95),Z6052,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2346,(R (R Z6952 u82 82) u99 99),Z2346,Z2346⟩,Z3568⟩,⟨⟨Z653,Z5437,Z653,Z653⟩,⟨Z1712,(R Z6296 u82 82),Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z7303,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩,⟨⟨(R u20 Z879 20),Z5577,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1921 u69 69),(R Z6508 u99 99),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2950 121),(R Z7799 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4812 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4946,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1210,(R (R Z5847 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2200,Z6831,Z2200,Z2200⟩,Z3355⟩,⟨⟨(R Z461 u12 12),(R (R Z5300 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1427,(R Z6114 u82 82),Z1427,Z1427⟩,⟨Z2413,(R Z7082 u82 82),Z2413,Z2413⟩,Z3632⟩,⟨⟨(R Z703 u94 94),(R (R Z5485 u56 56) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1751,(R Z6350 u82 82),Z1751,Z1751⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7508 u82 82),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3875⟩,⟨⟨(R u20 Z976 20),Z5649,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1973 u104 104),(R Z6572 u95 95),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z5007,Z293,Z293⟩,⟨(R u121 Z1271 121),Z5964,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,(R Z6860 u111 111),Z2250,Z2250⟩,Z3417⟩,⟨⟨Z509,(R (R Z5370 u56 56) u120 120),Z509,Z509⟩,⟨Z1557,Z6174,Z1557,Z1557⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7124,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3707⟩,⟨⟨(R (R Z754 u95 95) u111 111),Z5510,(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R Z1788 u3 3),(R (R Z6390 u82 82) u111 111),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u126 Z2806 126),Z7568,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R Z1047 u5 5),(R (R Z5750 u56 56) u120 120),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),Z6713,(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,(R u121 Z3055 121),(R (R Z4862 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4882 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z5798,Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6751,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z339 7),Z5193,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1347,Z6014,Z1347,Z1347⟩,⟨(R Z2293 u76 76),Z6919,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3505⟩,⟨⟨Z626,Z5422,Z626,Z626⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z6240 u82 82),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7241 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u1 Z817 1),Z5551,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6456,Z1871,Z1871⟩,⟨(R Z2874 u120 120),(R (R Z7715 u99 99) u111 111),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),Z5828,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,(R (R Z6803 u82 82) u111 111),Z2175,Z2175⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u65 Z415 65),Z5260,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1395,Z6062,Z1395,Z1395⟩,⟨(R u126 Z2382 126),(R Z7039 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3574⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5451 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1726,Z6308,Z1726,Z1726⟩,⟨(R u116 Z2646 116),(R (R Z7367 u95 95) u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3839⟩,⟨⟨(R u20 Z926 20),Z5583,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u40 Z1925 40),Z6530,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u121 Z2954 121),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z4952,Z247,Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5861 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2236 u99 99) u111 111),Z6840,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3375⟩,⟨⟨Z476,(R (R Z5311 u56 56) u120 120),Z476,Z476⟩,⟨(R (R Z1445 u76 76) u84 84),Z6128,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2426,(R (R Z7086 u82 82) u95 95),Z2426,Z2426⟩,Z3642⟩,⟨⟨(R u7 Z710 7),Z5492,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z6360 u82 82),Z1755,Z1755⟩,⟨Z2735,(R (R Z7522 u82 82) u95 95),Z2735,Z2735⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u20 Z984 20),Z5655,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1977,(R Z6600 u95 95),Z1977,Z1977⟩,(R u57 Z3019 57),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5016,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1279 121),(R Z5974 u82 82),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z6884,Z2259,Z2259⟩,Z3427⟩,⟨⟨(R Z519 u3 3),Z5388,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1566,Z6184,Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z7133,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨(R Z780 u12 12),Z5515,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1818,Z6404,Z1818,Z1818⟩,⟨(R u126 Z2818 126),(R Z7588 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨Z1054,(R (R Z5765 u56 56) u120 120),Z1054,Z1054⟩,⟨(R (R u40 Z2053 40) u56 56),Z6719,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,(R u121 Z3059 121),(R (R Z4866 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5808 u56 56) u120 120),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2136,Z6764,Z2136,Z2136⟩,(R u64 Z3220 64)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5207,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1359,Z6026,Z1359,Z1359⟩,⟨Z2310,(R Z6932 u82 82),Z2310,Z2310⟩,Z3522⟩,⟨⟨Z632,Z5426,Z632,Z632⟩,⟨(R u1 Z1663 1),Z6256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2598 116),(R (R Z7258 u95 95) u99 99),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3784⟩,⟨⟨(R u65 Z853 65),Z5561,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u5 5),Z6472,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u57 Z2939 57),(R Z7748 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),(R (R Z5832 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6808,Z2185,Z2185⟩,Z3321⟩,⟨⟨(R u65 Z424 65),Z5278,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1401,Z6080,Z1401,Z1401⟩,⟨(R u126 Z2390 126),Z7060,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3593⟩,⟨⟨Z683,Z5471,Z683,Z683⟩,⟨Z1735,Z6318,Z1735,Z1735⟩,⟨(R Z2665 u99 99),(R Z7489 u82 82),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3858⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5597,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1955,Z6538,Z1955,Z1955⟩,(R u121 Z2958 121),(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4961,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u57 Z1239 57),Z5868,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z6845 u111 111),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,Z3382⟩,⟨⟨Z486,Z5321,Z486,Z486⟩,⟨Z1461,(R Z6136 u95 95),Z1461,Z1461⟩,⟨Z2461,Z7095,Z2461,Z2461⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R (R Z5500 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,(R (R Z6368 u82 82) u95 95),Z1760,Z1760⟩,⟨Z2749,(R (R Z7539 u82 82) u99 99),Z2749,Z2749⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z996 20) u52 52),(R (R Z5684 u56 56) u120 120),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6632 u99 99),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u57 Z3030 57),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5026 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5984,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2270,Z6888,Z2270,Z2270⟩,Z3446⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5400 u56 56) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1578,Z6194,Z1578,Z1578⟩,⟨(R u121 Z2538 121),(R Z7167 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3729⟩,⟨⟨Z788,Z5520,Z788,Z788⟩,⟨(R u40 Z1823 40),Z6412,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2837,Z7593,Z2837,Z2837⟩,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R Z1070 u69 69),(R (R Z5780 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2086 57),Z6725,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4870 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4890 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R (R Z5815 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6793 u82 82),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u71 Z363 71),Z5222,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z6036,Z1375,Z1375⟩,⟨Z2330,Z6942,Z2330,Z2330⟩,Z3550⟩,⟨⟨(R Z649 u69 69),Z5431,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1692 65),Z6272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z7293 u82 82),Z2630,Z2630⟩,Z3805⟩,⟨⟨Z871,(R (R Z5569 u56 56) u120 120),Z871,Z871⟩,⟨Z1908,(R Z6498 u95 95),Z1908,Z1908⟩,⟨(R u57 Z2946 57),(R (R Z7773 u95 95) u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4931,Z141,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5840 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6814,Z2189,Z2189⟩,Z3328⟩,⟨⟨(R u65 Z431 65),Z5290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1409 20),Z6104,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2396,Z7069,Z2396,Z2396⟩,Z3610⟩,⟨⟨Z696,Z5476,Z696,Z696⟩,⟨Z1744,(R Z6338 u111 111),Z1744,Z1744⟩,⟨(R u116 Z2706 116),(R (R Z7494 u82 82) u99 99),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3862⟩,⟨⟨(R u20 Z971 20),(R (R Z5635 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1960,Z6556,Z1960,Z1960⟩,(R u121 Z2962 121),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z4971,Z288,Z288⟩,⟨(R u57 Z1250 57),Z5956,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2244,(R Z6852 u95 95),Z2244,Z2244⟩,Z3388⟩,⟨⟨(R Z490 u76 76),Z5339,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6154,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u64 (R u40 Z2474 40) 64),Z7099,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3670⟩,⟨⟨(R u7 Z725 7),(R (R Z5506 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,(R (R Z6376 u82 82) u99 99),Z1764,Z1764⟩,⟨Z2767,(R (R (R Z7549 u82 82) u99 99) u111 111),Z2767,Z2767⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z1032,(R (R Z5714 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3045 121),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5039 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5992,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2276,(R Z6892 u95 95),Z2276,Z2276⟩,Z3456⟩,⟨⟨Z606,(R (R Z5412 u56 56) u120 120),Z606,Z606⟩,⟨Z1612,Z6204,Z1612,Z1612⟩,⟨(R u121 Z2547 121),(R Z7204 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨Z804,Z5534,Z804,Z804⟩,⟨(R u40 Z1831 40),(R Z6422 u99 99),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2851,(R Z7605 u99 99),Z2851,Z2851⟩,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R Z1075 u69 69),(R (R Z5787 u56 56) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2099 57),Z6735,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4874 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4879 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,Z5794,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5051 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6002 u99 99),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2290 u76 76),(R Z6898 u111 111),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3475⟩,⟨⟨(R Z621 u5 5),Z5419,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1649,Z6230,Z1649,Z1649⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7216,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R Z809 u76 76),Z5543,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 Z1860 116),Z6448,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2866,(R Z7659 u95 95),Z2866,Z2866⟩,(R (R (R (R Z4796 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z5821,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,(R (R Z6799 u82 82) u99 99),Z2166,Z2166⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u1 Z389 1),Z5234,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1392 u95 95),Z6056,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2347 u111 111),(R Z6955 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3569⟩,⟨⟨Z654,Z5439,Z654,Z654⟩,⟨Z1720,Z6298,Z1720,Z1720⟩,⟨(R u116 Z2640 116),(R Z7316 u82 82),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3833⟩,⟨⟨Z882,(R (R Z5578 u56 56) u120 120),Z882,Z882⟩,⟨(R Z1922 u69 69),Z6510,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2951 121),(R (R Z4814 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4947,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1222,(R (R Z5850 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2207,(R Z6832 u99 99),Z2207,Z2207⟩,Z3359⟩,⟨⟨(R Z462 u12 12),Z5302,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1433,(R Z6116 u82 82),Z1433,Z1433⟩,⟨Z2415,(R Z7083 u82 82),Z2415,Z2415⟩,Z3633⟩,⟨⟨(R Z704 u94 94),Z5486,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1752,(R Z6352 u82 82),Z1752,Z1752⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z7512 u82 82),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,Z3881⟩,⟨⟨(R u20 Z978 20),(R (R Z5650 u56 56) u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1974 u104 104),(R (R Z6576 u95 95) u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5012,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1274 121),Z5968,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,Z6862,Z2253,Z2253⟩,Z3422⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5379 u56 56) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1558,Z6176,Z1558,Z1558⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7125 u111 111),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3708⟩,⟨⟨Z758,Z5512,Z758,Z758⟩,⟨(R Z1789 u3 3),(R (R Z6392 u82 82) u111 111),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u126 Z2807 126),Z7578,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z1049 u5 5),(R (R Z5751 u56 56) u120 120),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u40 Z2041 40),Z6715,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z3056 121),(R (R Z4863 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4883 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R (R Z5799 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u121 Z2126 121),Z6753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u7 Z340 7),Z5194,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1349,Z6016,Z1349,Z1349⟩,⟨(R Z2294 u76 76),Z6924,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3509⟩,⟨⟨Z628,Z5423,Z628,Z628⟩,⟨(R (R Z1657 u95 95) u128 128),Z6244,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7245 u111 111),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u1 Z823 1),(R (R Z5556 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z6460 u95 95),Z1876,Z1876⟩,⟨(R Z2875 u120 120),(R Z7727 u111 111),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4899 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z6805 u82 82),Z2177,Z2177⟩,Z3317⟩,⟨⟨(R u65 Z418 65),(R (R Z5265 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1396 20),(R Z6068 u95 95),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 Z2384 126),(R Z7050 u111 111),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3575⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5453,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z6310,Z1729,Z1729⟩,⟨(R u116 Z2648 116),(R Z7407 u82 82),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3840⟩,⟨⟨(R Z943 u3 3),(R (R Z5584 u56 56) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u40 Z1928 40),Z6532,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z2955 121),(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z4953,Z267,Z267⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5863 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z6841 u99 99),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,Z3376⟩,⟨⟨Z483,Z5312,Z483,Z483⟩,⟨(R (R Z1446 u76 76) u84 84),Z6130,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2427,(R (R Z7088 u82 82) u99 99),Z2427,Z2427⟩,Z3644⟩,⟨⟨(R u7 Z713 7),Z5493,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R Z6362 u82 82),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7524 u82 82) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u20 Z987 20),(R (R Z5660 u56 56) u120 120),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6618 u111 111),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u57 Z3020 57),(R (R Z4848 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5018 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1280 121),(R Z5976 u82 82),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u12 12),Z6885,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3430⟩,⟨⟨Z535,(R (R Z5394 u56 56) u120 120),Z535,Z535⟩,⟨Z1568,Z6188,Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z7146,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩,⟨⟨Z782,Z5517,Z782,Z782⟩,⟨(R u40 Z1819 40),Z6406,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2821 u120 120),Z7589,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1056,Z5766,Z1056,Z1056⟩,⟨(R (R u40 Z2054 40) u56 56),Z6720,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,(R u121 Z3060 121),(R (R Z4867 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4887 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),Z5809,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2138,(R Z6765 u82 82),Z2138,Z2138⟩,(R u64 Z3221 64)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5216,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1363,Z6028,Z1363,Z1363⟩,⟨(R (R Z2316 u46 46) u61 61),Z6933,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z635,Z5427,Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z6260 u95 95),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u82 82),(R Z7261 u95 95),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3786⟩,⟨⟨(R u65 Z854 65),Z5562,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u5 5),(R Z6484 u111 111),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u57 Z2940 57),(R (R Z7751 u99 99) u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4921,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),Z5834,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,Z6810,Z2186,Z2186⟩,Z3322⟩,⟨⟨(R u65 Z427 65),(R (R Z5282 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u20 Z1403 20),Z6086,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2391 126),(R Z7061 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3595⟩,⟨⟨Z685,Z5472,Z685,Z685⟩,⟨Z1740,(R Z6322 u99 99),Z1740,Z1740⟩,⟨(R u116 Z2694 116),(R Z7490 u82 82),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3859⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5601,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1956,(R Z6542 u99 99),Z1956,Z1956⟩,(R u121 Z2959 121),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4963 u56 56) u120 120),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u57 Z1242 57),(R (R Z5869 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2241 u99 99) u111 111),Z6847,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3384⟩,⟨⟨(R Z487 u76 76),(R (R Z5324 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6138,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z7096,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),Z5501,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,(R Z6370 u82 82),Z1761,Z1761⟩,⟨Z2758,(R Z7542 u82 82),Z2758,Z2758⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R Z5690 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z6644 u99 99) u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3032 57),(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5031,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5986,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2271,Z6889,Z2271,Z2271⟩,Z3447⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5405 u56 56) u120 120),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1579,(R Z6198 u95 95),Z1579,Z1579⟩,⟨(R u121 Z2541 121),(R Z7179 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨Z794,Z5521,Z794,Z794⟩,⟨(R u40 Z1825 40),(R Z6416 u95 95),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2839,(R Z7594 u111 111),Z2839,Z2839⟩,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R Z1072 u69 69),Z5781,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u57 Z2089 57),Z6732,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u116 Z3106 116),(R (R Z4871 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),Z5816,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6794 u82 82),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨(R u71 Z365 71),Z5224,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1387,Z6040,Z1387,Z1387⟩,⟨(R Z2342 u111 111),(R Z6946 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3563⟩,⟨⟨(R Z650 u69 69),Z5432,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1694 65),(R Z6284 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7294,Z2632,Z2632⟩,Z3806⟩,⟨⟨Z873,Z5571,Z873,Z873⟩,⟨Z1909,(R Z6500 u95 95),Z1909,Z1909⟩,⟨(R u57 Z2947 57),(R (R Z7778 u95 95) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4934 u56 56) u120 120),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1182,Z5842,Z1182,Z1182⟩,⟨Z2194,Z6817,Z2194,Z2194⟩,Z3351⟩,⟨⟨Z436,Z5292,Z436,Z436⟩,⟨(R u20 Z1412 20),Z6108,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2402,Z7074,Z2402,Z2402⟩,Z3611⟩,⟨⟨(R Z699 u94 94),(R (R Z5478 u56 56) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,(R Z6340 u111 111),Z1746,Z1746⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7495 u82 82),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z3864⟩,⟨⟨(R u20 Z972 20),Z5637,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1968,(R Z6560 u111 111),Z1968,Z1968⟩,(R u121 Z2963 121),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z4983,Z290,Z290⟩,⟨(R u121 Z1265 121),Z5958,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,(R Z6856 u99 99),Z2245,Z2245⟩,Z3390⟩,⟨⟨Z491,Z5346,Z491,Z491⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6160 u111 111),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2493,(R Z7100 u99 99),Z2493,Z2493⟩,Z3689⟩,⟨⟨(R u71 Z733 71),(R (R Z5507 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R Z6378 u82 82),Z1773,Z1773⟩,⟨Z2770,(R (R Z7551 u82 82) u99 99),Z2770,Z2770⟩,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z1038,(R (R Z5722 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z6692 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3046 121),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5042,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1317,(R Z5994 u95 95),Z1317,Z1317⟩,⟨Z2279,Z6893,Z2279,Z2279⟩,Z3469⟩,⟨⟨Z609,Z5413,Z609,Z609⟩,⟨Z1614,(R Z6206 u99 99),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z7205 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩,⟨⟨(R Z805 u76 76),Z5537,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1833,(R Z6424 u99 99),Z1833,Z1833⟩,⟨Z2862,Z7608,Z2862,Z2862⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z1076,Z5789,Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6736,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4875 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5795,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z6745 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5054 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z6004 u99 99),Z1341,Z1341⟩,⟨(R Z2291 u76 76),Z6900,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3501⟩,⟨⟨(R Z623 u5 5),Z5420,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z6232,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7217,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R Z810 u76 76),Z5546,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 Z1864 116),Z6450,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2872 u120 120),(R Z7697 u95 95),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4896 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),Z5822,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z6800 u82 82),Z2171,Z2171⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u1 Z392 1),Z5241,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1393 u95 95),Z6058,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2377 126),Z6961,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩,⟨⟨Z657,Z5441,Z657,Z657⟩,⟨Z1723,Z6300,Z1723,Z1723⟩,⟨(R u116 Z2643 116),Z7322,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3835⟩,⟨⟨Z883,Z5580,Z883,Z883⟩,⟨(R Z1923 u69 69),Z6512,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2952 121),(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4949 u56 56) u120 120),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R (R Z5851 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z6835,Z2212,Z2212⟩,Z3372⟩,⟨⟨Z472,(R (R Z5307 u56 56) u120 120),Z472,Z472⟩,⟨(R Z1442 u84 84),Z6120,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2423,(R Z7084 u82 82),Z2423,Z2423⟩,Z3635⟩,⟨⟨Z705,Z5487,Z705,Z705⟩,⟨Z1753,(R Z6356 u82 82),Z1753,Z1753⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R Z7515 u82 82) u99 99),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u20 Z981 20),(R (R Z5651 u56 56) u120 120),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1975,(R Z6580 u95 95),Z1975,Z1975⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4845 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5013,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1276 121),Z5970,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z6865 u99 99),Z2254,Z2254⟩,Z3424⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5383,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1560,(R Z6178 u82 82),Z1560,Z1560⟩,⟨(R (R Z2506 u104 104) u128 128),Z7129,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3710⟩,⟨⟨Z774,Z5513,Z774,Z774⟩,⟨(R Z1790 u3 3),(R Z6398 u82 82),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u126 Z2815 126),(R Z7581 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z1051,(R (R Z5758 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u40 Z2048 40),Z6716,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u121 Z3057 121),(R (R Z4864 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4884 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1118,Z5800,Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z6756,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5195,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1352,(R Z6018 u111 111),Z1352,Z1352⟩,⟨Z2295,(R Z6925 u99 99),Z2295,Z2295⟩,Z3512⟩,⟨⟨Z629,Z5424,Z629,Z629⟩,⟨(R (R Z1658 u94 94) u128 128),Z6248,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2587 116),Z7253,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3782⟩,⟨⟨(R u65 Z849 65),Z5558,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6464,Z1879,Z1879⟩,⟨(R Z2876 u120 120),(R Z7737 u95 95),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4900 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z6806,Z2180,Z2180⟩,Z3318⟩,⟨⟨(R u65 Z421 65),Z5271,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1398,Z6072,Z1398,Z1398⟩,⟨(R u126 Z2386 126),(R Z7054 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨Z679,(R (R Z5461 u56 56) u120 120),Z679,Z679⟩,⟨Z1732,(R Z6314 u95 95),Z1732,Z1732⟩,⟨Z2652,(R (R Z7408 u82 82) u111 111),Z2652,Z2652⟩,Z3841⟩,⟨⟨Z958,(R (R Z5585 u56 56) u120 120),Z958,Z958⟩,⟨Z1931,(R Z6534 u95 95),Z1931,Z1931⟩,(R u121 Z2956 121),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4959,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5866 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2238 u111 111),Z6842,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3378⟩,⟨⟨Z484,Z5313,Z484,Z484⟩,⟨Z1447,Z6132,Z1447,Z1447⟩,⟨Z2454,(R Z7091 u82 82),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R (R Z5496 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z6364 u82 82),Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7527 u82 82),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R (R Z5669 u56 56) u120 120),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6620 u111 111),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u57 Z3021 57),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5019,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1288,Z5978,Z1288,Z1288⟩,⟨(R Z2267 u12 12),Z6886,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3441⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5395,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1574,Z6190,Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z7148,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨(R Z783 u12 12),(R (R Z5518 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1820,Z6408,Z1820,Z1820⟩,⟨Z2825,(R Z7590 u99 99),Z2825,Z2825⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z1058,(R (R Z5771 u56 56) u120 120),Z1058,Z1058⟩,⟨(R (R u40 Z2055 40) u56 56),Z6723,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,Z3071,(R (R Z4868 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4888 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5811 u56 56) u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2145,Z6766,Z2145,Z2145⟩,Z3231⟩,⟨⟨(R u71 Z361 71),(R (R Z5219 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1365,Z6030,Z1365,Z1365⟩,⟨(R (R Z2318 u46 46) u61 61),Z6938,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R Z646 u69 69),(R (R Z5428 u56 56) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1674 1),Z6264,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R (R Z7262 u95 95) u111 111),Z2613,Z2613⟩,Z3789⟩,⟨⟨(R u65 Z856 65),(R (R Z5563 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u5 5),Z6492,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u57 Z2941 57),(R Z7753 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4923,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R (R Z5835 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z6811 u99 99),Z2187,Z2187⟩,Z3323⟩,⟨⟨(R u65 Z428 65),Z5283,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1405 20),(R Z6092 u111 111),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2393 126),Z7064,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3608⟩,⟨⟨Z687,Z5473,Z687,Z687⟩,⟨Z1741,(R Z6324 u99 99),Z1741,Z1741⟩,⟨(R u116 Z2695 116),(R Z7491 u82 82),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3860⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5625,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1957,Z6548,Z1957,Z1957⟩,(R u121 Z2960 121),(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4965,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u57 Z1244 57),(R (R Z5870 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,(R Z6848 u95 95),Z2242,Z2242⟩,Z3385⟩,⟨⟨(R Z488 u76 76),Z5325,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6144 u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u40 Z2463 40),Z7097,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3663⟩,⟨⟨(R u7 Z722 7),Z5502,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,(R Z6372 u82 82),Z1762,Z1762⟩,⟨Z2761,(R (R Z7543 u82 82) u111 111),Z2761,Z2761⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z1027,(R (R Z5699 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z6652 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3033 57),(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5035,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u58 58),Z5988,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2273,Z6890,Z2273,Z2273⟩,Z3449⟩,⟨⟨(R Z545 u67 67),Z5406,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1606,(R Z6200 u95 95),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z7185 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨Z798,Z5524,Z798,Z798⟩,⟨Z1827,Z6418,Z1827,Z1827⟩,⟨Z2842,Z7596,Z2842,Z2842⟩,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R Z1073 u69 69),(R (R Z5783 u56 56) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2095 57),Z6733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3117 116),(R (R Z4872 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4892 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z5817,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6795 u82 82),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨(R u71 Z366 71),Z5227,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1388 u95 95),Z6044,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2344 u111 111),(R Z6948 u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3564⟩,⟨⟨(R Z651 u69 69),Z5435,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1695 65),Z6292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z7299,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨(R u20 Z875 20),(R (R Z5574 u56 56) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1919 u69 69),Z6502,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7779 u95 95) u99 99) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4937,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1193 20),(R (R Z5844 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2196,Z6818,Z2196,Z2196⟩,Z3352⟩,⟨⟨Z440,(R (R Z5295 u56 56) u120 120),Z440,Z440⟩,⟨Z1421,Z6110,Z1421,Z1421⟩,⟨Z2404,(R Z7075 u99 99),Z2404,Z2404⟩,Z3613⟩,⟨⟨(R Z701 u94 94),Z5479,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1749,Z6346,Z1749,Z1749⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7497 u82 82),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z3866⟩,⟨⟨(R u20 Z973 20),Z5642,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1971 u104 104),Z6568,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2964 121),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,Z4990,Z291,Z291⟩,⟨(R u121 Z1268 121),Z5960,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,Z6857,Z2247,Z2247⟩,Z3413⟩,⟨⟨(R Z492 u76 76),(R (R Z5360 u56 56) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1498 u94 94),Z6168,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7103,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3691⟩,⟨⟨(R u71 Z736 71),Z5508,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,(R Z6380 u82 82),Z1779,Z1779⟩,⟨Z2771,(R Z7553 u82 82),Z2771,Z2771⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R Z1044 u5 5),(R (R Z5735 u56 56) u120 120),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1997 7),Z6700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3047 121),(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5047,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5996 u95 95),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2280,(R Z6894 u99 99),Z2280,Z2280⟩,Z3470⟩,⟨⟨Z615,(R (R Z5415 u56 56) u120 120),Z615,Z615⟩,⟨(R u64 Z1615 64),(R Z6208 u99 99),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2551 121),(R (R Z7206 u82 82) u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3754⟩,⟨⟨(R Z806 u76 76),(R (R Z5539 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u40 Z1836 40),Z6428,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2863,(R Z7614 u99 99),Z2863,Z2863⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z1077,Z5790,Z1077,Z1077⟩,⟨(R u57 Z2102 57),Z6737,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4876 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4881 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5796,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),(R Z6750 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5055 u56 56) u120 120),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1346,Z6008,Z1346,Z1346⟩,⟨(R Z2292 u76 76),(R Z6918 u82 82),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3503⟩,⟨⟨(R Z625 u5 5),Z5421,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z6236,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7223,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3776⟩,⟨⟨Z811,(R (R Z5548 u56 56) u120 120),Z811,Z811⟩,⟨(R (R Z1866 u99 99) u104 104),Z6452,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2873 u120 120),(R Z7705 u99 99),(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4897 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),Z5827,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,(R Z6802 u82 82),Z2173,Z2173⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u1 Z398 1),Z5246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z6060,Z1394,Z1394⟩,⟨(R u126 Z2380 126),Z6976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩,⟨⟨Z663,Z5442,Z663,Z663⟩,⟨Z1724,Z6304,Z1724,Z1724⟩,⟨(R u116 Z2644 116),(R Z7355 u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3837⟩,⟨⟨Z917,(R (R Z5581 u56 56) u120 120),Z917,Z917⟩,⟨Z1924,(R Z6524 u111 111),Z1924,Z1924⟩,(R u121 Z2953 121),(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4951,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5860 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2219,(R Z6839 u95 95),Z2219,Z2219⟩,Z3373⟩,⟨⟨Z473,(R (R Z5310 u56 56) u120 120),Z473,Z473⟩,⟨(R (R Z1444 u76 76) u84 84),Z6124,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2425,(R Z7085 u82 82),Z2425,Z2425⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R (R Z5491 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R Z6358 u82 82),Z1754,Z1754⟩,⟨Z2719,(R Z7518 u82 82),Z2719,Z2719⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u20 Z982 20),Z5652,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1976 u104 104),(R (R Z6592 u95 95) u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3018,(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5014,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1277 121),Z5972,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6878 u111 111),Z2256,Z2256⟩,Z3425⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5387 u56 56) u120 120),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1564,(R Z6180 u82 82),Z1564,Z1564⟩,⟨Z2507,(R Z7130 u99 99),Z2507,Z2507⟩,Z3712⟩,⟨⟨(R Z779 u12 12),Z5514,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1791 u3 3),(R Z6400 u82 82),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 Z2816 126),Z7584,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z1053,Z5759,Z1053,Z1053⟩,⟨(R u40 Z2052 40),(R Z6717 u82 82),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u121 Z3058 121),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4885 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5806,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2131,(R Z6757 u99 99),Z2131,Z2131⟩,(R u64 Z3219 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z5205 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z6020 u111 111),Z1358,Z1358⟩,⟨Z2308,Z6928,Z2308,Z2308⟩,Z3519⟩,⟨⟨Z631,Z5425,Z631,Z631⟩,⟨Z1659,Z6252,Z1659,Z1659⟩,⟨(R u116 Z2589 116),Z7256,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3783⟩,⟨⟨(R u65 Z851 65),Z5559,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,(R Z6468 u99 99),Z1888,Z1888⟩,⟨Z2877,(R Z7741 u99 99),Z2877,Z2877⟩,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z5831,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z6807,Z2183,Z2183⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R (R Z5274 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1399 20),(R Z6076 u99 99),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2388 126),Z7055,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨Z680,(R (R Z5470 u56 56) u120 120),Z680,Z680⟩,⟨Z1734,(R Z6316 u95 95),Z1734,Z1734⟩,⟨Z2657,Z7413,Z2657,Z2657⟩,Z3854⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5586,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u40 Z1937 40),(R Z6536 u95 95),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u121 Z2957 121),(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4960,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1235,(R (R Z5867 u56 56) u120 120),Z1235,Z1235⟩,⟨(R Z2239 u99 99),Z6844,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3380⟩,⟨⟨Z485,Z5318,Z485,Z485⟩,⟨Z1459,(R Z6134 u95 95),Z1459,Z1459⟩,⟨(R u40 Z2459 40),(R (R Z7092 u82 82) u111 111),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3647⟩,⟨⟨(R u7 Z716 7),Z5498,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,(R (R Z6366 u82 82) u95 95),Z1759,Z1759⟩,⟨Z2748,(R (R Z7535 u82 82) u95 95),Z2748,Z2748⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R (R Z5677 u56 56) u120 120),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6628,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u57 Z3022 57),(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5021,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1302,Z5980,Z1302,Z1302⟩,⟨Z2269,(R Z6887 u82 82),Z2269,Z2269⟩,Z3443⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5396,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1577,Z6192,Z1577,Z1577⟩,⟨(R u121 Z2535 121),(R (R Z7155 u99 99) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩,⟨⟨Z787,Z5519,Z787,Z787⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨Z2836,Z7591,Z2836,Z2836⟩,(R (R Z4783 u12 12) u76 76)⟩,⟨⟨Z1067,Z5772,Z1067,Z1067⟩,⟨Z2083,(R Z6724 u99 99),Z2083,Z2083⟩,(R u64 Z3090 64),(R (R Z4869 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4889 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5814 u56 56) u120 120),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2151,Z6769,Z2151,Z2151⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u71 Z362 71),Z5220,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,Z6032,Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6939 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R Z647 u69 69),Z5429,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1675 1),(R Z6268 u99 99),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,(R Z7265 u99 99),Z2625,Z2625⟩,Z3803⟩,⟨⟨(R Z859 u82 82),Z5565,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1905,Z6494,Z1905,Z1905⟩,⟨(R u57 Z2945 57),(R (R Z7769 u95 95) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4926,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R (R Z5836 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6812,Z2188,Z2188⟩,Z3326⟩,⟨⟨(R u65 Z430 65),(R (R Z5289 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1407,Z6100,Z1407,Z1407⟩,⟨(R u126 Z2394 126),(R Z7068 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨Z689,Z5474,Z689,Z689⟩,⟨Z1743,Z6328,Z1743,Z1743⟩,⟨(R u116 Z2700 116),(R (R Z7492 u82 82) u95 95),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3861⟩,⟨⟨(R Z969 u67 67),Z5631,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1959,Z6554,Z1959,Z1959⟩,(R u121 Z2961 121),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z287,Z4968,Z287,Z287⟩,⟨(R u57 Z1248 57),(R (R Z5872 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R (R Z6849 u95 95) u99 99),Z2243,Z2243⟩,Z3386⟩,⟨⟨(R Z489 u76 76),(R (R Z5337 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6148,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u40 Z2472 40),(R Z7098 u95 95),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3665⟩,⟨⟨(R u7 Z723 7),Z5505,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R (R Z6374 u82 82) u99 99),Z1763,Z1763⟩,⟨Z2766,(R (R Z7548 u82 82) u99 99),Z2766,Z2766⟩,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1030,(R (R Z5706 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u7 Z1993 7),(R Z6664 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3034 57),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5037,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5990,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2274,Z6891,Z2274,Z2274⟩,Z3451⟩,⟨⟨Z599,Z5407,Z599,Z599⟩,⟨Z1611,Z6202,Z1611,Z1611⟩,⟨(R u121 Z2544 121),(R Z7202 u82 82),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3737⟩,⟨⟨Z800,Z5531,Z800,Z800⟩,⟨(R u40 Z1829 40),Z6420,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2850 u56 56),(R Z7601 u95 95),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R Z1074 u69 69),(R (R Z5786 u56 56) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2097 57),(R Z6734 u82 82),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3120 u128 128),(R (R (R (R Z4873 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4893 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),Z5819,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6796 u82 82),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z368 71),Z5229,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u95 95),(R Z6048 u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2345 u111 111),(R Z6951 u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3566⟩,⟨⟨Z652,Z5436,Z652,Z652⟩,⟨(R Z1706 u99 99),(R Z6294 u82 82),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2635 u52 52),(R Z7300 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩,⟨⟨(R u20 Z877 20),Z5576,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1920 u69 69),(R Z6506 u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2949 121),(R (R Z7791 u95 95) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4941,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1206 u56 56),Z5845,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2198,Z6829,Z2198,Z2198⟩,Z3353⟩,⟨⟨Z459,Z5296,Z459,Z459⟩,⟨Z1424,Z6112,Z1424,Z1424⟩,⟨Z2407,Z7078,Z2407,Z2407⟩,Z3620⟩,⟨⟨(R Z702 u94 94),Z5480,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1750,Z6348,Z1750,Z1750⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z7500 u82 82),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,Z3868⟩,⟨⟨(R u20 Z975 20),(R (R Z5647 u56 56) u120 120),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1972 u104 104),(R Z6570 u95 95),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4840 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,Z4991,Z292,Z292⟩,⟨(R u121 Z1270 121),Z5962,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z6859,Z2248,Z2248⟩,Z3415⟩,⟨⟨Z493,Z5362,Z493,Z493⟩,⟨Z1554,Z6172,Z1554,Z1554⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7104 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3696⟩,⟨⟨(R u71 Z742 71),Z5509,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u3 3),(R Z6386 u82 82),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u126 Z2803 126),(R (R Z7561 u82 82) u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R Z1046 u5 5),(R (R Z5744 u56 56) u120 120),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u71 Z2019 71),(R Z6708 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨Z334,Z5049,Z334,Z334⟩,⟨(R Z1337 u94 94),Z5998,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2282,Z6895,Z2282,Z2282⟩,Z3471⟩,⟨⟨Z618,(R (R Z5416 u56 56) u120 120),Z618,Z618⟩,⟨(R u64 Z1616 64),Z6212,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2556,(R Z7211 u82 82),Z2556,Z2556⟩,Z3756⟩,⟨⟨(R Z807 u76 76),Z5541,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u116 Z1858 116),(R Z6438 u111 111),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2864,(R (R Z7615 u99 99) u111 111),Z2864,Z2864⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z1079,Z5792,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6738,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4877 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25755 ok25755)
