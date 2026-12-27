import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s31782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1523847) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 1117002666804314152) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 7305766419586253045782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 684626317392527492) (lf 1080976068271767563) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792728653582860428) (lf 1080980470345105492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976533143) (lf 1053965466563592288) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 999900283486847014) (lf 3260675) (lf 3260675))) (node (node (lf 11879587985) (lf 12483493912) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 125358553464916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 7305658325498614562824) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8781695136252470034526) (lf 3195205) (lf 3195205))) (node (node (lf 88520954929289) (lf 13691486284) (lf 88520954929289) (lf 88520954929289)) (node (lf 98531217821732469624815622) (lf 1008906380545622070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 7453376395475658784780) (lf 57731273269289) (lf 57731273269289)) (lf 3391859))) (node (node (node (lf 1204359) (lf 14630871130) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 1035947767908483112) (lf 56628540153895) (lf 56628540153895)) (node (lf 16174932169) (lf 1026937271729553492) (lf 16174932169) (lf 16174932169)) (node (lf 974931) (lf 1044936278955327514) (lf 974931) (lf 974931))) (node (node (lf 9887797105876965343236) (lf 1080981565829988363) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 131952939090032) (lf 11879702699) (lf 11879702699)) (node (lf 8120885273) (lf 7305541231908302716936) (lf 8120885273) (lf 8120885273)) (node (lf 3211535) (lf 855785096081817648) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 7896107267041817853976) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 126458467762266) (lf 136351858475160) (lf 136351858475160)) (node (lf 15504007363) (lf 7305766411889671651336) (lf 15504007363) (lf 15504007363)) (lf 3457357)) (node (node (lf 10404368998033136959498) (lf 112160656048204) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1646665) (lf 1080990366889279590) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 828753600833699860) (lf 136905372803303) (lf 136905372803303)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 1032203) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 131949851967528) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 999900283084193824) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 123153758814219) (lf 385041) (lf 385041)) (node (lf 7583703057) (lf 14228602964) (lf 7583703057) (lf 7583703057)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 999903583229689918) (lf 3326231) (lf 3326231))) (node (node (lf 954846693886673028) (lf 8265105198911463276568) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015844192430) (lf 128658296356966) (lf 105015844192430) (lf 105015844192430)) (node (lf 15571132580) (lf 7010456379322219577356) (lf 15571132580) (lf 15571132580)) (lf 3318163)) (node (node (lf 86321998758028) (lf 119858310889512) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663051) (lf 8265123239698251857992) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 7305631311597431685142) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83571339624459))) (node (node (node (lf 581639) (lf 123157785665632) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 900819992575541302) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704818709) (lf 9150593986731289870426) (lf 5704818709) (lf 5704818709)) (node (lf 16712130745) (lf 8560081973902582349860) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695919) (lf 10200875032) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 126457259802696) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 828750301493461000) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 891817184522174526) (lf 3244331) (lf 3244331))) (node (node (lf 963870386017198214) (lf 9150666008041444212760) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 46734143692867) (lf 1080966177365033014) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295)) (lf 3441003)) (node (node (lf 123705863938201) (lf 16643981352) (lf 123705863938201) (lf 123705863938201)) (node (lf 8634058124478226456714) (lf 8486457149184428113996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 8191120063133374562326) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 117656804573224)))) (node (node (node (node (lf 155655) (lf 13422911560) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 1008922871206674472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1827023) (lf 9150548947436481200212) (lf 1827023) (lf 1827023)) (node (lf 202317723664432) (lf 891795194289618966) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 900803498022609030) (lf 1035944471856726100) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96768634421388) (lf 1080981569856733270) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108003719927611542) (lf 9150621013826612281444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 891803990382641190) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 136353669906516) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321377) (lf 828759097586614280) (lf 15101321377) (lf 15101321377)) (lf 3162439)) (node (node (lf 101715631349909) (lf 15033663584) (lf 101715631349909) (lf 101715631349909)) (node (lf 127007083520195) (lf 1080963974583681078) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 8781559983183671934988) (lf 66527500738633) (lf 66527500738633)) (lf 3408249))) (node (node (node (lf 1335435) (lf 15301959780) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 1035951066443415592) (lf 100617059360931) (lf 100617059360931)) (node (lf 16175079629) (lf 1035944470984310868) (lf 16175079629) (lf 16175079629)) (node (lf 679987) (lf 8560027928508030550048) (lf 679987) (lf 679987))) (node (node (lf 95117487743109) (lf 1008926169741606923) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (node (lf 8120868937) (lf 6051198663690790535176) (lf 8120868937) (lf 8120868937)) (node (lf 3326223) (lf 999900284157935664) (lf 3326223) (lf 3326223))) (node (node (lf 10182981044251920580612) (lf 900803496814116888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911211163) (lf 14630764634) (lf 105015911211163) (lf 105015911211163)) (node (lf 8634112179769926238370) (lf 1044909887320522760) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178841)) (node (node (lf 120409073868947) (lf 1008923974744932438) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047028807) (lf 8265060189303468556360) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 855785094202769428) (lf 132506789388489) (lf 132506789388489)) (lf 85772108619800))) (node (node (node (lf 4630814725) (lf 1008906378532012043) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 13691617356) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107586579) (lf 8634103164865969160278) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 8560145022098342395936) (lf 7986798679) (lf 7986798679))) (node (node (lf 647179) (lf 1080992560946429963) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 15302344804) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558297154224209946) (lf 675614715459846152) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 122058139484228) (lf 3277083) (lf 3277083))) (node (node (lf 84022336846697872777953286) (lf 8855401009271242670104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 401441) (lf 131957099724906) (lf 401441) (lf 401441)) (node (lf 57731273252903) (lf 8559982881516640485388) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 4228128799) (lf 12214255656) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385788735498) (lf 8634085142770878251080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 8781370837496880168982) (lf 131407411962027) (lf 131407411962027)) (lf 1278091))) (node (node (node (lf 1630343) (lf 136351925198968) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 119859251085402) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295908500) (lf 9150666044325327929434) (lf 14295908500) (lf 14295908500)) (node (lf 1720444884563640414) (lf 1044936279626416164) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731789) (lf 1035911484024356888) (lf 2214731789) (lf 2214731789)) (node (lf 11437260579116744491030) (lf 13422805064) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690001951) (lf 8560009900915381501960) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211569) (lf 8560289153779092930622) (lf 3211569) (lf 3211569))) (node (node (lf 13745439023113) (lf 117658213859368) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505183301) (lf 8855337975369133785142) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 8560054939110678544396) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244399)) (node (node (lf 1008894837687255184) (lf 963870381587218472) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 42336231399437) (lf 8412679180088710447180) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 7305703369191469744150) (lf 132507192090799) (lf 132507192090799)) (lf 126452897726504)))) (node (node (node (node (lf 548883) (lf 14228185172) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 1080980466318344232) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 1974511) (lf 8560181045397803286550) (lf 1974511) (lf 1974511))) (node (node (lf 352267) (lf 116557293273172) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1026943871886327904) (lf 4228259887) (lf 4228259887)) (node (lf 5839167561) (lf 9150666050922397696102) (lf 5839167561) (lf 5839167561)) (node (lf 3293449) (lf 8781650069469870669862) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 125358687682646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 8560081958509419560968) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 720660063086346376) (lf 16107405424) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 118211393151171) (lf 112162669314124) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642281) (lf 6051207677487115059220) (lf 66528037642281) (lf 66528037642281)) (lf 3187075))) (node (node (node (lf 1597603) (lf 15704580202) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 1080989262411497512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101141137) (lf 1080980467258097748) (lf 15101141137) (lf 15101141137)) (node (lf 2023603) (lf 8560036935707285307424) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 119855828156506) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 6510157849) (lf 7010429355525432049672) (lf 6510157849) (lf 6510157849)) (node (lf 3277077) (lf 891809487940780080) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 8043735262827291246616) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466155389082) (lf 131956428636256) (lf 104466155389082) (lf 104466155389082)) (node (lf 1603338648727339044) (lf 5682272791614206427148) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359067)) (node (node (lf 981886983751221386) (lf 123155772325984) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4899512329) (lf 8486457146985404858440) (lf 4899512329) (lf 4899512329)) (node (lf 1080992019110461640) (lf 8781559987581718446100) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 10201686040))) (node (node (node (lf 10000375941) (lf 100064618856502) (lf 10000375941) (lf 10000375941)) (node (lf 10920940888539839889416) (lf 15033794656) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14295916691) (lf 1035945570495938646) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 7453376406470775062560) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 85772107841560) (lf 1187979) (lf 1187979)) (node (lf 131953275011216) (lf 16644522104) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610245066907) (lf 6125012661583527231496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 999907981276201030) (lf 3195173) (lf 3195173))) (node (node (lf 84023517546408279781031942) (lf 8412697165899917639704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 16107159664) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 7010483400919983849484) (lf 135805726957799) (lf 135805726957799)) (lf 3506533)) (node (node (lf 6375596059) (lf 14227767336) (lf 6375596059) (lf 6375596059)) (node (lf 129206375243971) (lf 8855464086054305038408) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139946) (lf 6494001593950499291158) (lf 130857656139946) (lf 130857656139946)) (lf 125354795368459))) (node (node (node (lf 79790579942186610048679940) (lf 1008916276754251848) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 963880282963492936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376054855) (lf 9150612004428334268512) (lf 6376054855) (lf 6376054855)) (node (lf 2040049) (lf 828755801064947750) (lf 2040049) (lf 2040049))) (node (node (lf 3288604689) (lf 900814493675225112) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195735) (lf 7305649318299359805448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 1071965570347876420) (lf 3359031) (lf 3359031))) (node (node (lf 1677910025) (lf 1409180) (lf 1677910025) (lf 1677910025)) (node (lf 97926090784102505085681668) (lf 918834387998048310) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 891813890684928012) (lf 62129454243941) (lf 62129454243941)) (lf 3375473)) (node (node (lf 2617548835) (lf 116560715481128) (lf 2617548835) (lf 2617548835)) (node (lf 182524098150412) (lf 8855473095452583051340) (lf 182524098150412) (lf 182524098150412)) (node (lf 131407411994799) (lf 8781442895090918227990) (lf 131407411994799) (lf 131407411994799)) (lf 8456044555)))) (node (node (node (node (lf 1138821) (lf 14362001419) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1026938369496236072) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893214409) (lf 8486529211176512684116) (lf 13893214409) (lf 13893214409)) (node (lf 16175145137) (lf 828753601236353050) (lf 16175145137) (lf 16175145137))) (node (node (lf 1400971) (lf 1008923970718318603) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1053968768185483366) (lf 7449468971) (lf 7449468971)) (node (lf 8120967255) (lf 1117024657439916144) (lf 8120967255) (lf 8120967255)) (node (lf 3244301) (lf 999900283755282474) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 10201579544) (lf 10403111059) (lf 10403111059)) (node (lf 12416630936) (lf 136353804124246) (lf 12416630936) (lf 12416630936)) (node (lf 15772459235) (lf 999900281473581064) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 828750302635262088) (lf 125356809093220) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8486430125394151096454) (lf 117660227453014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 7010438369321756573716) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 16644104312) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1117019159478976552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080977173958426768) (lf 9150566962934502342742) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 135255098540210) (lf 8191147090228696973344) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7526974222789667537028) (lf 1053965465221333003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719401) (lf 136351656640566) (lf 3288719401) (lf 3288719401)) (node (lf 12691900407449786155032) (lf 8559955857719852957704) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3211543) (lf 8781541988576371720240) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 8855392002071987912728) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911309487) (lf 128658162139236) (lf 105015911309487) (lf 105015911309487)) (node (lf 15571132642) (lf 7453160222693544607756) (lf 15571132642) (lf 15571132642)) (lf 3490139)) (node (node (lf 88521223348365) (lf 125354795581540) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512009) (lf 8043744296414825070664) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 6272613643467817746454) (lf 1925227) (lf 1925227)) (lf 963853892201398296))) (node (node (node (lf 1105927) (lf 116560715481099) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 16107536496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569923) (lf 1080981566769725526) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 828753601907441700) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433739) (lf 981870490875019288) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 117661166649416) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244826) (lf 8559982879317617229832) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309863) (lf 1044946176573243466) (lf 3309863) (lf 3309863))) (node (node (lf 118209782145171) (lf 9150593950447406153752) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 963872587053187126) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 7010510422517748121612) (lf 128108608413863) (lf 128108608413863)) (lf 3309929)) (node (node (lf 1318945) (lf 15301640232) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 9150666034429723279432) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 6494019608349008805910) (lf 62129856929895) (lf 62129856929895)) (lf 100064618266664))) (node (node (node (lf 79791760605869320014209030) (lf 109960223506504) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 109962706534472) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631495) (lf 9150621011627589025888) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371))) (node (node (lf 1187981) (lf 1035922482496585752) (lf 1187981) (lf 1187981)) (node (lf 135802505339063) (lf 13691240524) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708973774) (lf 6494001586253917896712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408193) (lf 8781650087062056714310) (lf 3408193) (lf 3408193))) (node (node (lf 2214797321) (lf 123156846313568) (lf 2214797321) (lf 2214797321)) (node (lf 1630279) (lf 963870384271835190) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1071957875780075532) (lf 66528037642343) (lf 66528037642343)) (lf 3482023)) (node (node (lf 11476967587) (lf 131953878499368) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913600174) (lf 999900282413105174) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 116559775957003))))) (node (node (node (node (node (lf 155653) (lf 1523723) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1008918473160097832) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 8486466160781729382484) (lf 7449862223) (lf 7449862223)) (node (lf 202317723713640) (lf 8191210135125922136086) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 7379382255801213173892) (lf 112158642372619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768634470564) (lf 1117009267364134996) (lf 96768634470564) (lf 96768634470564)) (node (lf 1108007568553951430) (lf 1080987064327864416) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 109961363914776) (lf 1319057) (lf 1319057)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338081) (lf 8191102041038283653128) (lf 6510338081) (lf 6510338081)) (lf 3227973)) (node (node (lf 101715631349911) (lf 14228357204) (lf 101715631349911) (lf 101715631349911)) (node (lf 98531217821735768226848774) (lf 8855464076158700388406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 8191246158425383026700) (lf 66528037642341) (lf 66528037642341)) (lf 3424627))) (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1117012562409111592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101173961) (lf 8634112170965712289876) (lf 15101173961) (lf 15101173961)) (node (lf 974899) (lf 6125057710773940551712) (lf 974899) (lf 974899))) (node (node (lf 9887797105876965343236) (lf 1117010364392734806) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 12483739702) (lf 11879702695) (lf 11879702695)) (node (lf 6510256201) (lf 7453115184498247565320) (lf 6510256201) (lf 6510256201)) (node (lf 3244303) (lf 101166881472560) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 8265042148516679974936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 128657491050586) (lf 16644513944) (lf 16644513944)) (node (lf 15504007331) (lf 8560145008904202862600) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 102814874558611) (lf 1008922875233304660) (lf 102814874558611) (lf 102814874558611)) (node (lf 4899528773) (lf 126456320475238) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 828759098391920660) (lf 132506789404873) (lf 132506789404873)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 900819990092513334) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 12215222326) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 1044936279357980704) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 1080989262411497483) (lf 647185) (lf 647185)) (node (lf 11216124826914795094032) (lf 14362820694) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909840411) (lf 6493929528659879837704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 1044939579503476798) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 8412679151501408124952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516145) (lf 131956831289446) (lf 516145) (lf 516145)) (node (lf 1892455) (lf 7305604284502109274124) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 87971467526284) (lf 123156845821992) (lf 87971467526284) (lf 87971467526284)) (node (lf 58829979623499) (lf 981894678385999944) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 7453205264187376533526) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1277959))) (node (node (node (lf 1122439) (lf 125356808634379) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 1008906383632629814) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531270608053633044) (lf 1026940570264436826) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712016057) (lf 855785095276511268) (lf 16712016057) (lf 16712016057))) (node (node (lf 927837190414745734) (lf 954846689523728408) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 837769598262853778) (lf 128656283091016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332690034775) (lf 7010483398720960593928) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 1071961172301348926) (lf 3309867) (lf 3309867))) (node (node (lf 963870385950048390) (lf 11544002600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55530236715075) (lf 8412616117599299239990) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394310) (lf 7010528436916257636364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387)) (node (node (lf 123705863938193) (lf 1032232) (lf 123705863938193) (lf 123705863938193)) (node (lf 8634058123378647646346) (lf 8634031101774372962380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110621361578709332299202606) (lf 8560054944608236683286) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 123154362794024)))) (node (node (node (node (lf 155659) (lf 13691314252) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1026937269984591912) (lf 1351717) (lf 1351717)) (node (lf 1958095) (lf 963886876946251860) (lf 1958095) (lf 1958095)) (node (lf 16175194345) (lf 909809593067536406) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 1053958870366240852) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1117010366875762774) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 9150666049822886068324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 8191246172719034187814) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 14228111444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321377) (lf 7010555456314998652936) (lf 15101321377) (lf 15101321377)) (lf 3211591)) (node (node (lf 101715094446217) (lf 15302099044) (lf 101715094446217) (lf 101715094446217)) (node (lf 118211393167559) (lf 1116992771602710582) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738601) (lf 8560289126291302236172) (lf 66527500738601) (lf 66527500738601)) (lf 3424633))) (node (node (node (lf 1597579) (lf 15436144742) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1117015860944044072) (lf 127005338427555) (lf 127005338427555)) (node (lf 15101173905) (lf 8855491114249139077204) (lf 15101173905) (lf 15101173905)) (node (lf 1666396739890462770) (lf 6494001599448057430048) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293082253) (lf 1026940568519524363) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (node (lf 5704851481) (lf 6124985639985762959368) (lf 5704851481) (lf 5704851481)) (node (lf 3178773) (lf 1044936280431722544) (lf 3178773) (lf 3178773))) (node (node (lf 10182981044251920580612) (lf 7896125281440327368728) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 125359358771296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 8191246156226359771144) (lf 1876069) (lf 1876069)) (lf 3227993)) (node (node (lf 837755303000948874) (lf 1035945572509204566) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4899528713) (lf 7896161336625625464904) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899593) (lf 1044936278552674324) (lf 136904835899593) (lf 136904835899593)) (lf 83571943735320))) (node (node (node (lf 9463472261) (lf 1035927978913873974) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 14228488276) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 9150611998930776129622) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 891800691847757856) (lf 7986798647) (lf 7986798647))) (node (node (lf 385031) (lf 131950456062064) (lf 385031) (lf 385031)) (node (lf 131953275027628) (lf 15436562534) (lf 131953275027628) (lf 131953275027628)) (node (lf 1558295504352788506) (lf 7305586267904576503816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 127555697705028) (lf 3211553) (lf 3211553))) (node (node (lf 84023517438318590189256710) (lf 9150548914451132366872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926021586976) (lf 136355146301546) (lf 175926021586976) (lf 175926021586976)) (node (lf 61029808136231) (lf 8781343810401557757964) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 6375612447) (lf 1523752) (lf 6375612447) (lf 6375612447)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 6125057705276382412822) (lf 131407411765419) (lf 131407411765419)) (lf 116558702215179))) (node (node (node (lf 1122313) (lf 12483354750) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 123157785968736) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295908500) (lf 1080983765792981082) (lf 14295908500) (lf 14295908500)) (node (lf 1720444884563640382) (lf 1071957877390688292) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473613) (lf 1116976278524985368) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 116561923440716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701855) (lf 6125057697579801018376) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244337) (lf 8781695118660283990078) (lf 3244337) (lf 3244337))) (node (node (lf 1677910037) (lf 123155772080168) (lf 1677910037) (lf 1677910037)) (node (lf 55531042054213) (lf 9150485880549023481910) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266164902) (lf 8781415867995595816972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 123156108116120) (lf 981884780365135912) (lf 123156108116120) (lf 123156108116120)) (node (lf 182524098199620) (lf 8855401037858544992332) (lf 182524098199620) (lf 182524098199620)) (node (lf 132507192058063) (lf 7453277321781414592534) (lf 132507192058063) (lf 132507192058063)) (lf 131950455947304)))) (node (node (node (node (lf 548899) (lf 14227767307) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1117009263874179112) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 8855446078252865290324) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 8560199059796312801302) (lf 16175194289) (lf 16175194289))) (node (node (lf 614411) (lf 116556688949259) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1035951071141085280) (lf 7449485359) (lf 7449485359)) (node (lf 8120885333) (lf 1117019159881777254) (lf 8120885333) (lf 8120885333)) (node (lf 3326217) (lf 8781695105466144456742) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 126458199326806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 855785093397463048) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 828750302635278484) (lf 16644276344) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 127008023044291) (lf 963886880972783700) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129453998121) (lf 6124994653782087483412) (lf 62129453998121) (lf 62129453998121)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 16107233392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1117018059967332392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174882961) (lf 1117009264277127252) (lf 16174882961) (lf 16174882961)) (node (lf 1859795) (lf 7305676353091263610912) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 119855223881739) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 666607516205088776) (lf 8120967193) (lf 8120967193)) (node (lf 3293461) (lf 1071953475719954480) (lf 3293461) (lf 3293461))) (node (node (lf 86321931657349) (lf 8265096191712208519192) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816283967642) (lf 136354475212896) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603336999258325028) (lf 6124994649384040972300) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391835)) (node (node (lf 88521223397525) (lf 1035953269090599012) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259970569) (lf 8634031099575349706824) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 8781650059574266019860) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 102264783069208))) (node (node (node (lf 11074117765) (lf 100064014286859) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 15302230116) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698602707) (lf 9150639020528540401750) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 8560181050895361425440) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 94568470216728) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1523838) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 6493947543058389352456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 1044943977549987910) (lf 3162407) (lf 3162407))) (node (node (lf 100615582834835) (lf 981868290106933272) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033746499) (lf 16644030584) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 7305631306099873546252) (lf 131407277777095) (lf 131407277777095)) (lf 3359079)) (node (node (lf 4228112407) (lf 14362001448) (lf 4228112407) (lf 4228112407)) (node (lf 129207314784459) (lf 9150611991234194735176) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857655943338) (lf 828753600967917590) (lf 130857655943338) (lf 130857655943338)) (lf 136349911933048))) (node (node (node (lf 79791760533807327459983364) (lf 1035937874518523976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 981894681473007688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376054807) (lf 1026943868799320160) (lf 6376054807) (lf 6376054807)) (node (lf 2040033) (lf 828759099599880230) (lf 2040033) (lf 2040033))) (node (node (lf 9731940489) (lf 954857689203769368) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 126457528238156) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195727) (lf 8191093033839028895752) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 1044946171204288580) (lf 3408183) (lf 3408183))) (node (node (lf 18143619751945) (lf 12483657884) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681079912863791333380) (lf 954863185017077814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 909828289194442764) (lf 66527500755045) (lf 66527500755045)) (lf 3408241)) (node (node (lf 2885984291) (lf 117660227125288) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 9150621000632472748108) (lf 13758980237) (lf 13758980237)) (node (lf 1080995317913796814) (lf 855785094336987158) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1409159)))) (node (node (node (node (lf 1204357) (lf 14362435670) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 1035945568885194792) (lf 125355869642884) (lf 125355869642884)) (node (lf 15101190349) (lf 8634103163766457532500) (lf 15101190349) (lf 15101190349)) (node (lf 16175145137) (lf 855785094605422618) (lf 16175145137) (lf 16175145137))) (node (node (lf 1663115) (lf 1035945571099918422) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1080990365949755494) (lf 4228243495) (lf 4228243495)) (node (lf 6510272537) (lf 5534653800828964536328) (lf 6510272537) (lf 6510272537)) (node (lf 3260685) (lf 1044936280029069354) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 7822239225953552613400) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 14362329174) (lf 16644513974) (lf 16644513974)) (node (lf 15369789635) (lf 1044936277747367944) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 1269787) (lf 136351925371000) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 123157785591904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 8559964871516177481748) (lf 132506789404901) (lf 132506789404901)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 16643981323) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 1080992560946429992) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069697327248) (lf 8412724221582542372950) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8523817079) (lf 8560081971703559094304) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 1080987063388209163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 12214845494) (lf 7583703087) (lf 7583703087)) (node (lf 12691900401952093700120) (lf 8781316786604770230280) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3227927) (lf 8560289146082511536176) (lf 3227927) (lf 3227927))) (node (node (lf 702645114753925252) (lf 9150539907251877609496) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819316918) (lf 131956697071716) (lf 12819316918) (lf 12819316918)) (node (lf 127558718603428) (lf 8559964867118130970636) (lf 127558718603428) (lf 127558718603428)) (lf 3162463)) (node (node (lf 720662262378037388) (lf 1409064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128106595147913) (lf 8265105225299742343240) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076604459) (lf 828750302432985110) (lf 61030076604459) (lf 61030076604459)) (lf 1008889888475185176))) (node (node (node (lf 73735) (lf 117660227526742) (lf 73735) (lf 73735)) (node (lf 1342130966160039946) (lf 16644407416) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14698569875) (lf 1117010363788755030) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1026906487148806168) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 119860189937736) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 6051252706886319079432) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457321) (lf 1044957171689521246) (lf 3457321) (lf 3457321))) (node (node (lf 819738705199775878) (lf 1008889887871205400) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161633475) (lf 1008908583326974006) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 7453232280287582666764) (lf 131407143526567) (lf 131407143526567)) (lf 3342697)) (node (node (lf 6509830169) (lf 15435874344) (lf 6509830169) (lf 6509830169)) (node (lf 129207314768067) (lf 1117002667207360584) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 7010528442413815775254) (lf 69826572574827) (lf 69826572574827)) (lf 100059182333963))) (node (node (node (lf 84122371432581) (lf 109959619084299) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292621) (lf 954875282731991116) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631447) (lf 1035951068054077536) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 101166210383910) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 1116987275789402136) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 117661971955796) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373654) (lf 828753600028393480) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522881) (lf 8781695123058330501190) (lf 3522881) (lf 3522881))) (node (node (lf 88520954929301) (lf 12215091254) (lf 88520954929301) (lf 88520954929301)) (node (lf 56630687899719) (lf 9150566945342316298294) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 7453340366678639755276) (lf 62129454243881) (lf 62129454243881)) (lf 3506545)) (node (node (lf 12013838499) (lf 12483280936) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 1080976069211586636) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317645164718) (lf 1044936278686892054) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 125355869110283))))) (node (node (node (node (node (lf 286725) (lf 1523851) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1053954470104891432) (lf 12013887651) (lf 12013887651)) (node (lf 1695947) (lf 8634040113371674230868) (lf 1695947) (lf 1695947)) (node (lf 1657386792662138928) (lf 8560145016600784257046) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 900799099506311300) (lf 963886877550231636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96768634470540) (lf 981902378054402134) (lf 96768634470540) (lf 96768634470540)) (node (lf 999917328870719638) (lf 1117015861346893920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 1450129) (lf 112160387203096) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 128657088397396) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818464) (lf 8560036922513145774088) (lf 193520556818464) (lf 193520556818464)) (lf 3260741)) (node (node (lf 101715094462601) (lf 14362574934) (lf 101715094462601) (lf 101715094462601)) (node (lf 113812943986883) (lf 1026920779055136822) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454227529) (lf 8560181039900245147660) (lf 62129454227529) (lf 62129454227529)) (lf 3252619))) (node (node (node (lf 1597575) (lf 15033524320) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 119855223881768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174915785) (lf 8855473099850629562452) (lf 16174915785) (lf 16174915785)) (node (lf 811091) (lf 6493992592248802672672) (lf 811091) (lf 811091))) (node (node (lf 1207006482449645572) (lf 117656804900950) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (node (lf 8120967253) (lf 5534689829625983565832) (lf 8120967253) (lf 8120967253)) (node (lf 3260687) (lf 891813893100847152) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 8633977029991542095896) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442819) (lf 891787497708224520) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 120407060603027) (lf 1026937273742819412) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259987013) (lf 7822338331533634011208) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 7305703368091958116372) (lf 136904835915977) (lf 136904835915977)) (lf 10470121479))) (node (node (node (lf 2483200005) (lf 963870384875814966) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 1523884) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 1008923972731666518) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 1071957877122252832) (lf 8523800663) (lf 8523800663))) (node (node (lf 253963) (lf 125352782102539) (lf 253963) (lf 253963)) (node (lf 132503030849709) (lf 14631256154) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 828744803935240200) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 1071961177267748926) (lf 3195163) (lf 3195163))) (node (node (lf 954848893111279748) (lf 8486466127796380549144) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 516129) (lf 136354877866086) (lf 516129) (lf 516129)) (node (lf 61029942616135) (lf 7453178237092054122508) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 2214846491) (lf 126455380754472) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 8412724213885960978504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 8191075027137100775446) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1278087))) (node (node (node (lf 1237127) (lf 128655343566859) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 1053942379906416694) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745106) (lf 9150621008329054142554) (lf 1745106) (lf 1745106)) (node (lf 136905708339384) (lf 891813892295540772) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1187857) (lf 1008889885857480728) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 720650711733633032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 8191246185913173721150) (lf 3326251) (lf 3326251))) (node (node (lf 1253401) (lf 1277992) (lf 1253401) (lf 1253401)) (node (lf 55530505150531) (lf 8486403093894271664182) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 7453250294686092181516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539)) (node (node (lf 123705863905425) (lf 102266795638824) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634058124478159274122) (lf 8855392030659290234956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090855) (lf 828759098526138390) (lf 132507192090855) (lf 132507192090855)) (lf 123151745089547)))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 286731) (lf 286731)) (node (lf 55528088969251) (lf 1035944469373550632) (lf 55528088969251) (lf 55528088969251)) (node (lf 13893198023) (lf 8265123246295321624660) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 999881586957123606) (lf 16175194345) (lf 16175194345))) (node (node (lf 106507) (lf 1117009264881107028) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1026940573351444570) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 9150639029324633423974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 8560181054193896308774) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 119861129461846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843361) (lf 792708305771692040) (lf 1843361) (lf 1843361)) (lf 3227975)) (node (node (lf 101715631349897) (lf 15436316774) (lf 101715631349897) (lf 101715631349897)) (node (lf 127007486189767) (lf 954875283671515212) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139051561) (lf 8781650055176219508748) (lf 57731139051561) (lf 57731139051561)) (lf 3449251))) (node (node (node (lf 1335443) (lf 15435874315) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 123153758814248) (lf 127005875298467) (lf 127005875298467)) (node (lf 16174915729) (lf 1053958869493825620) (lf 16174915729) (lf 16174915729)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 1053962166686400523) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (node (lf 8120868889) (lf 6493920521460625080328) (lf 8120868889) (lf 8120868889)) (node (lf 3195157) (lf 1071957878195994672) (lf 3195157) (lf 3195157))) (node (node (lf 86321931657363) (lf 8855355973274968883224) (lf 86321931657363) (lf 86321931657363)) (node (lf 104466155454634) (lf 126458870415456) (lf 104466155454634) (lf 104466155454634)) (node (lf 57731139018789) (lf 8560181037701221892104) (lf 57731139018789) (lf 57731139018789)) (lf 3277145)) (node (node (lf 981870491076804746) (lf 1026943870812586080) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 57729259986953) (lf 8265096218100487585864) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 891794094777991188) (lf 136905372803273) (lf 136905372803273)) (lf 10200743943))) (node (node (node (lf 10000343173) (lf 1080963975187660854) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 14362706006) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 1026938371241181270) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 1044923081460056096) (lf 7986667575) (lf 7986667575))) (node (node (lf 647199) (lf 131949851967499) (lf 647199) (lf 647199)) (node (lf 1080961229026328720) (lf 15704997994) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765570287405265141786) (lf 8191029983444245594120) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244321) (lf 130854232637508) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546404981246148614) (lf 963853891597418520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 15704506474) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 6272613637970259607564) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 2080595991) (lf 13422362664) (lf 2080595991) (lf 2080595991)) (node (lf 129206509478091) (lf 1008916276150272072) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207851638955) (lf 6493992586751244533782) (lf 129207851638955) (lf 129207851638955)) (lf 117658214260822))) (node (node (node (lf 40134925950981) (lf 954873077803057159) (lf 40134925950981) (lf 40134925950981)) (node (lf 129205167055019) (lf 12483657854) (lf 129205167055019) (lf 129205167055019)) (node (lf 1745044) (lf 1117012562812010586) (lf 1745044) (lf 1745044)) (node (lf 1720444884563509310) (lf 8560145024297365651492) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731785) (lf 11543969816) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 117661435084876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 6493992579054663139336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 909835981346619460) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 126454307012648) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042086981) (lf 900819989488533558) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 855785093665898508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935)) (node (node (lf 123156108116112) (lf 1008906378532012072) (lf 123156108116112) (lf 123156108116112)) (node (lf 182524098199564) (lf 963882478899740748) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192058031) (lf 8191147084731138834454) (lf 132507192058031) (lf 132507192058031)) (lf 136348502523944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001415) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 116556688949288) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 8560289131788860375062) (lf 16175194289) (lf 16175194289))) (node (node (lf 1155211) (lf 981902375571374166) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1080987067414872160) (lf 3154468903) (lf 3154468903)) (node (lf 5839167513) (lf 9150666053121420951658) (lf 5839167513) (lf 5839167513)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 128657222615126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 101164197117960) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 828746454143238280) (lf 1278078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127008023109831) (lf 1080980471284629588) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 6493929535256949604372) (lf 66527500509225) (lf 66527500509225)) (lf 3416479))) (node (node (node (lf 1089541) (lf 16107044875) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 1053968763756265512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1080987069697327304) (lf 8412697199984778100822) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 1859763) (lf 828759099197227040) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 1026943869403299936) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120770585) (lf 7305577260705321746440) (lf 8120770585) (lf 8120770585)) (node (lf 3326229) (lf 8191246178216592326704) (lf 3326229) (lf 3326229))) (node (node (lf 117108525703317) (lf 8486457120597125791768) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564735) (lf 15033417824) (lf 1564735) (lf 1564735)) (node (lf 1603338648727093284) (lf 6272568601973985820684) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3440987)) (node (node (lf 88521223397517) (lf 1080989265364385892) (lf 88521223397517) (lf 88521223397517)) (node (lf 7047028745) (lf 9150539933640156676168) (lf 7047028745) (lf 7047028745)) (node (lf 1117024664621465800) (lf 5903651740395191353366) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 900803497418096664))) (node (node (node (lf 11074183301) (lf 112162668904459) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 15436447846) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1053959969005453398) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 8781541979780278698016) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433745) (lf 10470227992) (lf 1433745) (lf 1433745)) (node (lf 3691405347) (lf 112163608428616) (lf 3691405347) (lf 3691405347)) (node (lf 120410684874907) (lf 7010456377123196321800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559))) (node (node (lf 118207768879251) (lf 8486511163792654336024) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624729795) (lf 918836590779400246) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 7453205258689818394636) (lf 131407277777063) (lf 131407277777063)) (lf 3424615)) (node (node (lf 6375596055) (lf 14630469672) (lf 6375596055) (lf 6375596055)) (node (lf 120410416439491) (lf 9150620998433449492552) (lf 120410416439491) (lf 120410416439491)) (node (lf 129207784521898) (lf 7305658333195195957270) (lf 129207784521898) (lf 129207784521898)) (lf 11543052299))) (node (node (node (lf 79791760605864921497911300) (lf 1053952273028038728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 1008916279237279816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839052823) (lf 8634112177562782056544) (lf 5839052823) (lf 5839052823)) (node (lf 1974497) (lf 7010555472807673069606) (lf 1974497) (lf 1974497))) (node (node (lf 10805715085) (lf 963864888458526744) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 131955086458956) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025162959) (lf 8560027915313891016712) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 8560199086184591867974) (lf 3424567) (lf 3424567))) (node (node (lf 2214797333) (lf 109962706780232) (lf 2214797333) (lf 2214797333)) (node (lf 97926681115941660810297348) (lf 8412679167994082541622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498697) (lf 999900281742016524) (lf 57731273498697) (lf 57731273498697)) (lf 3441009)) (node (node (lf 2886000675) (lf 119859250413608) (lf 2886000675) (lf 2886000675)) (node (lf 13758972044) (lf 1035940072937799756) (lf 13758972044) (lf 13758972044)) (node (lf 1080995317913796782) (lf 891813891356016662) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1409035)))) (node (node (node (node (lf 1335429) (lf 14630838362) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1117010363385823272) (lf 1368103) (lf 1368103)) (node (lf 16174932173) (lf 8855464092651374805076) (lf 16174932173) (lf 16174932173)) (node (lf 1974449) (lf 891813891624452122) (lf 1974449) (lf 1974449))) (node (node (lf 1155085) (lf 1053959967663112203) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1080992564973011050) (lf 7449468967) (lf 7449468967)) (node (lf 8120885321) (lf 6124949611188743929864) (lf 8120885321) (lf 8120885321)) (node (lf 3293453) (lf 1071957877793341482) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 7527172385566955733016) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475160) (lf 123159932829786) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789603) (lf 1071957875511640072) (lf 15369789603) (lf 15369789603)) (lf 3375437)) (node (node (lf 1270031589404983306) (lf 12483526782) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8486466157489772093574) (lf 1080989267377651812) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835916005) (lf 828750302298767380) (lf 136904835916005) (lf 136904835916005)) (lf 3441023))) (node (node (node (lf 4630585349) (lf 16644137080) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 128651317035048) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080987069697294480) (lf 8486511197877514797142) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8121147495) (lf 891813892027105312) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 1117015861950873696) (lf 139275) (lf 139275)) (node (lf 3288670225) (lf 13423296584) (lf 3288670225) (lf 3288670225)) (node (lf 12691900407449786056728) (lf 5903633718300100444168) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3277079) (lf 104465953226814) (lf 3277079) (lf 3277079))) (node (node (lf 7822122132367603810436) (lf 954846692342661144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819316910) (lf 136354743648356) (lf 12819316910) (lf 12819316910)) (node (lf 127558718603428) (lf 6272586616372495335436) (lf 127558718603428) (lf 127558718603428)) (lf 3211615)) (node (node (lf 87971467575444) (lf 116559775957032) (lf 87971467575444) (lf 87971467575444)) (node (lf 15638012041) (lf 9150548940839411433544) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545429098570) (lf 7010483406417541988374) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116976279532273688))) (node (node (node (lf 188423) (lf 117660227559510) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 1409150) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 8412724223781565628506) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161192) (lf 8781397866791225835556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433735) (lf 1053928084913078296) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 6125039683181291503624) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162411) (lf 1071978769453793374) (lf 3162411) (lf 3162411))) (node (node (lf 963853893275631750) (lf 8486529178191163850776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15235375299) (lf 1026922981836488758) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 8191102043237306908684) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 10625756950164884619280) (lf 15704342568) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8043708269824413548682) (lf 8043735291414593568844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 7305676347593705472022) (lf 69826572574823) (lf 69826572574823)) (lf 109960223064104))) (node (node (node (lf 110511187370117) (lf 981896874993221643) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 963886880033259604) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211661586583) (lf 8855491120846208843872) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 891813892429758502) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 94568201568280) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 119860995244116) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373646) (lf 7010510420318724866056) (lf 123160269373646) (lf 123160269373646)) (node (lf 3547567) (lf 8560289160376162697290) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 1523868) (lf 84122774184073) (lf 84122774184073)) (node (lf 98530627489893313900199942) (lf 981884782781349942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 8560145011103226118156) (lf 66527500755017) (lf 66527500755017)) (lf 3539313)) (node (node (lf 15235063971) (lf 1026930672914726952) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 8043744303011894837332) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 1071957876451164182) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 13422878792) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 963886874261880872) (lf 15235113123) (lf 15235113123)) (node (lf 1695943) (lf 8855401042256591503444) (lf 1695943) (lf 1695943)) (node (lf 202317723713584) (lf 8781505945485701529622) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 900803497552822404) (lf 1008922873824018516) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119165653132) (lf 1008923975818674262) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108007568553951382) (lf 8855473108646722584676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3482023) (lf 8560145025396877279270) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 131955623329876) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843423) (lf 8781397851398063046664) (lf 1843423) (lf 1843423)) (lf 3342661)) (node (node (lf 88520954912905) (lf 14631010394) (lf 88520954912905) (lf 88520954912905)) (node (lf 118210990497987) (lf 1035927978309894198) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227497) (lf 8191264172823892541452) (lf 62129454227497) (lf 62129454227497)) (lf 3375481))) (node (node (node (lf 1204363) (lf 15301640203) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1026943867054456872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758963857) (lf 9150621005030519259220) (lf 13758963857) (lf 13758963857)) (node (lf 811059) (lf 7305649331493499338784) (lf 811059) (lf 811059))) (node (node (lf 86321394720901) (lf 117656200593419) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040468655) (lf 112162400469046) (lf 16040468655) (lf 16040468655)) (node (lf 6510256153) (lf 5903624711100845686792) (lf 6510256153) (lf 6510256153)) (node (lf 3293455) (lf 909828291610361904) (lf 3293455) (lf 3293455))) (node (node (lf 1243006692703223812) (lf 9150485864056349065240) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442787) (lf 999873890375729160) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 120409073885339) (lf 1117009266290393172) (lf 120409073885339) (lf 120409073885339)) (node (lf 40136939708425) (lf 7896125307828606435400) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 8781442893991406600212) (lf 136905372803301) (lf 136905372803301)) (lf 112159246352395))) (node (node (node (lf 4630683653) (lf 963870381587218443) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 13423181896) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 8486529212276024311894) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 7305766425083811184672) (lf 8523800631) (lf 8523800631))) (node (node (lf 385035) (lf 1080990363466727526) (lf 385035) (lf 385035)) (node (lf 132503030833297) (lf 15033909344) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275482) (lf 7010438362724686807048) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 108863999754308) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 8634040080386325397528) (lf 1237015) (lf 1237015)) (node (lf 4228259873) (lf 15436071014) (lf 4228259873) (lf 4228259873)) (node (lf 61029942616103) (lf 8191048000041778364428) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 2214846487) (lf 11543756840) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 8486511190180933402696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 8560009908611962896406) (lf 131407411962059) (lf 131407411962059)) (lf 1277963))) (node (node (node (lf 1368199) (lf 131953878499339) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 109963646435400) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295908500) (lf 1035947769519194202) (lf 14295908500) (lf 14295908500)) (node (lf 69826438225983) (lf 999900283352629284) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 1026904284635398168) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 136352864600136) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 7305631303900850290696) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 8781541996272953114686) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768341) (lf 116558702215208) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412161093) (lf 8633977046484216512566) (lf 46734412161093) (lf 46734412161093)) (node (lf 8781695141208057757862) (lf 8191120057635816423436) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162479)) (node (node (lf 88521156264080) (lf 954863182198259752) (lf 88521156264080) (lf 88521156264080)) (node (lf 1679437) (lf 954875279644983372) (lf 1679437) (lf 1679437)) (node (lf 132507192090831) (lf 792716002353086486) (lf 132507192090831) (lf 132507192090831)) (lf 125351036780555)))) (node (node (node (node (lf 286739) (lf 14227767303) (lf 286739) (lf 286739)) (node (lf 1315073083908046852) (lf 1053958868151468072) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074417) (lf 8191246163922941165590) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 221195) (lf 116556688949255) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1080983768879988826) (lf 3288719399) (lf 3288719399)) (node (lf 6510272597) (lf 1053968765098475622) (lf 6510272597) (lf 6510272597)) (node (lf 3260681) (lf 8560289140584953397286) (lf 3260681) (lf 3260681))) (node (node (lf 3422773267) (lf 125354526933016) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 123159664394326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 7305703361494888349704) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 6789122479188201341064) (lf 15704752234) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127008023060679) (lf 981896881435787340) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 5903633724897170210836) (lf 66528037642313) (lf 66528037642313)) (lf 3473785))) (node (node (node (lf 1597587) (lf 15436177510) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1035953265466703912) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079625) (lf 9150666041026793046100) (lf 16175079625) (lf 16175079625)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 1080983764853276683) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 8120967241) (lf 828743704423596040) (lf 8120967241) (lf 8120967241)) (node (lf 3227925) (lf 8560145030894435418160) (lf 3227925) (lf 3227925))) (node (node (lf 117108257235091) (lf 7896161310237346398232) (lf 117108257235091) (lf 117108257235091)) (node (lf 104466155454618) (lf 128657893703776) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603338648727339076) (lf 8781695088973470040072) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342681)) (node (node (lf 981886983818403978) (lf 1053965468576858208) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 7047028805) (lf 8412670170690432434248) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621465828) (lf 8191246162823429537812) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 1080963973643681803) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 14631141466) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14295916739) (lf 9150621006130030886998) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 1071944679626932256) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 136348502573176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 131953275027600) (lf 16107651184) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245066955) (lf 6051225685288554807304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 909835988728627270) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279848181766) (lf 8265123213309972791320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4765294659) (lf 136355548954736) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 828750301761896460) (lf 128108608643271) (lf 128108608643271)) (lf 3457381)) (node (node (lf 4228112411) (lf 13690830888) (lf 4228112411) (lf 4228112411)) (node (lf 120410282221763) (lf 8486529204579442917448) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139978) (lf 8191093041535610290198) (lf 130857656139978) (lf 130857656139978)) (lf 123155772399712))) (node (node (node (lf 40134926016521) (lf 963880280480464968) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167022243) (lf 954873083708735560) (lf 129205167022243) (lf 129205167022243)) (node (lf 1761367) (lf 8486529217773582450784) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 8781695104366632828964) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288473609) (lf 102266125352984) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503480342) (lf 119860458373196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105784551419033653416149022) (lf 828752500516749320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326257) (lf 1044943972181000260) (lf 3326257) (lf 3326257))) (node (node (lf 2214797335) (lf 136349911810088) (lf 2214797335) (lf 2214797335)) (node (lf 55530505150469) (lf 7822338321638029361206) (lf 55530505150469) (lf 55530505150469)) (node (lf 1908841) (lf 101164465553420) (lf 1908841) (lf 1908841)) (lf 3342703)) (node (node (lf 123156108083344) (lf 112162668904488) (lf 123156108083344) (lf 123156108083344)) (node (lf 1495237412451287052) (lf 8855446073854818779212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994831) (lf 8560081966206000955414) (lf 131407411994831) (lf 131407411994831)) (lf 9060728872)))) (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 1008923970718318632) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 1008922873220038740) (lf 16040845519) (lf 16040845519)) (node (lf 1974505) (lf 7010483408616565243930) (lf 1974505) (lf 1974505))) (node (node (lf 1269899) (lf 1008923973335646294) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 125355869323364) (lf 4228243499) (lf 4228243499)) (node (lf 6510272585) (lf 1117021358905032810) (lf 6510272585) (lf 6510272585)) (node (lf 3195149) (lf 855785095679164458) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 131955757547606) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504023779) (lf 891813890416492552) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 828750302635278472) (lf 102266796474422) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7896134315035445444742) (lf 116560715825236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807456308923179341512744) (lf 828744804740546580) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359103))) (node (node (node (lf 872488965) (lf 16107266160) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 1080990361923141672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1008919579920498832) (lf 8855419057754612645974) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1728691) (lf 7305703374689027883040) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 1035951068658057312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 12691792315561036808216) (lf 8191020976244990836744) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3162391) (lf 8560181059691454447664) (lf 3162391) (lf 3162391))) (node (node (lf 117108257235077) (lf 8634031073187070640152) (lf 117108257235077) (lf 117108257235077)) (node (lf 8523341879) (lf 126459138850916) (lf 8523341879) (lf 8523341879)) (node (lf 128108474425509) (lf 7010438364923710062604) (lf 128108474425509) (lf 128108474425509)) (lf 3473755)) (node (node (lf 86322065875085) (lf 1117018062383415396) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638012103) (lf 954873080621727816) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621449416) (lf 7010456384819777716246) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 954846692946640920))) (node (node (node (lf 738671712145571973) (lf 116560715898964) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1342097980609806346) (lf 15704883306) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 954848893110747160) (lf 1695889) (lf 1695889)) (node (lf 3691405331) (lf 116561655005256) (lf 3691405331) (lf 3691405331)) (node (lf 122060489244874) (lf 7305604282303086018568) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227943) (lf 999910180299456586) (lf 3227943) (lf 3227943))) (node (node (lf 118209782161559) (lf 8855446045267516456984) (lf 118209782161559) (lf 118209782161559)) (node (lf 14161600707) (lf 954865387798429750) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 828753600296828940) (lf 135805324288199) (lf 135805324288199)) (lf 3457383)) (node (node (lf 6375858207) (lf 15033172008) (lf 6375858207) (lf 6375858207)) (node (lf 129206509461699) (lf 9150639012831959007304) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 8191102048734865047574) (lf 1957999) (lf 1957999)) (lf 1105960))) (node (node (node (lf 79791760605869319544422404) (lf 1080973870792310856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913991695749628042) (lf 1035937877001551944) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 52232641372183) (lf 8855473106447699329120) (lf 52232641372183) (lf 52232641372183)) (node (lf 16644964576) (lf 8560081975002093977638) (lf 16644964576) (lf 16644964576))) (node (node (lf 11879456909) (lf 1026915283241828376) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245099727) (lf 8781388844198808289288) (lf 122610245099727) (lf 122610245099727)) (node (lf 3350935) (lf 8560289158177139441734) (lf 3350935) (lf 3350935))) (node (node (lf 1677893641) (lf 116559776546900) (lf 1677893641) (lf 1677893641)) (node (lf 97926681115943859833552900) (lf 9150548930943806783542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273498665) (lf 1044936278015803404) (lf 57731273498665) (lf 57731273498665)) (lf 3457393)) (node (node (lf 11208532131) (lf 125356808634408) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1053954471447314508) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 909828289865531414) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 109962706092043)))) (node (node (node (node (lf 1597573) (lf 14630469643) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 117656200593448) (lf 56627600613411) (lf 56627600613411)) (node (lf 15101190345) (lf 9150611997831264501844) (lf 15101190345) (lf 15101190345)) (node (lf 974947) (lf 999900282681540634) (lf 974947) (lf 974947))) (node (node (lf 1206973497100812292) (lf 1080981567373705302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449600047) (lf 1117021361992040554) (lf 7449600047) (lf 7449600047)) (node (lf 5839069209) (lf 7010393326728413020168) (lf 5839069209) (lf 5839069209)) (node (lf 3162383) (lf 8560289142783976652842) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 7822320290746845429784) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 125358956118106) (lf 136351858475160) (lf 136351858475160)) (node (lf 15772475619) (lf 855758700554993672) (lf 15772475619) (lf 15772475619)) (lf 3391821)) (node (node (lf 1270064574753816586) (lf 954873082634993736) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8486466157489704943750) (lf 125356808847460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659657) (lf 7305631310497920057364) (lf 128108608659657) (lf 128108608659657)) (lf 3473791))) (node (node (node (lf 1409392645) (lf 1106046) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 1117024657037197352) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069563076752) (lf 8634085150467459645526) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 8121147479) (lf 909828290536620064) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 123154363039840) (lf 253969) (lf 253969)) (node (lf 7583703081) (lf 13691732044) (lf 7583703081) (lf 7583703081)) (node (lf 12691900407449651839000) (lf 6051207670890045292552) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3293463) (lf 891817192172601406) (lf 3293463) (lf 3293463))) (node (node (lf 954848893111279762) (lf 8043744270026546003992) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819284142) (lf 15301853284) (lf 12819284142) (lf 12819284142)) (node (lf 15369781412) (lf 828747003226963980) (lf 15369781412) (lf 15369781412)) (lf 3277151)) (node (node (lf 87971467575436) (lf 117659287601192) (lf 87971467575436) (lf 87971467575436)) (node (lf 127556839325832) (lf 963880279876485192) (lf 127556839325832) (lf 127556839325832)) (node (lf 1630363545429098538) (lf 720658408315027478) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 83571944439832))) (node (node (node (lf 319495) (lf 119859250413579) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 102266796605494) (lf 96218878664867) (lf 96218878664867)) (node (lf 1744981) (lf 8855446081551400173658) (lf 1744981) (lf 1744981)) (node (lf 16712130793) (lf 828759099465662500) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695879) (lf 85772108546072) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 125357748158536) (lf 12550824099) (lf 12550824099)) (node (lf 999919527894007962) (lf 6493974564656153624584) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 1071984267011932264) (lf 3195179) (lf 3195179))) (node (node (lf 7896026202252887867526) (lf 1026904286380720152) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1017928978064261315) (lf 1035930181091246134) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143297191) (lf 8560036924712169029644) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 88521223381137) (lf 16107044904) (lf 88521223381137) (lf 88521223381137)) (node (lf 8634004080183119200394) (lf 8412670172889455689804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 7453250300183650320406) (lf 69826438324327) (lf 69826438324327)) (lf 116557292929064))) (node (node (node (lf 110511187435657) (lf 1053954470104891403) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 1008922876307046484) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068487) (lf 9150639026026098540640) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 909828290939273254) (lf 3227907) (lf 3227907))) (node (node (lf 1187977) (lf 100065759117336) (lf 1187977) (lf 1187977)) (node (lf 105015642841239) (lf 123159530176596) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269340878) (lf 747672309497905160) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 8781650089261079969866) (lf 3178821) (lf 3178821))) (node (node (lf 101715094462613) (lf 13423050824) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217785703672605851654) (lf 8412724203990356328502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 891789696731480076) (lf 66527500754985) (lf 66527500754985)) (lf 3359091)) (node (node (lf 11476983971) (lf 1035937872303685672) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 855766397136388118) (lf 1974385) (lf 1974385)) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p31782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a33ec7930cf91b463c987008d031e4c368462b8efe18aa00ac681002919fe33f80148cfb19f400a46798cf200527c2c05f1f093e66086805d1f3140260e290089f77019c7dd4f6381323d8a7afc0991ebd3d8604c8f609e3f01a478f4f1d81fe3c72799c1031e650f7604d83dc8177025405d423180ce08c21efc09b07bd0f8e04d83e28473019c11c423580ce08d2119c067046508de033823684ef026413b4271813209c2139c09904e53c6e04c8f1a84eb026413a439980d20e620b0c06502c1058e03281628107018c041408980c6022205cc095017102de04a80b682bf01940af415d80ca0572042c06301093c2e04b8f0a835b025c0d641ab812e06aa1cdc06907350e76034839c872f01a41cb4f4986aa3d22796c04f1e593cd607f8f349e0b019c782500d85663ec20adc0650306056a7c8c06502f63e42805c17903b94026047810b0339401e2928032a00b01940ad5003889611927d3c0ef1f4d4006032818102b53f1e0e7805f05ce3f1a79fc5091e7d3ffe028813a873f01a41cf4ffd89fa13fc7fdc45309b93fe60818438950b139c542471b8dee1c6a040c04d01011b0e3c886c29fef02340758041013d3fd61c784889fe70ab42fe46a580c6013c04240cf8d4a033a79cc04f1e713fc60828fef880e038a7f6c1051fd710240714997866e265a040c17d01011ac63b586b09fd31c243444f85852a3e127f3c1051fc53f9638587178f261c5a7f1c0990542038a1f0c09b07c13f8616380e29f3f033c7cf814a948303dc7ef43e581360f9251dca371476177c5204fdf80ce0a8c071400385ce000a7eec0d7059d028e01b80a28d531aa40674fdb80b605b40a54fd98222050a1e4c5bb07911a7e34f80ce8f031e543c0862a9f1f186c16746eb80b608f401d80708db31a34375469180b600f41d980728007016c00187410db2088c00780051f1d000e02d86910d7e000a7ebc6bb0d8d3f56070843c8e071e143814fd384323f460fc82848e271bdc3894fcf80a609f47e6c1f904291a8635080ce9f97016c073809f00e63f2634686989f8f04340a44fc5888e138c2634fc389c631ca7c0c0671f013f06152833c84af024412b4fbf849e3ef636d878e8dc71aec366469d8dc61d0434e4fa5812a03dc13f8fa49f770a8c11846db8ef21b6a7c0c2a31f013ee631d865c9f6f1e6c399c7950e651e2e3c6878a8d4f1a9c06747258f2a1c927dac64509ce19b27d9c5731e311e5e3cc87971ee91ab635687930d153ec620580e29f5f105c27e4fad80ca0bdc0ad46dd8f221b7236bc7850dad3eae366868d8f0a1a327d3c05f04823e9a7d4c05d019e3e7c0a84f51809a3d427d3c03900e11a5e3c986969f4b014c05b42598122017c0fa8fa504b21b5436fc7930dbd1b4e0e280cf01421a7c3c886948d0b03ac1614683809601340e0467b8e26033c34286a8800f1b4c36c867b0d061a2438880068d471a8c0674007800e01d2386c7850e193e960fa8224800701c400181489e6b013c79a46e98d2e1e4c3744fa381363e8620280e28d771e1435d4f9f8d761e1435146ed8d061bb2003c00706fd1ade3c886b69f3b01c47c1c0cf1f061a227cdc2af00ce0bd411846c98ed61b227c5cf8b0da53e660e681489f2f0abc1884f958f221b4a7c9c06301011b163c986c48e131e4438441af812e06ba7c8c11102b53e3e0a480711f1b1adc7c5c7910d113e263658f878f261ab27a3c09b1e8d1d7e3cd821b8f2a1d7a10bc217003a086a0d8c09703613e160fa8222836304640d84f838f221a7a7c0c1f70461021e03180869eff019c15781f704651dde3cf86050d0f1a1c3bb4f7d803e00c410a4f7b812e06c2787c63b1e1d3de610082030c713dde0ab83109eeb18ec3364f73820607b27b8c0e109fd3dbe7a580329edb191c33646f18f321bc27b5c44b1ed304d423347838f0618aa398c7990e613d9e39887990f0d0b2608082c89ecb0cbc19882df04e53d8e10382ad04e53d8615582709ebf0aa41394f5d8cd2180c21fc7970f321dc221ac43501ae10fa7adc647066e0baa7acc1fb03f20cca793c32f066602640fc82ab04e52fe61aa8f2697e7026c206835507c92fc6088813a8dcf1b9c2b8858317e51b9e5fc857317e100060028001051e089416186d30f221b9a7abc0d709f93d167a286649eab104c24084f89ea701a41cc8655072d3d4603180fb030e020a7a7c70f0d7b1dac35e45578732153c2ab86389e9b036c06f80329e9707ec0fe8638890b19542428069081a0e627a4c069081a0e5a7a3c40f07c93d1632884fa9e87105c0714f418c5a18cc2434f3f881213e279ec64f0cc93cee272850483d303ec0c081e89e7303ec031818d01011cee3c8873a9e6f034c0f64f3580c60ef40424f338a123cc6204843c9e5f16dc2d8864f0c713cb603180fd01093cae08082ce9e530a9c2fd4f27813610341ee448b891618bc2424f1d880e3c72792c5091e47102427e4f2180c6101c1dc83989e3f101c1dc83969e3b0ee421e4f1b83fe09c278cc65d0a623c5e3c4874b8f2a1d2a78ac3c309953c4e08b81210379107e20f843101c53c4631d85690ada15bc2eb8f0f8cba19ac3c38f0d8f321e5a785c12103593c26319862f0ad2158c158823098273c24609849318813c2624c84a5180d3c1e227845100653c160ff82a904713c0e27184470989) (ReplayFast.packedGroup 6 0x26c04b9166a2d30f0c2e15167889a13728b2c09501320a1a8b1c0290429458601b8070a2bf0a1406c80d1059d457600c80290431456e27284c6a2b3026c04b8ffaa2af00dc82d5155812a025c0f081bea2a7025404b81bea2a31d543ce514f855207fc119514d8546451a8a5c205040e18e28a4c639040e0cca8a3c1f704654516082843a80bf017c0f886789f3f04347cf514381260fec34f514181ee09ec05d513f8c8619aa89ec10101c544ee20a839c8f2f1e5c3c34f179e2e197289cc38700650bbe03282eea26f114c85251358a2614ca899d11501c6025c1995131a24e0c82897d08d0b7d44b6302912b8d0e1e3a894cfb7098d449e33981ee8c4712f4397869285df01a424542e985d2188c177512589860f12891c055028144862af8238a23f03540f7511d8b760f1a88dc6c90d3602820cec1cd021a067288cc189038140560239014a22f006c171511581320aac07151138ba22fca888c461096d1ab61d8846100e61ab4094510f823e3dea7cfc05d1f3d44360e6819d1fae052a885c1f504ad44260f98256a20f1484882c6570c71440e14681f304b94406200854506fd1ba637482c2a1ff038406b8233003a021287ec11902c5436620690d8a1f70ca47b050f98b7e43de19a8255065943d639c87a10e6e1d742ed85bd0c3e19a2168c0f701750b2e16880d5059543ce16c832ca1e302d40e150efa1de43c44f08587167943c62c8858313b143be5a789df0b162cea876c5dd0af61812875d0eb0ca218bc5618673158e119c2478ac0a1d71944561897d026a2b042478673158d43a61108e78a1cf1444298414588a6136209fc145003604fa872c5db0cd5438e85c8464a1c30aac19f50df889a119286ec4170bf5436e07c843aa1b30d541cc50d78a5e43563a38760a15342a41f750d38d0e1822868c0f90175433e1b5852ea19b1c841f750cb87a641aa864c36d07dd431e226846aa18b16a429c50c3816a43060d381c0a17f196418750bda15242ba85dc75d0b8542e63198538a16f112c23350b589c23dd2859c65902ae0c3a858c269066542be2ed85c0a15b14642e750ab87a6135a854c75b0e39429e32c8157090d42960d384d8a147139426450a185560cf284fc13908d5427628e851b0065426e22684d69fc30b147f041e383c6038a266c4470999426613485d0a12f146429d509584d20cb2849c7210e6d4246049808d07d9423e0498091211542363c58760a117144c2e15089888a132a1a0c2ab06520d02843c09307fa1a7a842c09501ea038a841c01b0429420602a8218a09f040c827507f86fe3fa403a507d82063faa83dc03d01de09341d98074a0f3147c2e7507787560ec47584d819b12152c6c05075809602e2839c45309ad41c608c81aaa0df13447855035813e40d40ee506d82fe4012835c45309e2135a34ec113036606aa14ac29503ea1a720d7c1ab035e048426b50078a4e401a834c35906ae18e2833c50d0c3a0b3c16880e1016a10ea832c4070731418e3aa873509890b2615282c8a0c33d6410c4f8f820a3e3a82fc413073d417628481eea0b701cc82ccfc90141415e30e82cea0ab146429c4fc78dc21aec7e350538cea0b3a828c2990d45413e28481eca09b0194071504b852e1b0c36e904b001e0972825c1cf0339412619e9047867e411616c83329fdb0a947f650438bf617e4820c51f0ba940fe1a7837ca07b179c071503b8222058a81cc065201940de0ee80a1206b1a5c3655033882e4042183c30705fe18e27a1c2b31e8540c62098481073940be28c85d4a05b1abc34c502b88260e5a814c6c303411e5634686af0d761e54039502783160c62812c407072d408e7a58218a043052c35e80148ef3185c3bc501f880e10da3bcc0f50ef1407606a833ea037035419e50198d123e9a371c50308e60774371814aa02f1adc355501588c204a2809cf590429404615985fa9f17052c7eb81a09f0b3e2c7c2500f8f26174a7f8c50d03d93f6e203839e9f97144478c4bb38ba62eca3ccc2b301c51a7604f869d04b91e56094849102951e4e159833e8f2303ec3c6c1870f0b01347c94783820610da3bfc31302b91de6286843c86271964186430b861618c418946d381d21b4a2abc0690aad001e0308006890b121424343c981260f223b7c08d1f951db608081ec8ed701a47f84767838e3f6a051c08d0145096614a82588ec7015410a407580b601d2038c05b00e101de02d807680e7016c039407980b601e20cec08f0339088e02f8222814b023405241a1811e06821c0c06107010dfe030837e813f023404f43c781260f1a1bec06106f90e0e0308382844b017c112422780be089a0a8c05d02a1052e02e814a829b01740a6414f80ba053a0a4c05d02910f1604983c481430234050425d8122097212dc09104b5067e047819e8103019404047558f1a1e0a3a6c78d0ea91bd63c686f48e8f1e343a6471f8f2a1c7a33fc7850cfd1cae3c2872a8d5f1e14357469f8f221a7a33cc7910cf11c563c887668dfb1e4438a46fb8dfa1bea3a2c7470e891ce63a387388e4f1d1c39347238e8e1c8a3aec7790ec51d5e3bc87568e431de4390474f8ef21d3a315c7990c551d6e3cc875c8ea71e643a946f78dee1dba3acc6f70eb51cbe37b872e8e0f1bdc38347418e821db239fc7410eb11cb63b5873e8e031dac39646cf8ed6)) (q (ReplayFast.packedGroup 6 0x282686c06300d2019466584730a0e34aa65dc03f01d2375a65cc539196b18cc2354cb380c601a40328ccb08e6125c24e86eb117932ae28b8538916f186445b484580d20194319862d09191f862ee8337227d1ed631b863109190ea61d48d1707623b1a1d4c3ab07463452001c3a907560ea4034806700060ec47444003875201a4032800307623822001c7ed075201a483b83a90482000c27082ef08e61f821d4c00309c20bbc034806500c61ed468b8cc50752346c65591ec8f6b32cc00184e105de0e840338063196a1ed40c48cbb08e232e444b88450a06337265dc06900ca018c65d4cb580061fb465a4ccd87520ebc6924cb58cea1384177806900ca018c65a8d0f199611cc6664cb589c20bbc0318471074633346864cb380d2018c65a83a31965333666687e0908b0e8406f80d3087a1ed444b85ff095e228c18b88449977332c67384730a06225a65cc06308e20ea444b850319d132ae286819723fe33823f6c0dd01a6415a3e7c3b1076a3bba001c7cf1956037403480030756141c75a83b51f1e3bda001c3ab00d2019c00185071d15000e1478241197203bc1da81710fda074c00147ed8ce61fbc3cb87ec997301a403285071c1d1e5e3cb8fb899571f3c2838caa996f34b41d18d28995701a40318d2b0746349a45bc0dd01a60b3a45ac1a723a515ae2b586eb116a22f23e7c56b0dd622f43e788b58952221a3e7c56b0dd622f445a84b50f7604d43e748b580c601a445a8cb5076236b245ac3ab116a19cc37548b5a3fa018c0338cab196e15ac1d080df01a6480490188bd197632e42a48589087a22dc8f988b4997715ac0318cb723fa480490183a11975480e032806322ff14240c84cbb80c6019c655806900ca45fc65d854b116e19542b686330911480628387bb096a22f28fec063196e0e848fe87b500c601946528509194e47fe0b784750f7147f60318cb700ca32942b591fd194e11d42848896a3fb018c03281d9032115ae280856aa3f7145c29d4d118c6618b42444d059a2234128f6c3a123d947e62db85b523ef145c29f46d3811e1b4a8fad0870d1115ae37584af1071159e2b5862d0acd05a603480651b8205a46cf51f38b3619548ef51f18c7619a283fc3d30b9d40b61a983c49f3f07347cf4dd7814240b409440058026001483f4dcb807a01cc6c9c373113f1b443454845913e16844224ccd857e227a3f1c6510fc532b615f884c8db31b6416146eba3e61baa654c0df00d2019427f91f109f9226e654816b197d21c6661816b195921be033806500c621bc66081771b2521be033806302e205ac65547e980ce01940318ceb02e2372a3dac7b50fd2225c258886e8fd3126c24f88708f6b1eec3da84970f711f8e03480650fbf112c24447ab81be194427f46eba3ee226c375867123e91bae3d5816500ca01a470780671bae33343758e150a9209143f187e9091e193c2b487df1b9f18cc23246eb80ca01a470783ab00ce375c06f80dd01a6005c01185ab0b5a3e3c10c8e0d087637b46e7803d069e0f9c07782410dd61f8c345848f0da20dc23d5cccd00ca019c6eb80dd01a607bc6e281790f5609141208e151f1e37b244dd1f708ea33340b8889b23f21eaa44dc06700d247dc23a8e8b199a226c06e831723f21f64173833f1dc947e603380691d16037412282411dee3e3c75a4ccd80d201940318ccd08ea34aa8fbc06500d2122c40b489ba3e6226a8fac0df01a610f244dc06500d2122c0338ed11bf23a0423a91f50c9e194c422c89b108a08843f051f580d23b440328df908ea122c06e86650ce2227c7c787e1057e3aa28f9c0df00d2019427f84fd0ca247c62298488a3df05bc6624d9d9b3a05b40b98d969b3b36740b48dbaa3db034c06f8e918c2e10f2747d1ed1d1e3a2c2a28e90a3db47b477b85471df147b62a4854b1e0147ae768854b1db9344611d8d10a3d3069c0de51e785ce39228f2ccdd0486337a8f1c245049a38aa8f0c241047a397a8efc06900ce477628b8568a3b70904752517f81be034c8bf51d9803a08c22e6c5cb0b9a158a003c0070449475e31986370411475613b91d385b20cba8e8c34f07460df28e7c4650281473602580f30105472e00f8025005600c48e4cf0708d1471e20a8398a38b38ec1208e30a387035c06a85fca383042c0d044d189a23dea8dfcf79046146f626181a082a307340868150a3770d7431c51b982f605728dbc4d317f146d60798084a367015429f51b1837e070c0898f7aa35f10442e3835d07bd46b63ae8736a3571e243a5852ea353112c8d3c6590c713f6e7ed83bea34b013404351a38a2614ba8cfc659090d1886272919f0c4a18848d0c5bd0ebe19a28cfc4e521ea46628c1c5172305467628c82630ba1466e32c8482a1af144c86b85bca333139426251978bb214542de5195816a0a12820c09b013241028c9c2b70c0946467668d1d074e3b528c7ccfb1cf60e9c73e518d9ce239fc2dd8e84a317082c29851898e8e1dd28c3c2211d0546166f28e7305ce3a828c1c59f0a71460604d809709b545fe306843ca2fb3c34335517b813602541fa5179812a009c00c8097028207028bbc5d70cd545d604a8019013200a410c8286a2e7025404c82849feb025404b81c08d4f19547fa45e387fa178c3a086a6a2e3144c298516f8b2219728b6c3c30b7945ae1e184c4a2cf) (ReplayFast.packedGroup 6 0xa22911c1c1037e136422d9223051207e402a922ca44748dc0808fe2a1ab488c86183cb079e069426a80b5159a48ec86a8288a47748ec33b50d584aa026c1e0820b03f248b41098ad3159e2b244e590af0a26161c86a523ba46e0a847f18277020203f400e914b21e2050433086530ca23a367468196a46f008c06e8276a18702d41e583cf013609840d38265218644dc0df84d9022e46e43178637065e48dc00b80672466050291bc033227a48d602a8288a4470f2c1e7809b244648d405a81c1037e136408b8675246e10b491cc13303dd48de91b922ca447026c1e783cb246a02d40d2923704ee48b415082890416084c3388acd15a6272c5648ad10b16488a91bc02303f23f841445235816a09840d390c3226e06fc26c8117237218bc31b842d065e19d488a81ef00ce48ce19f8189062148c62ec8c288b8b14542ef85c4a45f15b42b285a5072d48b613b80dd006548ae3cf8fb4a4531e7c335521d842614fa907d21d241e25f2913c78b1f71483e1e5809b0f8a10ac90752258bba44fa90ec989243a25f2403c003100d487690e8982a447144c90f50d5a1aa14c2910c4a3094a2f4a90ec3cb01361f1490784272439487e31d8f18a43b128c4bf521b85420b3a846d08d215d4866251848f15b1485e0ff82a904ed48560898142977b128c252848f1779484e251848f1241221e3218221110d484624c892ea41f0984071520d9686177c5a8520b855a17e2904c6411575481e252848f1631478e25184a515cd40d607490348dc7072c37147bb8ae61eea3d3c0e90f4d47168f191c4a30f15fc8c3500b81da402a902c40909fd383e04a8e0ea40704040f74d278216349a3e7c3ab0f9d18862ed8620a37b07448de513d854a44f2886c10d2219480601f809e9e8b0a5c12b43c987fa0f223b7c0370edd3bc63398f44840308047784cd7807e335a8ffc57121cd44861589120a3fb0cdc7b640a381ce028a8dac04b23693d8e2e48f629e370aa478d506da0da47d405d427587c20f7c018835b214a09d28fac01d003e47ce13980e107bd47b628a85c2800b152c00251ab8c4a132a843c1a709b541de0d3907589b218dc199506d81aa035c139803107bd415e20b8f03855a038a44ec093113a3c0c45650538f16197280cc1a71b593eb60fb82309f4f0b641864f5f8e8e14c277dd19b1f211c8e391877a9def0a8c11b4ef5805a006c10c4ef185e208d2777c1f704693bb683490649d6f0f748174eb58c6a15a2748c63706210e061a783809d1b058481d8198800f104415685cb0bed001600280069d1701540a14e899db23b7c2dd8e9a8c93192431f8645192536766ce8cc51b3a05bc6704e278b0a389a728c7350e721d1c3d085310c3e19b271bc6570a2e158a719c0fd059d38be7138bd30b2227f2713c5930b1e28ca708c53523121812268c12109a1383e03180f31e85382602583bd2369375e07990749bab0134088817d027936b622684d89b0b148c0194d7f8aa6471a6a9c1ff1ebd34ae09084d51ef5349620784d309f9332608c8fac996714941e885ce916f040482981ee8beb0444179906c8be717cc07085f4912f09a414148878bba19ac3ce86f50e9a0bac313854c910b0a8c11947cd892a126c2508c148f7718f428891ab0cb9017e02f88870932221202fc4a50926225a001c05f00060eac0328063074633223dbc1b501711ea60da81ac8f4f00fc81b479589a606b22b5c3f5086d000e001816b00be11d409287a70f2a15ac28481e105de1f322b5c3a101be034c21e856b112e12bc33888a28ad701a4032848b216e13842b5479580d201943dc848b09c214243ca47a782d611d4092806900ca018c0c887b90916138428387958f761bac25787bc876b18bc31b831486c334b421b416983aa11dc0a5405f8f6e01a43e7805f0742037c069850d1d21017e3db80690f2a017c71b83b5116e394a02fc0030f2a1edc03480651b820424092816900ce38bc7d386890d163e1c34b80ef007201640948e4b06ce0d840508d251aa638cc7e78e2700be024c3d383f31ca11e563ca81c700ca01a40e58e0f0f6e141c03280690742037c069843d0c2e38441d98e088f2b1edc00183a101be034c3ca8437087a32cc3d483e702e603b401c80690c2e187469583b3048a01c4345869719ae35fa695c1730072361475b8cd71f923e9a3d4c0df01a60e8421e843707e605cc076803900d2016430b861d0c221ea414e8d2b0766091477691f500e134ae14e817301da01a402c8ef51d6e421c80c4cb381be034c1d0843d0f6e01a40338e890c2e0ecc74647a99de20ecc77d47958f6e000c65986cd0d1a05cc076803900d2019c03287a91baa04243ca47a982e6018c09283a101be034c0328fa703221ea46958d2d8cea10e2695c0dd01a601a48788429059a41da659c5010f6e000c0b980ed03b91ede0018cb30f6d349604881f50cf9335e07480a09997196418a4ca185de228a3dbc7b700d2018c2308d248f6f018c0348065199605ac09280211a5634b46508dad19ae06b40da87b69b5b018c0348065199605ac08481cd02961ae47c38129008e34923dbc1910f6e42dc3dc4d2d807e018c03480651996042409486ab0d5e1adc34c814b017e027a695c06900ca431c442848b09c213c43758887095e2232693c03f0251343635786c6996734346594d1587d2))) (q (q (ReplayFast.packedGroup 6 0x46465a98b4523222b9a823c1ad208d26a624989a8a4bf06b4199525b87e618741425253a4ea2622928c35b02423d341f25245880a1194227844d07c93bee77d848aa47b101421e52178c9e15b28eac5950afa28ba7f3c6550ad931fe098803286f7177c1bd4c5389da131261fc5830b122b925ebcf0708c92f2620283e4924b04ec235487997ae21e45e484b312492f5e5eb8c7f092e314a61ac4e7186921e6257849d187d1d4600188788b8347e42a042079fce1d4405a85c1248a47547bd81c1037e485c0f082070782497a914c65b0ced485e8918141051200741508276a3ab00b4017827701c20f922e2c0ff0109081e12a83c1040e485c5668ac523aa4a5c56990af0b8a4a628eac0b507821d948ea873901c20a8484491b107ca0a240cd81e1005e448c0e05217840e19cc56850cf805e007c0a04207840e1d1e2528ac6840f48a45f9825507821d1c103856f251e49dc93785ab219e499456350cf96a22d1c57489e30bb2465c94992528e8f48a490b8bf304aa0f043a392970eca1ce4569925124862b1a3a3cb23169a48f45978b3924c6490c32785670b4a1cd42b6856f15c61d1c28790cea48b17045608fe70b8219d493c82550782496c5628ad3094a491459582070b5212a456e525b8cea49e412a83c1158a2b4c922927b040e19c42cd8b3324b62d12922d08b0eca4914563527b8ce22cf293cc671085248f22e0c7511fce1702929c5930c0542ee21380e29d7718cc2b145c184c22fcc12a83c11d764a2c93d85c12176494c93c8b0716162c2485785db0c761d843ae878b0f3e3d9c554865d0ade15e471b8b02a4f30f048ea85c30a2a49e494c90af168e460c94dc4a915d14a665a19183252149e65a790af16a549de5a792771665494e5938b25165242bc2ed863b0ec21d743c5879f1ece2ab432e856f0af238dc59050bba4f62fcc04d83c110624a3c202842b01c51706945927b17e60f04937867324be498c85d91d50b82170c9248515168d42ee339928b07822c945948b1d215e176c10d92530ee60afc3035053894a2cb275dc26104aa0f0485d8ebb24f2414c94b821b23aa1dcc5808b0716162c242c19218a52f170c2898b3f215e2cea829cb1f164e2c948298b28a52b4864949c75b0ee149e61e0867324be49448ea85c30a262cac93c8b3aa3ab02d404d83c10eca1ce4844819b080a0f9401291d4a4a32c7c5928b29163a42bc10d87732432161c92952198bb6180a7b3c647066e19aa75dc0b507822ce45918b0516922d3475d8b4b247a18ec2c1921903363d9a90cc1bf03c212b44894ebb96462c142228b4d169249ec5f983c10ce6498c59784e523321cd439b87470d0e494477c835d07ca277406b8587057e0b3c75d51d5837e040c07150bb84ca09845f98255078219c490c90bb16022bf45858b090a26170c3b2875d0e721e7c8ea867515fd475627290a31eea47f40cd833523aa2aa285dc6750ce20f04949844521764a5431d84a51656144c2e187610eca1d5439c82d3211213140cd84ed065e2c3c256833f250a243294ac4a5166942ee59e8b5321762cca949c671164e129458e5219a4322c12948c4a915c94a3e91e926f24c54a2e30b840525154a361ae83e4a47b48f458252198ce219d491e4751a43225f2393c7270ea148a620882ad2451081e103827701c24a2e1f2922d86ba14e2103c20703f214ea914c27700620f9290ccfe704aa0f0490c922d2452260a92fcafd24be2c12914c993131e26544c39229131a460c254897ea44f489c3ce528988ae00ca943c57f14214a160ab848aa4e318cc3168482a453190c2ef85c524e21d7419a9228a4e3111428a86430b8a1d843b287550e720b4c9389088a50704640d65281866e2ad293fc103087948b690c922d04aa0f044c78991132a42bc2ed875d04361e7c3b989930c7619ac1a1898b24fb160c302527b882217e292fd25f1615414e2c190af0c76414c3b05279963e188459f5277964e18845a950bba176490a93ac4a5132548662029218a4e70cd4938c19b065d49be2ce85171df149b62ce8caaa4d7066c19a875505a60cba932d24924ca42bc934c21b24cf1dcc3015265964a496c5a1437b89da0dea931cb2f16922d345828b23168213949218fb724c3190c2ee8668a4bf2c1c3108afea4b7490c8d685c4a4ab47fc302823b0a9930ae92a8c2aa4a315bc92882b70512082c873853516820dac2d28ae2a4a315bc30452199fce48b4132826117e60f94017801f06b60d740a1867307e6496c29c853f0b56197c3318f35087a120c081819924a248644c1525d8ca2120a92dc2190512496608282cea4af123c58a4ef98c9e158a1bdc37b1df149562ee8c22a323177c8c8525393be18844ea42ed84420bb2928c90d161e493e24a8afe98ef176c2ef8c76a49b176c2ef8c24a49713942738bfca427129c90952498bb6177c5a1522d883a48b2923c499095e2eaa922c739248711148cc524188ae18e291fc493161d48f659784a5169548ee2578ad6a46f13943cb522d8c3a3f9c1f2835d245a185c29c522d84ca3f9c1f2801f04323f9c1f280250512026c13080ad01c5488e2768ec0a41f126457d50d5803e08627b3d0891ece1972861c731211142ee28990bb0e6d3f9e907809b079e0f2c05a90c32446069486a8fe703f248b402a850d21e13f9e91b80b51fce) (ReplayFast.packedGroup 6 0xdee528837b26c2305c99885ab253214e404b884526023bfc3755361a6624cb49afc67114b14d7620783e0a6b7115431c53598bb64b8a9abc59125c54d561e09088a6a73e1c385534d84363c3487c437b86f64d329a8c491095625029a7c497096224ba9a6ca5114964d2e2518a4693830afc4e053498bb63d9a9a3c3170cc94d168fe8b6ea6870f0c8cb534186664384197533f8c5e13723a9c7530ee14cf62ec8c7aa67707dc2b453398bb6191c3344f65867e3d9299bc40f07bd4cd63c787570a994cc69988a5aa667145c992533186f64cbe52884a514954cb652e92ed14914c8e32a9322a65749dc994c2b104614c9e0f9867f0dc2095a139c1f904e54c961c79276a53f095494f5323871e15a2921c3c324854c860de81c101ea02ea665c15719954c7e2228f1488f711ec31c51058a2e44128adc44522b54c0628e851b26012f2e5e58926a63b129425484ad124544be897865ca6370dec5254c17803e02c45e44bcb894e12ac5e54bb7982e12bc5db531985be0cb298bc5db1e1d21160d181a7012e147428d8f4d108a4c0291dc63d168d478e8f18ae71666128c58451e3a62e478c91d531795ba12a457f53118afe2952493c959124e128c49d530f881e13fa923c0d101b610f25ded311177a491c9875315a5fa0cb2988d317262a4c4298bcbff182a12745d65315892612a45dd5313812e00a4960531197961244621530f9812125c5da4b878c76190431e8b86a61b0574185530b893a2b72984c49915b14b0e8cb8ab2a32311b409a883116662c6424d891690f314542ec85be8737190431f8aaa86f7437c1bd839b25aa400c338887908ca18cc79390f58b5614e2793cf271206126c56c4f278962125c4844eff9dfe2ca42718b1a9dff139c2728b0c873711b41cd846486f7400c1bd484589fa211243ccb1d161e2bc45978b3516620f0c87a4831903a24342508b0e903b12cc24c89088b1f20742c78591139920764ef859515c9202e2c8857f16850dee1bd8676873718cc31b844f0a7e3c9c0db8bc886f713ec94792c306f616a429c85410c6618d428e851b08d63c9c1f181310272025c0198f4d01ba207441f880b1062208c41585fd09ca177c1e18efe86f74a3c96a846508da18cc22785390736182c1bd91a5064621e4981919086f713ec58e8b0f165a2cbc59a837b15b94b0e96292c2a60f0cbc198809925f94c1604b809906614c0e2598499095e24828a9c0d103de454a980d2fd0066068c96052ffa5fe128425a8bbaa5ff248c24e8940a5fb0b7c1708032a5f7077c0e180f303214be628e8208859b038406b82cca5ef06f40e080f503dd2f265e483f4a5eb0fd4979c0f9087909ce15082729ec70cb47b186389f1304a47c481dca5e3176c8f852ef85be147431c52ed8786188287cc5150bbe43e489f52eb8b3a1992961c3f50c2e14e42a086330c6a4b0c7934c7f98fe11aa974c19b1e294a6629c92990a814b9e2208464a5cb15bc65552e3a25a3ee2970c5dd0af2180a96fc5690aca4b7620a8396a5b7103c27e50f5888e13b487a84c4a5b33d2c10a4c53888e314a969c65305b20cb41978d5303464b4a83bc64f034e44dc83b83cf079613646a9920b0c6648ba96bc051016d4b5609a846c986b139461a52d3862a3e9c18b815ca5a30cdc7da52cf96f60cdc63652cd89da139462152cb86b61192964cd5306594af6319862f25794b1e0db846ca58b491410352c3836e11aa960c333065e0aac13952bf85b246a295ec22d0ad930ee2768c3aa5773bd482352b98c6a0cb295bc49d18754ad632a8638a5670b6419c832ca563015423552a789ca1cd43ce90a324e749cc7ba4207a54e081c582475f8bbe09d43af913e840f19c410352af85b2194c31c4f17867e0cb275dcebb09052a7e78b91a2840f19d49538aff153e2bf458584e507824aa458192af040e292a957ca9f254e2bf458584e507c20f8c070835b24ea2c2c554833f066e0c6c76052a984ea1d7c954474186b6120a388c7410e214ab6118856ca54f19c433a92a6a5570cd487952a98bbe190c33452a7a54e29442528a5aa54f2a7c10392a5880a0f82950c25525414a8e3288638a543066c94fc2d30665411e0d6904706614a7612a908aa45700747dd507589ce19a27d9c5110c7a3eca54fd075153e48ac94e8982a45719d41e08a9f160a260c5858b0115fe069c89b907709b22bec12a863721160cbc3ae833524552a7e83a8a9f12e24a760d384d90c6618dc793853ea53318d479352978cae0c4293dc453233548ce26a8638953f19d4919907524f619c454f527ba46641d41e0927b12e2069c89b90770ce2136412a863721160cbc3ae83350f3e2ccc58c8fb516a548ce83a8675246549e632a838f090548ce2528a50a3eb18f493c51f38bae3d9a8ddc35b237541b624984a5187509d628a85df0b7908168f991f520da354c04d8275034e44dc0df80e107aa3d3426c81c11eca08143178141237248ca949c41101c547ce016802f23e5210e0018842a4a7014c05c5075840e19c4929907513054a3e28b859b0a714a2e28b859b0a75494e10390750cea494a940c40507bd49e62b9865ca4ef19542b1527585b2441a932d2811699498e1aa840d07bd48e631b832ea0eb069c26c907508b60d6c13283df0cea035c7a680af038248e40df525b81c20cfa103c20724b5)) (q (ReplayFast.packedGroup 6 0x2ede5ed911f176d3dde32c8f76a427055c1854c338c6e0c325acc33716b12f6e5ed8c330946321288fc4a9094a2f327b2c90b09da2422606d299223d253e5ff84ed181925067b2894f09da25025d5d2131755254e4a984e31299342673991e11a1144ce09884669eb7078433b4e95822a045c31c4b778c762dda6d1c0d703dd31a608b81c098cf077c07144b9897239cc1228d0898cb194c9a34c51862e0c325fec2211eb52df6032833d0615078e0f180e3015646c25bdc2bf0fb9289622d84d8927f12a4585488786464c32378c63d18a1183e32e8fb9247512e6121824d19f5009628c82690ba200940d3833105664122012c51904d2174429c860b00490bb619b8fb6804b009428c893f0a7219dc2d58434804b146413485d10a72182c512893f05da146413485d50ba210441ee835b0a72183c339860b004a026c14280ab063614042b785d70b721bc4198819b01c60a2c2f8888716a644a45118331036e06d471a8ea31d2a368c12d846102ea1b8439584b894472d3c15f89e0910f4b3c6328a2316f631a44438c6c927f146413485d50136174405a921d232a0f4414382a70c26084416780d3020200cc0d181be85db146413485d1127e19d41768a25854e4962265c447099524c691391f085db09a428c85d10baa10441ee835b0a72183c49f853f0cb60c6c017802517f2026c1e0828501561194176491b8f260cb2176c6750ade175c17686f1065a0cc4318819b036a06dc07185f1170e19743c487870e663c348448f35033240149ca8d9d17fa3d9c48d46f1a022167c21c42ed8cea15bc17685f101c50bb62eb8b872022197419683310f0e0b4c31881b5036e3c3437889310326051c87e848309c247c45be8a2505da319a498d3951261183e012826905b2441c1968339202244cc307939981560a1249fc51904d2174429c860b245124c64988493095a24fa9cbc5db1eb94d7e102867526bd4dee9bd90e4a6bf295c9af8a5914ba176c2c192e3128f0d0c7874937926e124c25689469273128449c4bfd927a12846054931926212845fe4961985e258424a8c5694e3160c19b8f0e91e7241c25a8ad691e323cc25484ad11e123ce53784b511e523d69cb8a71096a23d29cbc49d094223c2545ca8b092612b447a4a8b94fa12844794937980a128449b4a838caa159247dca831516125447d5395a00a12229c9c63b0c822e229c6c25527194e460d384dca71f18bc2325135a26a3c529c6c3c10b854e2e5a7858515cd4e2628985bca7070a9419f537d8cea08129bdd0f720ed4db632b8564a6d713c489b53678e96499a9afd33d14b52dde322864716ed4cf63398204a25319142768447225219a220dc42b0836038a61bc337186d300624c8c00a66318dc232532d8caa18e46c2c5211b094c860d3832ea62712b447252d389da49ca102c20514a14b2622292738f121e1c3998f0d24e6131a22ec45d1f8908161028499096612945268a4b1ed623b2960c499094a29f294fc1a72681473e1e192a687df02741f7517d88aa441a7dbc4e522b63edc7b64205840a296a514c5730b1628a28a4c4ad0926250289ad36722692ea61b6836b1751447e4998bff093e2eb2868d17d0ee11cb619a8c36819f033c39684ee98ef0b649648fa6986f191422384ed225219b2058c0b103852a1663b933d190508161028a5088bb066c0de437b88920b5c3c04205a6be0dec102932d14ad0dee1bd8a5326be295c52e820509ca117428985db1aa611148688a85223e1ccc10d915b0b7e066c12a8c370666290c16986470f01447e3b9879b0c0a0d0c33750d1894e23b26a9d003149530de32882d9062e3ddc6a98332840b08145274a65857e2992542c587137529962c3860488bb11740cd8671040a297452c8a85149e29343228fc50e721e848fe8fb50cd20cd42ed92d314c9305e27284e7186d11769b58205182e117452e4a8589ca2a1222ed0d105b2194c96a845ca1a33bfc3388a570a26293c5218a59149a191c8fe85db088e1e6c10d8781253e41da7b2c4e509ce24fa60bc2051eca4bdc170863708ca305c0a04f659eca3c9a83bc5130b7d3d9620c92c1065e0ccc011936c840f49242ec8b46840b069c10281a7040e19448ac913708a6138426e86eb079e41dc16c92fd01623d949c1911f037d41de8a492c0840f48140d3937b0c6e1134197833509b6081c83b81a709b60f049bf937c840b0814328913708a613dc26e926307be1224017801f2642473c0bd90d1037d08160d393870c6e113498992c106660cbc00e802305564cc40d3820509b54e1e0d390a5270b4c3c26e5383826602c40e053818c6e4d029bfc48f14994df65858b050ebe2c0a9bdc1a709ba42941e584fea6f3145432585d90a9b08842a6537782fe060c0de5375803a00b40a053738716122a85dc41921754dc6844936fa35a16f29b6c42722294dae1bd8a52a6d30f0c1f5445da5820ccc016845ca6cf1cc43a45351a0d20e7a22ec03108ba452a393c7270a694d3e2438489082613f2866d0cd0e6d4d2e0de81bf00a2050298dc2b1237d0dee1bd931a97574d3c5d5849b123d4cc6868907d037d0dee1bd8a50a5334d445dd849512450dee1bd81a726624a642d5934aa6cb12c45da536389562b729b0c10303dd4d3622a838706bd0dee52b837b149d4c063388b24908b18143b9934d0ee1) (q (ReplayFast.packedGroup 6 0x4e7267ace5b1a0a33d272dce5b048208f47304e5b9cb6091c73b49bd937a2a0615f8a80a8c307dc840545f89ca47c27c4c109038e3e22079c04b01e54eee31d8a9ea2d7111c8b55233a4660cca36ac64122dd1a0628f93ba841f1b54340820ea8bb15c4a2dc5dd0c863d72a2cc5e520f1515e75f85491cf130ce3178c32800b10040024d93807a0d441f48d9328ab039c03a4e5f9cbe39a4755823b1d05397e72f8249047e39ca72fce5f04863962a29c3690a5d44ae00f808499170e8c230899e945f28bc6458a33147e15c451c4c87a2561822517cc8728a628c42bc8a2ea8a715cc2c18a36990f15fc2c58591190d4b6602792d89917514c645857b1911514e2bb8587192151462c68c8aa88300eca20544f856617e28f7c17923dd51360bc816f1985512e0bc816f197d0bee17d8f78a89304340a554479e964202a22c5f104d617420d7c329035d510e26081ac9b6f07246db5441848e01c2a1fc475096d50f601b8072823b04740b1492188ea2482a1dc091011e34f2a1cc04f0a720862a1bc90d1212139c48c543581fe0ef421e91b5086a10141fa54338a2e167429d543183fe0aa4118542f9f5a013c06a8f92a85b03f415182cea85704640ae4bf1809a2fc2a14c0fb03dd30666378c19094a3222a13c40d06aa0e7aa12c10528470ee404249b18bba48942bd82bf0eed237e4d881db11bd50861538fdd1e511c4638885e0a83f0f4c26e541d8222057aa0dc2b1046d50660ab81969f9718f47e5541781de1b6403a54158ca21992a09c63d0bbe19a2a08c63309b213741ae9336a2a34544336540f881e0f72a06c6370c62121a47dca8b11f51b1627781a10d8a1cf2a05c5db26ce45c28c4c603231214baa04c51f0ac9501e3ab879ea80b0f6c26b53ef88ae1222970c78f0d0e4b823a7c5130e9e1d749f78530a4d349a42de50db87e6436aa01c065260e046401954018a96151c76953ff84da09841024fa1812e040c7d0529f86a2012400a5239836e06b282dcf790469402e100839f26a200c417d82349fd7075423993a29ed30ffc8e84f3781fe018c7f54d3b81320aa40714d3387f20d4c1be4ca1821607140d04c9b87620fa482d48cf8a06072c80548a382321e52356c0390d5922461a783a308c20dc2446c5cb2415216e07c840507e602e400f83dc90af34ec64d82451a651f4e28c85d08f7f196c19147bd8a3e42623d5c7ab1046126440b47ab90461eac40b84e70936123c37587bd111a4b543e947ab8f56208c3df88cf0dd6216c86388908f7f215c45247ab8f562294451882300d2019424c849b119e1efc375818908e611c42818dc09147228c3d588a510460194031849b0f7e04d479b819691471eac448882290d3069c91c48578932208a3d5c8230f561bac40b849910711eae41184e7102d017e411862f00be1bac32887c50f563da43dc849b102d1eae02f86510dd6216c31787ab0f8a429442b405f8f8a208c02f84b3094a204496a87ae80bf1f4c318862f01be017c65088a309fa196494f886880bf208c02f849b1ed21ef29fecec50a963afa44ac3c10b9d216e411885b09ce139444a47b98f7e139c3dc53fb89ca4b229fcc58324fa44ae895865ca7ef019c03286350c5a0c429faccfb0a96345a9f9c2d921294fc63a5821b21ce4fbe83b820b04aa0a0a9f6c06900ce019432b93d50c6a0c5292ac5110f361e743cf874b0e9a1a1c92a4cb5996a14fa45ed09904d24ae202fc46f00be223424788bca7d3059c9f453eb816a0fd2900c0e9240146e608891b89fe303e47f845e38126178a833c0f920cd4fa60e393a2a7cf013c7b753e582063ec29f1c4e51ed94f862e88f1b0ad94f7e04b809b09b94f760ac8310a49748ec92553db8bd649da9e1d2fd006604b40d18457278503ce07980baa7b3196424453d78c6a18b418753d58cae15a29e9c5bb191d4f467fa813522a54f3e28e82110a754f360e181bf0226448a966c1a5025a0702630c2dd1ef5249e966892718c14f2e73c823d1a254f2632c815709112a8e19b8aa2a78f00cc0d19306a78b11541af53c382aa048a9adc2d91eed1bc632c935a8c93192437853c18cea46429dfc4f1028946468f18465089646429dec135218d4eee2f285d0a773199c73152418caa49029dbc09701320cca9dacebd1d92199c7664a5f866e297a9d9cffb240a136a9d8c51b0a714ebe2b38a831e9128960d28a24a34f114c8d353ad9ffa136a9d5c2a1054e17429d4c6350a714e9e08c9004a10700b484153a58e62428a9d1c10902954e861558276a73f16ec12e539d86b60f729cdc15d06214e56319853ea59f11b409a92cea6cb055c7bb90bf268f0abc11945fd856617f2986c41307313e7e23b8f9e8eff1dfc185530388b60694981933709b94c0e26b84d907be06947a652ff8cae48ec31c51e1807201ca4f2c33713c921864308cef23c23962967d30325fd4a66188811d0c71492e32c9240a4770b6c91d4b7d80ce03745be4d0982a60642430c8611a1148ee16e80329873102421b4bcb9d5e348c1208e86929f0ac411949239246247c2598bac924712b42528922924f139c61c48bfa496253a458cbcb124e4d9460a4861848e08ec67d485b917e22c427188a490af215c430848f10b52246448848f1149489e68d8eab04823a0a88fc65908ae0b7431c4c7f9e0e31fa5edcf7b0381) (ReplayFast.packedGroup 6 0x44b6896865c9d770e3c75d54f5a0062c52a54c63b22de1644a5454bd8cea2d244ee82bf0ce62d2c2c88b4d0c7645bca54d0d30f1d181e9e68288887f19ac21f8606993314442a64c958b4a3cf211cc2391e0a0cb2648cae515c22a94a7a89cc991b323464885df192932362ed85dd1919324e6498c990bb2325a722ce451bfa05b468e420f881652f20d5c2d90355010611d81f10082083a3bfc77f200950961dc840701fe018c1519425295243fc91580190caa44f483e94dd090d542628c90c52781302e60584ad1299541e2ed9367234554162ea85cf23130ab42fd50d1a1a2180a606c5dd23112eae5d58c0caa07420c7455501a86208dc157832ca6f315ec9bc54ff84de0822a7ec30f06220abca5354fb9c5a374c0b68cfa84730abc11c54f9857e3aaaa7bc20b1f6553d619b89b0a2ef143c30f91770ba153ce030867aa9e353442b254ef9fa6085aa76d0070ba953ae3bb866ea9d3071c0ee54e782ea4052a72c555283544e68cf919b02b244e288ec3fd2239538e8348396a9c32b541b68ad6a9bf176c83b472b896e1ca439587090d9a0df406680c303b9497e1ff850308e20df4a3784b6913f1c2c345837d018601ca125c24b0a5a01dc44f8374a24b0edc80f44ef87f6140c277511b8762233c7d594be9fe7042c3564fc787f644927a2c1bf00a206f2749c05500a6070226fc19b09c2130c26f890a9cdf07d47e38f4489eb13d4203848a9c5709a4a42802524bd17f67f985fd0659389608981ac9c47014405c4c85924e321266fc5831e1d336e66d8e2319be08f47154e23848e08ec66e4cdb9c4a336c1208e228cf74404200867a9cbb010c074911b0341021e02780869a5f09a41434d0786ba0f8a4b5c96b1d2639bc11e8d2e92d725ac683824b1cb91736a2c868117f217327dfc59122de0afc7df52938bca1ef27dec59122de3ef4128503d8bd240f2908c36d0a5d452628b859f0a79365e31d8b2898d70154027819498130e3c8ee4bff805e007c09d47cd8f9a302425684b317fd317e04d806705624a4a4a9c40507e60f8249ac9531269310e04d840f01c530263e68c430f9a129c6044c5989c631624accc5f182e31aa499c93312b224ec247894a98c30b646304caf995e365c0bb8cc4995f05c40b58cae926748448a48932a423129490854dd8c5e18dc18751ef929e17428c4c5710a2246226ddd1ef1b754b4e22392d2a9b70f6c2e74f8b821a3e2aa6cc3c127d5535e2c58a16a327192c14185d72325535613485d485f30be419f54d387a6175205bc3f501f202daa68c6350c5a0c3291cc113247144761a8911ca99f17cc2fd84110ba953361e69078a997064418c54c981aa08c27c0d4311f020a1aa53cf79046543fe04290ff294d44ae07f912aa98f04147ef54c58a3214fa8a1d49d01c541ee0e591429f6304147d846d98db241ea13bc32f04ed530e2ae85610c7153061db90249f630a9c7d854bf81da05e4039539f85324e7aa5ec615087952ee7c68078a88303bca2054b9809e086428b9438a96f10541cf512b877244ac79054b58776156487f8398a9670724148869ea96341a478f531d86aa3c7a8ecd1d9010948ae91580849faf134c5f94b5f8386228a0a8c1511fae0672491c0ab038522c64588923263a12d4257893296bb0cdc5ae4a6d866e2d7a52fca5f14d952be23c847f1ef136ee67081711b7552b60b8817702f2363aa55d23b217d4dbe223936ea2030d3c88053db871a4f6aa54cf1f003e5092a53c01f0731455e0739156a94b01440a14a1b989e162c50d54a3a29e45341435409864642fa913c3f324c547962f29408a38b00441be4cef847e39a4741823d1a3508fe8e28245047e33ba8e2ce59049633ea25cc4b9244d33de8e291e519d125ae11f824519ed23464b588d0a93f527c711824519b5479e6e391e71c61527e125823f19b9395e28f921696b70cdc5ad496b83b625aa67ac4fd275a038a0d5c11f035533ae67a949f1cae33ac67a949f1cae33b2a50c4610746247a5d7c52d175d527e67a8249049608fc67c4ceb848633aaa4ec805293703648229492a56b112c95a488b81b2034404a8099059e0a12444c09911161a04444536f87864dbc26253ad81b6026c04b93aca93306ec4b847598c6218d42b14599806e1664a2a87590d25525e82185d29caf0914126824b1cad3ad63188eb4a92b036c04d80970ce64eb2822c099012e4112a49c33f2609524604d80990ba9523e19b8d12a91b0a94071548ba912099498a5489806606a49835487879e0fd2a42c519005e09a41709099205e0ccc20881a907b9520e04c809b205d52061348897050e03dc05c547f8a3a51f6108853ea8f749149f5547986da468a7e4c4112021028e7e480a2a8ef2c241b68af6a8eb0e2c24454739fbe1592a38c109029951be3848728a8db1c441c14fe99fd234caa35c3f301f2101421c5221851e089266bc69719ad1e9e0e587a698e3074c9d14c1fa5064d025e2cc1f244231c24aac4a912a9256e5e29221175d25562578c0e926b3044259893492a7129425689549123011c44849419282254c4ad5469872a122aa33c657062951965418fe7071e16da325c51f0ba11536325854ca25f14542ec8579225d518e08987948e9f0adc3a7524b9d2a00ca843c265066539de92580329cc30f4c8434e5b882e103c83c4d0588a6))))) (q (q (q (ReplayFast.packedGroup 6 0x264481e91ff0ba545bea6a84112131171e4be897104d20b641968335132a171c84c94bb0bae264c31d866b0f3a1e2ca8a899122de2592a8ac97112fa4a4c4c6951f12c9171e4be897104d21f243e285270a32147c48d89910b8e174c2f38fe12a8253de02982188b8f147c48d89910b8e3f2e338898d1326246c4c8897112fa09a43e487c50ba61f4c84c898b0c6a0cb47e5897b067253dc8ffc269112e3f841e683d92902006c8234fcb8ae60b947e5820b112e0b1419f491b92fa25c413485ff131a47fc48d8635065a0cd44b282bf2a2a18143b88f0d227e2652a8ac5dd132947fe2bd8964923725f44b894d5213210442eb898d13221f243e295451316246c30287730e9647fc10588971a5e4eac07b80e2923725f44b894d50f8a0adcaa0889700a6082c7d989931236550c1ed92fc99bf25f44b887bd132a175c66f82d912f63d9c3cf86872a2a161c4b25515aa2a181266fc97d12e21ef44ca85d70a3e09a4196891b066a337c4c9554592e225f413489910a3254b42eb8965057e18143b895451e1a26547b3897b05b2195c858910524663c2aaa2c99112e225f4a628965057e54b420885d70a32026c3e2898d2a8a0f6caa189930c7a44b2aa2d52d04d2084c8089314aa8725c44be891b297642642eb94d504d2550c3c98330aa87261c4be82e10c6218dc0cd87952506265489484871309246ea5d909904d2246aa5dd4d504d24abc32982d924663c2c8584e178a4e099c2e84db782e252ec0a54db59b6a07340e381d31c2d36d66da81c5039e36f26dacdb71b6955061348284aa7f16aca0a4c7d950a31f249cc493127138de2cf8e36a96b06a487fc45b02450eee1dd94b50ab200c487f80d504652a0e7a08a82a0af026482b541788e62b8a000c28f01de0004a0b46d981de093436c499d81ce00124cbc997133931ce59a84ed161d30ee61d8c72aa7b13942718bbeaa774b1484d54aba9563d02a64d4c90109492e031804d249554e62298486aa6f3b7ca008e82aa6b2c6c2498b0aaa670cec97e9340aa6311d473e502d88ea34ca0b9c03901da05cc0384c93820a10f2646cc8d19253f968168fe51a6554be2d49454aa5b09a43e9552b8c6218d42b25529816a2f22a93c45102754e569ca8464aa4b099c2938208aa47190c272866ca6c75494a91936315fd5496481890d0946241aa91c4b1094e2b5aa0cd3ab24b14d960ab8193283200b422b81150d4e4d92a90c0fb0d4946a691d80330a4e46a2a8fc63d0afe1972a8ec31b0325546e20883dc996332c40b88d98994b52b40ba816f19495156a2a8538aa2b0afc4b2551193a22c1c4d88b02aa1f00bc00f8142a9eb18d431994bd82b2048aa1ec659287950ee00b802100c650eaa0cc157032650640268142a9574c346885455a13a51261098540a88b0edc29c5429a8521b32a1ec48929ba0abc4894f9781b248ec7cb543b82860652a14c6bb15c53e5e32c8f9729554586073916080eb0e8403a53e7824636129edc2cf05014e2e61f938aa77b18d4a7e5303868e37fa94cc1551a210a5e14d82971ce126be19194fc8eef1ddc4d74b5d96ba2e7a5c5c11b02c519365bb864d171531b64938c6ca4df04bc09b8032960b0714582500d82064032885c28f2215446e01e911aa4cb168c9ed50758c8a41d25e1c02d178540b61fc902c841f0414107522b81fa48aa520c09514812fc60be8bf0a4af148ca22525181ce50f2917c03728a947560c09428a1b7101486d488d882222327f5c16b1fd53da62388f689a77019c69d46498cb619228e0c1b31c494406046943aa1a7018c9f34f9f87fe3e7a7b7c2dd25311d061aa87409e07193c9174e9183fe4c625e1c01b2605192631d8648978316e49624b4b8b1247525a0c4d524a12ce65dc8bc309ce2f02597c5cf0baa10547814b23a382343469347b781ea1eda58ac0551edd2c1607481dc95c70734a244309805e4014180830920d11ba60328097083d1b8e0b786e281d703ac374809e959b0e9488049138c5e3a4246ec139026236123d1c2af046d1dde0ed88dc88bb11745a594bd165e1ddc2528b048eef2b34a7a42eb8dea0baa22ec6711692434c489845d21a6244c5a494bd165e1e8c5918acd162a19443328b4d09ca1ddc59c950f1682169457184a32a35434ea5e8b2f159a545458a47a3a97a2cbc3d18913094e437c58247a3959a2c5486986711692194422e8665192a16ac5a08b392a1e13843d150d3959a2c54a5e8b2f15c612c4251951b1225117618b845c959b52f4597849b1226123c58292d5131d27762ee90d088bb11745a694bd165e138427384e5162a2c8c3d1c98f226e2b3222ec9dd156a2d348fe87a30df6263c3cd9265057e26c418c831b06962d040ec845d15c6164c869445d8e6652f45979257160a3dac9de8135162a11745915257a97a2cbc92b85a52a3a244c64a89dd057e2d3418b8ab50c8e49942ff838f24de2ce42c3843f0bae544493b84e10c664972937c64f24de47748fd82b11f595476a5e84a7165d4ef69de898eaa372c147b5898eaa33453c196551785b218e23bbc56f0b3a27745a082bf24c217743bb5515a006129c5825513845a0822a88d4bd165e2d245a684a315c652f459784a7094a244c5a58c95062e434c55a550fa8ba2d32869d1fd057e434c3cf52558bba4954930550d83c206f2a85d283065d) (ReplayFast.packedGroup 6 0x28c633994150f5528062a58e6a937b144499a4933a0fe18cc85548858a2215c4297475384de0cca2c6c26921620cc431a82d90f2642622c0c44d1e1515d62ba8581191216345ea45818b0215dc5e94575940228cc2ba8a388ad718d431886370ad24c6c3ac456180c601940ca455d8b56438a2add3790ea618121cac51d03ee14ea1c1d2c1150e124c53f407b81fe01ec07dc04d010901ee78f80ff072a01ec06c855a80f73c7c1ca80ff00c601ec11780e280f701ec07d8f1f01fe46d41c181810abe0e5444285612a721574a1891130ad522160c0942501fe0e540a4806308f2142469d8681298652bc14181ed19ea08141179117010915ae33a856a870703ec8da81490c3a0e0a2adc0632285133e04b80e281f750b407d42519dfe31cc58e40fba36a052407d8251072e035c042804d0707070c144897086eb46d40a4828884a303ec2b0855d00f6094411681570326013492580d1010903ee128822f00c603ec04280191e3e0e540714251a45609448da83bb029250c48fd807b072e3cf4178828106ea53240268eab1b563b2c85b846113790dd600e85c484a3038406b91d880f705240c5818d236a171400e801b1f36094431b807b245650c4118828101c20e5c229832d1ef6526203dc5c500f60064031822f1fdd0bc61788c3f1c5e2f442ca8a3085e30bc45ec9451147d0bc67138e2f0b0e2802128c25128620bc4a614251a36a05240c6818b03860a1c4b84149809e17141de8148840302340498d4483a7133c207939c829305242ad818b06ea051c0fb93e71dde4d1c64b41ab8b2253e20a6c1b503d905261de8b93029210041ba8475185e07dc640894f229e3bbc027823301aa3e4c10c87d302ca036417283a104160874035806317fa3194a1c851b213a041c0a686c116921c4c2128d33207e0e0c94085451de505266408eef03ee4d1c4428375028e05241de8c971e720ee47258eb1068e3b820a4cb93185e3204777804f03ee08cc06a8f93043205941728375028e01ac6c78f99029215bc1dd85ab0b5207dc4a7914f1dde08643e98c8d0c9208cc06a9347041608740e981931266078470e8b4903560cb20e9d14f043a080432e878f0db6094451e832d174105266408eef009e07dc11980d51f2608640b280d905ca4d1c1ba814700c6325c79c83b9287242740838fcb0292074c7234d8f972630bc0fb8c81129e453c777804f046603547c982190fa6059407080d9268e22141ba81470416087403580630d723e1c1dc8f3517fa319464b8f39287242740838b49085e13fc80a8da51b3e36bc07886e297270ef461781f71902253c8a78eef009e08cc06a8f9304321f4c295816501c203641729347110a0dd40a383a100c62ff464b8f39040250e4319909d08d2402c08381231b1e369c7598eb908c211d45c94d8f9b1e3b9c1a38e549b1f11d40a686b90d821b443898d331b1e3b8c1a38e4e9b1f0d3c7b4942f1b6236cc269928c985f07dc6408eef009e08cc06c8375028e018c1dc8c258cb212246888637117d09461288a3a9267064c7ad81ec917f1bc473b47cd8f9a24ca2f1c08f1f3d0dd60fb855b077a0dd4a5c81f7009e018c777823302a6086406c909d28710dd61de855b03ee3204777934706ea062c64b4375877a320477781f7268e221464b8f390bc60dd46ca8d99068e363a2f1cdc71c0a0d1c6f74375877a178c64081f7110a156c7778c65009e08649a38c97287218cc234894f1e7222fc29583750c02309423093031b7d30966129287185d0dd61d08de708c2011c1dc8de9225e0d3c38586d106e922fe45f8dc8969332343248ba1147a2d442ef8b48947b3ef42ee85d914792e865d08fbd13b5325e9eb943899030ef49f345e3877a07dc1dc85e318ab3444a1c45e3877a07dca5c85e28cf7118492f45e38ab60ef41dc8421085e10940fb88851dde453c1199347129e13fc14580d918ca17fc1d0804f00c6085410c9439233a515414286330a364f5c6eb948907be3ce40c58a250bc6371c6de8db91b8237246e28dc30a8a199c9e945e3917e315433d8de31bb2376c6ee8de11bbe151407880610cce178a62ac1c90396380a45fcdf1068e381a33dc67b1bd20d1c700467b812201846408c55117e38546f68e0d01e219ea45fc667117e37fc2308d98990301840488deb0b7603c4709867b1c15315662a8c810932325aa44d26f08d150be230804706e937d62388df49bd737646f885bb1bd5116e31c845988b61162944c6a708aa4a2222cc45900654f9e0fb94b8a3ff18cc9f34e378916114c27e455b809e3e4c06a914703ee38dc2aa855b287138de71b83bb23fd38dea17804f1f2603548a381f71c6e08628ffc04f1f2603548a381f70aba50e2897cdf11bd22b346f34fcb838e05bc0a44bfd83ee4d1c8a78bfc9bcb124c58b4cdf8926129450b4c939d4a11d46f24bfd83ee013c0319305262a4ec410c491ba4b2038464946f58b5641522e3c63d225d02a64be89711f96426448d89950b8e25ec32383370bae19ac3ce86f522de535413487c90f8a0cfc071832d06620b4c17082df035a0f6ca448965015234bcaa08bfd0426184c4c6898b19be264248dc5f10bd2246c4c84fcb8b8e25c44be82690c6a147c196891b067e26441598fca8b8f25c44be82690f921f1416c832d0672171c44b8d2f01ee038c8b7851f1236)) (q (ReplayFast.packedGroup 6 0x309613385d497fb0a0c1438bd981ee0b3a5ebd3a725ed000e00191c897ab000c82b44cf8006133a5e9c0031849116e001845a88b3000c22c4bd1800647fa45fc003117d2ee600194889743000c9444b93800646a258ac00316292df6001926e96f7000ca974b6b80063e5a5a4c0032a652cbe0018b2e91bb000c46e4a878006403253fc00329d928fe0018c42947b000c6c24a3980064cb2518c00322712806001903c93ff000c7d1499d80063ec23ccc0030f31232e001948c918f000ca4548b780064bfa452c0032139226e0018cf490ef000c5eb487580064c52439c00327c921c60018fa090df000c9e3486b80064f0a434c00318cd21460018c7e8837000c20d484d800648ea0f1c00303c5212e00190ba9087000c97e483f80064c1a41cc0031fc520ce00191149057000c89e482380063f8240bc00321092046001907c900f000c7a1480180063fb2071c00301c5107e001841e8067000c01947fd80063c1a3f9c0031e111fbea15830e8fdb01a484c47eb9e9215b23f4c003016a43c49f58fa103811f8e12a82b723291f7e28f93e08fbb02d4143474f8d0e1d3c30247d796d2160c5b547c58ce64d8a3d7c58b0ae627fa3a8c3c321ad1bae2618bb885df000ca0f90ab07a60ca42e9842d1e850b9e13492b929a90af68d9846a853b21a49c841af8c6e4e420a8c1510652507a0b8c4171ff905461e994d30ba6147c81940dfa156398431983d329a606bc26d40dd80061164a02803281a718e4034c003200d019e13280b500ce0d6c1fa406780064f1c019832918d1019609d813f022e1192031c0032a8209a47d885d280bf000c05a85ad058a0b1c0e0841d099d0166080921a804708b49b64021853a267200bc34f06e1001615f927c80070bbc3eb82e701ba1bac00188b7000a008412082470fd1001606e82e70dd61f5c00188b700ce019403180051986330411d8cbe800b037417386eb0fae000c00b88b701a6079c0dc81b300be0bbc033806300b2001467c8cd1193a1fa415e82b9011e07347fb86950d3e14243e2400581ba0b9c37587d70006005c45b80d303ce06cc002806900c6008c11d8d0f19a611d40a882e52261008e06e82e70dd61f5c0018017116e001406981e70366017c034806319e233b46678475057a0ae404781cd021a19cc19082e51f520ffc2848cf2802f0bbc3eb82e701ba0194031886f004622dc00b823b1135008e0bb8171047a364200bc06500c621c2001c023100e005c10c800305ce037c00246eb900e000c17782e7000a019403180230f5e1bac65287508f5f1fb417787d700ce01940318cdb289a05e40b7944b04763302375d08101bf16ac191402185de1f5c0b8806700ca373411e8dd080070bbc3eb82e701ba1bac45b87af00061f743a882e7000a008489180df06451f7603380630f73527c7148ce9047a38c23d7c2ef03b6208c001c67500051bae001867505de1f5c17380d300ce018c41181ef03b633da001c0030dd621dc0318069077d1bae03380630fae037406982cf05de0b9c0028065057e0c8c375944d19ed1bae17380d3224d0bbe3d7800505ce0c8c41186eb09c20bbc3dc47af8ce61eba3ecc33526411eae2bc87aa8f8b01a403380631a060ffc68047af85ce0c8c002475180ca018ca568cbd02d6329a173c7d700be19d40118017000a1d443d7821905ce0c5c06e80d300ce018c16785af19d51eae31e87aa8f5f1f5c3a887af000a0c5c41c47af85ce1d44415951f0f121e1c10d8f0d0fe61f14400802505b2117487c883e85cf201c3a8865705ce167c8ef42e7900e1f643eb87af000a1d4418b883900ce018c06e80d3100e1f641678023002e08643eb8ceb0ade20cc17387510cae01a403387dd102e18fc32e912d0f0e175c786856d0a3e1174872883e8fbb195c034806700ca3444788883e8fb310bc02f42e78fae201c3a8833527da168c17387af857e20ca173c0670ea2195c0348065066a519c31a856d0bae201c31b82e727da168c2b78005062e20e441988170c7e44b23d5c5d922591d46002831b0ce6017a2d6c0b50511017e02f806900ca1eac654848a8b4302fc03945619f1a2b8a173c06900ca4f62002c2e70f5e16842b0800510211586069806500c615840cb813503d916860318065032e07843e24005800a20e417387af094a208c22f806500c616840cb42e785ce0194031801702ca008422f8141195d0b9e002883900ca018c4088dbb01ba1d44172833f01a605940f3806500c632bc0d9806900ce12843ec87df0c624d042d681711a260b9c67d47d980ca018c452948f066e05c46f947518ffa0194033891308c916b60328df3066e21aa2d0c1e1287500160338065000a244c9fb92af16f90aee5008e64800b03745188005067e0aec2d685a10fb20cdc3a847d98006019c43990e90fb916b615d8005146215bc2d6800310ee1f647b3879f0d0e2dec30247d980d2019c2eb85dd0bb621cc72b88748b5b00143a842bb800a210a06fc7e30f55001606e8a310b5a034c16785a500ce019419f87eb057628c42d285ad01ba0cfc3f580df0bf6034c167800510961f642ee8cad1d59001651885a50b5a037419f87eb01be17ec06982cf07420cdc00247eb80ce213446588c70fd60cdc87442bb90a21fbc15f9184800b01a403380631d423b1475f8d131cf20afc15d82c10009) (ReplayFast.packedGroup 6 0x196c2cb82e103da4d04089951c8b2f15bc09d858f1452370ca4e8b7b0036460c32d831b02aa05949e78235020e14ac23785ff07420cec41181ed2a3a065c90a8db5141237cc73c8ea10296090c35f912b28ae1cfc2cb4a09827629b42bf89e5141129b65368ba29b8728a42c7813b1b8619d44fe4dc3871e52742b7882301c617b46e0d2770ace148ca188cf89b7315cc4a14c01a0da3002516d49d218a28b431991331149283621084fd14192ee693183be944f414c5814a1585c252d2504ca09094a2852506cf41218927f6506865b144e27f2514cdb9177127f651489fc9b7f08145224dbd970212945b94db9a51e26ec2c58a52973f2e7c09d89e50b162d725cfc9fb0b162e7a3f9d33b0fe5302632a8c089b0b36141414975840a25d26d9cb7d216d33ce31d866a8b1f33cc2c74da5866e4392679c65b278233ca6cfca3d0ac931be8a78c6e9a13014c02a81c2997f21a40e14cb980662294378480b901632fa50bc56f197215040988a1699bf04b46524cbd85b243e20bfd06b24c632f209dc13b19be05fc4054cdf827605fc65f4cdb82ae45fc8534cbf93b615e44ef4c7b81c20e7a637cd09046530a606a80e10875304e60985911823337c6d2417fa5ca05fa09dc675027528b600d8c6f142f15bc9d8949d0a7218cc3168cda935f146488f4935a29e47ba474d49d0ade15f64528538827715f40bf949d0ade04ec4d788e9218a4ec4319862d197e11aa474c93502764b5450b88e9140d285e09d817f0afa1094a4e865902ae28b450b88e917734c444dd4a2d8ade415250bcb7b005e2f0c22b934e941331ec2bf8a2c935f31bc0bf413b91d215f40bf865b142e282486286330c5a26bc09d846a935f15bc9d489ae9413285c49ac8e911c724d42bf8bb9141212cc4714bb9894a4c4a50bc17f177223a42be8a0708423042503ca17140e12645044a17894a124c61e857f142d30460bf857d084a31bc2b7949d2752055c32c853920aa18cc28d8f4107be30445bd8c2902263ff2608c6592a064b646084d0985460a0a614d49d182201fc6eb81491b3e208c41982849823055c853904f03212826608857f1411281e601857f140d2856614857f142926a60968d08934712944d489a28277044409d805518dd36be99b92c48afb23a432d857c9b0b494c1424bb98ade4ec4a4e85390c6614745dc4c6f8ade1502043c0870a8131762718c7a92db146ca55457da78225fc2ca857d12d93066216841d01c526ce06b81ec91d34a3c0bfcc970cea05fa473c2d918dd05fe0bf88e702fe23a44fe8c5d0afe26cc24c8c46936726cc0bf88e918ba15fc32d8f6b183131bea8c8cca936705fc4748c5d0afe26ca62ec8e913b128664fe8499143123a60bf85730b16276a473c8e70ae6162c51484b311d1239e47384b313f9286e51484991435289e2528a27183128362b9858b145212945064c3ba29e451c1414a278afe282a4fec9fd144d239e473857f12b92f3ea6e94a6943328642bf8c46969730ec62e4a1b8cb615cc50d49fd8afe31ba3d7cb4b0f5e2d2c5e789fc8b8b064c0cb804d0b8933d631984d6999f113431c417fa93a325c6678cf51b5e05fc6c285eb086636546d8d2d512f936166d88657293a15bc11785210ac905fe64b8611199e325c6d78cf50cae52742b78d45045e1594a958d850c660c540bf84689b5f325c3088c97199e33d432d9003064636bc1178db1a93a35126d7c6570ade1594a9586330622057408884689b4f1ff445b4ca9995211b26c2c65729e135162108d4499eb325c6678cf51b0a19d46074d9f861a061418a4c0f9b3e36942c58c019802303a6d2ca07093228226cfd06d09261294a6b4d85a93a15bc1c781571a224f541168ba11a7701f41df4cf5999e325c2108ccf19ea08bc6c28c9699eb34ec67a84ff0ade325c667949d071e159c2f68d449b3301441444d958672038a69dcd3b19ea196c3e64d91861a0c4419c904c9a77325c667838f1a7649c49324d8f87c62f260598bc89a7734ec64b8ccf045e3616a4e8d458866038a69dcccf071e15bc93893d49a1f11942278b7d08d9148629185209a0718cc46e84668a4318cc2908bb89a03113c23247ef85b21fba67cc28329ee0a1267bc63308f2158a679c97f0b2a2592667ccf5199e12bc6794cf58cea325a679c9cd0b162b7a678c4ad0952240a676c63308fa4f5266dcb1508d52efe25a8bbe9817302c48384a115f5302e24984ad121124f66058493094224f2669c5eb071a159a667cadd0b122caa661c40729c5330631b909f109932fe0988b1497a705645e94cbd89e249ea656d50b06291fbe3f7832e995304e44284ca7845a4f52652c1a521fd32760988002992f196c8774b6d9ede4e6a5b4c455147129ce272901914e52d9e7dc8a618f1e1a1c90c47d795be2ba43eb8a6115792d963c38f0d034e47f42709381214929869c58ae51f721e1c7868f670bae0cdc32087e121ca29845234b6382ce3e22530cae1128f1ef422e47d796c61f5c5b48abd16da18ec5308b65128e44b25b2c5d70bba176c5b287bd16cd3236278953897772ce427284ed17751216245848507264362644c0b5037d3206a1893ae98ff175ca32474f8bb61d3a639c5ef0be2038a3f5c7eb20f131a61428f4b29ed2f3e2bf8bce98cf1d243ad9076988703540f64ba789422e9a617c0b517b5))) (q (q (ReplayFast.packedGroup 6 0x400c3e4800111ee400c3ab837b0c8219743c38f0d0f86203e57c934915e91f0e320865d0f0e3c343c4874b28f21f0c9a48b3a86f70dec57547c993062604320865d0f121d2ca3c898a8f87190432e87890e9651e459f47578cea09d21b7ca610cb909d613a897104ea23dc16a82051ed6292c2528a6a84eb09d447b864105aa00044c089890cba1f2425784a50f1e25fc4c1875706de262c85b8231025e26345bd896526f226421b7c6410cba1e2410d874b0f86144c54f917121be0dbc1b28a8a8f03400c4c142758c820b5447b8f6b000219743c4821b0e66196c8f18b65101e28641188a270a2a09d42528ac7163a11141e1931f0f024a842e1427595fa0f0c13a8b0a96cb2bac2528af0901f190432e87890e960dec252947916550dee320865d0f12086c4078b011582144c54f8f1900920d945b2837b15f92d965b28b0a9517261c1bdc3c306f6247250cd15917862dec33b492b96f64f0202bc07d00ad2476847938921160a6499348f991f212a424e8afa91f32b642498ad691ef0b5447c88f70c82000432e87871e1a24ac2498675123a2c5a47cd2d508da119486f863711f123de47e92d511ed1f8e32080010cba1e1c7868dd10fc62e7a495c8fd0cea2c1c48ed3492a6923f650c8afb09322bfa47cc44f11f1163e09a858e91f325f44b888ef826a4edc4778b7c91ef262424c898491df0b7c132881b9c4a0cca16ac45d10360b5447f481b895a206c16a8aa890370b54801881a91a72ac49dd8aba9037128455542d585aa2474469891d10360b5432080010cba1e1c786892b11de23c447e8f670bae177c6e688f891df0b5448e88f726be23ba495c81b05aa2a2a48ec4ad10360b54525481b90360b54476481ba0060b5440ac4a11499119e1b68750863b24ac24e891c85ab0c7416a88d4863b0b54256898309420b54801898485ab1904000865b063a19743c38f0d05aa119c605890719e2246419b91fd1ece439427085d70bbe245448886550b463aea314c907094a2432233c641000219743c38f0d0cb61ec4233890f193a24546d2891888cf000432e878904361ccc2898f19041611b4801846521be26b4a0e8909089e242c1f1890522d60f0c2398df685ab000416a82d7095a190432e87871e1a2c2c19b90e50cea2c1a16bc4b3095a2bfa16ac4a105aa400c40d846d08ca04e4319947d10ed0b566f484b50942196c18e86750fae108c8018641000219743c4873308ce2c4457688151032144c6f38a9f1e3218a416b82d500920d9423290df0cfe113c58686c707c60f0c78a819d1bed37a680188309bcf19743c4851325ce1e026f1c425278128e69208a389bc316b402c87dc8463167c1184ddf9e8e4b126eec1390262229264ed3c10b5237245bd93cf042632726edc2411c6937661208ea09ba328b47b38b509b7f082c4d647e38b8e1f8c3d54c9b81ce326a67bcdbf12e117ae1de85ea8e7f009c39f496d8a2e25b23ebc65b0fad1ebe32a8cf68aeb1ebc2ba464d8c7e19326e2c6431b8937362cf93329b9316a42a04c098b3e3022011c5230045371e081905c978700bc5e14201811e080217fc2ff1715092e02d8f9c807700ec12544df8782137a465c0951195326e0218c9a8d8b07443624dc58b0e4952277c1cb09dd370e0bb8ff29b8303c4a594d0381264a7a356c1770d59334e98294028e8319443a04c358b524ea2463d305118d21d69828874935b1f749c693ea91b7236c0ed89ac9793007c5e44c1d87264f12464cfb90e9e1e3a405c3371d85163e0f088c8800300044058c1d2306163a5cec839065927e64fc858b173930760008c96981f08145644ba38bb641d25cfc45d26922d1a464d51d21fa06f2461c8c9211e230a5a5c1a5277d28b6906845c85a309fc168446782be50742288466942330742c58a109293114c2789278927324e460384ad129128a625289d094372abc2528aa89433129491f4759962e128448a4597966210ce2528b0684630e3c9e7851726563022115c1990222065a000c58f0b2e08c40008a2d0cea08aa118cb4b12f908ae8018a1b143100062c78a290b2e04eca4e856f0002340c8c1861d0c2209241189431045633e2124d38f0ac9000630e813b0eb228a419d858f23062e7c32d831b084a10cc2a183a10ade00041244a0d80aa11b2000d2531d4217fc6c294ef2862013c25c8000849304ec3ac8a290676163c8c18b9f0cb60c6c75084250866150c2ff83a11cc609247508d85051250c46eb8001800239e23acc58f084210cc21785971452460c5a5861d141a1d6410c94ef258e3d62506c61d293a28341414b4b9452163c30e8433084a52746c28a0d84c235122cbc597084a163a504cc351695281e19b89c8934702ac07148e380aa06ea118d431046217b60fb82828b2f28a42f6858f0b2e52745bd802f178610bc94788e3140e055450645ed8b1e10bc4fe861d0b1e10cc210949d1452268c2f680e28003000468949a3885e04ec2b78c0f071e37023acc01d1d2633e49ff84ce8bd70ee40a485668b2f165c219858e8b2f28a42c78597293a17ac33a88e313fa281c5bd90c507164a622f5c13b0b2e03842b7858f067e17ac1c68cd30eb250c4196897c8e7f00bc00d887504c2038a2cbc6750b2e268c4c146bfa58a136a2cbc58f1b8619d42cb918311c5165e2c78a29293a370c5bd81550276) (ReplayFast.packedGroup 6 0x4a4c4ca85d7132218ec9fc4e57a52a537a72ad0df1639393e252898299e32cd42528b0a91e733c44794c998aee3262717c52729fd257ea41895e9c270094a3d4d8f8a4638ba691c5a31a451936237864c990714946414cbf9fea32fa177c01f1b1d05461d294f280cf026403340dda302037206fc2ef02a2037a01dc3b30075381e0e28e5c919703dc4654da588963bea65ad4811b4a006c00f90c7177e18d40d690b0977f53548b783dc96e719045b948fb8bba180a29ac36d0a6919261ec92c4862b4b544b84153a3ee196c0a986771b920c52218c15929f90c5632d815323222efa0a9c67502a60c545df8df719690c5652283151c0e53142188e14862b400c0a9d4c51c2a196c18a81530c9214fc28e83231ca919265df831502a6398c32d86751c2a45e429f8c6f06461924a684153977e0c547318675298a38548aa8e5718de054a18aca45298a398c70a8e070cb6526c18a88fb0cb20c8c63b86498672107a18ac3150863192432e82d91c9e297218ad49b02ae13d447384311b29054e29f851d0c5a18d402b88a502a60c5202bc0af0266015a637ce1318dd395e0f08e650a7e22940998e569ccb0b640d1812d02a63c4c0914e638cb619d42e04e57837a070c0d180af1149393e3c38f0d0f12086c52b90f914a932f630183eb112b175c44a4bbf932a3854a628e07197925364a684a1093a24a24a6cbbf129932f665e8fb8862b393c18a4e5598de5344727d3a11f820a0a65ec7890f0e086c786898f132a25f465e898c9c8f038419e4ddd845a0c52235c6331bba11aa722c633277938c600d813917b538be16d95129c53055c0c94ba784522aaa18ec31d096a2e9a23dc65908f642fa65ac53f1bba32d2587cb0f095e4c22051c0a322c13856a628230961f4c2c5874e13a29e08a45fe4e0d8aa62fe48564ccd98e63332705c2a5059d381e2b79097000138169e58e629c071794340945928622fe42b34e018c1a1f3a6ffc8a508b537c66f886389bef026404a80d101b24f6a015c029005614a26f8c2090ff937be61492589bdb43648e385d29bd73c2c94184868fd7147c3f54de7879a038a608d4271821319e6339170982352dc2e942d180a60b425e8d4310c952a2e31a8bd094572a2c2db4a1d8b3e2a2a509cc11145628742478a1298f322948624c4f8ade41540004c27989e309c2478c789ba30db489a4dbf8ba2174c29283dc9b4b52040288d2e9a9f28042e84a7f80660f6c53f4ccd94c2026403494db00652e6e8b38ccc882f105ca824b5b96b62e6a691c5e50a3e4c92666c069199d32de2eb91a092c3147c2e88f1b0ac924e649c89608b93149c2e44c9da47a0fd22e4c0690b9202645304c8589e20372618c4f1090530ae22a92a2978b30c49268c2a973318bc316835e96b3035406b85fa8b9317cc03485c901b232124adcb5917310bae323866b05d61e724aac95b12aa2f12618cc31246230b21c2c355070a54125cbcb97066e2d5a631cfc318c5277632189dc991b524445f4c858a4a29847a685fa99070f442ea4c6d881e174a493d38509b1138e4938c8518da138c62d4489a0d21222640c3d1205d2cbe8208b6892bf146459747cf8f9e33344af4b698a3e49045b4803291d743648e390ac91cb316447584af11c9316625a84b11455305e2f2945919021a025e6c5e50fbd2eee7368e87047a348a5cfcf49227642b25c3c5db087d2d965b285470a923b525b2ce7d0a8a3a1259cce45280253ea55ac6810fa616ca555d4cf0ba12a2e7a48553215929ae5308f29299e14947a64a618ba2174c04d8068945b039c0768d4e94370ec41d58ec6827b00bc00f813c84e709e41394a1997762ce4a9e8bcc92bf1f3c65b47f38c6618bc3f949599e023a7c2dd8efc928703fc04448d391a6310464184ed12b1234e60b8c5912b12176081843a8bef0a9c2fb47e39daa3a142a48ede8f874d1c18847b38cb2055c646458f90ba12843d942d5989a12844af4275896a12744a1423184ea2ad413a8a4304ea25ec3e182d504ea08c42118a18846309d42c787e305aa234c1188a19954a23de2548aa891a709d446987c30fc600045c3865d0f12086c47b8ab7154e2acc9a18aac91ef41ac9b583c125862b3a469c6750f851f8e16a82751556124c554458f800209d416a858f156225ec5218a190c762aea2c7cab111a62aa41b68aa685ab0b5413a87c312f6196c7b5858e8f8709d44bd827514360b547b58275155612645574625812a457a1bdc74b0e4a14bc312846286df069ca08427584ea1172001ccb528fe084c001427584ea28b41b7427586f609d447b8a61200628b43e147478e8e2b023e1c641000219743c38f0d0fc6460c3e1929126924a6a530ca6106f728b400086410cba1e1c786837a94c309d451680010c82197450c87871e1a2cec9a48b3e945b196c47b82751bc61e0433a84a51311286632e878904361d2c407c5131b7e45c23abc67519ed09d613a875706df19040008a5d06de29623e4c5150bbe153213ac641000219743c38f0d0eae09d41bdc9912692265213ac2d511ee09d43ab8f6b06f61f2432080010cba1e1c7868a1926d6203c32080010cba1e1c7868789043629847b39349145a08c49484a6196a22ca41e1919709522d1c1188ae894332b4c9a48ace8f931904000865d0f0e3c343e1cb0726922c2a1bdc00111ee)) (q (ReplayFast.packedGroup 6 0x382e80e8e0a9c07113431985a51df22fe483c4ddd90d225c26d3c6370c5e3772463c213118d342e13490469983084c1088032979748b4940424d9796330412682451ce93306685824319f928de07a92528477431428d8519250101060f88041047648822a3c6010a8e090c51b4c4d83b629425e6c5870bb63baa544c2cb10720a1a1e8c46d07a208c432d8465089e112c09a813906462db411688510cea454a3f5d15d1dc50f4628f8a890cae0f4416c8ccf0fd610942e647eb87a2147c5448675257e4b3a1e8ca8928b24b2c1e886570a3e52443f58cc1199e17323f5c4650cae147ca4885e5089a112c6268bcc87a3147ca4885e528b21a0483f83d11b4e313478d8e030b461faa701d09f116d313628f8e171899369ea2c83d10a3e179483f94911f3a008c626c8e51b4d1fae317844b0fd52a2628f85e528b21a04a1880eb21be2fe49c7856c8b9b168c2e686571c0528265448a09189935b62d49054804339e46898ebf1ada00847624ce7a0ca1f3a1d9c67127810eb61d68349068639221d6ce3b068a3aba1d2c3ad074a0ecc6735057a16218d4a6a4575842215d45be8002a0a70db42c39506a07b164c304447f88fe11e47a54fdd8a3e174413c8216912b1e243c387331e1a22525d3c553227524d68a78ba71269392e33a843699cb120487e4cc7864e443a364cd030d9246f2631c6b70e1211dc1ff91c502d12a265048c6293f72d640f749e593ca27ea4dfca89137d0eb672583ad19c932c60708fdc82d732c40bb816b198d40ce90181c2a01b50c477b8280a01746ec1ee5007854a0cb27fdcda324fd3fde331854095130afc5444ff580b6018468b4ff3880610047684fef881617ea5b6c62f16d93fb673e83ff1d013f8e09d8f0e9fc342847e082849f9702dc21a4fc3a8fe3ef67d084649c8b18b47224fb184ca363a617c02f016a521c6174fab88d614e27d4d14f268e0cb2218c6330a3610c27d1d3cf289200ca218c659109a10c40194b6b82b23e345b582328b83084c2e04fa18c6648743fe4f8d8cb23e327cfd35d146130fe16e8c3e94d7146455547afa75629aa20bc3db082e0372178c56f145e1ebc1784e77834e0ccc73b8ffa9f3b195c3408f1b23c93e6ea6c92689f331f742d682a124b12f3e64e84348617194c5e7830a9f2f15c487385dd26cd3e3616e93dc97ff2ffc8e54f89a3760f8a1afc51f07260f441af4b6d8c6618dc5b64f6f86d62baa7adc3d127d532a66808ca89e8f3d241fa4f439666481c5844f29889a249a78acc730ac938c60ab86a7174208b44894bcda8b23d245e64de798e61742659d24908b91e6653085d508221e6246ec657216e0e3c09c88dd0ad208b443b4c3f88ae52f247ac0ff0d491ebe0ab838f0d4e4a142298faf0f5d23c6132931891cb02bc71848cf9dea3a2a314c64b0baa17bc9ce457599060f4413e83f4885b2dac1c3943c883b18dc45f429b88ca549c23640eb8462393c314841d016a03acaa082c50c263ac431a909881d7393c20e80b50c5217fc32d852b067610942168abd0b12185c30e85ad232a1a94a18831b0aea12e46bb8ec31d063aac01a829b01d515d605a94ef0b59107631482310cb614ac212841d0ade305c2ba441d9c9e08c431484290cb610942168a45293630fc30e8611083a0c840448d1b1d56196c190852b042e39a412388e5148d10766598429085a107421288cf1bce23c41cc863311ea3aee2328bbc987f185c3144c178a3e305a47ac17125b649c2478c5cf0ba64ffc4348ef3016201a2467c51f0d021794a2c8efd27fe0f3443446298462393c2958629119e02d44458b790a1a43c40df8d09022601a4a0c8eba919f393c46792d511e9233e31488cf084623c2467c629084630fc295865b0b6e393c165831b042e3aac73481e11c8610ac21181650162141c0428edb1a36233c7d5944091eb18a4211900311e93c2643089ba9e0f099c3ee4f0183464d0277fc1a30665105e20b85ce8c53196c29590ef0c5137a61e880328c5318a46f482d696f31f742d6826324b118a672792d5046218a432e87890e96393c5bc80b50e8e34bcaa0820b0a62143ca0c4b799c9e4b5499746298c7619045bc41718c5218cc0b84efd81623bcc75c40dd944a0372730c51f1cc13bce0d1812d03790e161c4838492c31f7c1db89609dcf1ff40694ee39d0e2c5275dd1950b5a07e48404eb99966174413780329cc331cc6f340b1826602c2314c3d327210b5e16b86289bcf17442e793ff1bcd05c61e9907f1cc2069c0b84e87806243526dec20b066a45dc2984b819d0e21ba5bccb811b7a12648018b78919709a444b8d2f190602cc43a925b11953ace4b885d70bba1ef44c64eb184d23c5a743c26f10e924ce27089329cef0f0494e4e6da75a037a732c5d70f792256a2f88952331037e1e994d505ce18cc06f4e6384d21ef42f88f169cbb0db45074e4f815208c2717c2df1c5d33d61108b3693ef16444fb44f389e6054c4c544f3930213cc4c28cf50932262267ac493130619d44c880a9131e144c4ca85db0f02437c4c344f389e626248018e4e8f0313b49b744f392fa25c472e813b09e6263c4ca863b153e0db43c0446386da118a279c2d91a5e52048589095112e232c00d81ad22de13cc1ec8cf4916f147c45b4e5d930208c44b8897d112e09a465a82b713060db43dd898d0c96) (q (ReplayFast.packedGroup 6 0x41b41e245619cfe188c1db8e7d07f239ec04f813d010233ec01e805b01260e8404a8561037206dc7168e1901da52fc88d81c50d123a0434f84090516038a2b0c05102be3f6409ece7f0c460e840b3809f1ba604f41db83bd1cfa33ec23a856102f634cc6ab870f1c461af41f38ae31fca38642609238827b39fc73d862307423a0c09e8051009a01546ab8cfb1cb233bc2968d92827b374c311815f17e211bc23984751d0239f420483b91a2a04f48278196827b04f43e68f3d073d345667d8e7f1cf6057c0b38c9b1aae06e40db81970f9a3bc499f866497e3374c73f8e7b0c460e840b38bf1077239f4699870b0e1e1a5c35e8ae31c323cc40d981b71c5a355c02180e91a293cc60b3862307420ee473e8d330e1e1af45718e191cf63cc41f383e91bae355a798c62307423f942608e2497e3374c73f8e7b0c460e840af816719f600f42b08f1d0d121adc5718bf09e3b33ec0b3807724a212e46778fa51aad158673d803d0c460e840b38c9b1aae06e40db8e2d1c321584a5f40118e121adc1be80110295369624084fe9873388c6ab462382be478c311809f0ce23cc2311c65b013e3a0461c86710c4603ee07d8cfa8c4711bc7408e7b02ce027c01e83b10c4638b45e781b91fe1188e2818623297d30e632d8e7b1b4a38b43388c389b4b3d448dc8cfb1ba60ec42398ad8987339ec0b3809f0a0641fc73e8f491cfe0d441fd8f1d19f600f41d880ed00e6286434484c10dfa0f141f3901e97e3485470c494b88de11cc1cb84131d0125165718dd282bf027c0af8e7b128a39fc1a8894b203e30e47408e7d08be059c1d1847124be2b646d28e2c929739ec4a28e7f06a2057c22f8167013e0e844a581351c46355c02183e906e21bfc38387090d26494467d83b917e239f48168dd29297437c801894a9fd354c46e94db99cfa330e1dc8cfa96db11c473e494b82ce13ec4a08e80928b057c20290df12434e7423249138bfe16e4a4e8e7d013e038c500828b1d0a2d94200946c8ecf51bc25d44f9875605ea124cae31c3105ee7f4925082bf057c09a845f02ce027c6808e7b200645ec23290df0c5e18cc31b87670742106427c83b9076e4d4467d8249007a244c0bd8f55207238b47408c330a0652fc34787011c9e12fa489c1671ba6244c0cb8f3f23823a0470c847315c61b04397892089f3340473d815f2006437c3b384190742119409a845f02ce39f41a784f91ba6244c23a84fb1d02318c39489219c9e12ea27cc16702f638b492f84f91d011d9e8128e7d07462b642388cc282bf42ec71681671cf645ec23290df0c5e18cc31b844b022e2db40af8dd312421d9c67d804d077a0ee42be8e830cca39f42b48475128a36e44a5476787420f9c22f803d297e1a2434586b70da20dc4008876708e6330e27d8e809243059c8d28cc31cfa0ea449050bba00646e46e9816721be3cfc74084731211059e04f816502ce38b40f781670a1a38b2803c7911c593e6e1568e7082eb19c4572416782ca027c0bc8cfb02ea374c0b387851b4105d67cd81751b413f2604f80889f3705e467d809f01013e660868dd29eb7389470c4f07876239ea77dd2011b413a56a318e189c271e5470c409f81ca03fc07c8d57020638b473d8cfb006e0ec4a5f868b0d2e027a6f1c3291ce137861ca93289b97144c7cd4d7988a649e26b7c4e1185d31460d3858c985f04ec3cb4bab82e20812516c65318a125ae298820b1f3117de10882131bfd169e2b28569082a482a2b6c96b0bee33aa189c84d062504c609890f11912044c6178097016a0f9c29590ad0b4e2eac3ee9195042633044528cb1069a4ec4a439259298e26747bd8f3527d6444c2b68e132566448c11881651bc2246c1d085ab06362d146bc93f5145a372c3b78d6e9bc342b45d591950fba32c40988c89012e084c8788113298e169c4528cc127d602d4a43899d222615b49d884230ce616d25d5c5a7026243c46448113012e02d45d58cc1290e4fac8dd832b221d2eae2d682a1215a49622d3c62d0a7e04c48788c890226025c05a8cc1290e3dec09890f11912044c04b8cc12762197c85685a71f9219da2d3c631026243c46448113012e02d43ee91951982521c92c90071ef504c62d38bab036630bc08b941f0a1a146474a812d1b4613f4856813120aa3fec32f83b71df61f32617cf5b0a324874a418cc11e0e00ca5d5c5a7004a30bc28690ad0cee02d40e085a72906000c85685190ce61bd485d8de10232048408f95210c72194433081951755169e86a917b217e378c86b90e90b4e378286bd0bf22f63e8c86a90bf016a435a6f1d0d51bc645ec85f8de121d302d466090d7a59a54a285fd0d503c24ec49f584050c2e42fc33b4d799a3a1dbc6bc50d58a1a4d8285fc5ab24fd42ee6608de0a15b19c46f14c81804a3202855d3ab1b0942767d792db0ba5422e13082849f5742541348635155529fe0d48a7e8b534f042d48faaa10b120c245845702b541fe23883a31ed21c3c38084bca0fb134ca0750778812038a091c6330c6a048a24ac495091e24324dec63d137a47d2828c09120a141b626084faa0d3342410a505d80023c3a823c64f25d53f26130841a9f3b175c7f14c818a32487406f826921325354640887510863f248588e631e1622da78dce8707b917de65885f69dd73a1c5df4ee38002487a73ac00126b1) (ReplayFast.packedGroup 6 0x59c0358043032e1a3c3678b051ffe355a09ec0c3027a142c740413d819e3864061850102ce027c23994170d821af4397868f096e117c086878d19f50436040816724a252946ab40cf80ba0434740847303aa04f404091c121be04fc0c38cfb0982005c73e809f080e133c0a1828b018614040b3805100aa355c72c808d24a2039c34480cf0dba100c8848f9b1d0904f60868e8108e6051c00b8e7d1cf60204061850102ce027c716813d19f6065c021868f0e0212dc22f813e821b051c00b8e7d0102027c8378465027e04340cb813d809a508a086c5090185010e01e94be802f39ec04080c30a02059c1d1804308be119408b80171ba611d4a1f87290e121adc6318d3315c63a047098e7e802f030c0218465022e437c801845f1cf60e8c040850102ce027c8dc92831c5a38640ae817d19f600f407680730d161a3c36886cf002e2c141f38c38808702040218d57021a34546e9410d821a030c73d83a308ea04f42118ad8827b051c1bc80c30a0e122a021c10d1cf60e8c1bc8081018614040b384230086374c23a8ad9091613c42848e251c5a04f470c4043821a027402183f4821b39ec0408167013e388c6ab810d1cfe05446e98dd5193633ea0a8c10d1cfe0fe404f80811c46355c73d83e90746059c23a903f1fca1c3c26086bd15c63d6a086c09f0102388c6ab8379018614040b380431ba611d40868fed0a1238b474a813da8522c12021ce7b074602040b38dd519f6494434487091ed23a044518042821b020473d83a3018614040b38475207e1c3c35e870115c612f470c84f302263a2a050ce83080e155a040ce7b0142355c0dc8e2d036e38640e280c30a02059c0408cfb007a03b40ee86cd0d1a0ec403940818142355c0db8e1900a2030c04f8081080e0ee4041817d1ba634b4086850107e639fc2838e81098611cc1fd86c4810339ec0508d57036e386402880c3013e39f41d1808107e6108c73f80830a0e05f474084db091611c437540819cf60d3c03080a11aae06e471681b71c32071404780510186027c05d813d04fe45042838e591ce23a0402481f31ed21c2c33e80811f3104f628081671ce603c40ee86cd0e1a3da40a840a19cf6028407380e9200e33ea050c09f0142374c0ce813d0087386402180c30a02059c1d8815f193649441f38e7f0d1e10143678b051c5a14247c891b90cb234149df81b397f2120a0cec0a11ba6030c04f81b31c5a020467d911b02a3141c740413d810233ea050c043018614040b3813d08de11d42398e7d1d0205440d98e2d29d21b2c34b80a107ce0fa48db8e7e82a33864021815101421a54361819c82a3059c1f48e7f263a3d2467d83a10edd04f6061804302ce0544387869b027a028473e83e707d239fc5fc84c1049238640e68f8a8493101c061809f236e06cc7408e2d0cea446c661843882a3030c28081670d7a1b3c57194e91c3206cc716413d869e0e8c021850102ce3da41be8e81019a142481a8e2c8187059c04f8623074239ec09e815107ce0fcc6ab804302be33ec1dc80811cfa374c23a80c301421a6434a86bb18c62b8c7408d251c31030e311816707420bc40a883e7027a0fcc6ab8e7b0086057c67d83b91cfa027c0408dd308ea030c07491d11c5a1c3c0d986bd0491057e92880e720b1054609e84050c460e840b3809f087605446ab815f077a1dbc67d415f827a101404f843b02a2355c178862302be158471681b30f22101404f843b0ce2187470c83a102ce33ec1df84b924a22fe4509868908de051424086b71289158673d8623027a0bc4202809f087605442cc8e7d02ce0efc33880811ba611d42b0848b1a4a443470c456182be15822ccc1d9077233ec88d8e81236e06fa2b0c8fd1e8505462ff82f11cf6188c0dc81b71c5a185c30e8e19038a3a0c3088e73011e3a1407882930db205446dc42f1827a027c17883f31c450bc609e8e7b0c460e8404f8d570ac233ec1de83b91d0639f43c281871c5a03a41788e590a5a16642128dc90ce213cc4db45999cb214b41a78d570086101404f843b07ce0dcc381869901410bc62b08cfb013e057c3c28623077239f40408dd308ea0ef4741804d027a026c2cc82f112d2304c3428c570b0e15ec6259183184d1a1664a86650c5a14e44d585770af626d2178d4151a2214e41788a2f1d6a1fcc51c45998ac233ec31183bd077239f404f815f0102374c23a8e83027a10141d08913084a543c94045619aae04f4202809f0ac2166430b843a8b33188c1d081670b31186e2ff861b0c1a39cc74282930d0915863118d57027a101473d8bf11de2158431183a102ce04f4202809f1b4a109411d8ef49de3044c70c86230742059c92886890d6e04446e98ae308de00bc741870900d604f42028e7b097233bc7788425047618541ef8e851fba2b34a138e7c9de3188c1d08167027a101404f8da58b3210ea5f8c06b02be2fc47458cee97e304f42028e7b0c46057c74585619d060e846ab8167013e396429685610b330f9c8ab4561887613cc2ff8598827b2fc46ab815f027a34542b0809f027a020431183bf080e2fc46ab8cfb1cf606e4716911b1b4a3a0268ac11129492fc604f813d0102188c67d8e7b1cfe0e840b383e922ad158604f813d010233ec73d8e7f06a2188c1d08167076e39f41fc85611aae49441f4817b0d1211bc23886fd1d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x452066c5b903a6103c70c809b002e027c0de8a3f0a16098c738904b1cf2201c2e88a611b7e249ca7a833a8187030c36386af1cf6005c6d080711c32042c0b390148187030c26080171b4201c470c810b033d030e01f8d57013e28fc4a985b9002e368473d8461008e01c470c810b02ce0a2c1368e7102521aac36e825a80e3033400b90c7013e00fc6ab80c31d020fcc20283c11b4227fc0738dd724a633ec0388e7b09e603bc23089a71ce619cc338914481cf033404f803f1aae030c74083f3080a026c1e081b5144a38b407383df021a33ec0768070821b012c07980330222385a073c503002e36840b3834d06aa39ec73e8461074611c439540cd813e00fc6ab80c31d020fcc20280171b42059c42d8bf907ba06d473d8e7d069a38b423083a324bd030e1f984d320fa254c017801f0a4a3dec05d90990a0e3eba01fc0171b42027401f80c31c5a03a40a18e81019a386473d846116be374c5b185011a4903360618e2d022a1abc08b40c3802e36840618cfb01ce03340868e18819b030c67d8167019a39f41d592510d1e1c0434586d10d121c241e0815f1d02005c6d084d31e7e39ec2378461069e47441c084bb285e10042b989bc819b0f04061815f1d0233ec00b80cd1c32134c2848f55032a371a066c0e7002e04346d040c3802e36840b3809f01860d5473d846107723c7c790814702a211bc6e980cd1c32349c80b8ae2819b2fcc28f809b10e203346f3826d1ef5047e1aa840d1e923d4c06687952a7206b2066c355081a3d4c86c8f49013600b400d8121023e121c5b48fd6818739ec73e819d03aa374c23a80171b4204240b383a302fa030c74080cd23a23ccc74184010c1a3a120eac0171b42059c04f81810106006c0ae8e7b216e52820cece7d002e36840b383a1077a39ec7418461019a374c0c0819d1d0211c47b4870b0e1e3e1c3808d270976386409d93a6833b06046e340cd9cfa0d3c00b8da108c2018401f808d02ce027c084847502fa3a0406191d1070203345b293a320422f5435c86c11ce21b4439781f3285e3ecc25d417d9fd63d3c7b4415183023f220a1c3c102be005c6d0803f02ce027c07481cb0a0640dc0ee83e70d9a39ec3868f691cfa0ee40a14147802e368404f81431cf611841f38355081a3d4c86c8f4902ce114c0a38e812a72054421e85010a1a1e9c716415f99f6039c03841519d02005c6d08e7b08c242dc2148671251e22c44aa90a701d62ed460a83b10a0633ec0c08e2c828f130400b8da102ce12042698dd31c3207345914143881a0d82050c0171b42027c1f9922717f2431c05083b7077239ec741905519f611840778e7305a2396411f852d141502861f9840d1c9651aa038ce7f002e368467d803902ce027c2028071014210dc1d080730d121a3c38486b70e2a1c047f58dd3080a027c21b83a10876005c6d08e7b047611847b48e7d24c62fe489290c71d0616e42ff809b02ce027c826828b0bd23a1420185e10a86509c23789fd0975028600b8da10072059c0504071802e368467d803902ce01c4050c3e707e6355c73d83b102bd01c6280840509c2026c00b8da119f600e40b3809f028601c4344868f0e121adc3808feb1ba639ec1d884611ed212dc25f8e7d08de498c5fc83552982509c741851f027643f463980a0828733ec28080171b4200e40b38e7b08da0ec423080730d121a3c38487011ed212dc25f8e7d08de498c1aa9025298210bc74190550b22284209fc0171b42042401f816727d21ae47c38126822f005c6d0810b02ce405473d4115802e3684363900882230a9c1598e73068e39e2086cdc31cf503ee08581671cf6033e7b480c3a6a64052050d3bf09b20e7ca60862f0ac9020692984f2802f005c73e8e7b0102101c06180a1200611943178637089e52c4a7194c119f60e8401e8f1c814302846e981111cf602046ea8cfb07620432061c0171cfa101c0508dd31cf60204061850102ce1a3c38080cf01f60e5c23790031baa33ec1d884bd022a3a0c09d8e4e822b39ec04080a11ba6030c00b8e7d072e400c6ea8cfb07620e64088854f1d1619d409f81570a7e1f5a07dc0171cfa02041ab84652a1d033e34586d1002e39f473d80810186027c1d083b9084610bc1db8cfb1c463a0c339803d1aae033c1a68355071239fc1f486e706e5033e00b8e7d076e3a0ca4e80c30ce6108c1dc80a11ba6044473d8081019e18dc3188635162a3964677853d09e614b451940cf802e39f41dc8cfb013e020406184231c46355c073949d00b61a3c367868d0d12101c0508dd30a02059c2868e2d160a386494190710dd20a2c07d8e81019e41ec26a8e7e81f71204672905f0cae3642067c0a11ba6030c374828b010241c4941809f002e39f41db850d1c5a0ee467d84231c46355c073808d00b63a0426b81cb17721a8c136840325660cb43c98e848143005c73e8e7b0102030c2808167013e033c0178115022e044c70c80a101f633ec01e813d1e3a1a2434786b70d9e2b8ca0b894b1d02108c2848e231c5a2c146ab413d880e0edc2ab40fb8186033c08b802f028e005c73e840707723c7c7a98507090d028608b8115005e005c73e8e7b07420ebc05040cf9cf6027c06783a1076203ea067c147002e39f404080cf1c3204f40a88cfb009a050c80184650c5e18dca5841519c5a39ec04080c30a02) (ReplayFast.packedGroup 6 0x5c6d0816719f600e47f4918f002234ca007c0171b42374c084803f1cfe39f41fc80091c5a059c1f38e7b07d2355c0078cfb231e01c47408509009611bc902404b808e40fc008c70f0e261af434985a12745003e00b8da1021200fc73f83f9001238b40b3804b0f6e38640e683a308ea405400886aa801339ec01f8e7f06a2005c6d08461001202fc70c80cb01260fec0e5800f008633ec02d80cd0106130494181b108da033c1d78e8303b238240e140cf8012140c01f8167013e2b6448f925f175a4d6c73e8673176a08c433a895f0fad032e01f8e7f012639ec00483fb0396003c0218cfb002e3684230835102ce0e841dc925f1cf9020e01f8e7f012639ec00483fb0396003c0218cfb002e3684230850302ce032c39480cf0742020c25b40cf81961ca400b8da1007e39fc0048e7b017e386404983fb0396003c0218cfb08c2140c1a88167013e016c06684ef096e1cf41d187171cfa0f14060c40707ce0302066c4e1007e11bc23890fd1cfa101c812839d06ae441c26b8c60819700fc73f80931cf600241fd81cb001e010c67d8351013e1c2437e873b1ed20f142778e7d07ce020c20380c19a5a407a05fc10b0986539c6868ca081070ee45b6400f801e0a2c0048b6d013e101ca4e80e2801f03040078cfb010633ec73d81d9002e36840b3819908c20ec4236891e8107005c6d08e7b008e00240b383a100e61a3c38085032221003e01f8e7f1cf60d4400480171b42059c00783a1077219ec73e400f8106374c05f8e73051639ec00484e1007e005c6d080cb0216386404b800f0ed606c473e907307462b62065c0831ba602fc7398f2d1cb2032c0608e7b0012072c01f8e7f02ce0334738829903e63a14681820f0d9e14040ee40cd8106374c05f8e73051639ec00480171b42059c04c876b019e39f205fc09f05220a341498e791ce23a1404c9038810739ec00b8da100124fa40418cfb027e355c8da80171b42042401f8e7f07f6059c1d083b900e239f2041c6bd0d1e030414580171b4239ec0b381730d223a0c15c8f8f1ce5003e04b809f0516038c2058e85053e0a646f18e78801339ec0ec8e81007e39fc00483f91cfa0ff4742800f002e36840418cfb007252fc34586d107ee027c230835106e20fa46ab80950222038a041c1d91d0200fc73f800907f239f41fe8e85001e005c6d083b91cf6118402d8481206240945d38f3d005e472c7418bb50276058a02dc0171b4211840ec803f1cfe059c6e98193021247340798d56801f005c04f83a11e0e33ec73d83af1d062e9c6bf8481003e064c04140099cf60024742800f1e0e33ec1d08e8107460ebc73e8e8301ce2e9c6ab846f090204fc6e9400f80123a1405f8e7903923a0401f8e7f0126005c6d0809f00b633ec01c80ed01f6003a02dc0091d0a02fc73c8e81013e0334074805b01f72f5414b40e99d02018473e805d1ba6120400b8da10772409473d91cb08c221b2066c0e901e2355c73980951339016e05f8e79039200fc73f80930d421a5c02d8d570d461c0c1a38e731c123a0c0668e7a80b7005c77d4009801239ea007c05b1f0652fa004c0bf1cf20a7c0e4803f1cfe024c00b8da102ce11840218cfb001e00240308e7d01e6355c073846d077221b2079c3e91975003e01f8e7f012602fc73c81c9053e010c67d80171b42003c0738d5701d20fa466b86a081cf0e848da400f807e39fc04980bf1cf2072414f804319f6005c6d08461001e03a40788d571ce6382474180cd0dfe1c245668e7d07723cb472c854108da2eba066c03f1cfe0d4400b8da108c2011ca1783710a5a0f9c1688e58801f00fc73f809303920a7c0218cfb06a2005c6d08461008e059c35186a10d5e1c0c36f837107ce0fa46ab804b068e4054739800f22824e7c738404380b60ec40768f83008502fe74081d9007e39fc00b8da1013e10244198e711cf6011c2308351017e33ec0cc805b076203b402186890d161a3437e86d106e20fa46ab8095100e3a1482883c9038a071c2608e191ba606c408c8d95200902fe00b8da11cf61184740803f1cfe059c04f80bf1d0a383c4038d57012e0fa465d80c38216386205fc0171b4239ec0238e81013e10244198e7103b200fc73f8299017e200404b80951c3206ec6ab87a507d21b4a05fc03f1cfe39c42dd8e7b013e39cc05f83bd1e6a396488186e50e3644741f38360817f39cc7388299007e39fc2dd85d7002e368473d84611d060ebc30080bf1cfa0ee42368bb2817f2b342a28710817746d46ab40a189820f92038c16908ee1b04389903e807f39ec05d8355081a01c470c80a11d02074400b8da1021600fc6ab8167202a1aac36181a109820fcc1ee40bb81423a0473e80171b4201c407d8e18817311c400b8da102ce13cc73d84610ece3da2050c03f1aae0fcc20780171b4201c470c810b007e355c0b3809f1cf6028405d80f3003e33ec80a8dc307ba1aac05f84c12051028600b8da11cf6011c0388e190216023c01f8d5702ce027c05c801f0096014c99b8cfb1cb216e402d83b1147e0a2c1318e7103e60974370868d0cfe01cc1a780a11cf902e673d81d30186103c00b8da100e23864085803f1aae059c04f80b9202a1aac36180e71c5a03341f08bc3282213040d080bf039a073c3568dd31cf233ec183900081cf005c6d080711c32042c0b390150d5e)) (q (ReplayFast.packedGroup 6 0x5400b83a11dde451c06c803b00b60c040ac8cb900a60154025813b13c1016e2a08eef1c8a14e201dc5390a823bbc00a914701b207dc00b83a10862014c02a82130076012c09d8b450af62d3a025cd771a3636ac0bb876e8077253c8a787d30ead00562a0804b0076013c63c804b0cea013c04b80d1084a520c7c9805b218a18cc31a862d276e504400a934e80b719d406d80d90136025c7fe928529262012025c04b009e02643129162809700ec027857c804f009c0168bd280230044023d4010fc501162ee85db146900ee1dc803a807f30bc569403b805a013c07f8f9302aa315200bd4150ca2005c01d93ef02b2011201dc0170076344429c403ba82a00ec0c28541009e3e4c068857c80770efc00bd4150ca20e1c00b803b2a720514a4a8453023200fc0ad8541023233047a5906912e100fe00b803b0ca254e40a28119292a0e1c339941505e6469c28c8fa319ed00ee01f803a808b055418c403fa0aa005c1c394150ce6011c16c9045007e056417b832f035a01147fb4047a82a0c6482a8017070e50543398ff70a7218d47a093b7183e0554022ccc1040900fe7a08538802b0e1c23e880502aa00cc7a58014807725f42a080170ce600ec63291530a7218cc7a0851d146206c4749403b802e505418c85391e8206c49bb4017871619cc27e84790ca2505400b83170a8211fc240838727be00ec81390d32872048c50a81a512f900ee23c8651071e505400b831720b6150423f8481070e0e2c2ae86710ce611bc9ef84c102ca0e84a2290550c6a00ec6ff810719be413c0c8921516924d04a0884dd1b6a0f9c21390db007e27940228d511a6e327c0768db6808b028c0238d1e807f00fc41c80450096016c8ab8ce919b2381c694405b90ae35a46be8e6f1a91012e02d8d5e808b01144cb804a80b7455c66e8cd11c0e33fa025ccfd22ae3562022c245008a347c64f804799c6381c66a404594da15ec1108ab6807f265c126403b80aa014c0c8904f10ba3a4c69283f4802f15043399055002e084c67b40178ce2150482a838b0aba19cc00b803b00ca448c0988bc31eae10ea01dc541002e194423c85390c6a1204339934f27be17dc6528a1512f9005e2a0847f0429005628e853e801f03541539472801339ec00a83a1002e36840088cfb0072003c0048e2d02ce0edc01d868b24a201dc78e8d5720ce12e201dc0171b4211840b3801119f600fc73f8351001e005401c83a1076e3a0c01d8e59001238b404f86d11f0e0dc41f383e91aae494c0da80c3202900560088cfb1cf60ec400a8e7b001e0024716803f1cfe005c6d08167013e42dc230891f008a0f9c1f48d57203e0f9c33981e1176a28dc2794045802a059c00b90b71b4239ec230891f002206540aa803f1cfe011474083fb06a233ec01c80091c5a0dc437f87070dfa1a4c1e28fc724a2130470c87a91aad011600a8e7b002233ec00780171b42059c2408479032a11a423083b1123d00560048e2d008a005474085092409011673d8011076233ea00ac015002e36840088cfb007200247168167008a478492880ef1aae39cc83387791e39011656c803f1cfe0fec022800f002a0e5c0178e7b06a2002471681670d121bf41e28fc7098213b470c81ad143207844944045801e027c0604015880e003a008c0091c5a005c6d081671cf6118400880151ba6060423688d6802b39ec00783b9013e01143528e590176005c6d0810900ba118401f8e7f06a2011c049816700b6012c00a405b807e39fc1a883e9002e3684230804700b60ddc08480091c5a059c106812b0d561acc35b86ed1fd6186c7998e8080b7005c6d0810908c2011c0b3870500971ac409540458022005c6d08e7b08c200fc73f8351008e003c1dc80091c5a3a0c1d791b51aae0fa41b886ff0d6e3fac8278e808023005c6d08e7b08c200fc73f8351008e003c1dc8407001238b40b3809f002206040f08dd3203e04241f3812907ea1ad43bc87071d060ebc1b84011801e0ee47e4400f801238b401f8e7f002e36840b38e7d07f2003c0088045030239ec0ea846d08c247441de892f0e163a0ca0a8f871276405409d81072001011673e8cfb0756005c6d08045002200fc73f8e7d001238b40b3817b1a66355c389869323c203bc8338e72808b00440078e7d001238b401f8e7f002e36840b380450a021424740804b00b6060467d83ab1a661c3c73d87012221016e01f8e7f02ce05849d3906b1c32130c46c404b801238b404f81e7001238b402285091d0200440078e7d007e39fc0b3809f0302055c67d84f90756355c56c842324a602e2022c011001238b4007803f1cfe39f41a980171b42059c04f81e919f600e427c83ab1aae34cc44f870f0da239ec380889108c20f9c04084ba802311bc73e84711d024814004850b1c59003e73e8dd308ea39f401f8e7f1ba6003c02d804b0d723e1c69983a10022005c6d0810902ce027c3528e59008a049a038c3292741012e01f8e7f1cfa374c007805b1a660e841a983f90022005c6d0810900c2024c0b3809f28e205a45718c7105ca3a0470c8e790d4a3964022804b078e1c6433f81f3068239c2025c09f012e201c01f804a80b7005c6d08109007e39fc1a983f902ce027c385870f0e2e1af41e3947102d22b8c63882e51d02386473c8097100e012e1a0918c8023374c73e803f1cfe) (ReplayFast.packedGroup 6 0x27c2d2819c813f02ec48a88e10b0e246448486450106193c33994371eba175c9cb845d0a3e3be448690791e9205ec19a80b908ca027c4b04083817e243c4838083120a0db405d89151232303448880c1120102fe0ad88f3017e4d8a0adc8e10176245415f891902b6245c0b3935682b7005c0b840838106056c605891682b705c4041c0bb122a24640ad8651035e057c37a890f11c219cc48689010106242c2728dc512220e3c2d28f3d0a3e15a418c82f527e623b20afc8e1035e056c05d8915002e243c2c3815e835f1f140ad415f923202ec48a845d11da043446a40178b56005a0adc3e7122e056c0af41718ce606ba05dc671122e19d405d8671122e19d40b841af920e125448441a18b3e41520cec6730339067e7be92dc833b3c9c486417b92123ed43d087450c8a1404a1b85051e4e1574487945d12220d2421f85d70bb605ec22e40bf8ce6245a051c65b017e028c48c40bf9232196c47680bf120105ee48087bd11d902ee48484991219028e48b817b122211742898231000218ec7dc80cd0f121e1c10d8f0d0176176c48a80a30b46240c1b5890707a223520bdc45d0a26245c11891f50f121e1c10d8f0d1232177c05d40bf922e02e40ce8905017e24442b987bb1f661e5c1b6820b09c2241c279901902f502fe13489172526192c48a85d70b0602fa0bdc9170ae61eec3cb836d02f63d920cec7b101d6037c09d8fe3185e242c7dc85d709ca1e1c3de890d1e1a244433a9225122903060ce80c112290676470890f0b0e0afc0cf845d0bb64d6430289170ee61dc4339874b1e1a2434a3c8ba30339067e470890f0b0e0afc30487730eea1dc43a5878b1e1a3ee448b8673121a23b413480b922ee3ed4908819d921205ee801890682ef4eac5ec40c182ee240c060890f06d20f9c31d84a9019a241c94983d1042e13ca0bbc5a3014603020b9c7b11f8623b20b8d00305ad05a68b5845c82cf175c2ee89110b3e373487189090926241a0afc903093a23cc801890882b724140ad84231061056e801842305ad0556245940d0aa63bb20a8cabd1582124456141478bbe1f24a038f66828b0b6465641439d7e0eac689413fa772399a094cead1cd6091c68e41279efa3f3475b41239bb2344a059c659016504865b29536808f19d40238bab12e1045e11e82ba81670c346658322808f049c33a93ad022e02cc09481a9024604fc4118283008e3304056c6172761011e09181270cea4eb408b8121027e208c14180b5016604a483784ff008e195463440478ce219d47368123275a045c0568121027e226c9598231168a208c14180b309fe0c6c10c8eef001207ec23f85fd0c2e011a09fc409024104ae18294a6824719d49d681228253137431b908708b1049e1e5809b1046049c1e7812109a6026c0948f591982048c67c412985120a0c05982650065049e09084d301360b84199812384c23062090d18101be4b1426b867508a6426c33884251779045e30e908b183104560d385db29be4e2412a83c1022306bc199410f84c2212a086c5db1b95042e63987bc820f14e48bd846a81f7135478540ed956e08844ef40e7959e03460688b2501ce20dc076845d0a322964a6a916f2132175c5a88c811c564e745fc8631189e24c427084ed09062c5a079c0cb0b2d03b60688b2501ce29645a885b904620b640008fb925a62c5c3c38f0d0f12086c41b90f91686145c920917d1982054a068c991159e034459880cb160e4dac6f240e98a3253541088213290a0f6c01940e781962c1c6f28b3b01d22b940738b4323ea2cec0688b31192e03a457280e7168614440658b070f121d2c908842315e903a606584a9160d039e0658b0701ce12b448a40e7871e19540688b3101ce2c942298c3081cf196c59d8c97071e004c0658b0701ce2adc9c980eb0462197457a8b510f121e1c1b683370e963c342978acf04d245da073c0cb160e4a149e484e10c6e2d447dc92c9159d03460658432819f111444a40cd88ba000454f40cba006264496a8758818704c452c40c18ce2245a05cc335066e02e205fc9171e1e29c419a80b991fe4fcc48040a39202028c118845d01724a2c48780010cb60c8c734851312323ee43c4821b0f0e3c3405d85d7004618ec54f88e1041a1eb405f83350f2e13845e08ed91d1201c471084df0d921104087862a817f0b643d889190cae3b0c7d387ef061e199c1178edb09023b4c1d18d45120502ee67985bf066a240412a90f28173028c22e820b251e243c2898ee31231028e47692931201027e31b909511d9020e865890102e22352040cd05036501160228a3a80ef02bc142405b9a3a0904756404ba7ea347201dc5d9057e156a009ca5900260afc4dd401394b2296c8778c870c762972003c017000e04ec02d89e0800f004c01d800905ca00541d08d1b00b6001c6bb804b1d35004e01d8541293a3e34029857c800f016c00a8d1b007630242a0800905ca14ac1d08fcf1aee41547658037245e09cc6c986890d163aac76c8f950da20a3c113822300260dcc1f3823b24c6001c023405b80b6055c01d8015097252747c68077186a1dfc1528d4480ef016c01d80150972527403b801d00624f3c18982cd054a04148264077a93a00ec604854100ee084c218853880ef00ec00a82cb0971016e01d865927520c42025cf85245d00ee8c1854103ee))) (q (q (ReplayFast.packedGroup 6 0x138472784af157a29cc53c440381d62924727838301d608c41fed3d107f30e6c23243ef84d2403c173439b8c661144226844f074a2efc4728032870703ac1c18aff01e62ea4118852b0f7612a453a87d7178e4a4c55e4383894a03cc0758383095e2e921c1c4af01e608c429587d7157a29bc1fc9293176103ce0af8e4f01e6033c96a881c81e7033c1cd85830b1615cc0798383092627c21c1c9f301e70fbc1c1849301e6129461e43ef84622bfc24c83ee81e708c494980f287df300c603929314f90e6e067815f073619743c38f0d094a2bec55492d11615033e11880cf20060fe41f78d2319e20ff47dc87871e1a10040798a4b1582081c5544401894a057a1fec0cf200608c41fc83ef1a460f7a1fcc7bb06da2c2c57f91f50f0e3c341188e4f15520cdc9f18a4b15fa314456043efa006289a067d00302be03ac0678af91c9e03ac1f78231094a2f845b78573066e1e5c2728bdd18a22e321f7c4a514f5033e0758a490462348c0af80eb15f20f7c28f8fb90f0e3c341f784e5019e4d121f7caa7066e3db47b384e10bae35e43de8b8e87cb400c57f43df8b16160c4ef409b8132026c06c80db292d0f761d2821887b708c456843cf820a2f3a1e4cc6905050f1e7e88288874b00c429383a4875f026416e43a7843207f41d2c26705b90e760198843210d0e269588218870b026c6f442dd8ba2546c2ea415b82b20b74016865902b6502208bc11700950e06098897c86fb23c4102437796ee193462d437383ee53da1b8d4311dee0a0a1b0c0d51fa903b60768b4286af114c78543478c2e1f3a0a1c36d0e4e118a09ac5b70b66179455a40218286008205dc0bb068e0c541a3813506ae19d49ca821104260d821abc0bb068e4b544c5898f026a00044ca88c90cea26421a3c1350cea000422e953516ce039a09ac8fd026a08c2188cadf095e0c4209ac0bb000233dc2368135131e25f4822834713220d5c1328d0e86af25f416c832d10360cd44ca8d6f2a750d1e09a897d05b20d1c1968335262e26521a3c13512fa411409b825504ca171c5be87fd24ea263205dcc0b01760b547e1949b0b1d0b5640a808281770d5c16a83470462074c5888ac9094202ea1b0c88b10ed0d5e22e835700020d842ed935906d70d0c82e436196361284051435fa6624b4a1abc831069b196c1a4c675048d0d1e86f865b0f9a24f41a3800116ce19d449c4347a1be24da188d2b715bd0c3e2c18b44860f0afc54a43058a3217445358b59215504460d3811085ef1174000917085eb2a1463a42f3a7623a1a178c1a3190601a443a87930ba10b5e09d865c859b0afc304403b8af600ea15dc2bf052d0ae66dd808281830e9406041afa90606ba14fc67316b502e605c8dae804f006c0134299a9ca378214bc5b91ce90a46777900c851b112c1af4273881e192212dd4911a9d09262918ca6800745ec001424781ce2d3a122c5ef299908fe51585b4847711542444227a2b23212106c5250709079e28f85c883ab0b640748e2a83a704ec7dc41cf85be33e20e4c51522d9057e4eb815f1656073c22e81d51662079c2c381c882bf073c0ea8b3108ba2cd40af8b2d0a2e275c15f8e751666167429c41cf93122b1c0f38af103a62bfc0e78b2b06da057c596851f14a20754598909929aa175c1e089d70b0e0afc3028e110ee6082c38f83ef1a5d073e0e78a5083a729440e981cf1655074e0e9820c844736549f9420d83ce075421a41d383a6075433b41d383ce209496a815f165a147c0ea8b310c9e169459a866513ae0c642c382bf03a623749988639199e380c12885d729d5079e0f389d6840f4d247b381f39cca11720f3c1e703aa2cc40af8b2d0b26161c56e91831655079e59a81d5166229440f3845d131204c40868b2a83cf057c59681e70be207545288989158e02d40f4c26924b20a120f3c15f165a29443de8ac683ab29440af8b2d03aa4a4c56341d583aa19c48f18671104a079c59585a91311079e3388b3302be2cb41e8898883ab11740ea8b2b0a2629440af8b2d166a19c459980011f723b8c3c4820b0e96086c0f38af1135a26220f3c3e7242213cc1e88afe83ab057c8c18b2c82bf057c0ea8b3313ae15ec3388b3083ab15fc4eb415f8a862cd40af8b330c1e1e1c78681d5155e3d9c8fe85d709c22b1c528823104d254b445e90991656496c3198e4f01d642946df41d58a86057c599860f0f12086c59a81d508ba074c7f185d7158e294441282d904d254b484c90b1165618cc3168fb304160a1c4c481a3015e034a0eac5150bbe16fc787825525562b1a0afcb350a8619c459881d50fc248945578ac703a60b6422e90f904361dcc1a1815e83ab1e7c3438671166223ec59a41d394a20cd49f98ac6839f009456341cd962a42da0e4caf1039a07244c441cd8bb62cd20e4c1c90a26275c15f86050ee6086c2de83c31ca9072657f947906da1d243a8875b163a2b1c08a8b3483670b1484541af81d253120ceca3d0b4d05ee6ca8b9c82e732c4082925910724aca0b8c57b1d5505a615f903c82cf17742bc92e282bf081c302415b86461f0a060ce531c9a0e9c67440bf964e2c640b48af681770b6496989508173011c6ef409fa2ee3c62041c083013e245c0518173121d027e04190030106027c487855d0339027e47080830176245448c809f1222371486f8f64813f) (ReplayFast.packedGroup 6 0x24c047873321121fd438f809100ce13cc1c8808d074d04e63fa880302721e1c786806705de057c801849910310bbe048826900ce196c80186751032091c420863f05de0cd419b93f30ffd0f36048808f0126400c62888190996207a1e5c3cd0816173a0d7c1af1c5504e609c87f50e6620341ad816c874f21f4628885486b7024404580df100504e609c87f50126023c399881321120f9c1ad83918122019c0a984f311563144431435b87ce1ccc048808b104e05b4074880282731c7c046873310b205b404887f918a21f2a048c09100ce08c4047809308ba423c3b087650f161ce40e982d70176400c09c8893211212b46cb87b30f8104e603384011025024622e8067046202443b0878b03a60b5c462863d017620b40339183200621ec25488928123019c118809102722102048c091105a20d494788268123024c04891ec86b3009c7bd432b80ce547c4168fb90656348c000432b80ce18ec0e980670cba547c2b78001182e20b2046c093011a4322182c73302db023c049816c85df19ac91285d70c9620b2100c26919020c120b6c8132112207a09cc0670126024484681d280cf1f1c41d86730fea200c1e5813927d64b6c1f283cb027219c49f5808f011a02440b68d3d1a8e32240e0826904c222345f98bc91a96350c0338201067e4d047c88d410f6a34c43338477114d0806047808d255e34fc94681891b4505b609c83e5017a002c046809102da0ca48ca8d6727060d646b09203199235343718d3482db23c41e5813927d604c40b693ff0fba465410c82a7117a0bba0b6c3e5079604e404581a3109619c49f5840510e227fc07f87e9079e16b48ca954100aa22341958bf32a524a345a0874123764abc0b1864f0cbe19844168f0516723a34041413987ca024c046813906b605b418b8d7282db0f2c791835b012602341f28d87012235941328269040201c46bd832b02720f2c045867102da0e9c328839110d604cc42081c30cce362420a90851ae50e46615839124e10e9e1e588d308620ff419b884886b70f2c1ad826925490d6e09c83cb07ca44041ac835b08524d741f192c50e8210bc21b840c86b7331c92d83e086b3023404883171ac104e61ac813907960f941ad83d52202331c1d383e187c2402caa0865327050e9e1f283a687ab0ca413481bb1b460f821adc3e507960d641ea8bf9011a04e42148d0707c60f841ad84111b4621049578741037610cc1958f890c9e20b47828251080510ce04680911ad6359c3338d62885334bc01288bd235e3baa1eac08f011a02449ae8d2504d234f21acc3e502720d641d3cda303850d661f2808d012608040488d65065235ec13483cb0ce205b209cc3cb07ca024c0468091074e3594100832904d235ec338813902db023404980911aca482c27e8d891b0e199c218413987ca08043388093011a0f2c8e080911aca0ca40d1826104ca09a4195808b01ae05b443781391962181a0b6c08d0126022c00f816d147a0d6441685f31b0208cc6ad416d8126023410091c11aaa30ac0ae84fb1a72361c4a0816d0f0a328a1d3c3cb07ca0f54214840f074e341c1f1835b0e824abc0df83cb0ce210bc219840c874f34bc01283d700aa0e9a214c3e11a5e0e94012908087ab023c04680912382368c69e826907c10f2e1f2808b011e02340488803034e43046288201037e34f4132826107962f0c1ea8da30852022c0d38201011e02440468d3d04c20f2c04590c1034e08040df808f0122023469e826504c22f0c1ea90cf266e10e21eac86902660f547a643cb834e06fc1e588690852204421cc1a7037e430451284d9224618dc144882b065d10a68018f28882f0a1c142912320650fb60d281e70062333420b43e58ce202d4214843107ca2b1c049808d07d910c60478093118222cc44184392122400c38e90c311250f961f28429086202ac05780b502be022c1fe90b104d218d4170879906610ff604983fd10fa188443f4431811e024c45d88cd115e219c85184e50e6e1ce43ae87a123fa213c16c91d3066642c419a827d1186548ca19882c88530f9486d93b287cb19c421883e5034e2b1c0d28267034e02d42144267815602bc0f385cf0baa099c5ea80dc87cb02d4049808d07ca2b1c1f6c4690e3a0fb442a446990be1cc40478093214621021f2c4310ce202bc0d1843f07c90ff60478093011a0fb41fe871d274a22b221fc1e729a90f96338808f0126024421f88b91176230445490af0bb61d948948739113242241f2443f816a023c049808d081a10dc801843f1166224c1f69093211110fe21f88ad07fa22ba21fc08f0126428c39b8721212110de21c8437106910e60478093011a22cc45383ed21263f12219c841086610de049808d07da0ff438e8731113910ce04788af109e30dc450410b815602bc05a8c51034609a444b810b074a079c3d744318ce2436a217c093012222e445d88c1215e1d743cf9349158e21240d3865305b23e22214c40d10ce21941fe8840881b024c440888310fe188443e81a710a9100e6ae8d8d0a96360a1fec093011a024485e83ec870715544a741c5838a072c70f40f39c9e08c4075838307fa100c727838301e610345318a750c8216241b4865d0f761e3c549868707a22a5430482bf138510361c180f31486393c295840d095e1f5c53c83d1066e29dc2b98796881b)) (q (ReplayFast.packedGroup 6 0x2b603380c701b602b2089c6752409036e30b93cf01b618d428b8fa881b74f3c29d8cab229e08cc9598eee818f526c3388f25061a413a056c067015a031c06d80670cea02b427d86172172031c13984dd0352044c31a862d0bee1502089c1a90c2e14ec9d88cc0818f19d427f40ad80ce185c33880ad002a04d4063831b09021712063c617018e19c400a91b5044a04d4144823106361a945a291c3024102b605686170ce24f3c09a831b19de12e40cb8213058a4ec408941358c2e04d2056c6170ce202b418d8135a08a0b6466585390672055c6a2896c815b4d6c11889e080cf185c03380ad208a14e4319851b026a33040ac919e826b185c2a040ad8c2e4f3c0568cab046902b630b80ad0a81044e19f8cd2815b185c0a280ad01aa09840d993b122e6084c66088751692068c08c81130ce23fc4929831b084a23d409a40ad8c2e08c40a29173195619c418d8b45015a18440908d4520c9051630b82c504f24ea478b40678c2e14e4316851b00ce08e428b86330c6a0cb413094a7028a19c44c94145846205144638152847318d4033832f276e0bba033c0670ce2108431986751d75019e31a93b70a2e18b431992c50c2e4f3c33a85fd26a219c426b80670672351475d4067846208e4033435b9bb633821a8c7871e1a1e2410d898d132a43e44c7432b8e4a111459b8463024a1ccc4178673168a12b40418a55131a2b2ca8681e10346066c0e19089263e02bc1e0845d00d25352031caf306562cdc581836d0e3e20bc1f5936907e2295456583c108ba0274031432b96060cac0af8a27091e128c5a28b13002e2b82195c675168629544c68acb004a19cc22e8b47168a49241b58296861b42b45e1892a860b1e7c3438a6485df068c5bd83b285d3074c28b82d9208a064c90e88be85af4b8405142c39dd2092e2818e48847f2b040128982844b3cb42a041f18cea004a084c1d31f4103a632d80e90211074e1088fb08327460c0c98b1b093a2ba20c9c1f103a6064c22e41f1949a12745234193a906064c28b853f04223ef20e9c1d301ce028c3c78687027648620e9c675161d06861c08a44833f067c27689d3057611749f98ac2833f275415d845d27e62b120c9d18311f1028e051813b1f720b5c31f8b1a8147400c051418f8cb6004a0c0c4af15fd028e0c0813b1f7200340c78193095a067c051838f0a0e4a120cfd18302763ee459f419382763ee4585418f82763ee467841818276183a021c2d9067208bc665400b8016010a0bec00b1b8105be005824a82db002c354414b80161a7a09cc00b0d4504d66ce818f0105042632b82d9061a0cd409d8517059604242cf8eab0aca3e7408f410985b24a5c88285170cae042429d91dd0aca33b40cf4109948e195c16582d9061a0cd494b91050a2e0424788811f1d4a0e8c751411f95420afc4e3410988fa08fc05d40e9948e47e42ac8149075103763e9813481933bbc1b840a58c962d12044c453071613dc2414085a4b613fa03dd323071e4a6451e405da9c201361b48f6e808316ac29c862d0cc900d606a80d703c5006607f8089010a01347658dab00ba3b6c00c8ed3069e059423083a302fa497c6fd81811c85006602e8edb010a013401a801b011246d400c8ecb1b5611840b28d77008206046fd8feb0d721c5c7c38d271c4206b408f84c11db20fa41a883fb0789010606e8d768033017404286a5006a007c00c8089236a02941cc839700f639a46bb8543001201047558edb02ca032406ece430396140c81a40c990d206041538a8280bb0214026801f00320074044805d01923b4c8158481282a36cc0c981e123c50326042804d1b563b2c23083a308da2b5a02ec00b010a01346d58ecb0d4a39a401a801f00320074044816508120324769839709024c346d98dfb23f601ec02e810908c240544d28009133e1aac0f883630cf103260448085003a0064765804d1b56343c64540a581c202147658035003246d46bb84071da641dc2028edb1db20fa40648699014903263868f68818f19548ee40c59db6152476840bd834630fa049c26914fe42c2048c36d219a4c7a047c61d232902368d69168811715ec422406789c63a3c5a2400d927e2ba2005c06701161e24046808b0f120244033800b001a190432e856f0af220b428f85390016019c006808b0f12190432e8579105a160c401879b01221fec3de91f31189003604787da8017023c3ed808f1006022c3cd809101260cdc7b391fd0bae002c06e952d0fa9002e04586f90de602442dc80bd001a002c06480c5018e17843b486f70d761b5c377822505d211cc0a5816f05860d2a06ec06701161e248fa87e681271fc4047c08b0f120244033951f105a023c320865d0b16165404988c5034221ea049c06701161e2404786410cba16542c580912a3e20b428f88030f363d9c2eb90990fee06843fd408f811e019c045878910a6213c1958675108e1264424408f80ce022c3c485910daa3ee4429408b9006022c047881300ce393c3fa87330799023e09c8067011b074c420408b811e1fd438f80910116024c0b680dd18a203a4406808d0fa103760b6871f01ba218c046885481bb023c04887f50426084417783050f8e141c06e4305a452019a177c13900ce4a3c33a882d2a3e12943f2416d86b61fd2049c73308be05b2047c45f0fea023c1ad8304811f) (q (ReplayFast.packedGroup 6 0x1d8a10ac0cb01ba00348bd857512e507ee7a3840725e5041e08380cb001a119486f8633089e08c4a4182dd03f221da083ca0d0195037696a800d0462146408380cb009a196c82a8215003a00b401881f903f616d406e82dd0aa22e6a10ac00d200608c482a82e30cb60c84a4180cb00ba08543fe804f0751085613c80cb2562085213cc00d0462520c1fc8107801a032c026865b04f223d418d800d019608c48bd846b0796041c098805d21063df41d481cda2f628747a9844b03990b8e50e8b9e83cf3ee45b9865c81973854006404d809a017433a8134809b003411880cb0b36013428c853f1efa23ac02e88f508da14648d98fcd1c021f4a0a8c05d063e0ea2065c00d20aa08c2026c00d0cb602b2006c05d0952032c554865b00ba09d40a8800d019603ac19080f3066e013475e925b203a34b20a8c0cb00ba0c74065823104ea393c02e83f1026604b4079867503ce1624075800d1f721e1c78688f71ece01342eb87bb1c2e4264565815105c62cba006c0cb00190fc60798e4f03c20c7487881c3013a23dc25485890c8219743c4871f009a0fc4575431d8952292a065ce4f25aa032c13a80eb20060c72065c05d04ea16242018fb90f121d2c3c786870e3e03cc1b494530a1e08c433a8cbd0195100e801894c84eb262c201900300ba4b5413a440380ba12a4580429985322f421e8c4ab00b90e9e251805c813f0f4458683a700ba027c339849702bd0f461d3805d013e261c2018f6b07a1100e04f80830ce60e9c1fec05d0962057a1d3c3a7163e027c00b8b0d074e2c7c04f855d15fa0ff41f1c48f02bd0f4657e86730946057a1d3c09f260227541d38aad10422ca44c3858707c629943b987710e963c3456283fd02be41d458683d1149e0ffe13493f3061a36f414343d19652261c22e8205021a468c80183d115dd0ff6339809e87c72ca42ed845d0bba2c842eb8a4f0f7a2b121d3c3a7149d0ace134832d1e2e496c1598dbe87af176c22e43a7874e2c944ea8b29066e26c418285d70bb62c844a38ac487a30db457e4305860a3d9a1d3c671013d051e2bb8146844b0c34697409f96520e9c1128b27013e08c44c383d7163d0e9e1128b27013e08c41d389872a122a32112cb27013e08941d3409f958a0e9c1f1809f0b72019c1e843e5816a06cc8228c1887a30b6459380a30f0e3c343c4821b013e43e45908b1f013e2c9c051878904361d2c09d83a7130e0f444078afd28f22bba1f1c09f0b720e9c4c3937d14d1027e04f8a4e87c302d48ba8ca91c2e18541e343db866a3e7204fc3db163e2b1422e898722ea2c9c05187871e1a04ec31d8269061a4fcc14383350416027a1edc3a7130e2b141eac02500cd0e9e1d3845d16522c94593836b074f275459483a7057e52a459343a7874e2a3c4c38025159d0e9e5928b1f07b60e9c59383d50b06365c32e8b290f0e3c3415f89eb1ece1f842eb83e087b72c9c58f858307b50f864fa87bd14410f6e5938d97190d0f5e0128ac487ab2c9c051878f0d0e04ec4ea82cd16490f3e186839b1a5e4ac41ee43cd843a31fa093c519205e0b741eb801f024e53121e2c2d91b2a0cb413680e2814b175c2ee80a48767225c1348d2f11964acc5ec42bda90626bc28c844b057a2e4a1d3c9c1151d0e66293802d04de0564a6981ac87030b947274371821a4d7a028c05124690c3e2b8830e83af157c8908031073105b60eb83ff1ed21c4c0b64363970a17745c1423984c64eac1424175a2462f6a046c08d22b5017602e867315ba2ba4523838106c62b7c1d3817500ba202456d84e5157a25fc11c86710a3e4264134830d27e60a1457285d7139a0cd415b858729d508e64bf805d0ce211741d38adb148e0d8c56f8ae525da2b5411c810c86c70d8c1b88ae0874f01741d3926d07010e9e56f89cd02ea0174574897f0ce22b942c38abd05b2069c1998255148e314472b845c86e349b402e420789ca0dc20bacae9139a2a943238337070201745238abd12fe0e9c56f817503e7081c2c3879f0d0e1d3c0f98a64874f0174338802515ca11741c8c2bf170d0e06570836386c62ba2100c09b004a08021b1c9cd07022b94523854306c632421c5c09b04010e06338805c86e311148a843638bba26c415f8335157a4fcc16c808b08b908e62c389cc827f04fc735405d95ce08e405187871e1a1e243a58a4715d225fc02e8ae7157a526c134802515be08e49f9830d066a34bc8bb820b027614c211cc97f00ba291c55e802515ce08e43eb430d815602bc9f982d91b2a42c48b781a300d10176574897f15ce0c3411880a30f12086c3a5800108ba144c8b8820b157a01744d6935e80bb2b9c55e830d0462028c3c38f0d0f12086c22e82d921f22b843a5800123461e3c343805d24320f44572430d88ba2af41b18ae7061a02ec8018bb686c72b9c186836315be019c572836b80022d9a1b1c97514cd0c36573845d0cea2b944e682bb15d109862ed826085df09a404742798b6a041a130c7610f3a4dea056c61720aa02b211ccadf044b19d407941818b6a14e20acc2df0ea5051659584a5160104d625481808227129456040dba2aa45e2063c24d13a502b603383da810f25f4033c6172752019c06380ad0cea185c9e7949b19563ea420484fd1046011c2298bcb09ba19c40d4832316f6021c25c808318b22732063c11300cd) (ReplayFast.packedGroup 6 0x11740448513135a06b4023897c835b057c051809f12fa0b644ca93fb09ca260c9739272829f03ac05187890e960bdc105821b08ba0224289813b135a1e3c32d83490d0e48644ca414981ce028c3c786870f121d2c09d808904d20b64959833301be320c6858f0b003622dc555850f0a62082c14182b724fa3acc4ca40cf81461e1c786813b1fc63dd491b85d7019d051626b809e82870c1c4e14101803a007c13882dc81eb24b42508bea8113022429580d38cb607c2044d32f01a60c5416a8971148a4dac044809e81a7400c526849914a102265228a5d2936034c07a80891f7103d62c180f18cea2962069c971148a03cc52882050276028c16c923709ca4b4c19a9273149a0cbc22086590346427c0694089948a400c1af8a4c81031b543c580f101020222078c9f90b0627da044c2e50cb60c6c19d880b15a502062b7865b0eea091c16689ca807f19747dc9208805700ac02e803f00c7400c09a40439a12408a015c081007e055c32d8013200600ac0c880430266018c6fb8089071e1a9c5d0848b257a114c7d740898102196c0098157007e400c0158191008604cc4d480631bee16bc3a3813302ae196416c8089047606dc1ce408982ae196416c88e7067208ec01983bf04ca1dac14040638cb6004c80180a30f121d2c1058e8722ba42040fe884d234e0e9417b81448087233c279402b8cb6020409d90030056004c0ab82e508de05947149365032e04cc2168e3322e638c42d78dfb1c863aac0e3814f01e21aec36681dd0a063cdc76d403f8cb6004c8018157010213d43d986591116010c03182d9007e08ec07180ab124604cc4359259078d018e040865902ae1ecc801888b008613d48d881e3015e018c283919e80c7222c09d84411e26018c7bd825f045206f48eb812504162b245608143157d010e2798ef51d0e06b474581910292013c8698dd7076a0e747f0403f81aa010c01f4081810202240ab80f503ca1ecc04f8659014625f44ca900305b2260c96484e11bd65034051897112fa45d4858832f1b2a51a41a840f5811202044d980f502ae400c13540f58112028c04081df1366088c16c803f01ea0404aa08350844702044be41dfa00602044bb84a512f1022672780818cb6022400681e10102109433b40cf9266027a040c089001a07840678231010218d45298ac918a20aca040c089001a08c40f080cf03be294c5648c5129aa0acc27e86310101077e044800d03c2033c1188a5322de2b22044c1e11ed6077c11184a515823dac09a805d02ae0224135803e81130b6405181570cb251d49b980890882138404f9273161509ae09a805d04cf1a9c1c78e36844707840af41bba26e027a038c28500e206ea10ac49100b907368f4809e834b068c134843f29aa174c03b851f28410546583810902a241147de419fa5662ff20a8c2d90422099463792f88213411416c8109220904de3388434825f0afc54e410784aa044206ec38116fe12645ba407d8882131a028d0df0846109c03e81ef200601f40288423084a13ec476809f059629745288c4d09ca38e424d89be80a3437c236807d084a037414d8bc908ca18cca0c805081bb11943198d0122f602d4654952928320f1a05bcd1902f2390203fcd951ec101f6236812f08ca18cc03f9491026e18bc31b8ee725aa109c03e92d707e6309203ec46d08ca18dc68090df25aa02dc03e84650c661094211821721ea19da05bc07f07ea109c236812f08ca18cca4881370c5e18dc77380b704d6212a05bca6118be37c203fc46d026e4b540359245016d01f6477897c80d7340486f846d08ca18dc4778db080c718cc20e405fa08a4fcc1348223100e31b201fd0451b2a239a015c02b007e037403e8f390f7e062c0c2806308da017a031d48322b9017e09d80a30f1e1b6c035865b048e082c02f849300c61ecc27a807f009e041c0de83c503860d645228fcf016a2fe481783dc80bf017c4e841078846082c051878f0db604ec08387b300c6124c4c1410792e225f41ee82d9035d01f63df802b01ba00fc03e818d0316061403f8423298a196c0098df708da091c279950d0386042c08383ed034a099c42680331a560beca92410783365314051878f0d0e1e24399813b013e0e9455f8ac115a60b5c19584451742464c26390a1033d037601f922880c7274c02fc2bf04a500fe015803f010601f40c5807f1ada19d4031805f08da4cba02fc15f094a028c3c38f0d0f121d2c09d805f09e6459496a8b0b16020ffc3a3405f82be1294236805f1305018e10c81f90a4e096a01fc4b30cea057a015c7bf017600ac2258453013e115c22a8441077a005423780a30f121ccc3a5813b02ca055c03e818b08ba0ee424584e1007e468c0318b0b08c2131c8868d9a80c7114c04f844b0c661e1c78687890cb64bc4a0991f1048e175c212932500c500fe05187871e1a2cfc41494130066092459b402b877a02ec00a86590f7e4f240ab807d00fe429c3539475070e138406e86390a5200ac1018ccb066a365401f40dd85b22014426404d809a14340cc406586ce0faa026c8f30007032c47a800d01ba041c06580030462520c4b8897d042608447d094851249000e08380dd01960134006865b046241542da81510b8201940014151848a41545ff9083039a0542083c0dd019600340838231042a11b48bd85750732))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4a05dc0bb0462000433a80a30f12086c5a68b51168e465c43c899515a60f0408340bb8462020404f80010cea00fc32d80a30f12086c05d8193017a091c22e9343168d02f65fb8bfb17ea0afc3d540bb8102054c00a8213042200044ca80010102400c32d80db15a60b641748cb902b604b405e401580022972003cce700b90006078800712fa08c4040800700023ee416c82e906a1001e040867501e208c4003805d002a2b3c2548150802b00045b3845c800f03c404082310186054c32d80bb0cea222c1098211019e001c29b911f19824d3422a8f9e800f001c9d48015064607844d48cb881e304ec078808102a6082c01f81490cea18ec118812f1f7e059c10e8a991812064a0a4c36b01e104ee078805d00023ee43c7868702d200fa061c0c3010204c401f82bb14ad030e0408675018503d600289988103020406840e78fb2027a040c005167e00fc04080e705761172040c675010103ce0028a52810308c407a808101e604ec05182d90f0e3c340bb8149013e22d40d38335216a1afa0bbc005167d05263c5800509ca4b4c95392c90292400c5f483c31891052660d83c317bd04ee1f2823081eb001460740f3800a2caa068c005131502060028ac8807f26ec01f81ad1452020204dc1a7013502064b2800513b2275c33a89df1376272c012808101461e1c78689e308ba18ec8728343052d033e109821102622d2c113817e81373a4c8094089aa1219da040c9bb046200fe01f8965004a272a01fc9d9000b02240678005013618cc227844d007e0204079813b01461e243a580cf007e13cc1058148807f022407a820b22ca026c0448005007e18bc067844d0c6e03447c480f30276112c3198283050e02bc3fe8df11b1e31bc33a86190c2613ec22e825112b100fe12a803f01e6028c002809b089a027c04480cf01a21e2410d81770a2611720bbd16908b903d604d80050112033c06880f301461e243a582f681a31134227863301a103ce002809b089a113c31980cf011208c472780d1875e0e6a066c28302ee0a1a04dc465000902065df897c807f078c067803f010208c405182d90f16034422e8081807e02242ff8005019e026c04083f91c9d02062ff8089000a026c067852b05b242c40408c51079d0206002858108c900fe01f80cf15f101262269386807f078c0029003017600fc002808900924fcc19a8f0f0bae373c84c4049869a03ca01fc0cf000a400c09d80f31c9e19d496a80f4800b0014079867507be00fc00280f30cea033c066803f019e2be402480050462393c0448fb90f121ccc0408c5107de027c1e08125a112066c2c64081807e00140678b55000a00fc06780f30cea14ac04089ee809300fc002808901e608c433a80cf16de2f945f38a710bba175c5f087bd171900fe0028e4f011208c40798675019e012462882b30c6a42642eb803f024a079c3c787870d0e3c34583927d16160d0c679403f800a03cc33a83df000a08c4044804906da0fbc1e0803f0f121c7c1f54049800a03cc33a852b00922d5c5ca808113e1049600280f30cea0f7a024c0051c9e03cc1b687bb092619d4295800d0cb62b4c5678acb0c76160c32e84ad0f1224041bd81e1158604940de894903625472002c0cf011214ac09d80a30f121d2c0db80050092026c0ee84930a6a12b410584f3044a24040158ac283bb012400281dd03be078e0678abe83bf022405187871e1a1e24399874b0276033c16c93f304d242c419a819b1fc645dc2eb85d30782422404f8c51231613ca0eec049036e022400280a30f121ccc0678b9105b242c40cd89a118a206949aa809e8093033c0db80a3000a01243c58abf05b2117406680d195f218ec13040cd81a22afa024c0a30f121d2c09d92110c3e0db40664005800a033c0db8be5171a2f9c16b8be10c76028c3c5808905b209845f193f307b61ef2002c1b7160e06dc4c18ac103ba001404f845d01461e2410d8115161500160db89831582077416c80a30f12086c399874b027600140ef888f185a144c8d183c322d201241b28255123a0ccc22492e883bf028c3c786870276486422e4005836e260c56081dd05b2028c3c786870f121d2c09d852b0cb645c429890e7184630b4287861f25a630145078005079a3efa0eec2d90112411405187890e661d2c09d90b1044a31440cd81a50416027c1e091ab0a6106de33a813b01461e243a581b70416033c0ee85350276028c3c4874b0f0e3c34044852b0e8e2604678917507fe0bda0eec13b01461e243a581b7041645c404487871e1a439c3a3898319e222241ff845c836f19d404480cf09e64594051878b0e8e0b641128cf102be11740db84a503ba473c04f41dd85b2028c3c4821b1cee483a0dbc78904362bac9fd848f013e39dc576414fa566106c60c8676829345c44c7410f821e4652075d15d1bed033e07581b7029202240a7815f132a033c19a93f312f9052633a81b7029e03ac044852b22ea05244be41b7829e03ac05187890e9604ec044852b016a06dc33a8b7912d6143c11c87e924b201547e941b78112053c075865b02be06dc0678677066a4fcc08980890a560f820dbc15f0112053c295865b094a19dc1f08b0a829f03ac05187890e960bdc105821b08ba0224289813b135a053c07388c9132906b680180ba829f053c07580a30f121d2c17b820b0436) (ReplayFast.packedGroup 6 0x422e851301360344024845d013e02ec22383c320c60b4c05f40bd8102021c22e80010a2602f480182d9009202ec05fc09f08ba02fc03180890e6e1ce432283c30eba1e8433690f70b8502f6801809a810f02f4043400180022cf2052c001014903460008376817f000405f40cf80022d12066c0011335032e000896e81870004a3b40bb8002138a059c0011445029e0008a5a8147000441e409b80022c62044c00115ed02060008ad080ff000455c406f80022c22031c00116a500fe0008992801b00044f0400580022d4c1eb824680070ca485040018006018c00281530422000428c921d290621da001c003001a2b02001c06f001a000c01f8acb15a60afc0b3406f801a2b3c33a8400800b00140068ac880c70034522403580a20fe2006c0350002003403194c500de0094a41809b0846049c136841e80df196c01a80010112018a036d431046a1e8c98c406381e6018c01a800104d201b403782c51e2e18d430a909880df09a48ca889700ee31441ee406d8cb6000c51780050b5e018c064803f06362cdc8c3836317063b7ca1081aa80c700d4000904500c619d40368269061a4acc0f4406d8cb607c4031c001000a00d405187890e6603cc82282d918a209a418690b1013e4accaa0819b0346496441185e722de1fb42e98633213e0f0484484c91842004e2728afe801b00d40018001007e001432d805d0b2a018c2d9800d014641143c786db002631441348225061a4acc1058e872a8237b415b824f04a601bc03692590cea023c84e807f177e18cc8cd407f8b7242745048e9f052a362a009c063001a0b64000865b0006001400986750102149c7d4807f01660c4203fc063001a0b640018035000202042938fa90a4a196c0098675042e41142d9803f000a01fc05d885112a901fe03f800101021494319803500c6003432d80130cea028c3c4873305b2000c00285d31bda0ccc1e0819b034e34948cd809f1412132203fc0810c5a18cc031800d05b2175c7b1833500fd020601a800100c6003432d8013208a0b640018081003a006c7d480c30bae17a42f3807f078a0cd405380b3110e04cc65f40c380c6003416c8003006a020400e8fa90002196c0098675042e028c3c487330b6600fc00285cf0ba20f0486c80bb26420cbc059809f25b628240cd8e8f099a311a05dc01d21f63d1434182c919d502060008063001a196c009867505b2001404085d104de32341884081806a0004031800d0cb6004c33a904505b200fc02e8595000a175c03f833526422e043788a091262297203fc0051fc62a5a031c0350006000432d85192782060201ac0d1000200d4026c61720a900d6000897100060e2c4be4019857e2a6a001c003006a034c01a8003000a09d400080191a46063a00cc0350006085c0018005009a006413a800109e6018c34085cd0b4650c48f2862f270e2b22031c0350101013601a8003000a09d432d8425002500d6000801900fe1ef42f8804d006a4a4c001800504ea0ecc7318ef50c6e18c43f584230fd20372026c00100fe147c9498269009a00140018e87177e31444c54035800201fc3de85d704d2147ca6a916f2526000c002801904ea19541c7803500c634142b582e1079215bc15b804d0fd63a1c1688bbf218226d497189b8809b033400040358006001413a8423000201fc94992288057147c13193ab0be20ad200cc01905b201fa00cc003006a063c00c8003000219d432b851f0c7251641e0844101461e2439980050056333c026809e8103000c0c740358006000401a80010a3e195c03f80638c7245bca6a8063273901fe00280031591018ea6a82692465013650484c4805700146004019800200640158003006b147ca4880050cb62b24134814e8057000428f8003234e195c31c84410cb600ac0f88005152100ae000851f013e028c0018005112a2a5a00cc019000603ca00cc0190002147c8d392b50de2000428f8bbf0e8d0066000851f234e1bc495a911f0cae18e4001801920822efc31483a504c622fc0268675006a02bc01582cf02ea0a22026c00301e9006606980038002147c32d9483251e000c0c98657135e460c00c8153009a1bc431c91a7198242e416e8e0d03f23f3405d8763009e04040748323250a055c72d8ff90321013600181930002520c8c1851f0c6e0b64026884d07264f2402e84b51201013616c921d148900660018193000201348c1851f0032018c00e921d0a7e013c02a807f0c6e336c479407fa0aa195ca41851f0c72020403f40bb8a3e17c41178fe6810310ac32b851f08fa106c6f38c7304da1f7a03fc42b048a520c8c1865700fe519c117841a80ff520c03f87d3100e0552031c0010006064c02689af2906147c03182db109a0e1460e4063a9062da492b841a809b000c0c9918300c6017200cc28d0579000e8c1805d000604d401f918300ba16540008299251e147c32d831b009a0064a0c84b8809b460c001805d251e000401f85950952079c3c786db0cb60c6c040820b009a1f4c2a98a1b04a602ec540404d8cb60c6c0fc80bb1f9a1d8c027804c8177000c02e84a9047e0002040d14901950056016801b005e2daa000c0150cb6000404080bb19ee019c0af8113017b4f442d440bb802a0004040808719ed00569148001802a02ec00080810262265205dc001010208c400a80bb05d2)) (q (ReplayFast.packedGroup 6 0x3d60008237237e18cc77c40f3a60a09a469788bd112e0cc4309810a81e349b400040e9846a00b40b140e393d227b424789e681bf37f42398edc81bb00248f584731be9036e5fa822116e1002e0058e3c81a737145b040d1857e2e22067c6671d5103366628d170096027e23a8b1280bb017404e809f1a41017668f805d1dc1032e33880008187126c92740c18be60834a5b40bf96ba15dc4f240bd8002157409b40bb8ce6000205cd0b9012a48b404040b38bda33e2056c1fb086902ae58984ed18b9029e3bb88df11a2236c2ed858718cd025604a8080814b00b4a218f58812b4cdc04440018002029a048c0951345004e1e1809100264aa2039c3a100e501e61d0807881470e841bf405d8756017204fc3b100b902761d1805c8137127c02e40978b0a0172049c4c109f902362608f7a8113136404f408189ba027a03fc3d3013d01c60d4809e80df069c04f406788a6027a032c097021d018e030816c80930b64024401180221e8a02fc41503ad01269db817a801f0364007403fa9223bf2012ceb312f90046157812a801b524475c4005892e0172000c001048e0204008802501010006040803f0112003404f85ff00be0004033802500de117400290ef08cd00fe03185ff00be0004040802500921172006c0a3001a022403f808108ba0234006808900c617fc02f8001007e0dc42c2807100ba01bc049809b0c8a110c0324093929219da046c00d0112018c02f800101460c3c03f845d021a00fa03fc3d301be4fac066400d87ce003404040678112018c2ff805f0002009422e80050a26400c04d878121be027a006d0df00c6017c000808900de009422e90530019019628981150ec21d743aa879f05a61f64872405f80c6028c02f80890102027412380930a2e009422e8005014a01fc16c808d0212074c0378065013e11648d382132292085404d4065801a0f0c8c1806700ba180c3918064814b145c29c8647048e15bc19b90d0813b020402f80a30c2e004405681d5212d024e067808100c617fc100845d001a17742ff80b30076022c16c807e8123145432181c9078611143b0937124d61d7a046c5170cae545a033c56f0af632ac067405f826200fa024c03f21de0dc2008c03f00c6004433a815f009201bc02f829d013e019c198832d03360b64176807e80cf004402f829d013e19d4024806f06fa057c22e80670002144c031825527fe023403f8647066e081c7db82d3033609da046c01100be0a7404f8675009201bc0af845d00ce0004289806323a60f940cd808d0111017e008867506fa117403380010a26018c1e080b9258a0d741aa84e11a4a4aa4197833123a6033c31893ff00fe4ab43238cb6804b028c1348025048e004401f82e7117a0bbc20891af10464e6402f4025807e17fc01280910782069482b402580c61dcc012800104d20294532800c8123024404f873300c6314c04d9003024a01ba048cc51007d023e27084e5037501c6028805d142e389a02fd4911401014e50f833713d10136060805c808f3f6c00340118022011c33a8048808f00448018675008e013434080cf00e2411416c8333035e066c000851100a6550469782c710464534105805f04b6280429285d318220f041ec809f0176132474787350ade3d7a029c0470022013403882d906660ce4822830d196a375c13f8053011e06a40498b9b14c207dc17c860b0972032a047c011008e01340389045061a32d416c81af06724aea038c6750022013492d901d010a01c40478c5112420fba047d253196901c6008925b008e01340d98d2f1e2e18d419385d51b5a02b478d404d85de00fa008c03f008e0134008828322ca08949c1404d808e00441418287013a0b14163916500e211740338001009a027c824819b00de02241e18090809b4e0c6ca803f04e60442008c071008e19d419a8011009a018c34080cf0002082c28880c302be14cc01f874918a23c34a91809e8023019c01f8011034e3d647498218802301c4105845d00ce000404f8011033601bc04484451ba1004601f804700220ccc04780af11c502661708efe811f019c16f821880e3011c047803e808f011c13d832900220342023c03f008e027c0558329002202640df404784d202ac033804700ba0994008803f0002117412a80710512027405f808881570ca400880bc813309a4192826506520aac04c867506de2f0c05580af0d7e0e7422d889b081e104c5cc40d1837e00fa05fc513078645a41b490a8817b322401f407184fa086402a8070808f0aac04c8d44802300449c1867500220b141638081208a038c16c82b703b20cd43b683d5017a0004031815f08ba011c1a5806f0df20f9424787330436022404d8e772486027a05ed04504d2280420285d2802302040088323002202f41428329223200fa05ec0bd067219d4008803f22e602ac40b81ef031a3514203834700b902f618d80118cea040c0f781ed22e6004405e91d5030e02fc6a28c1920ee407c245846d177902fe1ea80be817b19d408181ed00220f5405e80bf855606cc1418077036a418205ec67522e6351460c8103203e021e1d4805c8023004419e82af0c2e12e400640118cea040c0f69173150e0cf48508e47055e465414187831e6a17ac1dc8011019d012601f8047a0060124040804709f64b149f540498102022405e9003010e) (ReplayFast.packedGroup 6 0x2c2a04ec09d1d4502de5a380b7026a054c4f18a5d019200241108aba816f03541de80e101aa04dc52e80cb13c6034400480b710c201cc77a82ad0176008c02891951d16310c0cc88df06b503861db80d5819602dc07080d5017610f2068c0cb016e453c07080d5017610f409b80b314b902de05b8c3b14b902de4f180090442032c05b813502a62e240688170816f02dc1de91b51e6a0a2452e40db8176040205bc0b701963fba05bc9e3097201cc06580bb076e0282039c00900e6016a011c9e31bde10d461481811fde297461d800900460edc1de805b168e01ce025854b23b5010621a81811bde481400580371fe60d4c2a583c100e611c458940239bde10d40c08c2913c6010452e8c3b00123fbc09a817b0972397c317815301fe44ac027821901b6008c01b81211c2e0f0c64740a396260bd42478bc480e704040c080cb240a30a47548fef1dba01cc004854700c23b6c07783bd1a3101ce76e8ea9229e30ec2e98cb3023d01862a3854b1db6028c1de87131a323b243498241020d00de005806102020604065810b027248146148ed7029a27fc86d8ff30526039407f81031aea02dc68c8149006e01cc34486dd029605f40e381c51d8237e4001833f06063a648858008829b3b7476b91af111a533a0a4ce41261e38fa09ccea7261e3aa2085c00b0202060406584711626018c7538c29080a3fbc42e8ead1c6a140c62085dd1889018e0808181001611c458980cb137e06040658c291fde30ec004812116ca0a3c2a583bd1a3a016c76680ef13be278c03189dc801704040c080cb1d4a48146148ed11fde3b547f9829300163b3c86d89ff1ae2039407f81031fea345c71e8037039605e4039868d0271002e065818118523fbc76a92051da205242818e3d26c2002c769817f0a8e042a005c0cb240a3b440c0814918523fbc76a82931fe60ef40a68ff51a2e3b1c077800b09d613a45f64149819605241e08c291fde3b54149814d026a3b4c31686010b9e31f20a6c3fb077a3fd468b8ec701de0fa46b880f90016072c0e88e3d029a3872005c03d0296002c344936102ca01ca0a4cbef057e280a080c0cb086a032c08091b501fe3272080c0cb015a021a060c0c1227503ee8a783830562080ca674031846a08dc0188c7a8143101c86c810081373dc486e40919daa199c75f405d9f222f5a014cec501be256a011cc29240a27fc0a2401d82f6069c4ad848f172d00365518ad2800f032c00380230b62001c02e802328fe0074014802d114a035c06a80bb02aa14fc0808f59086a17ec977800d040a03ea02fc08307a2259a003c0230062001a02ec03100ba008c003405d80ba02ec06581a10869017604d8023804600a4016801d147a053c018805d109a02840ac863901f20414116801d006200a44268149005a28f40658091257a049402f41598046028402e822d003a00c401481250625028602e822d003a00c4014884d005a0284a3381a502b9028602e822d0062035c014802d003a28f40bb80f9020a008c0a480cb0123035ca27901b1c5e550410b405f8292032c797847d252d0176011810300be00c406b805d072e11f4092808d832e0ae202ec10501f20f1c02f8023203a017452f8637029200a4016801d147a032c06a8217011a05d4a188f16811b035c06a85551c5e17e202fc031003a00a40168a3d029e18e4421897d00620074014802d147a053c31c884322963d2c52280d701aa02441434023805200b400e8a3d0196053c08180d701aa00c40b480bb00463de431c914b1e964b7c6cf90430bf2017c0468485012601fc21a408d8bea03e40e1405f81aa2ff41658ceb12c5008e06580d701aa00c404681b100be0924011839708fa17e46d381592035017e065814f011a18dc05d8029005a007451e805f03fe07e46cf85a72a4a172c7e5405f829e06cc8018637011a05a4014802d003a28f4081805f0ad2082423e8e8b2995017e06b80bb0366019c31b80cb011a06c49a080d5006200747d68bfd036e017c32580a11f9506de80e899700b906ce0a780cb011a00a4016801d147a035c06a8031072e4b7c3f9943117fa25c20d8c029005a007451e814f01ae0354018835701f60e5c96f8563049250c4821408d8c6e053c014802d003a28f4065810301ae035401881b1011a0e5c96f8563049250c48218f171a5502360818029005a00740d880bb0196400c033808d086a041407c83c7038608140a0826f02fe0bc20d8c0f9037d026e06585b0800b026c0028956835f274c1f189d0835b400c680839e8357313447641a981962f62000d33d000101060208000834f0a7c0004017802e00020d2ca2d0001064e823800083230c2c000418f8aba00020c3d53f0001060664a800082ff3194000417ba82a00020bbcf03000105d690b800082db4974000416ba1d600020b4cf3d0001059e18b800082b7198400041558cbe00020a9c653000105463288000829f193c00041498b3a000209dc5a5000104de2d58000826b1994000413381960b2a097ccf5156104b6253811882230cdc088412b90660cca093cfb700dd0496331800081c7020c071833702d5046605d815e822b0cdc554411398de0322088cab1156e3034559408180de0cbc31b808081570484055410f811a115c08c848c821708dc0044109931a08844bd4107807a01d2080d2f50869))) (q (q (ReplayFast.packedGroup 6 0x44001918900b600bc115839f00b2017c00389e504c6205c010405f8012048c0398a6c80b7000c0b140538052000c00f90fd17160cba014c003003e43f492d901d05fe04ac19d401f803a012406580150022007c92d901d2022382c014808d00a620cc0ca805b03da06e4142405b83c22592029c08d017607ba014c0090006017c1cf8073019a2c4c1208c92803f00740658015003e02ec01489fb011900a60018015003e032c05d809b0be60304a10801d002200240118195032e014c0148aa30245014e7d595410372310a014c197032a059434e89e51a2637cc7508e1b1d7e3b0414780ef0bc5007e05d8029000600540299427003a032c00f805b1d1a1db49f5914480b7480c046401f800600a400a8053073e007c01781ad003a0124008802300be023402d814101c5017e25c8861026e3a1a02dc02900060054029839f035a509c00e80cb032a543c9f5885c80a7101c014c01d0092032c0088009002a000c014805f117a019c02d80530199016e02d80d700220054024805f003a000c20780bb20da02040f6808c80b702ec0338011002a012402f88bd001200a400e80cb0006033427f80538046014c02d8241019d019e00880150092017c45e8009005200740658003004632c40828839065a18c405d84ff019a014c09a823d026e04fc13f806680a7000c011804501be014a033c0cb196200740088009002a000c01188390e7e0cb431b863105be02ec54483890432511c63580e3082e042202fc0cb0012000c011802912b629b44f2812101ba088409b84e101a62d72014c0031be64ff404f8ebe803b007407e8049019632c441c93831c660054a108011000600dc014811d21fa058c198802f073e0ef402ac003004604845898a6d24460222014c0490052013e1de813480530074065801528424e0c0118cb11c6600dc07e8839000618c4316832d0ba232cc0144037800602ec7b8401d80920ef400e8011000604d405d8e5f0c5e11940d7401d8092032c00a80110006013c02a8135017618bc318862d225603fc23294391f2607e41e38037232a436c20c85d500be13fc2f9833b003a05140558ec080bf07e419680a5010a051201bc003017600dc1e081350c5a18c406580150022008c2ea8d850be60484589805f06660cb40cd872d00dd017e0b5813480ab0ef4024c00301b5005605d81690276000c080401180220054a18804900be064c02a405f8022005402494311dde0a0a003c023008a001a02ac3730505012615181a8802b004406580151962290200ac01502a604d405d8003016604dc080401582a604d405d800300910046001801102a602ec09a80cb002a01268a7813b0201005644582851962531a008d4310522064c7c080b28007032c0018011286200540648193004f02cc6588a411f010056001817b0176032c16580151aa60e9c0138143013a3a92013c559014100560088003030208d43d18e911489004600180cb0176400c0a88015004e012402a805f0302529c11986330c6e019c49a801118ee42cc23d810f26ea4bdc4b8405f802a05ec05d80cb286a021a02ac049000605ec065805f02760154719837480bf451c0894055802a021a024c00302f60a8c15480b700aa000c15492b314890056001817b002a055c180847d061204f200ac17b0006156400a914f0776032c722893500220644151804900ab02cc09b80e08093000c0bd85590196391449a808e8023453c157801105fa3dfc19e806702260ccc0009442800f2794762400382f6001c1de8007030e060402480cb00aa222c02f886100123a1c00180a701da04bc065818102f602ec011811901a2371455982bf060a3aa45658cb30b1a34941f7407d82be129c58040038092017c4309003000e061c77a9123019602ec03e8003200a32bc041407d960e2454253815e8007017c003818102f6008c06a811901a23714024805f10c2400c00381871dea448c1058055030205ec2b780bb02a2008c4c68acb25ee3e9c037819b066a000c728807d079103560c380bb20062c0459581870ade0344253945b12b9029e7bb815718d6213202fc0070302276c06589df00aa001c0c3804902f615bc01189d900be082c7cb405f8506177480189cb12ca09a42d6805f0e964fc44428e5d1409017e2ee926680ab001c0c3804900a9001e02480cb017602dc00380d500ab085c78440078176400c0bd80cb004603842d88087080e154c21e927f01f2001c14482850432082c12a8d0900aa06644c8800900be0d6c02d8025014d038605d80cb01ab064c0508086816f05ec05d80cb2869023e05d8cf6809302ec065891b01960604004808f01da2b3c047818101960b2c65880bb02a2400c00a80d51f4e012490189912696000c07b93cd033d023e04780b7056e05ec05d802321da1dc4786926102be034627084e500ce0edc0b6408f816e0adc0bd856f019602ec01189df0bba18143b88f0d139625944eb808f24c102de0c089db030e060459b80cb03022d0c80180cb0302508416580bb0046057c5818acb094e020c06a9383156622f465983048047278c05b80d10196060465882cb004603840048b470176400c59a82211576035448c80e5894e2c2a070ca4129450356909935b1f81008e06880cb0176057c58d848f1616014401140b7816e05a409d80d1817604048018b35074e) (ReplayFast.packedGroup 6 0x20a00bc015022a2c2a008c0bb002a00640b280110062005c015815f003e4fcc19a84a72a21007e00a815f003e005400b815f005e129c581402f805e117400b8031196600640b2801105b20afc0454031802a039408c4017802a02ec0af8017003f129c4e84017805e007c05d815f03b6003c15f80310b0e00540af80c3094e01f400b8afa80630594008801902e638ea00cc0bb002a00640af402f802a04b4583402b802a04b4525401f81760ff200ac015003e00540358010803f0c5400840158176032c010802b00a23fec2368021005601444a1801d0176032c8018465015a007c00a804c803f032c05d802b00a2491c680802112860074871801f200618cc2288047015a4b7c2b1824928c2083c6cc8032805700bc01580cb20062c5a017c035005d00ae05d802b006200ba01ac0bb0063126c0af402f8042020a015c02120062c6c0419003005602ec0af89d303b6161c15f82cd0efa1dec4c28ac30df61d1416c834b1e76039a015c02b20062c44010890f0176126c595402b817602f200dce1704d200ac45e4005819602ec2ee801b156e057c01085dd000a020c2538b06805b139403f40058bba150c01780051966063c07580351321001601680210bba02ec8018005162d00be2ee8a58805b006c2ee8ab68037177c2ee85d705ca117400d80cb015220dc56788bd04d2426404c863500d23ac415280768057382c67c4003a04e000a014c1850005009e0c5800280470634001402182ce000a00fc15b000500760928002801f000c09280bb1ee6000c00f814f0196435444581890306007497d80211962382c7958fdf0542003c153802b0c6a145c196800d065a032c22e8ad31592272c5e68ace8043007c065801d004203c40034021800643540c4801f029e032c4458183004206d40578a8b016a02ec2b28569082a2172010c00321aa053c0c1818925f6007c065888b003a0a14a1880210b4e145c290800321aa007400f82852862032c445818d0176008c1df856706c221ca011c003029e007c86a80bb003a0a14a1880cb1116060c0c492fb0042169c287863303820d040c681d900461a9c1c6885d00ca057c013802909ce123c4f18b97049900a64ad80c6804f14143a18ac9159e272c3a5858712d5008e00190d50196060c0c492fb01762f3a010c14f0a3e3c5200fc0bb003e0c549b0401f949602ec00f80211b460074013826726fe008a013c0bb00ba07aa011c0bb14a1008606580bb0206008406c8c431852291473082048043000c065818d003e02ec1df838d10ba45ec6ee401f803a053c05d80cb24fe0d84205840701ea159a00ec0030176059c9b0401b8196296200cc4a71581005600181670355004618c80028017263c001897d12e209a40b380cb0f7a398c4c885d7039e161c15b8e10801301bc04a4007a862009a001c0bb0092032c0088015000e000c09b83bd042e002407d89bb0252296400a80070046177452a4009800e01240018137042e0ef40088f088007000c00c801b06f211c400e8009240a032c0088015000e03140058ea8803b0064001801b08e211d409a8153002a08dc0748f711bf1006e09a81530c62032c00a80070006008c00d800b003a08dc11a87a30062506ca808f71072a024477280bf1da5007600d8007001200747698243137500760088015000e44ac25c89ba803704d40a9862d0196004400a80030036008a00cc13502a618b40658011002a001c0018023162626fc755801900373a94a138031225603042e784b9008a3ab200cc011002a15242a2800928363ab2008c0070265002e00c89c4800f001c20580070092106400580cb000e32c400180bb0022002400d806300823ab200dc407000d002e0038407000e002c2048edc8017012400384190196000c05d801100820022003c007009206040a980cb000602ec09a80110012007400d83b7001649648a282a500a25344a0c801f23d6028c76e401f800e054c065800b0006004492c82a5026a01241db801d003605cc4e58023276a0a2c08288390302002404884711ed22c4c385854b043e1b7c12b8e9c8017001c0a98135009200841db801b003a0604065888b0022002405d8003004600a400f8ed51d4a002c68b86670482109c75f8d951395007e001800700220024024818102a604d401083b70036032c00e8029003e11c47b48b130e2601cc025854b0d26277c01e8ead058201d2014ced11dba34647648ea9069e3fcc07780608043001c0248153009d006e02481810196508400d401f9d8e3b34238854b1625007605d800309fd006e0038153026a012409b818101960044808918918660f22003c0110006002402480cb003a007c87e8029000e0fdc65881612076058c0b2811b065e006c4f28d131c363a846d4828f01de00e40b781d108123b0200dc861097204dc77a40078006007c0b08029003e0074065801100120054001805300420164a108163005e0e7c00d802d13ca001c74b93fd0b720962016c0091c0a045c536401b8006005400f8049019601640b1802f073e006c016801d1d1a3cac08e942100a600a487e8011043200dc09b805480b3008402981650052007c00e80490022002400a800300b2218425c81371dea058a02cc0cb13ca344c7508e97051e03bc0fa80790d121b7412e85b90be6001a010c0530052007c00e80cb002a)) (q (ReplayFast.packedGroup 5 0x10a003c019000a00440108007140e005c004819b00de456c27287370e721a1c3d09261003600a43348647195629945584009800200441798008800f005400c800500020044010800713922aa44d88ab30052004c00480f11d0d004e0cd806f22b6139439c87a10cdd001e00a949b000a000400c8011002600240d1800719822c044e881f32a2100267ac800880270bcc00040099d26526c010803310de438404c4005802a000400c801100422964002852b22ba3bd47438ab7160e0cdc4c88acf0176057c0038e930739001e0cd8126800b00440108ab713222cec00889df00020064010821301e22d0c0768337000a44fc175879d0c4e0b4c3a6854d159e3c044744001800229644c88007001204c459d4009802a001c000899114b22b3c01880191676117457a91f70a7602ec5a18cb30c66146c0098008800f00044c88a59159e00c40088df713be00640108ab708ba051c5a1814f001e001c05a85ad0fba02c47798f810339001e00a80011322004452c8acf0062117400c89df00422adc0a38b4301762cc42958df7160e123c58b8007003e10d2000c01500320044010802b005e11742ed80010b0e29941828a430ee625ec554874b021a51e45534001805e11740158019002200840118001159200348fb89b11595008e4c5897b23ee00ec4c6400180020064017845d0bb600ac15f8011004200d48fb81310a7602ec036856d0c6a057c0118027011607349768af2806b004400c802f08ba00ac0108ab10c8e0cdc1c8402fa12e02a4017800100622b22017c0a900560afc00880210b0e00bc5bc80bb00620cec0068def1d5d00c60088021112e382c079402f8b0e02a415f80190022008452182cb148a0cdc18289b11d5e175c52a901d24b6003c28f80bb007e10ea000ca53148a25c484b8000805700644b289bb139600ac4ec9097026202ec22e89cf02be4bb403780b8805700444e589bb0032008450389c9006202ec0af802b005d00c6002802913b500be32390d080570054008802113a214ac4e58965293626ec04b857113b6001c02b807b091e274a014c5d70bb6251a00fc01100f60e3c69d401b866e2aca00cc01f0022297401080bb132a006480e8e0b24b616b421d4019932a007c5a8801113c6006c59f8587003211740108abb00762d1c05d8ad302be003c1be83ad19623eec01583450f7200a48f3402b9776009c0e680930585007e4f18b510032117400d8b3f0b0e082c8b8874b0ee60b3200dc01113c62d4400c845d00422aec01d80f1168d006682a8ad316a200444f18b3f14ba008455d801b04d2175c53287750e9a32645a38e630a3e50640e740118022) (q (ReplayFast.packedGroup 3 0x262c2c390d08003000c4be897100020cd40048213000e4ec441f4009866a00640088021000625ec3238965000a0004105898b0b0e00244be89712816263c01282e7005a3d72004c0150022000c4b280051316161c010801913060004105898106da502c0058110800f000c19a8011004225ec00c800500024ec400a89710426066c4be93051306330443a807104d213948ad898f0e721e8499c40038a020004001821720aa33da001c501000a000400c80110042001c4e5833b001a26c4565800f001232246f78c291f5a06f4001824c8013003c07880110042001c006816b0676272c00280011592161c1258ee909a2) (ReplayFast.packedGroup 1 0xcb003a0464002801900220084001897112fa25944bd8647000226c44c6802901e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31782 : (runProg 6 (evenMask 217) (s31782,get4 s31782 0) p31782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h79 h84 h90 h96 h98 h104 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s31782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4258 u26 26) u29 29) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5136 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z5755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z7258,Z2885,Z2885⟩⟩,⟨⟨(R Z188 u84 84),Z4543,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1123 u94 94),(R Z5274 u22 22),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2233,(R Z5849 u127 127),Z2233,Z2233⟩,⟨Z3323,(R Z7594 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4785 u26 26) u29 29) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1381,(R (R Z5376 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2454,Z6811,Z2454,Z2454⟩,⟨Z3633,Z7852,Z3633,Z3633⟩⟩,⟨⟨Z577,(R (R (R Z4941 u14 14) u26 26) u90 90),Z577,Z577⟩,⟨Z1789,(R Z5493 u127 127),Z1789,Z1789⟩,⟨Z2676,Z7016,Z2676,Z2676⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4284 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5167 u84 84),Z926,Z926⟩,⟨(R u104 Z2062 104),(R Z5778 u127 127),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2940 57),(R Z7360 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4611,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R (R Z5311 u22 22) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2252 44),Z6724,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3384,(R Z7688 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),Z4840,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5392 u26 26) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u121 Z2547 121),Z6849,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩,⟨⟨(R Z625 u29 29),(R (R Z5011 u14 14) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1818,(R Z5578 u29 29),Z1818,Z1818⟩,⟨Z2697,(R Z7097 u28 28),Z2697,Z2697⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R (R Z5191 u84 84) u127 127),Z976,Z976⟩,⟨Z2083,Z5799,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z7450 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4671 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u32 Z1202 32),(R (R (R Z5330 u26 26) u29 29) u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,⟨Z3430,(R Z7738 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z490 u90 90),Z4869,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5408 u26 26) u90 90),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6923,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3756⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5065 u22 22) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1871,Z5680,Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),Z7195,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4394 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5210 u22 22),Z1051,Z1051⟩,⟨(R u44 Z2151 44),Z5821,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 Z3104 128),Z7520,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R (R Z5358 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z6783 u28 28),Z2401,Z2401⟩,⟨Z3521,(R Z7769 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R Z544 u79 79),Z4901,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1714,(R Z5428 u29 29),Z1714,Z1714⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩,Z3805⟩,⟨⟨Z797,(R (R (R Z5086 u26 26) u84 84) u90 90),Z797,Z797⟩,⟨Z1921,Z5712,Z1921,Z1921⟩,⟨Z2848,Z7235,Z2848,Z2848⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4268 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R Z5150 u84 84),Z859,Z859⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5759,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7265 u98 98),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z4572,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5282 u22 22),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2239 u108 108),Z5855,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R Z7605 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4790 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R (R Z5380 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u104 Z2489 104),(R Z6829 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3642⟩,⟨⟨Z584,(R (R (R Z4945 u14 14) u26 26) u90 90),Z584,Z584⟩,⟨Z1794,(R Z5507 u127 127),Z1794,Z1794⟩,⟨Z2680,Z7026,Z2680,Z2680⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4292 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R Z5173 u84 84),Z954,Z954⟩,⟨(R u104 Z2070 104),(R Z5782 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2947 57),Z7409,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z285,Z4623,Z285,Z285⟩,⟨(R u71 Z1167 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2256 44),Z6734,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3390,(R Z7694 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z462 u14 14),(R Z4848 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1487,(R (R (R Z5396 u26 26) u90 90) u127 127),Z1487,Z1487⟩,⟨Z2556,(R Z6861 u98 98),Z2556,Z2556⟩,Z3725⟩,⟨⟨Z644,(R Z5022 u14 14),Z644,Z644⟩,⟨(R u44 Z1826 44),Z5656,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2704,(R Z7128 u28 28),Z2704,Z2704⟩,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4343,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,(R (R (R Z5197 u22 22) u26 26) u90 90),Z983,Z983⟩,⟨(R u57 Z2102 57),Z5803,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),Z7459,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4711,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5334 u26 26) u29 29) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6756 u98 98),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,(R (R Z7745 u28 28) u98 98),Z3446,Z3446⟩⟩,⟨⟨Z514,Z4873,Z514,Z514⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5412 u26 26) u90 90),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2623,Z6930,Z2623,Z2623⟩,Z3775⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1897,Z5689,Z1897,Z1897⟩,⟨Z2758,Z7201,Z2758,Z2758⟩,(R (R (R Z4060 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4414 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R (R Z5227 u22 22) u29 29),Z1058,Z1058⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z5835,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7529 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4763 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5362 u26 26) u90 90) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2408,Z6791,Z2408,Z2408⟩,⟨Z3546,Z7794,Z3546,Z3546⟩⟩,⟨⟨Z548,(R (R Z4912 u14 14) u84 84),Z548,Z548⟩,⟨Z1724,Z5451,Z1724,Z1724⟩,⟨Z2663,Z6980,Z2663,Z2663⟩,Z3821⟩,⟨⟨(R Z806 u79 79),(R Z5093 u84 84),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨Z2855,Z7241,Z2855,Z2855⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4274 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5154 u84 84),Z897,Z897⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 (R u104 Z2912 104) 128),Z7276,(R u128 (R u104 Z2912 104) 128),(R u128 (R u104 Z2912 104) 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4586 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5292 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2244 44),Z5866,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3357,Z7631,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4794 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5384 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z6837,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4949 u14 14) u26 26) u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1802,(R (R Z5541 u29 29) u127 127),Z1802,Z1802⟩,⟨Z2684,Z7039,Z2684,Z2684⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4298 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5180 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2074 104),(R Z5787 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2957 121),Z7421,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R Z4646 u127 127),Z291,Z291⟩,⟨(R u71 Z1174 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2260 44),Z6739,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3417,(R Z7705 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z473,Z4860,Z473,Z473⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5400 u26 26) u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6901,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R Z651 u79 79),(R (R Z5041 u14 14) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u44 Z1833 44),Z5667,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2715 u84 84),Z7162,(R Z2715 u84 84),(R Z2715 u84 84)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4366 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z994 u28 28),(R (R (R Z5201 u22 22) u26 26) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5810 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z7468,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4733 u14 14) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5338 u26 26) u29 29) u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2334,Z6766,Z2334,Z2334⟩,⟨Z3489,(R Z7751 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z519,Z4877,Z519,Z519⟩,⟨(R u1 Z1666 1),(R (R (R Z5416 u26 26) u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,Z6937,Z2644,Z2644⟩,Z3782⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1903,Z5695,Z1903,Z1903⟩,⟨(R (R Z2767 u118 118) u125 125),Z7216,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4099 u14 14)⟩⟩,⟨⟨⟨Z162,Z4486,Z162,Z162⟩,⟨Z1070,(R Z5249 u22 22),Z1070,Z1070⟩,⟨(R u44 Z2194 44),Z5841,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7568 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4772 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R (R Z5366 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2428,Z6799,Z2428,Z2428⟩,⟨Z3572,(R Z7802 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1734,(R Z5463 u127 127),Z1734,Z1734⟩,⟨Z2667,(R Z6994 u28 28),Z2667,Z2667⟩,Z3826⟩,⟨⟨(R u1 Z814 1),(R (R Z5105 u29 29) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5744,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2864,Z7247,Z2864,Z2864⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4279 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5159 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2057 104),Z5774,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u128 Z2922 128),(R Z7322 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4595,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5303 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2248 44),(R Z5872 u127 127),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3375,(R Z7649 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5388 u26 26) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2538 121),(R Z6845 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨(R Z598 u108 108),(R (R Z4973 u14 14) u29 29),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1814,(R (R Z5558 u29 29) u127 127),Z1814,Z1814⟩,⟨Z2692,Z7044,Z2692,Z2692⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4306 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z5185 u84 84),Z969,Z969⟩,⟨(R u104 Z2079 104),Z5794,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7441,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z295,Z4659,Z295,Z295⟩,⟨(R u32 Z1187 32),(R (R Z5325 u26 26) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u44 Z2265 44),Z6746,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3424,Z7717,Z3424,Z3424⟩⟩,⟨⟨Z484,Z4865,Z484,Z484⟩,⟨Z1590,(R (R Z5404 u26 26) u90 90),Z1590,Z1590⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6911,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3739⟩,⟨⟨Z689,(R (R Z5046 u14 14) u127 127),Z689,Z689⟩,⟨(R u104 Z1851 104),Z5672,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2719,Z7190,Z2719,Z2719⟩,Z4014⟩⟩,⟨⟨⟨Z88,(R Z4383 u29 29),Z88,Z88⟩,⟨(R Z1046 u22 22),(R (R (R Z5205 u22 22) u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2126 121),(R Z5815 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),(R Z7491 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4743 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R (R Z5354 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6777,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3505,(R Z7757 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z535,Z4887,Z535,Z535⟩,⟨(R u65 Z1701 65),(R Z5422 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z6962,Z2649,Z2649⟩,Z3799⟩,⟨⟨Z758,(R (R (R Z5082 u26 26) u84 84) u90 90),Z758,Z758⟩,⟨Z1911,Z5705,Z1911,Z1911⟩,⟨Z2826,Z7227,Z2826,Z2826⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z4510 u127 127),Z166,Z166⟩,⟨Z1103,(R (R Z5257 u22 22) u127 127),Z1103,Z1103⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4779 u22 22),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1374,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1374,Z1374⟩,⟨(R Z2449 u79 79),Z6807,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3615,Z7831,Z3615,Z3615⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4930 u14 14) u22 22),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1765,(R Z5480 u127 127),Z1765,Z1765⟩,⟨Z2671,(R Z7000 u28 28),Z2671,Z2671⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R (R Z5112 u29 29) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2875 u127 127),(R Z7254 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4215 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4259 u26 26) u29 29) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5141 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z5756,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7262,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z189,(R Z4551 u127 127),Z189,Z189⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5275 u22 22),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2236 u108 108),(R Z5851 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,(R Z7595 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4787 u26 26) u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1384,(R (R Z5377 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u44 Z2461 44),Z6815,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3635⟩,⟨⟨Z578,(R (R (R Z4942 u14 14) u26 26) u90 90),Z578,Z578⟩,⟨Z1790,Z5496,Z1790,Z1790⟩,⟨Z2677,Z7019,Z2677,Z2677⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4286 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z5170 u84 84),Z938,Z938⟩,⟨(R u104 Z2067 104),Z5779,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2941 57),Z7398,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z270 u22 22),Z4614,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1161 71),(R (R (R Z5313 u26 26) u29 29) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2253 44),Z6725,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3385,(R (R Z7689 u28 28) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z436,Z4842,Z436,Z436⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5393 u26 26) u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2548 121),Z6854,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨Z631,(R Z5014 u14 14),Z631,Z631⟩,⟨(R u44 Z1820 44),(R (R Z5580 u29 29) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2698,(R Z7118 u28 28),Z2698,Z2698⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R (R (R Z5193 u22 22) u26 26) u90 90),Z977,Z977⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),(R Z7451 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4683,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u22 22),(R (R (R Z5331 u26 26) u29 29) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2310,Z6753,Z2310,Z2310⟩,⟨Z3441,(R Z7739 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z491 u90 90),Z4870,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5409 u26 26) u90 90),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2613,Z6925,Z2613,Z2613⟩,Z3759⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5066 u22 22) u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1879,(R Z5686 u127 127),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z7196,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4399 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R Z5215 u22 22),Z1053,Z1053⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5827 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u128 Z3115 128),(R Z7522 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4758 u84 84),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1282 u90 90),(R (R Z5359 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2402,Z6784,Z2402,Z2402⟩,⟨Z3524,(R Z7775 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1715,Z5448,Z1715,Z1715⟩,⟨Z2660,Z6973,Z2660,Z2660⟩,Z3806⟩,⟨⟨Z799,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z799,Z799⟩,⟨Z1922,Z5713,Z1922,Z1922⟩,⟨Z2850,Z7236,Z2850,Z2850⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4270 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5151 u84 84),Z864,Z864⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5760 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u128 Z2909 128),(R Z7266 u98 98),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z194,Z4576,Z194,Z194⟩,⟨Z1129,(R Z5283 u22 22),Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z5860,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,Z7615,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4791 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1388,Z1388⟩,⟨(R u128 Z2490 128),Z6830,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3644⟩,⟨⟨Z586,(R (R (R Z4946 u14 14) u26 26) u90 90),Z586,Z586⟩,⟨Z1796,(R Z5508 u127 127),Z1796,Z1796⟩,⟨Z2681,Z7034,Z2681,Z2681⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4294 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R Z5176 u84 84),Z956,Z956⟩,⟨(R u104 Z2071 104),Z5783,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7412,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z287,Z4627,Z287,Z287⟩,⟨(R u71 Z1169 71),(R (R Z5318 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2257 44),Z6735,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3412,(R Z7695 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z464 u26 26),Z4850,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1490,(R (R Z5397 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2560,Z6866,Z2560,Z2560⟩,Z3727⟩,⟨⟨(R Z646 u79 79),(R Z5024 u14 14),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u44 Z1827 44),Z5663,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2706,(R Z7135 u28 28),Z2706,Z2706⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R (R (R Z5198 u22 22) u26 26) u90 90),Z986,Z986⟩,⟨(R u121 Z2112 121),Z5805,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),(R Z7461 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4726 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5335 u26 26) u29 29) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,(R (R Z7746 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨Z515,Z4874,Z515,Z515⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5413 u26 26) u90 90),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2632,Z6931,Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨Z2761,Z7202,Z2761,Z2761⟩,(R Z4083 u14 14)⟩⟩,⟨⟨⟨Z141,(R (R Z4418 u29 29) u127 127),Z141,Z141⟩,⟨Z1062,(R (R Z5228 u22 22) u29 29),Z1062,Z1062⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5836 u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7530 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4766 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R (R Z5363 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2411,Z6793,Z2411,Z2411⟩,⟨Z3547,Z7796,Z3547,Z3547⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4914 u14 14) u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1726,Z5452,Z1726,Z1726⟩,⟨Z2664,Z6981,Z2664,Z2664⟩,Z3823⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5094 u84 84),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5722,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2857,Z7242,Z2857,Z2857⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4275 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5155 u84 84),Z909,Z909⟩,⟨(R u71 Z2021 71),Z5771,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 Z2913 128),Z7281,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4587 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5293 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2245 44),(R Z5868 u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3359,Z7632,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4795 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R (R Z5385 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u57 Z2512 57),(R Z6839 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4950 u14 14) u26 26) u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1805,(R Z5542 u29 29),Z1805,Z1805⟩,⟨Z2685,Z7040,Z2685,Z2685⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4302 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5181 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2075 104),(R Z5788 u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z2961 121),Z7427,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R Z4647 u127 127),Z292,Z292⟩,⟨(R u71 Z1175 71),(R (R Z5322 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2261 44),(R Z6740 u98 98),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3418,(R Z7711 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z477,Z4861,Z477,Z477⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5401 u26 26) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6904,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3735⟩,⟨⟨Z679,(R Z5042 u14 14),Z679,Z679⟩,⟨Z1834,Z5668,Z1834,Z1834⟩,⟨(R Z2716 u84 84),Z7171,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3996 u29 29)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4367 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5202 u22 22) u26 26) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2121 121),Z5812,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z7472,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4734 u14 14) u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R (R (R (R Z5339 u26 26) u29 29) u90 90) u127 127),Z1235,Z1235⟩,⟨Z2336,Z6768,Z2336,Z2336⟩,⟨Z3498,(R Z7752 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z522,(R Z4882 u127 127),Z522,Z522⟩,⟨(R u1 Z1672 1),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z6939,Z2645,Z2645⟩,Z3784⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1905,Z5696,Z1905,Z1905⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7217 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨Z163,Z4494,Z163,Z163⟩,⟨Z1072,(R Z5250 u22 22),Z1072,Z1072⟩,⟨(R u44 Z2196 44),(R Z5842 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7578 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4774 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R (R Z5368 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2429,Z6803,Z2429,Z2429⟩,⟨Z3574,(R Z7806 u98 98),Z3574,Z3574⟩⟩,⟨⟨Z557,(R (R (R Z4923 u14 14) u22 22) u29 29),Z557,Z557⟩,⟨Z1735,(R Z5472 u127 127),Z1735,Z1735⟩,⟨Z2668,(R Z6995 u28 28),Z2668,Z2668⟩,Z3827⟩,⟨⟨(R u1 Z817 1),(R (R Z5106 u29 29) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1954 104),Z5745,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2872 u127 127),(R Z7248 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R (R Z4190 u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4280 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5160 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z2058 104),Z5775,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u104 Z2923 104),(R Z7353 u28 28),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4602,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5304 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2249 44),Z6714,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3376,(R Z7650 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),Z4803,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5389 u26 26) u90 90) u127 127),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2541 121),(R Z6846 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨Z599,(R (R Z4977 u14 14) u29 29),Z599,Z599⟩,⟨Z1815,(R (R Z5571 u29 29) u127 127),Z1815,Z1815⟩,⟨Z2693,Z7051,Z2693,Z2693⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4307 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5187 u84 84),Z971,Z971⟩,⟨(R u104 Z2080 104),Z5796,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z3019 57),Z7442,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,Z4663,Z296,Z296⟩,⟨(R u32 Z1191 32),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u44 Z2266 44),Z6747,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3425,Z7730,Z3425,Z3425⟩⟩,⟨⟨(R Z487 u90 90),Z4866,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5405 u26 26) u90 90),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6915,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3750⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1854,Z5673,Z1854,Z1854⟩,⟨Z2735,(R Z7192 u28 28),Z2735,Z2735⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4386 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z5206 u22 22) u26 26) u90 90),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2128 121),(R Z5816 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7499,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4745 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R (R Z5355 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6779,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3512,(R Z7766 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z540 u79 79),(R Z4888 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1703 65),(R Z5424 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6965,Z2652,Z2652⟩,Z3800⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1914,(R Z5707 u127 127),Z1914,Z1914⟩,⟨Z2827,Z7229,Z2827,Z2827⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z178,(R Z4511 u127 127),Z178,Z178⟩,⟨Z1105,(R Z5258 u22 22),Z1105,Z1105⟩,⟨Z2228,(R Z5846 u127 127),Z2228,Z2228⟩,⟨Z3318,(R (R Z7589 u28 28) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z365 71),(R Z4782 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,(R (R Z5373 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6808 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3619,Z7832,Z3619,Z3619⟩⟩,⟨⟨Z573,(R (R (R Z4937 u14 14) u26 26) u90 90),Z573,Z573⟩,⟨Z1773,Z5486,Z1773,Z1773⟩,⟨Z2673,Z7003,Z2673,Z2673⟩,Z3831⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5114 u29 29) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z5751 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u127 127),(R Z7255 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4231 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4260 u26 26) u29 29) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5144 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5757,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7263,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z4554,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5277 u22 22),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2237 u108 108),(R Z5852 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R Z7596 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4788 u26 26) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1385,(R (R Z5378 u26 26) u90 90),Z1385,Z1385⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6816,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3637⟩,⟨⟨Z580,(R (R (R Z4943 u14 14) u26 26) u90 90),Z580,Z580⟩,⟨Z1792,(R Z5498 u127 127),Z1792,Z1792⟩,⟨Z2678,Z7020,Z2678,Z2678⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4288 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5171 u84 84) u127 127),Z940,Z940⟩,⟨(R u104 Z2068 104),Z5780,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2945 57),Z7400,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4618 u127 127),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u71 Z1163 71),(R (R Z5315 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2254 44),Z6731,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3386,(R Z7690 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z440,Z4845,Z440,Z440⟩,⟨Z1484,(R (R Z5394 u26 26) u90 90),Z1484,Z1484⟩,⟨(R u121 Z2550 121),(R Z6856 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨Z632,(R Z5015 u14 14),Z632,Z632⟩,⟨Z1821,Z5653,Z1821,Z1821⟩,⟨Z2700,Z7121,Z2700,Z2700⟩,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),Z980,Z980⟩,⟨(R u57 Z2089 57),(R Z5801 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),(R Z7452 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4691 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1212,(R (R (R Z5332 u26 26) u29 29) u90 90),Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6754 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,(R Z7740 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z492 u90 90),Z4871,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5410 u26 26) u90 90),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2619,Z6926,Z2619,Z2619⟩,Z3762⟩,⟨⟨(R u7 Z707 7),(R (R Z5068 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,Z5687,Z1893,Z1893⟩,⟨(R Z2745 u61 61),Z7199,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4407 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z5218 u22 22),Z1054,Z1054⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z5830,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7524 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z334,(R Z4761 u84 84),Z334,Z334⟩,⟨Z1341,(R (R Z5360 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2404,(R Z6785 u98 98),Z2404,Z2404⟩,⟨Z3525,Z7779,Z3525,Z3525⟩⟩,⟨⟨Z546,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),Z546,Z546⟩,⟨Z1718,Z5449,Z1718,Z1718⟩,⟨Z2661,Z6976,Z2661,Z2661⟩,Z3808⟩,⟨⟨Z802,(R (R Z5088 u29 29) u84 84),Z802,Z802⟩,⟨Z1923,Z5714,Z1923,Z1923⟩,⟨Z2852,(R Z7238 u28 28),Z2852,Z2852⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4271 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z868,(R Z5152 u84 84),Z868,Z868⟩,⟨(R u71 Z2016 71),Z5761,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u104 Z2910 104),(R Z7269 u98 98),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4582,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5286 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,Z5864,Z2241,Z2241⟩,⟨Z3353,Z7616,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4792 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5382 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u128 (R u104 Z2500 104) 128),(R Z6831 u98 98),(R u128 (R u104 Z2500 104) 128),(R u128 (R u104 Z2500 104) 128)⟩,Z3645⟩,⟨⟨Z589,(R (R (R Z4947 u14 14) u26 26) u90 90),Z589,Z589⟩,⟨Z1797,(R Z5532 u29 29),Z1797,Z1797⟩,⟨Z2682,Z7035,Z2682,Z2682⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4295 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5177 u84 84) u127 127),Z958,Z958⟩,⟨(R u104 Z2072 104),(R Z5785 u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,Z4635,Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R Z5319 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2258 44),Z6737,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3413,(R Z7696 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z467,Z4856,Z467,Z467⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5398 u26 26) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2576,Z6867,Z2576,Z2576⟩,Z3729⟩,⟨⟨(R Z647 u79 79),(R Z5036 u14 14),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1828,Z5665,Z1828,Z1828⟩,⟨Z2709,(R Z7145 u98 98),Z2709,Z2709⟩,(R (R Z3985 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4358,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R (R Z5199 u22 22) u26 26) u90 90),Z989,Z989⟩,⟨(R u121 Z2115 121),(R Z5806 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R Z7466 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4727 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5336 u26 26) u29 29) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2321 u61 61),Z6761,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3471,(R (R Z7747 u28 28) u98 98),Z3471,Z3471⟩⟩,⟨⟨Z517,(R Z4875 u127 127),Z517,Z517⟩,⟨Z1659,(R (R (R Z5414 u26 26) u90 90) u127 127),Z1659,Z1659⟩,⟨Z2635,Z6934,Z2635,Z2635⟩,Z3778⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1900,(R Z5692 u127 127),Z1900,Z1900⟩,⟨Z2764,Z7204,Z2764,Z2764⟩,(R Z4086 u14 14)⟩⟩,⟨⟨⟨Z157,Z4473,Z157,Z157⟩,⟨Z1064,(R (R (R Z5234 u22 22) u29 29) u127 127),Z1064,Z1064⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R Z5837 u127 127),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7537,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4768 u22 22) u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R (R Z5364 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,Z6795,Z2413,Z2413⟩,⟨Z3550,(R Z7797 u98 98),Z3550,Z3550⟩⟩,⟨⟨Z551,(R (R Z4916 u14 14) u84 84),Z551,Z551⟩,⟨Z1729,(R Z5453 u127 127),Z1729,Z1729⟩,⟨Z2665,(R Z6992 u28 28),Z2665,Z2665⟩,Z3824⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5095 u84 84),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5724 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2858,Z7245,Z2858,Z2858⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4277 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5772,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u104 Z2914 104),Z7290,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4590,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5295 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2246 44),Z5869,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4796 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R (R Z5386 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u57 Z2518 57),(R (R Z6840 u28 28) u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R Z596 u108 108),(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1808,(R Z5548 u29 29),Z1808,Z1808⟩,⟨Z2686,Z7042,Z2686,Z2686⟩,Z3875⟩⟩,⟨⟨⟨Z35,(R (R Z4303 u26 26) u90 90),Z35,Z35⟩,⟨(R Z967 u84 84),(R Z5183 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2077 104),Z5790,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z2962 121),(R Z7434 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,Z4650,Z293,Z293⟩,⟨Z1177,(R (R Z5323 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u44 Z2262 44),Z6741,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3420,Z7715,Z3420,Z3420⟩⟩,⟨⟨Z479,Z4863,Z479,Z479⟩,⟨Z1553,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1553,Z1553⟩,⟨(R (R Z2586 u54 54) u58 58),Z6905,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3737⟩,⟨⟨Z680,(R Z5044 u14 14),Z680,Z680⟩,⟨(R u44 Z1838 44),Z5670,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2717 u84 84),Z7173,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4379 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R (R Z5203 u22 22) u26 26) u90 90),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z5813 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z7473,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4735 u14 14) u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1250 57),(R (R Z5352 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2339,Z6770,Z2339,Z2339⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z523,Z4884,Z523,Z523⟩,⟨(R u65 Z1698 65),(R Z5420 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6940,Z2646,Z2646⟩,Z3787⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1908,Z5700,Z1908,Z1908⟩,⟨(R (R Z2770 u118 118) u125 125),Z7220,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨Z164,Z4498,Z164,Z164⟩,⟨Z1074,(R Z5251 u22 22),Z1074,Z1074⟩,⟨(R u44 Z2198 44),Z5843,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7579,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4775 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R (R Z5370 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2432,Z6804,Z2432,Z2432⟩,⟨Z3575,Z7821,Z3575,Z3575⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4925 u14 14) u22 22),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1736,Z5475,Z1736,Z1736⟩,⟨Z2669,(R Z6998 u28 28),Z2669,Z2669⟩,Z3828⟩,⟨⟨(R u1 Z823 1),(R (R Z5107 u29 29) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5746 u127 127),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R Z2873 u127 127),(R Z7250 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4282 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5163 u84 84),Z917,Z917⟩,⟨(R u104 Z2059 104),Z5776,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u128 (R u104 Z2924 104) 128),(R Z7355 u28 28),(R u128 (R u104 Z2924 104) 128),(R u128 (R u104 Z2924 104) 128)⟩⟩,⟨⟨Z247,Z4607,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5307 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2250 44),Z6718,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3378,(R Z7651 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),Z4838,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5390 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u121 Z2542 121),(R Z6847 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4978 u14 14) u29 29) u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1816,(R Z5574 u29 29),Z1816,Z1816⟩,⟨Z2694,(R Z7072 u28 28),Z2694,Z2694⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4308 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5189 u84 84) u127 127),Z973,Z973⟩,⟨(R u104 Z2081 104),Z5797,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z3020 57),(R Z7446 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4666,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u32 Z1199 32),(R (R (R Z5328 u26 26) u29 29) u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u44 Z2267 44),Z6749,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3427,(R (R Z7733 u28 28) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z488,(R Z4867 u127 127),Z488,Z488⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5406 u26 26) u90 90),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2610 u98 98) u122 122),Z6920,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3752⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5063 u22 22) u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u104 Z1863 104),Z5678,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7193,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4388 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2131,Z5817,Z2131,Z2131⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7500,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4747 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R Z5356 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6780,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3517,(R Z7767 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z541 u79 79),Z4889,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1704 65),(R Z5425 u29 29),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6968,Z2655,Z2655⟩,Z3801⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1919,Z5709,Z1919,Z1919⟩,⟨Z2830,Z7231,Z2830,Z2830⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z182,Z4523,Z182,Z182⟩,⟨Z1108,(R Z5268 u22 22),Z1108,Z1108⟩,⟨Z2230,Z5847,Z2230,Z2230⟩,⟨Z3319,(R Z7590 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4783 u22 22) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,(R (R Z5374 u26 26) u90 90),Z1378,Z1378⟩,⟨(R (R Z2451 u79 79) u127 127),Z6809,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3620,Z7840,Z3620,Z3620⟩⟩,⟨⟨Z574,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),Z574,Z574⟩,⟨Z1787,(R Z5487 u127 127),Z1787,Z1787⟩,⟨Z2674,Z7007,Z2674,Z2674⟩,Z3832⟩,⟨⟨(R u65 Z847 65),(R Z5132 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z5753,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2877 u127 127),(R Z7256 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4266 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5148 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5758,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7264,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z4562,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5278 u22 22),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2238 u108 108),Z5854,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3335,Z7603,Z3335,Z3335⟩⟩,⟨⟨Z387,(R (R Z4789 u26 26) u90 90),Z387,Z387⟩,⟨Z1386,(R (R Z5379 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u128 (R u104 Z2488 104) 128),Z6817,(R u128 (R u104 Z2488 104) 128),(R u128 (R u104 Z2488 104) 128)⟩,Z3641⟩,⟨⟨Z583,(R (R (R Z4944 u14 14) u26 26) u90 90),Z583,Z583⟩,⟨Z1793,(R Z5502 u127 127),Z1793,Z1793⟩,⟨Z2679,Z7024,Z2679,Z2679⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4291 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R Z5172 u84 84),Z942,Z942⟩,⟨(R u104 Z2069 104),Z5781,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z2946 57),Z7404,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z284,(R Z4619 u127 127),Z284,Z284⟩,⟨(R u71 Z1165 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2255 44),Z6733,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3388,(R Z7691 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4847,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1485,(R (R Z5395 u26 26) u90 90),Z1485,Z1485⟩,⟨(R u121 Z2551 121),(R Z6860 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨Z635,(R Z5019 u14 14),Z635,Z635⟩,⟨Z1822,Z5654,Z1822,Z1822⟩,⟨Z2703,Z7127,Z2703,Z2703⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4335,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R (R (R Z5196 u22 22) u26 26) u90 90),Z982,Z982⟩,⟨(R u57 Z2095 57),Z5802,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z7454,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4698,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1224,(R (R (R Z5333 u26 26) u29 29) u90 90),Z1224,Z1224⟩,⟨(R (R Z2318 u46 46) u61 61),Z6755,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R (R Z7741 u28 28) u98 98),Z3445,Z3445⟩⟩,⟨⟨Z493,Z4872,Z493,Z493⟩,⟨(R u32 Z1614 32),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2620,Z6929,Z2620,Z2620⟩,Z3763⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,Z5688,Z1894,Z1894⟩,⟨Z2757,Z7200,Z2757,Z2757⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4411 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z5223 u22 22) u29 29),Z1056,Z1056⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5831 u127 127),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3231,(R Z7528 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),(R Z4762 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5361 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2407,Z6786,Z2407,Z2407⟩,⟨Z3545,Z7781,Z3545,Z3545⟩⟩,⟨⟨Z547,(R (R Z4911 u14 14) u84 84),Z547,Z547⟩,⟨Z1723,Z5450,Z1723,Z1723⟩,⟨Z2662,Z6979,Z2662,Z2662⟩,Z3818⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5092 u84 84),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1924,(R Z5716 u127 127),Z1924,Z1924⟩,⟨Z2854,(R Z7240 u98 98),Z2854,Z2854⟩,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4273 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5153 u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2911,Z7275,Z2911,Z2911⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4585 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5289 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2243 44),(R Z5865 u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3355,Z7630,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4793 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1390,(R (R Z5383 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2507,Z6832,Z2507,Z2507⟩,Z3647⟩,⟨⟨Z593,(R (R (R Z4948 u14 14) u26 26) u90 90),Z593,Z593⟩,⟨Z1799,(R Z5534 u29 29),Z1799,Z1799⟩,⟨Z2683,Z7038,Z2683,Z2683⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4296 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5178 u84 84),Z961,Z961⟩,⟨(R u104 Z2073 104),Z5786,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,Z4639,Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2259 44),(R Z6738 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3415,Z7703,Z3415,Z3415⟩⟩,⟨⟨Z470,Z4859,Z470,Z470⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5399 u26 26) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6883,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3732⟩,⟨⟨(R Z649 u79 79),(R Z5038 u14 14),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u44 Z1832 44),Z5666,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2714 u84 84),Z7155,(R Z2714 u84 84),(R Z2714 u84 84)⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4359,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5200 u22 22) u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2117 121),Z5809,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),(R Z7467 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4730 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5337 u26 26) u29 29) u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2332,Z6765,Z2332,Z2332⟩,⟨Z3472,(R Z7748 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z518,Z4876,Z518,Z518⟩,⟨(R u1 Z1663 1),(R (R Z5415 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z6936 u28 28),Z2642,Z2642⟩,Z3780⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1902,Z5693,Z1902,Z1902⟩,⟨(R (R Z2766 u118 118) u125 125),Z7212,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4094 u14 14)⟩⟩,⟨⟨⟨Z160,Z4478,Z160,Z160⟩,⟨Z1067,(R Z5248 u22 22),Z1067,Z1067⟩,⟨Z2189,Z5838,Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),Z7566,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4770 u22 22) u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1366 u28 28),(R (R Z5365 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2423,(R Z6796 u28 28),Z2423,Z2423⟩,⟨Z3551,(R Z7801 u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4919 u14 14) u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1731,Z5454,Z1731,Z1731⟩,⟨Z2666,(R (R Z6993 u28 28) u98 98),Z2666,Z2666⟩,Z3825⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5104 u29 29) u84 84),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5735,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2863,Z7246,Z2863,Z2863⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4278 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5158 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5773 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 (R u104 Z2921 104) 128),Z7298,(R u128 (R u104 Z2921 104) 128),(R u128 (R u104 Z2921 104) 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4594,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5302 u22 22) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2247 44),(R Z5871 u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3373,(R Z7643 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4797 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1430,(R (R Z5387 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u121 Z2535 121),(R Z6841 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R Z597 u108 108),(R (R Z4952 u14 14) u29 29),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1813,(R (R Z5550 u29 29) u127 127),Z1813,Z1813⟩,⟨Z2689,(R Z7043 u28 28),Z2689,Z2689⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4304 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5184 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z2078 104),Z5793,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2963 121),Z7437,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4654,Z294,Z294⟩,⟨Z1182,(R (R Z5324 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u44 Z2264 44),Z6745,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3422,Z7716,Z3422,Z3422⟩⟩,⟨⟨Z481,Z4864,Z481,Z481⟩,⟨(R u32 Z1560 32),(R (R Z5403 u26 26) u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2590,Z6908,Z2590,Z2590⟩,Z3738⟩,⟨⟨Z683,(R Z5045 u14 14),Z683,Z683⟩,⟨(R u104 Z1850 104),(R Z5671 u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2718 u84 84),Z7179,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z4010⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4382 u29 29),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5204 u22 22) u26 26) u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2125 121),Z5814,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7490,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4741 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1251 57),(R (R Z5353 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6772,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3501,(R Z7756 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z529,Z4886,Z529,Z529⟩,⟨(R u65 Z1700 65),(R Z5421 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R Z6961 u28 28),Z2647,Z2647⟩,Z3789⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1909,Z5703,Z1909,Z1909⟩,⟨Z2825,Z7224,Z2825,Z2825⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z165,Z4502,Z165,Z165⟩,⟨Z1075,(R Z5253 u22 22),Z1075,Z1075⟩,⟨Z2207,Z5844,Z2207,Z2207⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7586,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4778 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R (R Z5371 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2438,Z6805,Z2438,Z2438⟩,⟨Z3613,Z7830,Z3613,Z3613⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4927 u14 14) u22 22),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1737,Z5479,Z1737,Z1737⟩,⟨Z2670,(R Z6999 u28 28),Z2670,Z2670⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R (R Z5109 u29 29) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5749 u127 127),Z1977,Z1977⟩,⟨Z2874,(R Z7251 u28 28),Z2874,Z2874⟩,(R Z4207 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4283 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R Z5164 u84 84) u127 127),Z921,Z921⟩,⟨(R u104 Z2061 104),Z5777,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2939 57),(R Z7359 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4610,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1149 7),(R Z5308 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2251 44),Z6722,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3382,Z7685,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),Z4839,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5391 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2544 121),(R Z6848 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3672⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z4992 u14 14),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1817,(R (R Z5576 u29 29) u127 127),Z1817,Z1817⟩,⟨Z2695,Z7075,Z2695,Z2695⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4310 u26 26) u90 90) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,(R Z5190 u84 84),Z974,Z974⟩,⟨(R u104 Z2082 104),Z5798,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z3021 57),(R Z7447 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4670 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u32 Z1200 32),(R (R (R Z5329 u26 26) u29 29) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u44 Z2268 44),Z6750,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3428,(R Z7734 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z489 u90 90),Z4868,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z5407 u26 26) u90 90) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6922 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3754⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5064 u22 22) u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5679 u127 127),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7194 u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4391 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,(R (R Z5208 u22 22) u29 29),Z1050,Z1050⟩,⟨Z2136,Z5820,Z2136,Z2136⟩,⟨(R u128 Z3102 128),(R Z7512 u28 28),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4750 u14 14) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R Z5357 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u125 125),Z6782,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,(R Z7768 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z543,(R Z4893 u127 127),Z543,Z543⟩,⟨(R Z1706 u98 98),(R Z5426 u29 29),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2658,Z6969,Z2658,Z2658⟩,Z3803⟩,⟨⟨Z795,(R (R (R Z5085 u26 26) u84 84) u90 90),Z795,Z795⟩,⟨Z1920,Z5711,Z1920,Z1920⟩,⟨Z2836,Z7232,Z2836,Z2836⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z185,Z4539,Z185,Z185⟩,⟨Z1114,(R Z5270 u22 22),Z1114,Z1114⟩,⟨Z2232,Z5848,Z2232,Z2232⟩,⟨Z3321,(R Z7591 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4784 u26 26) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1379,(R (R Z5375 u26 26) u90 90),Z1379,Z1379⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6810 u98 98),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3632,Z7841,Z3632,Z3632⟩⟩,⟨⟨Z575,(R (R (R Z4940 u14 14) u26 26) u90 90),Z575,Z575⟩,⟨Z1788,Z5488,Z1788,Z1788⟩,⟨Z2675,(R Z7009 u98 98),Z2675,Z2675⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R Z5133 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,(R Z7257 u98 98),Z2878,Z2878⟩,(R (R Z4255 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31782 ok31782)
