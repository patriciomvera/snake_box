import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828887084204060) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 1130525561388253192) (lf 15369347237) (lf 15369347237)) (lf 647243) (lf 2007253)) (node (node (lf 1269899) (lf 119858310889516) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 1130511269347491872) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101272277) (lf 3326221)) (node (node (lf 12013723795) (lf 981890277923356730) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1130522267282505802) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 3277151)) (node (node (lf 119857371897994) (lf 14227947604) (lf 119857371897994) (lf 119857371897994)) (node (lf 13624713411) (lf 8191237165519779430438) (lf 13624713411) (lf 13624713411)) (lf 16175177901) (lf 100064887128118))) (node (node (node (lf 1335431) (lf 119852807700508) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1130525561656688652) (lf 15503515811) (lf 15503515811)) (lf 1071978770998051014) (lf 2023655)) (node (node (lf 918828891447050372) (lf 9372026947921477763116) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452199) (lf 1130496976098770982) (lf 11745452199) (lf 11745452199)) (lf 9224371956933029609626) (lf 3244321)) (node (node (lf 1237015) (lf 1008918473160097850) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 118756383326216) (lf 32439015923739) (lf 32439015923739)) (lf 65428391796839) (lf 3457387)) (node (node (lf 6375596055) (lf 15301689444) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 122059347443786) (lf 125908377182403) (lf 125908377182403)) (lf 110620845065368920025317422) (lf 1144019866924613643))) (node (node (node (lf 10000343173) (lf 16107044892) (lf 10000343173) (lf 10000343173)) (node (lf 127555161342116) (lf 1130488178931875862) (lf 127555161342116) (lf 127555161342116)) (lf 1794259) (lf 1941725)) (node (node (lf 1433759) (lf 981884780365168694) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 1130522265135022122) (lf 132503030849709) (lf 132503030849709)) (lf 15101321435) (lf 3260721)) (node (node (lf 13745439023113) (lf 1144046255204073530) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 87970862596116) (lf 69823216705591) (lf 69823216705591)) (lf 127008828350631) (lf 3408249)) (node (node (lf 53328528777241) (lf 8855446081551400173658) (lf 53328528777241) (lf 53328528777241)) (lf 15503777987) (lf 7584211049) (lf 16644137080))) (node (node (node (lf 1368199) (lf 100067101294636) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1130496975293464602) (lf 1417261) (lf 1417261)) (lf 14967054487) (lf 3227907)) (node (node (lf 10805715085) (lf 131953610063926) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 16846143582) (lf 3691421747) (lf 3691421747)) (lf 6510288929) (lf 3342667)) (node (node (lf 119307817394313) (lf 8855473088855513284672) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019871287591070) (lf 8191210137324945391642) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 136904835916005) (lf 1138716)) (node (node (lf 2886000675) (lf 9372026979807314968678) (lf 2886000675) (lf 2886000675)) (lf 927853687049044106) (lf 2007267) (lf 94568200896536)))) (node (node (node (node (lf 286727) (lf 12080021532) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 1130485979237498892) (lf 125906229502117) (lf 125906229502117)) (lf 5302214727) (lf 8121147495)) (node (node (lf 24740152582149) (lf 11543593004) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228259887) (lf 1130531060557086752) (lf 4228259887) (lf 4228259887)) (lf 15101272217) (lf 3260687)) (node (node (lf 46731190542357) (lf 1144019866924613690) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 1130531064315183192) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3440993)) (node (node (lf 18143888236557) (lf 125358956118106) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 111062083518506) (lf 14161600707) (lf 14161600707)) (lf 1080994217999302828) (lf 1138746))) (node (node (node (lf 1335443) (lf 136347495383068) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1130491477332590612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1513262256589733904) (lf 1693419988264484952)) (node (node (lf 81605370723245044590002182) (lf 98963160514612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1130512369261789222) (lf 16040452263) (lf 16040452263)) (lf 14832853205) (lf 3162407)) (node (node (lf 10256524826167014998022) (lf 1008926169741606970) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 483357) (lf 7453178237092054122508) (lf 483357) (lf 483357)) (lf 61029808365639) (lf 3309935)) (node (node (lf 12819112095) (lf 131956831289446) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 8560172060188781084734) (lf 125908377182341) (lf 125908377182341)) (lf 132507192058063) (lf 14227767307))) (node (node (node (lf 11074117765) (lf 1035940071326973980) (lf 11074117765) (lf 11074117765)) (node (lf 127555161325704) (lf 1130496975025029142) (lf 127555161325704) (lf 127555161325704)) (lf 1531272257522515988) (lf 1720444884563640414)) (node (node (lf 1187857) (lf 1144014369366425654) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 16845766704) (lf 12953460909) (lf 12953460909)) (lf 15101321375) (lf 3359031)) (node (node (lf 18143619751945) (lf 123158187999296) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608856825886) (lf 87970996813846) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 9076870068535266394310) (lf 3506553)) (node (node (lf 106113677910169) (lf 8855473103149164445786) (lf 106113677910169) (lf 106113677910169)) (lf 50032947060803) (lf 132507192107185) (lf 1008918476045942860))) (node (node (node (lf 9739988966106397196292) (lf 11543199788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 1130511268944838682) (lf 3020251173) (lf 3020251173)) (lf 14966907031) (lf 3318163)) (node (node (lf 11879587985) (lf 918834386655871030) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1130512370872401982) (lf 12148170915) (lf 12148170915)) (lf 123709890961569) (lf 3293521)) (node (node (lf 1269787) (lf 116561923440716) (lf 1269787) (lf 1269787)) (node (lf 4362592289) (lf 111061680865316) (lf 4362592289) (lf 4362592289)) (lf 16712016103) (lf 94567328596012)) (node (node (lf 15235063971) (lf 1130485978969063432) (lf 15235063971) (lf 15235063971)) (lf 1679437) (lf 2023651) (lf 105563317338136)))) (node (node (node (node (lf 548899) (lf 12214255644) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 1130494775330652172) (lf 56628540137507) (lf 56628540137507)) (lf 7449731143) (lf 7986798647)) (node (node (lf 81000834017446539126980612) (lf 8265060173910305767468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1130500274499485732) (lf 7449468971) (lf 7449468971)) (lf 52232909840411) (lf 3227927)) (node (node (lf 99516071190661) (lf 15033172026) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 1130534363923857512) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 130307766132901) (lf 3391845)) (node (node (lf 1302559) (lf 136354072559706) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7453367404769078444074) (lf 1613893) (lf 1613893)) (lf 62129856929871) (lf 126453166161978))) (node (node (node (lf 1089541) (lf 1144019866924613660) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 1130500273425743892) (lf 11879637129) (lf 11879637129)) (lf 1728595) (lf 136905708437736)) (node (node (lf 1433745) (lf 112162266251316) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 1130531060959739942) (lf 62126769446957) (lf 62126769446957)) (lf 14832804045) (lf 3309863)) (node (node (lf 100615985504407) (lf 1144034160575987770) (lf 100615985504407) (lf 100615985504407)) (node (lf 434221) (lf 96766418878476) (lf 434221) (lf 434221)) (lf 108203214782563847118798918) (lf 3457393)) (node (node (lf 14966579355) (lf 16643981418) (lf 14966579355) (lf 14966579355)) (lf 1026937276495052932) (lf 140203773452495) (lf 15301927012))) (node (node (node (lf 13221798021) (lf 1035951066443415580) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1130511268676403222) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121510599237781) (lf 140203773386943)) (node (node (lf 139277) (lf 864791191127326774) (lf 139277) (lf 139277)) (node (lf 132504104607917) (lf 1130522265537675312) (lf 132504104607917) (lf 132504104607917)) (lf 17114587355) (lf 3547567)) (node (node (lf 84122774184073) (lf 131954281152576) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 118757322850326) (lf 106115691372703) (lf 106115691372703)) (lf 9076870068535266164902) (lf 3359103)) (node (node (lf 123708011454617) (lf 1117012562409242714) (lf 123708011454617) (lf 123708011454617)) (lf 99739700883462732043010058) (lf 132507124990128) (lf 119856096428122))) (node (node (node (lf 10268778629) (lf 94565114003500) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292645) (lf 1130531060154433562) (lf 97318390292645) (lf 97318390292645)) (lf 1108004269683425430) (lf 3514795)) (node (node (lf 1812127763) (lf 9371927874227233570870) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1130531062570352702) (lf 1482805) (lf 1482805)) (lf 123709958062240) (lf 3473749)) (node (node (lf 50031738724379) (lf 13691076684) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567408) (lf 8191120071929467584550) (lf 12953567408) (lf 12953567408)) (lf 1117024664621465828) (lf 12080701492)) (node (node (lf 1351717) (lf 1130494775062216712) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 2056403) (lf 131951596797976)))) (node (node (node (node (lf 1204357) (lf 1144014369366392860) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1130507969470382092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16040714443) (lf 16712130743)) (node (node (lf 774698310208405636) (lf 1035922479409578028) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 1130514568150859812) (lf 11879702699) (lf 11879702699)) (lf 1558297154224209946) (lf 3490073)) (node (node (lf 954846693886673028) (lf 16107044922) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228341787) (lf 82472499068936) (lf 4228341787) (lf 4228341787)) (lf 9003056068993060733092) (lf 3408231)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150469) (lf 111063425695806) (lf 55530505150469) (lf 55530505150469)) (lf 69826572574767) (lf 139647305891898))) (node (node (node (lf 4630585349) (lf 15033171996) (lf 4630585349) (lf 4630585349)) (node (lf 15637815461) (lf 1130512368053829652) (lf 15637815461) (lf 15637815461)) (lf 1745107) (lf 2056429)) (node (node (lf 1695883) (lf 136351522422836) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 1130507971483648042) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12913153249393756454942) (lf 3260715)) (node (node (lf 12282224791) (lf 1080990361923141690) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 127552744914956) (lf 35738356244535) (lf 35738356244535)) (lf 131407277777063) (lf 3424627)) (node (node (lf 8191210140627843104918) (lf 139654620758136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12027736546106338197510) (lf 1144046262788145326) (lf 1138794))) (node (node (node (lf 319495) (lf 139646433312796) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 1130534358420930582) (lf 783720904639398026) (lf 783720904639398026)) (lf 9002984002601856041108) (lf 3162371)) (node (node (lf 3288604689) (lf 119858981978166) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 16845881406) (lf 16174686353) (lf 16174686353)) (lf 9371954918371161129118) (lf 3260743)) (node (node (lf 119307280507017) (lf 8265123235300205346880) (lf 119307280507017) (lf 119307280507017)) (node (lf 140200551833775) (lf 7231871359099246788634) (lf 140200551833775) (lf 140200551833775)) (lf 66527500755045) (lf 10201653272)) (node (node (lf 8265006124671624741008) (lf 1080987063388291168) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 120410416455883) (lf 974931) (lf 126450951569415))) (node (node (node (lf 221195) (lf 864785693569187884) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 1130496975696117792) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526963769429) (lf 3293449)) (node (node (lf 10403094675) (lf 1080963973644107830) (lf 10403094675) (lf 10403094675)) (node (lf 134152566751380) (lf 1130514570432561222) (lf 134152566751380) (lf 134152566751380)) (lf 7181475939) (lf 3391835)) (node (node (lf 85232590831888008332066826) (lf 119860995244116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 8781442903887011250214) (lf 1597507) (lf 1597507)) (lf 1630363545429098538) (lf 864791188308672523)) (node (node (lf 12148056227) (lf 1130507969201946632) (lf 12148056227) (lf 12148056227)) (lf 1062970472097464460) (lf 1728691) (lf 9371927857734559154200))))) (node (node (node (node (node (lf 155653) (lf 94565113888796) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 1130531058946473992) (lf 12148056197) (lf 12148056197)) (lf 647239) (lf 2007221)) (node (node (lf 1400971) (lf 123156845821996) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1130512368859136032) (lf 1433647) (lf 1433647)) (lf 16711885013) (lf 3162383)) (node (node (lf 12013756563) (lf 1026926274868150330) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1130525565817438282) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007363) (lf 3318163)) (node (node (lf 119857170497674) (lf 136353669906516) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161584323) (lf 8191246172719034187814) (lf 14161584323) (lf 14161584323)) (lf 15906676941) (lf 1144014369366392843))) (node (node (node (lf 1597575) (lf 125351036928028) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 1130534357749841932) (lf 12282355879) (lf 12282355879)) (lf 7584096335) (lf 16577781943)) (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1130500274633703462) (lf 12819226795) (lf 12819226795)) (lf 9224362949183415074970) (lf 3277089)) (node (node (lf 30238247673875) (lf 1035940071326974010) (lf 30238247673875) (lf 30238247673875)) (node (lf 532539) (lf 7453367386077380771848) (lf 532539) (lf 532539)) (lf 61029942616135) (lf 3162479)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 127556905664586) (lf 125908377247941) (lf 125908377247941)) (lf 110621361578709332567638062) (lf 13691347020))) (node (node (node (lf 11074084997) (lf 16643981340) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881714614408) (lf 1130491477466808342) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1728707) (lf 137455329968348)) (node (node (lf 1695903) (lf 1035927976698921014) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 1130525563669954602) (lf 12953460911) (lf 12953460911)) (lf 140202833862875) (lf 3309873)) (node (node (lf 48929945346069) (lf 112163071557696) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216705583) (lf 118757188632596) (lf 69823216705583) (lf 69823216705583)) (lf 135805726941383) (lf 3424633)) (node (node (lf 53330676293661) (lf 9371954915616207143002) (lf 53330676293661) (lf 53330676293661)) (lf 15503843527) (lf 62129856913457) (lf 17046757502))) (node (node (node (lf 1630343) (lf 819749697295401004) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1130500273828397082) (lf 26941055131685) (lf 26941055131685)) (lf 16577667271) (lf 3252619)) (node (node (lf 11879456909) (lf 136351656640566) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 16846225512) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315872) (lf 3178833)) (node (node (lf 720660063086346376) (lf 1080969471202246720) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019320927797406) (lf 8560172040397571784730) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15638257893) (lf 119856096296988)) (node (node (lf 11208532131) (lf 1144046255204073578) (lf 11208532131) (lf 11208532131)) (lf 981897982156300426) (lf 2007251) (lf 10201022488)))) (node (node (node (node (lf 286731) (lf 1144013269854748700) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 1130488178260787212) (lf 125906229436549) (lf 125906229436549)) (lf 6375989323) (lf 8121147447)) (node (node (lf 42334217805837) (lf 131952938975276) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1130534359092019232) (lf 7449485359) (lf 7449485359)) (lf 16711884953) (lf 3293455)) (node (node (lf 46732801155093) (lf 13690830906) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1130534362850115672) (lf 105015642742935) (lf 105015642742935)) (lf 1603338648727339076) (lf 3490145)) (node (node (lf 2214830107) (lf 126458467762266) (lf 2214830107) (lf 2214830107)) (node (lf 15235342531) (lf 122057199960106) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 112159514787898))) (node (node (node (lf 1597587) (lf 12885426204) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 1130493676355878932) (lf 11879637157) (lf 11879637157)) (lf 1513271052682756112) (lf 206716307161192)) (node (node (lf 1187979) (lf 105565196386356) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1130514568285077542) (lf 16040583343) (lf 16040583343)) (lf 14832853197) (lf 3211559)) (node (node (lf 10256632915856673923078) (lf 1035947767908483130) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 532533) (lf 8781397853597086302220) (lf 532533) (lf 532533)) (lf 61029808365607) (lf 3375473)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964839618) (lf 8781695123058330501190) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507192058031) (lf 14630871130))) (node (node (node (lf 13221601413) (lf 1035947767908483100) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1130500273559961622) (lf 1400875) (lf 1400875)) (lf 1531270608053633044) (lf 1720444884563640382)) (node (node (lf 1140957193) (lf 7527136373262611120182) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1130507971886301232) (lf 11879686289) (lf 11879686289)) (lf 140202833862863) (lf 3244351)) (node (node (lf 48929945329673) (lf 125357211287616) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251527134608588390430) (lf 91269531746326) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 123705863954585) (lf 9150621008329054142554) (lf 123705863954585) (lf 123705863954585)) (lf 58829979623499) (lf 132507192074417) (lf 1008926172627337306))) (node (node (node (lf 1188959098322862084) (lf 918828887084318764) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 1130512368456482842) (lf 24741897609229) (lf 24741897609229)) (lf 1108007568621060294) (lf 3326211)) (node (node (lf 1204243) (lf 9371864823832450269238) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1130514569895690302) (lf 12148170899) (lf 12148170899)) (lf 123709958095064) (lf 3342673)) (node (node (lf 32437673631771) (lf 119860458373196) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356162593) (lf 130852890460196) (lf 35738356162593) (lf 35738356162593)) (lf 16175145189) (lf 11543830572)) (node (node (lf 11476983971) (lf 1130488177992351752) (lf 11476983971) (lf 11476983971)) (lf 5167996997) (lf 2023635) (lf 116558433779736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918834384642424860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1130496974353940492) (lf 56628540203047) (lf 56628540203047)) (lf 7449862223) (lf 17114800375)) (node (node (lf 81000834017453136398098442) (lf 8486484153190006341676) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 16845668388) (lf 4228243495) (lf 4228243495)) (lf 50033349713947) (lf 3277079)) (node (node (lf 117110136316053) (lf 15301640250) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 7231754255613330292744) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 128108474179749) (lf 3424613)) (node (node (lf 2214846491) (lf 139652607492186) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 118759067680816) (lf 55530505150531) (lf 55530505150531)) (lf 62129856929839) (lf 7114014727))) (node (node (node (lf 872488965) (lf 13690830876) (lf 872488965) (lf 872488965)) (node (lf 15637815463) (lf 16845537300) (lf 15637815463) (lf 15637815463)) (lf 6107603027) (lf 136905708437720)) (node (node (lf 1695889) (lf 119858847760436) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1130534359494672422) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1008927827197329612) (lf 3162411)) (node (node (lf 10671562903) (lf 1144037459110920250) (lf 10671562903) (lf 10671562903)) (node (lf 434205) (lf 8781442889593360089100) (lf 434205) (lf 434205)) (lf 108203214782563847118798886) (lf 3482023)) (node (node (lf 12819095703) (lf 17046683754) (lf 12819095703) (lf 12819095703)) (lf 1026937276964839556) (lf 1144046262788341966) (lf 15301959780))) (node (node (node (lf 1105927) (lf 126450951569436) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1130512368188047382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 119311307415701) (lf 1148555360443678942)) (node (node (lf 2214731785) (lf 8855301946572114755638) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 1130525564072607792) (lf 132503030833297) (lf 132503030833297)) (lf 14967070879) (lf 3162439)) (node (node (lf 119307280507029) (lf 136352327729216) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200686117047) (lf 8191210135125922136086) (lf 140200686117047) (lf 140200686117047)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 123708011454609) (lf 1144034160576118874) (lf 123708011454609) (lf 123708011454609)) (lf 99740291179273090748661770) (lf 132507124957360) (lf 1080983766665396314))) (node (node (node (lf 10268844169) (lf 1116987273641410604) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292621) (lf 1130534358689366042) (lf 97318390292621) (lf 97318390292621)) (lf 1108007568620961942) (lf 3383707)) (node (node (lf 3422773267) (lf 1035927976967716918) (lf 3422773267) (lf 3422773267)) (node (lf 1387137825643986964) (lf 1130534361105285182) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123709823844512) (lf 3490133)) (node (node (lf 50031738740763) (lf 131955086458956) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567392) (lf 8781415882289246978086) (lf 12953567392) (lf 12953567392)) (lf 61030076604459) (lf 12080734260)) (node (node (lf 10773132750418740527108) (lf 1130496974085505032) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1062970472097464516) (lf 2056371) (lf 136349643374616)))) (node (node (node (node (lf 1335429) (lf 105557411708956) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 1130511268005314572) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14966972615) (lf 17114783975)) (node (node (lf 918813498284261508) (lf 8855473077860397006892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702695) (lf 1130525563267301412) (lf 11879702695) (lf 11879702695)) (lf 1558295504352788506) (lf 3195163)) (node (node (lf 7822230218758660702340) (lf 16643981370) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959840795) (lf 87970057289736) (lf 3959840795) (lf 3959840795)) (lf 9003074083391570215076) (lf 3424615)) (node (node (lf 4228112411) (lf 136354475212896) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 111063828348996) (lf 55531042021381) (lf 55531042021381)) (lf 69826438324327) (lf 12886007872))) (node (node (node (lf 2483134469) (lf 15301640220) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 1130514567077117972) (lf 15637717129) (lf 15637717129)) (lf 14698586323) (lf 2056413)) (node (node (lf 1302663) (lf 864791188308705334) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333678096) (lf 1130511270018580522) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 105785658228184424664121374) (lf 3309867)) (node (node (lf 6715326495144419672198) (lf 1144040757645852730) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 130851279847436) (lf 69823350956091) (lf 69823350956091)) (lf 128108608413863) (lf 3473779)) (node (node (lf 1318945) (lf 9371927886321861476428) (lf 1318945) (lf 1318945)) (lf 1468229558850871302) (lf 9372026984762097385646) (lf 16107233392))) (node (node (node (lf 581639) (lf 1144046255204073500) (lf 581639) (lf 581639)) (node (lf 95669055742090) (lf 1130491477735243802) (lf 95669055742090) (lf 95669055742090)) (lf 9003002017000365523092) (lf 3187075)) (node (node (lf 270353) (lf 123157516910646) (lf 270353) (lf 270353)) (node (lf 132504104607889) (lf 16845946950) (lf 132504104607889) (lf 132504104607889)) (lf 1843297) (lf 3293511)) (node (node (lf 88520954912905) (lf 8855419045659984740416) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833759) (lf 7453232287984164061210) (lf 140200551833759) (lf 140200551833759)) (lf 66528037642343) (lf 94567328481308)) (node (node (lf 1335331) (lf 1144039658134257764) (lf 1335331) (lf 1335331)) (lf 120410416439491) (lf 811091) (lf 131948912394247))) (node (node (node (lf 352267) (lf 9371810775139363586092) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 1130500274231050272) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287332377) (lf 3178765)) (node (node (lf 12013707411) (lf 1144014369366818870) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1130525565549002822) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7181492323) (lf 3440987)) (node (node (lf 85232590957989897477251082) (lf 123159530176596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 111061815083046) (lf 4765294659) (lf 4765294659)) (lf 1630361895557480490) (lf 12214919222)) (node (node (lf 15369281699) (lf 1130512367248523272) (lf 15369281699) (lf 15369281699)) (lf 8707854107422429315212) (lf 9224480056518695862450) (lf 810742494416699420))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295900) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 1130534357481406472) (lf 15369412773) (lf 15369412773)) (lf 778319) (lf 2023543)) (node (node (lf 1663115) (lf 125355869110316) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 1130514567882424352) (lf 3288719403) (lf 3288719403)) (lf 14564368537) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 105560230330426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1130531063375659082) (lf 105015642841255) (lf 105015642841255)) (lf 15504007331) (lf 3342687)) (node (node (lf 981871590588432522) (lf 139652204838996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 8191264187117543702566) (lf 15235326147) (lf 15235326147)) (lf 15906676909) (lf 105557411708939))) (node (node (node (lf 1204363) (lf 7114014748) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1130485979774369812) (lf 15503581351) (lf 15503581351)) (lf 7584096333) (lf 2023607)) (node (node (lf 385055) (lf 12080070708) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 16845684774) (lf 16040452267) (lf 16040452267)) (lf 9224371956382669815962) (lf 3178789)) (node (node (lf 30238650343447) (lf 112157300195386) (lf 30238650343447) (lf 30238650343447)) (node (lf 483381) (lf 8781695088973470040072) (lf 483381) (lf 483381)) (lf 61029942616103) (lf 3244399)) (node (node (lf 10805829787) (lf 136354743648356) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 130856782774366) (lf 117111747289221) (lf 117111747289221)) (lf 110621361578709332299202606) (lf 14227767303))) (node (node (node (lf 13221568645) (lf 17046683676) (lf 13221568645) (lf 13221568645)) (node (lf 127554490237064) (lf 1130493676490096662) (lf 127554490237064) (lf 127554490237064)) (lf 1728659) (lf 2089087)) (node (node (lf 1695919) (lf 100062672142390) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 1130531061228175402) (lf 16174686383) (lf 16174686383)) (lf 15101321423) (lf 3391797)) (node (node (lf 18143619768329) (lf 116561118134336) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216672815) (lf 7010456384819777716246) (lf 69823216672815) (lf 69823216672815)) (lf 131407143297191) (lf 3449251)) (node (node (lf 53328528744465) (lf 1026940568922259546) (lf 53328528744465) (lf 53328528744465)) (lf 1035941177349128326) (lf 7584210993) (lf 17046790270))) (node (node (node (lf 1122313) (lf 9371765739143089799212) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 16845586458) (lf 3288703019) (lf 3288703019)) (lf 14564253847) (lf 3260675)) (node (node (lf 10805715081) (lf 8043699250522946633782) (lf 10805715081) (lf 10805715081)) (node (lf 3691405331) (lf 16846274670) (lf 3691405331) (lf 3691405331)) (lf 123710025212065) (lf 3211601)) (node (node (lf 972861642219094152) (lf 1144019866924957760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 91270202834976) (lf 1581121) (lf 1581121)) (lf 136905372803303) (lf 9329000476)) (node (node (lf 11476967587) (lf 1130480481410842632) (lf 11476967587) (lf 11476967587)) (lf 981896882577490058) (lf 2007219) (lf 981868287690752024)))) (node (node (node (node (lf 286739) (lf 100059450884124) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1130491476795719692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449731147) (lf 8523800679)) (node (node (lf 80999653353768227677749252) (lf 136350985551916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1130494776941264932) (lf 3154468903) (lf 3154468903)) (lf 123709622493337) (lf 3326223)) (node (node (lf 99516071190675) (lf 14227767354) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 1130531064717836382) (lf 855784546461073558) (lf 855784546461073558)) (lf 1603338648727339044) (lf 3514795)) (node (node (lf 15944730714125) (lf 14630600794) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 127554758180906) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 119856096297018))) (node (node (node (lf 1597603) (lf 954868679756480540) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 1130494775867523092) (lf 11208532105) (lf 11208532105)) (lf 12396716473472877428752) (lf 206716307161176)) (node (node (lf 1187975) (lf 8412580087702768582708) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1130522264866586662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101305045) (lf 3227943)) (node (node (lf 10256632915856606773254) (lf 119853881704506) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532525) (lf 93467883945996) (lf 532525) (lf 532525)) (lf 65428391780391) (lf 3408241)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 954875284410613892) (lf 140203907735759) (lf 15033491552))) (node (node (node (lf 11074183301) (lf 119853881704476) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 16845553686) (lf 58827831877675) (lf 58827831877675)) (lf 1531272257522401300) (lf 1720444884563509310)) (node (node (lf 2214731789) (lf 8043645207327418089526) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1130512369932877872) (lf 16174686381) (lf 16174686381)) (lf 140202833862815) (lf 3277119)) (node (node (lf 84628054144109948558278664) (lf 126456722931776) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 96114251522628260181950494) (lf 107762206408726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8781695141208057757862) (lf 3219847)) (node (node (lf 123708011454623) (lf 9371981937213971415130) (lf 123708011454623) (lf 123708011454623)) (lf 58829979639883) (lf 132507124990184) (lf 1035947770123173978))) (node (node (node (lf 1188963496839159814) (lf 981879282807029804) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3288703013) (lf 1130514567479771162) (lf 3288703013) (lf 3288703013)) (lf 999917878626533526) (lf 3350935)) (node (node (lf 1543675923) (lf 8265123229802647207990) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1130522266477199422) (lf 12282388643) (lf 12282388643)) (lf 1013431976714764448) (lf 3375445)) (node (node (lf 32437539397651) (lf 125358016593996) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691323553) (lf 6494019617145101828134) (lf 106115691323553) (lf 106115691323553)) (lf 16712016101) (lf 11543863340)) (node (node (lf 12013887651) (lf 1130491476527284232) (lf 12013887651) (lf 12013887651)) (lf 5167996941) (lf 2023603) (lf 119856968712216)))) (node (node (node (node (lf 1106053) (lf 1035927976698888220) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1130500272888872972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13893198023) (lf 16712130791)) (node (node (lf 112711552868493) (lf 981879283881033772) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1130507971080994852) (lf 7449468967) (lf 7449468967)) (lf 1558297154224275530) (lf 3293463)) (node (node (lf 117110136283269) (lf 15435874362) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 7453115184498247565320) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9003074085041039229124) (lf 3457381)) (node (node (lf 2214846487) (lf 125359358771296) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 7305793455477668479024) (lf 55531042021443) (lf 55531042021443)) (lf 69826572574823) (lf 9329000506))) (node (node (node (lf 1409359877) (lf 14227767324) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 1130507970007253012) (lf 15637733513) (lf 15637733513)) (lf 5704933395) (lf 2089211)) (node (node (lf 1302667) (lf 126455917625396) (lf 1302667) (lf 1302667)) (node (lf 11216124835161333678124) (lf 1130500274902138922) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1826911) (lf 3195179)) (node (node (lf 12282175639) (lf 1080989262411497530) (lf 12282175639) (lf 12282175639)) (node (lf 368669) (lf 107761535320076) (lf 368669) (lf 368669)) (lf 128108608643271) (lf 3359091)) (node (node (lf 14966579351) (lf 136355548954736) (lf 14966579351) (lf 14966579351)) (lf 1630279) (lf 1144046262788341934) (lf 15436144742))) (node (node (node (lf 73735) (lf 1144040757645852700) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1130514567211335702) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 9003002018649834406084) (lf 1148555360443678910)) (node (node (lf 3288473609) (lf 112162400469046) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 1130531061630828592) (lf 12953460881) (lf 12953460881)) (lf 17114587343) (lf 3211591)) (node (node (lf 88520954929289) (lf 139650862661696) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117039) (lf 8560172038198548529174) (lf 140200686117039) (lf 140200686117039)) (lf 1908841) (lf 3473791)) (node (node (lf 864779649745617040) (lf 9372026973210245202010) (lf 864779649745617040) (lf 864779649745617040)) (lf 99740291233317385855918090) (lf 132506990739632) (lf 1144034161180262490))) (node (node (node (lf 684626317392527492) (lf 105564659515436) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1130493677161185312) (lf 95119232770189) (lf 95119232770189)) (lf 1108007568218308758) (lf 3178761)) (node (node (lf 5570256915) (lf 8855473083357955145782) (lf 5570256915) (lf 5570256915)) (node (lf 99517816152213) (lf 1130512371275055172) (lf 99517816152213) (lf 99517816152213)) (lf 1859683) (lf 3539285)) (node (node (lf 50031738707987) (lf 136353133035596) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624206496) (lf 7231916401692590342182) (lf 106115624206496) (lf 106115624206496)) (lf 58830516477995) (lf 100059450884103)) (node (node (lf 10773348927598900822020) (lf 1130500272620437512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 990904631520952460) (lf 1859795) (lf 9150503878454858579992)))) (node (node (node (node (lf 1597573) (lf 475164) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1130512367516958732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714439) (lf 2089207)) (node (node (lf 7527046280383705464964) (lf 1080958476085968940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1130531060825522212) (lf 12819243183) (lf 12819243183)) (lf 9224371956933029675210) (lf 3244315)) (node (node (lf 954862087049461892) (lf 17046683706) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959775259) (lf 91268592222216) (lf 3959775259) (lf 3959775259)) (lf 9003074085041038983332) (lf 3391851)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 127556503011396) (lf 117111747289283) (lf 117111747289283)) (lf 61030076833871) (lf 12886040640))) (node (node (node (lf 2483200005) (lf 15435874332) (lf 2483200005) (lf 2483200005)) (node (lf 15637815433) (lf 1130525562193559572) (lf 15637815433) (lf 15637815433)) (lf 14295916739) (lf 2007277)) (node (node (lf 1433735) (lf 12214288438) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333661712) (lf 1130512369530224682) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 12913288357932668928030) (lf 3178801)) (node (node (lf 1253401) (lf 131948912394298) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 8781695091172493295628) (lf 69823350956087) (lf 69823350956087)) (lf 131407143526599) (lf 3252619)) (node (node (lf 53328528793625) (lf 9371981929517390020684) (lf 53328528793625) (lf 53328528793625)) (lf 12027736546106338197510) (lf 1144045712428351662) (lf 16107266160))) (node (node (node (lf 1122439) (lf 7084360466799689891884) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 1130493676758532122) (lf 94569476931722) (lf 94569476931722)) (lf 14564352199) (lf 3195139)) (node (node (lf 401425) (lf 125356540198966) (lf 401425) (lf 401425)) (node (lf 8855301943827497320592) (lf 16845979722) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6510338137) (lf 3342663)) (node (node (lf 119307817394325) (lf 9371927879724791709760) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019871287656622) (lf 8781397861293667696666) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 66528037642341) (lf 9328607260)) (node (node (lf 2617548835) (lf 1080990361923174502) (lf 2617548835) (lf 2617548835)) (lf 981897982156300482) (lf 1666396739890462770) (lf 139647305891946))) (node (node (node (lf 614411) (lf 112161729380396) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 16845635616) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426865689) (lf 3244301)) (node (node (lf 14161191059) (lf 9372026953419035902006) (lf 14161191059) (lf 14161191059)) (node (lf 134152566636692) (lf 1130531063107223622) (lf 134152566636692) (lf 134152566636692)) (lf 15504023779) (lf 3473755)) (node (node (lf 85232590957989897410068490) (lf 125358553464916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 118758396592166) (lf 5033746499) (lf 5033746499)) (lf 16175177957) (lf 918834388870463542)) (node (node (lf 125906229436579) (lf 1130514566271811592) (lf 125906229436579) (lf 125906229436579)) (lf 1062970472097415308) (lf 2040053) (lf 864785690750451740))))) (node (node (node (node (node (lf 548869) (lf 864790088797028380) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 1130484879725854732) (lf 15369281669) (lf 15369281669)) (lf 909391) (lf 8523817079)) (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1130525562998865952) (lf 3288719399) (lf 3288719399)) (lf 16711950553) (lf 3244303)) (node (node (lf 1220629) (lf 1080969471201902650) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1130534361910591562) (lf 105015642841239) (lf 105015642841239)) (lf 1035953273856082082) (lf 3408225)) (node (node (lf 18143888236565) (lf 123159932829786) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 8781650069469870669862) (lf 13624729795) (lf 13624729795)) (lf 15906480301) (lf 1105978))) (node (node (node (lf 1597579) (lf 131948912001052) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 1130488178797658132) (lf 15503646887) (lf 15503646887)) (lf 7584096273) (lf 2039929)) (node (node (lf 647215) (lf 1026919677798334516) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 1130507971215212582) (lf 12819226791) (lf 12819226791)) (lf 15101305051) (lf 3195173)) (node (node (lf 84022336846697872777953286) (lf 1144026463994478650) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 483373) (lf 6272586616372495335436) (lf 483373) (lf 483373)) (lf 57731273252903) (lf 3285391)) (node (node (lf 10805829783) (lf 15435907174) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 130857453863016) (lf 125907840311429) (lf 125907840311429)) (lf 140203907735783) (lf 14228185172))) (node (node (node (lf 10000375941) (lf 1008918473160097820) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342088) (lf 1130494776001740822) (lf 127555161342088) (lf 127555161342088)) (lf 1531272257522516036) (lf 69826438225983)) (node (node (lf 7600842271574581133446) (lf 1080963973643714614) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 1130534359763107882) (lf 132504104607919) (lf 132504104607919)) (lf 17114603743) (lf 3522869)) (node (node (lf 48929945346057) (lf 119859653066816) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 8191048005539336503318) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 135805189808295) (lf 3473785)) (node (node (lf 87045020344130017658339344) (lf 1035947768177016922) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1663051) (lf 1657386792662138928) (lf 981896878281670732))) (node (node (node (lf 9739988966106397196292) (lf 864785690750566444) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1130507970409906202) (lf 26941055131661) (lf 26941055131661)) (lf 14161600663) (lf 3293443)) (node (node (lf 11879456905) (lf 8486421108292781178934) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 1130511271360757822) (lf 12282405043) (lf 12282405043)) (lf 123710025179297) (lf 3244369)) (node (node (lf 972865490711134344) (lf 9372026958916594040896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362592305) (lf 93469494558756) (lf 4362592305) (lf 4362592305)) (lf 16175145191) (lf 139647305891868)) (node (node (lf 12013838499) (lf 1130484879457419272) (lf 12013838499) (lf 12013838499)) (lf 981897982089117834) (lf 2056439) (lf 1143997876692008984)))) (node (node (node (node (lf 548883) (lf 864791188308672540) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1130493675819008012) (lf 1368103) (lf 1368103)) (lf 6375989319) (lf 8523800631)) (node (node (lf 81000833945388945089052676) (lf 139649520484396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1130496975964553252) (lf 4228243499) (lf 4228243499)) (lf 1117015867454554264) (lf 3162391)) (node (node (lf 117110136283283) (lf 14630469690) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 1130534363252768862) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 125909316706469) (lf 3375461)) (node (node (lf 18143888187405) (lf 131956025983066) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 8781505956480817807402) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826572574827) (lf 123154631229498))) (node (node (node (lf 7158066364012550996100) (lf 1080969471201902620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 1130496974890811412) (lf 15637733541) (lf 15637733541)) (lf 1513271053890732048) (lf 206716307046488)) (node (node (lf 1302673) (lf 9371810779537410097204) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1130525563401519142) (lf 1450033) (lf 1450033)) (lf 15101305037) (lf 3260711)) (node (node (lf 100615582834835) (lf 1080983764853276730) (lf 100615582834835) (lf 100615582834835)) (node (lf 532509) (lf 7453250294686092181516) (lf 532509) (lf 532509)) (lf 61029808136231) (lf 3441009)) (node (node (lf 12819095707) (lf 16107044970) (lf 12819095707) (lf 12819095707)) (lf 1026932878448541828) (lf 140203907735727) (lf 15033524320))) (node (node (node (lf 13221666949) (lf 1144034160575987740) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 1130507970141470742) (lf 58827831894059) (lf 58827831894059)) (lf 121510599237829) (lf 1720444884026638398)) (node (node (lf 3288473613) (lf 8486367065097252634678) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1130514568956166192) (lf 106114751766673) (lf 106114751766673)) (lf 14967070927) (lf 3350935)) (node (node (lf 88520954929301) (lf 12885770304) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691372719) (lf 111060741341206) (lf 106115691372719) (lf 106115691372719)) (lf 9076843046387410583718) (lf 3416479)) (node (node (lf 106113677861009) (lf 1080983764853407834) (lf 106113677861009) (lf 106113677861009)) (lf 58829979607107) (lf 1085498367919587504) (lf 1035947770391609434))) (node (node (node (lf 9731907717) (lf 1026915279751823404) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 1130525562596212762) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568621060246) (lf 3482023)) (node (node (lf 1812111379) (lf 8486484158687564480566) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1130525565012131902) (lf 12282388627) (lf 12282388627)) (lf 123709958095008) (lf 3391829)) (node (node (lf 50029725442067) (lf 126457528238156) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624206496) (lf 93469628776486) (lf 106115624206496) (lf 106115624206496)) (lf 16712081641) (lf 981879286095626284)) (node (node (lf 15235113123) (lf 1130493675550572552) (lf 15235113123) (lf 15235113123)) (lf 5167947789) (lf 2056419) (lf 123155503644696)))) (node (node (node (node (lf 1138821) (lf 1080963973643681820) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 16845471756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966972619) (lf 2040055)) (node (node (lf 112711552835717) (lf 1026915280154820652) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1130512369127571492) (lf 7449600047) (lf 7449600047)) (lf 1558297154224275482) (lf 3326231)) (node (node (lf 810731505810817156) (lf 868410) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 81372987424776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9003074085041039229092) (lf 3506533)) (node (node (lf 4228128799) (lf 15033253984) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 7453376415266868084784) (lf 55531042086981) (lf 55531042086981)) (lf 69826572574799) (lf 139647037456442))) (node (node (node (lf 2483101701) (lf 14630469660) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 1130511268542185492) (lf 11879620745) (lf 11879620745)) (lf 6107586579) (lf 2056411)) (node (node (lf 1433739) (lf 131953475846196) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 16845717546) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 69825498701915) (lf 3244331)) (node (node (lf 12282159251) (lf 126450951569466) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 111060070252556) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 3391859)) (node (node (lf 14966841503) (lf 139654083887216) (lf 14966841503) (lf 14966841503)) (lf 1468216364241534982) (lf 1080995317645164718) (lf 1106026))) (node (node (node (lf 188423) (lf 131948912394268) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1130525562327777302) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9003002018649834406036) (lf 1148555360443547838)) (node (node (lf 139273) (lf 116560447045686) (lf 139273) (lf 139273)) (node (lf 16174817457) (lf 1130534360165761072) (lf 16174817457) (lf 16174817457)) (lf 17114587295) (lf 3227975)) (node (node (lf 119307817394327) (lf 8265060184905422045248) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200686117023) (lf 6272640667264605274138) (lf 140200686117023) (lf 140200686117023)) (lf 62129454243941) (lf 1105931)) (node (node (lf 1008894837821472912) (lf 9150621011627589025888) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 99740291233317385788735498) (lf 974947) (lf 1144034161448697946))) (node (node (node (lf 106507) (lf 8412580083304722071596) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1130494776672829472) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3227913)) (node (node (lf 10134659219) (lf 9371981917422762115126) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751396) (lf 1130534361507938372) (lf 134152566751396) (lf 134152566751396)) (lf 6913040483) (lf 3359067)) (node (node (lf 85231410240267290920763402) (lf 139651667968076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953452704) (lf 7453277330577507614758) (lf 12953452704) (lf 12953452704)) (lf 1630363545429098570) (lf 100064886734902)) (node (node (lf 11611185315) (lf 16845438984) (lf 11611185315) (lf 11611185315)) (lf 1062962225558880396) (lf 1859763) (lf 9371864807339775852568)))) (node (node (node (node (lf 1204359) (lf 112155286781980) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 1130514566540247052) (lf 12282290339) (lf 12282290339)) (lf 16040845519) (lf 17114783927)) (node (node (lf 918828891648401546) (lf 1144008871808679980) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040468655) (lf 1130534359360454692) (lf 16040468655) (lf 16040468655)) (lf 9224371956933029675162) (lf 3178785)) (node (node (lf 954862087250813060) (lf 981896874993221690) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576050203) (lf 107761266884616) (lf 34638576050203) (lf 34638576050203)) (lf 1892455) (lf 3441003)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 118760544075846) (lf 125907840311491) (lf 125907840311491)) (lf 69826438324303) (lf 105560230330375))) (node (node (node (lf 9463472261) (lf 868380) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 1130534358286712852) (lf 96768164659336) (lf 96768164659336)) (lf 14295916691) (lf 2007261)) (node (node (lf 1695879) (lf 918834384642457654) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 1130514568553513002) (lf 11879702701) (lf 11879702701)) (lf 12913288357382577569822) (lf 3244337)) (node (node (lf 18143619768341) (lf 139646433312826) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576148527) (lf 82473304375316) (lf 34638576148527) (lf 34638576148527)) (lf 131407143526567) (lf 3375481)) (node (node (lf 35736342732825) (lf 1008926170412744794) (lf 35736342732825) (lf 35736342732825)) (lf 13893165251) (lf 1974385) (lf 16644104312))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (node (lf 95668988559498) (lf 1130494776270176282) (lf 95668988559498) (lf 95668988559498)) (lf 14967054535) (lf 3219847)) (node (node (lf 9731940489) (lf 12214681654) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 16846094424) (lf 1466419) (lf 1466419)) (lf 6510338081) (lf 3195211)) (node (node (lf 119307280490633) (lf 1035933474525855808) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019871287656606) (lf 93468823470106) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 132506789404901) (lf 1105948)) (node (node (lf 2885984291) (lf 1144040757645885542) (lf 2885984291) (lf 2885984291)) (lf 8043708269824413548682) (lf 2056437) (lf 10200776728))) (node (node (node (lf 1155211) (lf 116559775957036) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 1130507970812559392) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526963769369) (lf 3260685)) (node (node (lf 10403111059) (lf 12885426234) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1130534361642156102) (lf 1499191) (lf 1499191)) (lf 15369789635) (lf 3211615)) (node (node (lf 86871821664394) (lf 126458065109076) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277955) (lf 130853024677926) (lf 13356277955) (lf 13356277955)) (lf 16175177933) (lf 981884783653765174)) (node (node (lf 12148121765) (lf 1130522262853320712) (lf 12148121765) (lf 12148121765)) (lf 1695823) (lf 2007269) (lf 11543085084))))))
set_option maxRecDepth 524288 in
private def p27559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc151825b04ea08fa65dc0dd051618dc64a8a61157a27cc20885c5139224e40b98cb981521a0c343865b0cc619d436b8c9f993e01aa65bc05900b62aa265ac2171967076c12f4cb183c2085a657c52f195532b631a85f30bce0c4c1bb835c99570df41de4ca786f20f12571c52f0771228602c82151872076c55a82a304bd056e020815a913715cc1be849107ad06160408184820b14bc1dd40a395ca18d415380a318da329c082819106c6089c5648a1704ce18e42e885c50c6a226c450889c820b2b9465380a318da30f41538635020a06a41b0836306162b2450b8365080e32aa450c59b11410416153863506ee0d741b082ff061606dc0d78ac9052201ec50b8267019e2b84526841300ae02a4341865b0d7a0adc2e18105046a2b8a655c07b04ce033c0044ca997de2bea653c0a318da30f455b4ca58d22049a64ec0eb01e231445304c9994d62fbc5364c8780ce000c09342b9857202a2051cc87054e01fc63e8ae50c6a028c0c881b7036606bc0d4837706ba0bfc1168a4d19322b22644cc890151326664a8104992f1cf434849618c6a259c4b1859b12c132263488bdd8e7a1a1a082c9f700ae0a2c06a8a7d14ca32240a280f10d122f7409340a3854e31fc643807f18fa0184572863506c20d8c063836506163174082826101450ae634582b90e4719a436140a387fe18e431b8c9d0146029464b8c9905661af432d87231946106c20b85d1194a066452a85c50ae624f40b989ce994b29b453585c50ae61684117852314e1328e6508a6f03422902650c199033a295a64ecc9d1591327e00383b8993b32541ff80dd00130a2c31b82b3186e1af4004805700b6196c5248a530d662fbc1298c9b8ae6295264ac07900f62982082c1e3009201fc31c85f30be217bc2ef809d19260be4082820d03d208bc1cf8514990f0a9c03f8c7d00c22b9431a8c8706c20d8c1b2830b18fe031c62e8c95156e29345648a650522066403c83ff00ae037461b4c9994c606645254c9794c206645244c95959232466488a92992701fc6154c9184c62ada643cc871525323e03f81870132011c5154c87990e2b2262cc05718b1323602b803701a60514645c067186302a46188674990f2b94153807f18fa2adc0d981b70322098c06e829100f6321c35e865b0d0632265268ae100ae104c0544c87852232162e282b699070d74640c36303520dda63fc635015e038460f4c7d83d6097a63dc51f077931e614e863505920d8263bc28700b218d40548c370d0e0d94331835d0d5a0bfc10a4c75987231ce1b282ff06b931c6153831298df0acc5f3821498db18e413e828101060a8c6344c6b850231a60f2825e98cf03841bb4bc587d218dc31a8bef07e22bfc57b805b08060dec6318b0f082e136426d8bc498cb1d2c3694c638806016c0ce80a90d0e198c36b83b698c31d343424c5f835218d414e836d06c13156078805718a9308631a8c208ecb1d94126875c98bb18dc0408180985b30b40c4807f144530962f985e700be01841898c2498b7196c33a806698b303c462bc0a918ab1a1c629c6630d2204a2628c1af182d313e07b813a989b0854625c6930e4e1aba624c12700ce1a3c3a58674988f1d4c39a4c3d810630f2622c03f1887055403a4c4197de11d238ec74f0e3930fe35880a90cd21a2a0c2c637030930f6151825a987702040c24c3983c208520c2c0ff030930de1598c35815230ce35e8c318e961a0a617c63701ba0acc35e865b0d0602a42008403184d30b60c38189147e288c615c047013130a631b840f0816309e57f8bef160d309631a80bb017a0d8a611c635015e1cc605883628cdf19bc3984c218162039c60fc37706c1307606f8074976b181c3258bb50c51306e2f785e7044e152a60cc20517d9305e31b80810309082e23784710836082a5dcc60717710d7e2f885e7078a106c237435d86be03041ae4c158c6a0aac2de80c306c1304e31c8c1185ae1752607c5a70ca918ce30084830c650c0e10783028ce31124379862d0ce21d22606cbff0ce719cc3a84c0b8382138a604c13506251936303864c8d8b1d3c3624c078c06301a339c6730e7e18b2603c2e705f130162fe856f0c61300e303862c9803079c0174bff8c1e1932364c7530d912ff62fe86328e731ce42ee46998ce21a625fdc6ed0def1d4c37b4bf997ee17ea163c2db058e031a5fbc0290056141a5fac7430e8a1c225f9c01900560eb25f8c2f501f6045a5f7c085082a0e1c1f34bed8c060bda5f5c0f7022d2fa615b8be78d521d2c35e4be58c6a190a5f1c0b30186075a0adc05d01ca056c03a4be182522f7e36c8bdd8e4e1a4a0f4c0b9017e00ba0f3c1e703d217ea5edc0e5034e05540ea4bd9883e031a5ebc5e90bea11ba5eac40108592f4e07281a702aa075a0b0c0e500ba058403a4bd182ba123a5e7c14f179b03dc08c4bcb895e0ff25e4c5fd0c2618ca5e3c635127d0b7607482dc978b0edc5e1c4290da611ce3a586e288db11cc2f5846c978327f42488a008bc7180c102851c8417018c1bf83c483fb110c22285f90bc60bdc10581fd005d2efe305847f0c592ef6315850d17771d04388c74f0e21126e1e5849a977318ac5dbc64b176b1cfc5d9c7530ea12ec6305862c905f20bc191832f104d20be4178329120d2ebe21e843f005d164e2c8859301512eb60f582a10451) (q (ReplayFast.packedGroup 6 0xaac61285f30bce18d417f831303660d841b283770d8610742de8537048e09040728ca382aa010c03a46c38dd203743614c9d8bde179c31a85bd0b72159c2a746e9850a0a1c55046c3996e061415986bf0e7a1ab436186e918722a92374ccb715422af410d82150a4e0774562823b151d1b0e15986bf0e7a1ab433b8cb7192a1b0c61c821513e6001403546c385661b0c38186e9196e18d452f8aa9193a16fc2dc83ff083e30dc0ce8aae993b18dc31a84030b4210bc0ce84db155e31de20f84d8856b0abc0fb82ab0c6a33141b2837703520d8c17f8227061616d42de85bf1826107420f822f046a037415a82bd0d7e1cf43308691193a0a1463b4c9d80ae2b0c64e81a1025931de02b82ab0c6a16f420f841d083201ec63b8ca30342314457d8a0115362c0c07581df006e0df400942b581ba292414282b514a61afc52289e900b61cf401b867700d5331631a835d044e305265ec0c3195b16f42dc8c2b8ace1752331c40f0816198a513c0df1991063e05780b5185506360c6818f140e061c505418f831e0624513418d9452296c0c68a0c98ef18d42da85bd0b7e0ffc15c459d8b3a29040c98a42938b064453c8193032a29840c28a4884df09bc4e28a1298eb05140334c478c6e2afc5f78abc988b020c151825b04be09840ed8c76986b02a45eec72518712bf639e86ac84df09bc1338a8e91531cf433b46698c6e1034208866395562fbc554452d80ae198a0fbc0a315ca2b240fb852d0cd22aac31b8bef15521044523805701ba0a2c31a85f30bce0c4c656835d03520c841b282a311522a8403d865b81521a0c32d85c50d7a0aea334c1f715ca2b2414580a30c6e01646568321016e03141518afd17de0f9c015837918a22f745298a49082214bc65886b10cd21b6c1dc4bdd992a18dc5f7805905162adc56d8a6503c21044297819919a6085a57ec52d15b92766292852f15f92746061836292c3036406a89ec92bf18d44af89610b2a259232fc1e100b218d412986b30d6a196c32f86bd0d5631d4159466381521a1c3318691025916760ca819914b514b605181f7195a06a462e8a6515ca028c0fb8cad06420a8c55b85730b3a103403e8ac9051618e42e880dd0b8a14b24e2c263141d23e631a88fb11f2165447948a98332317452f43218c6a17cc2f381a906260d8a0fbc0a303ee0c8244acaab0a5e2be2190c3210b39168661a82b68b3b028c552432195ca028c0d981850b420c842948bdd192a2b940f0805915920a2c31a88950b3a094c35986b50cb6197c35e86ab18720bfc1ae83650b8a0ad22cecae50b3a16342cd8ac90c7218dc31a85d113aa250406e817318ed22565728ac9051618e431a85d101ba101c2e2852d0b3609344a0452d83c2016431b8635139e24f44e281730cb602a435e86870576198c1b286ad06ba0bfc61c45298c6e297c536852f17de29aa190cbdd036606142d08ac901462b9431d86390c6e18d42b9832114be14bc535846914de17142e889cf13c612dc4ec846509d50c865728bdd0366168456480a3066e0c840c28c950ae631145578469155214a42918cb7156215cc206828b0c7218d42968265063a2744438893f0cb609ec0ff85950d7a22a419582b48a5b18e431b852d03e2098c13d8894988b18e431b86350922274c2ca85d1139d274634186b304a609540ef8173151a02a411d80d513e10c865728bdd0366061464a85a11592099419049c58d061acc054817304ad14b631c86370c6a274c2ca89cf0b9e15bc2b589d1138a1434326852b97661c3a249ca1d08d22882190c5250a5614b40f080590ae60a2c31c86370c6a094c35986b50cb6197c35e86ab18720bfc1ae8365056a165444f89d3178e09ec1008493064207c44ed850d18471774623870e983f0c744964bdd8366061464a85a115ca2b2414580a30c6e18d45508a6100b214bc55e8bef08d22f7455f8ac3081a067424880a90d061a14343865b0cbe198c35e86df0d5a307c10a82ff06ba0d9415d85950b1a274a60fc6370a5e2af45f78abf081a18e431a801107ae16342cd85d113a91f6e02480988b4306cc0c28ae515920a2c0518637198a2fbc23485a103ee2a845618a61157e104c03e8bdd00b211a45618635033a1f6c0548c370d0e0d94331835d0d5a0bfc10d4bdd80be032406c80d5019e29e44f98c4514251f6e0d98469158612440ce807d00b209843ed80a90192035406789f31992284a3edc26100fa016431a86850d0e197c331869b0dbe1ab410d821705fe00340088c2306c605e41e880b707d2022c04f8a1283ef020c151825b04be32f40fb824118da06cc02f86390c6a00fc06f823b00ea09ec0aa82a3183d1f6603d805903c232c412986ab0e9a1ad22d0cae501462b2466281b30b8a1682392cbdd0d59168623481850516335420685730b421c9433186ad0fb22abc02c8cb08fb318e431b87db0b9e159c3ec8cd7138d1f6e31b87db139e335e658849114bd335603d84690c6e2fbc0c2828b14da2aac58180591962104c0ce8cd38d5a198c3438cd181ba02a2667c58f13993336341874b0cf5332e025809c997b020c151825b197a31b2664c07f007e0262663c6351276163c49b4cc595ca028c2f385ef0aa62b2431c85d10b8a26a2661c40d08222be2660c6dd0cdb02a4336868c997f1aa4358865b0cd219d436d8c9e997b) (ReplayFast.packedGroup 6 0x34c3c285f30bce083c18b8169030201541ba8a4b06d61de45e3400b834a0194005868101a6258453d46818f0a06940c281911a1e0a4c0c18681028a321e66f8a289893030405a8c39042a32cc53c418380aa219438186b1042a00340028c4880171e140d281b10322030405a80551a1e0a4c0c1800b150e051443287030d6230e410a8c4b99662b0a432c0550cf21a5464341839a1e0a4c3c281a50322030402a80d30196283466f8273145229e40a080ed1872312c093400b9a1e0a4c3c281910186030402a863503061c9c34486af042a086c005851f015216f42c9c4131851060e68782930f0a06140d785f30bce083c18b8169030206940c880c30182015431a81831a0634443c18865059a16e447e8a8b0b1a164c392c7250435219631a88c919d221941268a789a231e140c281af0be6179c1078317034a06c431d84b709de236a0c1c6931a1e1e140c281af0be6179c1078317034a030c06086370c6a23c46868647119a060c16b85b91515343e3c281af034a064402a8ce114fe034c0a280670cea1d2c347812a95132a242e58a8a9a1b18dc31a88f106762302685ca8517de2a0a681c693032201540a2812a869702a41a586890e4e1b320c1c191016a015431b8145024e03ac0c147859a0605a40c081a5035e061402a86351486293c06982931a160dd4680836b178e1e141a087a0978f06140d28a43035e293c1b581b114ae341c0c880c10c6a02a461b868304c21d2c67486bd14920aec12685bf178e242262dcc5b0d05342e0c281b114ae341c0d78a4f0526069452180d3032201540608d0901521a0c3a5867519be289401a814900cd342603d8077149209cc5044d078c6e102c2078a5517de294a681c1a5035e01541808ce114fe034c0a280670cea1d2c3478d029a0b097c01481829a0706bc0d28a7f028a064402a8cdf146a03b40944d0195960c045254ceb8c6a0a746754cff913a2412630c0130152318432e4cfd95222ad40418c6899f70a7c2de4cf999f229ca138c1e504e133e618f8ac699ef1b3c36e427380fe09cc12d4cf58c6a0ffc3348ab3053e33b62e585b8999b33340544cd98e9a1a140544473815210bc239868299af0a7c2e64cad81a6339453b4c97956a0c7c5654c7f810607aa138c08304e20972340c1410d0131f62f785e70c6a33e2628c31f02ed28ae02a80cb18a1281e01980351456281c13b8a3098a3023403488a90cf93056078812697d30a741b046a18532097a0cac05501a606540e38127192e1a82340c149148519b6367868084ef01fc07182770fb50a8633686ea83d707ac150825e978f061431a80c3036216e452b864714b1278e2f385f102af11d40ab846a93bf00640c149db829e0dca338c43308fa19c244bc6070c551be63a786f88e871d143a1486394ce061452746ef8e9e1bba0c0c8630302225c53248fb87ce2baa468c6350c7232b244bc89715b1227e12f8ab8912f061444f88970be6179c188489f8be6179c188889d86ca234467b8bc6912f0dc432f48798c6a21c444f833b10f1197e4688904856b016461c8215196629820c0c863030218d466e81f7112e298c15a8a5f00b20a1c32f835d06c2305417f80c30352147c2dc8a5b043616fc06c8be88cbf218c0c0889714c60ad452f828700b21b0c636807f03ee337431a8365184a31fc1bb81a906c6031c17f841914da01f406e865f0566298435f825f0e7a076c44cc6ad04290ad63618c6d00fe337463e82b4912f33742f985e7010206146768c5100520c4c12f82b51591218e0c085f30bce18d44318cdd112e29940c28ced035e0d8418982c905ae089c44e85b519b2226244bc86319ba177c2f985ef0bce18d431c889f059a0b244f1835d06c206bc0d988fb0625218e66b85df0be617bc2f386350c7233d45338863059a0b2446888970676278c18788fb845608cc1138a710a2e277c2ab89da912f335c67a8a6710c60b2446882bf059a17cc2f38897044e0c3a44bc6350b6a257c539486399ea299c66b85df0be617bc2f386350c72227c19d834110f2218c16b889d061e08ac119822714e2145c44c8557112d234631a88d106720d044b248d18c6a23ec19d88d099eb061466b85f30bce18d41888cf50592227c67d886299eb17cc2f3831119ae18d467a88d112ca33ee1a08ad899eb17cc2f3831119ae18d456c833b067223ea66bc5f30bce2f1c43882c9057e241466b8a65030a0c4467a4cf98a96153c20e85b899af18d41b081af14c906062f985e70c6a0c9c5e38cd703023374532818519da06bc1b0831305ae089c49e89370b6a33620c0c3270302299267bc33d118933ce115830e83032f1c2f985e7030a0c44462818119e624120c0c7950c6e0dcc0d2818099af0c9c66b8a65030a2f1c2f985e706e20c444828cf5918a33ce19e8ad899e316fc2da4cd799ae2992677caeb081a2bca674c08119d133b631a8cdd19d706bc1b14ce984ba096c01480c1182d339e0ed825c99cb069462e4bbd8ab22ef2671c75106ed06160d6818499bf020431b8cde99c3020431b8035146a337e07c818299bb0aac66dc29d03ed33662ca8ae499af06bc62e475181c2324a326c7530ea2193266aca610ae629b2610c0af01ca30825e0cbc113d5334e31a8639083e33162ea85b8990703c429646c3855e18d40fb82ab190630f415a82af03ee))) (q (q (ReplayFast.packedGroup 6 0x23365778321150d19fe55280350242002c2f985e7066e0c5c33f86c10f062b8244fc1910186030431b889f04361ac4381868b01520f342cf8b03161e2fbc64e489f8186030431a851f0b3616f4587478386020a4c3c1489983c20c7c432c26104a11e0e0d586cb81e2064402a812d0d261c9c3578c488d8329bc0d58a5a8cff0c04149867f0d820cec45e46c18c6a1e0c25a81210016064402a86370bce17c423a8bef14da102c06b80a90a5a1a1c006873d113119fe6868635117a0cec0b88818867b18dc31a8d0d06720cf449842198c6e18d4466895d0682240201ac219154a18d401a82ff06ba06ec33f83768d4703c4094468f84c2063a33fc1b7028a034c005819100aa299457080f10cfe2a4c44f82748cff002c5328079028a034c0c8805504e22adc62a828d080a02a213ac05510c9086610c814501a6002c0c880550d4609d4670867f14ce2b2c0788c15032a1a3c0c4874b143219d40348277006e2a5233fc1910d4609d40a280d30526060a13ac6a3001608640a280d30322030402a8a5f154e03c460a867f032a1a4450881870e7a28b4365818f04ea2a841478347863e0d1a351c00b0432316c52f8aa703161a8a13ac26100aa09cc13a8aa3151a0a2401b82b300ce22a435f46a38cfe28440058a5f043205140698191018202d402a81c70f0a1a8c19f831f0e4e2a84360825b04e609841598aa28cff002c52f8079043205140698191018202d402a8189038e1e14351831f0e4e2a8433f825b04c200cc046478581e201e43c24c5b80160c04533807901a604840c880af016a01546298031006600dc01c8a19152a2b9c04c809b04ee09841f88d0115d60a1c2008c368433051406981210016064405780b500aa18d41b2821905fe0d74552830114ce01e46298031006600dc01c8a19152a2b9c04d827707e234045758287080230c6618806c98a7002c53380f1028a034c0c8805500d2227e33a874b0d1e04a244ec0c1016a076c0f0889e8f0b05dc34ecc530d3908660a280d30242002c0c88055006a297c03c8c150d1e1a4c3a587270cea1a2410c80a90f0a2a34432c03700cd1e1606980af016a015403380310066284413b8099154609d437446698066329210cc0c3018218dc2f985ef0bce18d4334866315662abc2de81b7062e2a9c686836b113a0f345518aab19ea2fbc2a74035828a034c005819119c200d4531821914ba09c43c28a6084330514069800b0322030c06080550c6a07740c18865052a1c0c53986b1043100d60c88ce1006a05140698055182a1a3c3a5867518b62854019806699c3051406982870305316e02a81450322305434987270d5e1a3c3a5867501a6030c060863518b6060c0338295000a00dc63a82198432331628f85bc994b06240464c75958e09c454f4c5b828a06440698785851a060a01ac055028a064401a8c150d1e1d2c33a86930e4e1abc0a280d30322030c06080550c6a060c0338287051a0a54002803719fa0864139851f0b7a2b1a01ac14501a6002c0c880c103060a1c1468a6304e62982005c0c1016a18dc0d8800b0f0a00d455747858362061463f8cc518b610143c24c5b8c6e179c2f8807b00fa310455f478598fe31d43c281a5036206bc0c2819100aa338455c8a7901a6051468180a90d0e316c39e80031949340e63f80c30182179c31a85f1052e340c5634c5b8f0a069463f8a79028a034c62d4ce18f0a06946708d05828a29f2670c0d718ea1e140d7819100aa34140018ce1024e0a3c6444d13851e0a145654d05836206bc0c281910186030402a85e70c6a17c406b8c5b01520a3c1488af31a0716f42a2847498b7015462d4cc583622b8263ac1b118ea2b82656c0c3018218d4204840d15f62c3c64fc5450b79322e2b98b0298eb002c06080b50c6e31d401ac0351a0a2a8201ac00b006a198c3c281a514ee05140d78aa7195a064402a807b051e322a01ac03519be28b2331c6370cc531d62028785034a06bc02a8c9f0da61d2c33a8cc5006e340c63a8a7e9a07331401b8c9f0da61d2c33a8c7f0f0a069402a8d0314f231d60698c749a230a5c5634d03993e1b5c39e8687034a064403d8d10998b327c36b873d0d0e31fc0d281af03222adc662807b1a222a52662cc7f156e05a40c080c3018218d431c822b045e340c56e8573198a2b92688c055051e29f406980a89a1f0dac15d4d038362061431b85e70be2310264fc2ff0186030405d80b500aa18dc64f8d031a0e078c1148add0a3e2fbc1f38adb1a130de41dc4d07818602d402a863715322fbc1f38a9706f20eda681c055035e0bfc64f8c7b18fe340c55b4c7b8186030405d80b50c6e2bac5f783e715d200b41bc8c7b0451340e03d8785034a06441478c8d14f9327e63f81690302327c2b98ab6996732345474c9f85fe015464f8cb30a3e32ac572854515b532ce06180c1017618d411485bd03c62a7a64fc07d18fe1e140d281af0322030c0608635196616f403e8c7f00aa147c655854515d22a0c64f8abc99672bcc5458ac7193f0a3c6464785830a29323bcc0c30182015431a85bd0a8a147c64f8a528d03137c217420f8186030431a85390b79002e0d281b1035e06140c880c100aa1e140058a43149e295c06982931a0e083c68480a90d0e1cf435680c1016a30e410a8cb31491083e0c281af0016293c14981a51486) (ReplayFast.packedGroup 6 0x86e33480c3018218d403d85bd0a3e2f9c0d3819100aa18dc03c821b0d96035c60f840b081e342a365c0c1016a076c0f086ca843701e400086690186030431a807b0b7a147c0c880b500aa17bc2f380d3113a15542a783b50f42076c006800503c2097c623840b092202a434186850d0e1a243a5874d0e7a1c9c33a869b0d5a1c04033817d02f2086c1a081c10975227606980790cd2030c060863500f616f428f819100aa22740ee87a0913b034c03c80010cd2030c31a80c100f616e42df8be7034e00d40c88055113a32a453180a906d630cc15d4ca98186030431a85bd016a102c2078a7106d6316c0ed81e104be311a538cad50a6e2b32531c00b00f6298c03c8be7034e162c0618635018216e4676866903220154150c2a11951298e531834b14e133b65448a7a9953030c31a80c100f6329e2dc8a9d8b7e1a0244ec0c30c6a03042de863b0c6e17bc2f3834b0a9e2a742778bef04e2137c5828ac50922218e18f8928800319a406180c10c6a01ec2de851f17ce069c0d980350002064402a886314fe2274577807901a61e862028c1e8cd3030c31a80c100f616e45f381b3016a19a41498287051a2ae425f8aca8cd3030c31a80c100f616e45f381b3016a2a9c147828915422a8c25fc2cd04b501ee5f381b300f60da61b48295052e2a9a1b4cab305262bca03dcae501ae2f9c0d98035001618dc03d8aaf15de29bc1b48ac3063e12fc20684110a5332a458144bf86d22b0c0f0800b14de01e40c880c3016a015431b80a90d0a1a1c3a6873d0d6a1b5c12b857316062fbc1f38afb06f22b8a1b4c00b14de01e40c880c3018202ec05a80550c6e097c01681db07ce2c0c2068c1f0a3e14bc1e28afa80f7035c5f381a70366064402a86370c6a104c294837500f60da403c80a90d0e1cf436b8ced097e29dc5538aab1546191c33444bf897e06cc0d38375018202d431b863503b6077444e825f19fa191c53c8abf0cd30dac248895c897f104c0c8805500f202a434487270e021a1c39e86ad0d061d2c35e81b3034e0dd460f821505fe12fc32386690f422a14248833c897f104c0c880c1016a2bac55c8acb0922096c13082b70b2a12fa334c6470f420dac334833c8f4301e420986370c6a2574653866989222b3a1b4cbe70366069c1ba84130016064406080b50c6a297c5338a5b14c62984323836b04be1e840ed8ca680f72f9c0d981a70a520dd4209800b032201ec1b48a5f14ce296c53181e106d6329a294c41301ae002c0c880c3016a015431b86690302297c68a8c9514c23354054857317de0f9c343852914d60de439e86d70771345600581910186030405d80b500aa097c139802d03b6282c03b8c1f0a3e14bc1e28a6a8cd3104c06b8be7034e06cc0c8805500f202a434386890e7a1c9c36b870106d233b43348a7f150a191c24884be8cd3104c06b819100aa01e405486870e7a1b5c1b48ced0d121c9c38086830e9619ec5f381b3018202d468b86471a2a124455f825b04e609843348a1e9a2f01e406080b51572096c13982610cd2286268ac191097d343618c893099db030c06080b500aa18dc1e383e7005a0de412f8aa115c6311a1b4c0d706d1227e2978cb086d302d4061863717ce06cc0d384130322015403c80a90d121c9c366836907ce0de45f786870e7a1b5c44f8a7715c62a0a44fcbe7034e02d431b80c30366104c0c8805500f202a434487270d9a0da41f183e90d061d2c371889e994b137c499489f89be10a21b4c1910c6e30fc1b4889f15d50da6323831f06d20d2261fc637187e29fa62ac573125930fe542831f0ae612444964c1f987e085a5f3c0011499227e24887838ae6307a1a5c0c3018218d46764035800206d452640018be6179c0908035154a315419b831706960c0400080f10526064402a8d0d03ba329233fc637081a1044685434b806a2a9433f8c55060204842f985e7066e0c5c000829300aa03545f3834b0f06227c587478386021e0c000489f80f20a4c31b86351a2a2b0c18f88c11192227c4624d158322030c06080b50c6e097c12d802d04c20f9c61b840d16050d2e02a8293060203545f3800100f2002c0c880c1016a22f468a864708260d2a68acc2f19f2098412d4be78186030431a85bd0b72147c2df86c197ce086a000c2930016030405a86c1056a1ac4381868b0cf2064402a80d7080a02a4000806a9a1b030445e831f19fa2adc1388a9298ab315456c4d038ae62ae2653c29500aa035405486830d0e1d2c39e86bd0d5a0aec10b85bf0b1a147c4af4c5b850e030c06086350b7a16e428f85bf042e2f9e5f382ba98ab03040908035064229f2365c25f14f119fe01a81210016030433f88cd0d96299c1908a5a919b06ac0db8a7e8d97030409080350cfe23341b28aa5018602d431a86cb18b6329c143828d052a31546804ca7913a03c403c81910186030405d80550c6e18d406b840501521a14343874d0e7a197436f86ad042e147c2de8af30a5e2ba45f78aeb0922329c05780b500aa004c1e8803100660fa404d8a1899eb0cbc0bc4ce18e9e1cde39b85dc98b72274078819100aa316c652ca2d0429316e06180c1016a18d4143828d052a2b2c62acab915e6315412d46cb954a00d409080c3018218d4190835d05fe1b2c143828d052a29ec53c8a8b187a315616685b8945b1ac438186950259)) (q (ReplayFast.packedGroup 6 0x64406180b50c6e2a2c53c8a8710ce30fc540838107cd256e11580009213002c0008c7f192a100c0c88055067e21e405486850e9a1a6c341874b0cea0024057822b00d6000c019803702ee29d46478a0e90cf01544334905866a095247dc00118fe002c43dc18119aa29ca1ebc57307ad1e16005800118fe29840c880550f09213e0008c7f14f2002c530819100aa284c0c4884f15861e160da8a49028a30543c28339038d213e31b86350c8e12444274879851e3442433c65f01511e8625a8779876a1a8e2f385f108e9197e341874b0cea01542cbc03900d50d160a28784867f100c2cb80c30c6a03042dc85bf0b7a147c005800118fe32540c880b500aa170c32f86a3077632540c880c3016a18dc31a86d70db21cf439386870d2602a41478a7914c2069c2158a4907d203c41f1812d157e0d1419f849112611a8e02a80c30322000463f800b192a030431a85bd0a3e165c3bc81ab0d462b0a3bcc65f00aa030c0c8800118fe002c64a80c10c6a16f428f859714f21a8e1478cb88cbf01540618191000231fc0058c95018218d42de851f0b2e197c33f86d70db21cf439386870d2602a41478a61158606d452481450d4519fe02a83ba8cbf015405a80c30322000463f800b192a030431a85bd0a3e165c65385c38c6e1b9c375873d0d9e1b5c34683b901520de41be828f07ce2afa239c4df08e5165e0058a650b2e2b640d48a7c8b2f030c31a80c10b7a147c0c880550b2e12d40db820f028a03c42e18be10771170e0038c528b2f2b840618635018216e42df85bd0a3e064402a85c30366293407885968b87030c05a863709be10bc373873d0dae0ee41bc837d11f5165e02a814502522f7c1dd45918ae6095c12a800d066a05da158c635193d01ee147831f001e00440be83cf04ad002656480010186030431a8639001201ec2dc425380aa32e201accc10775002601a800b000231fc64a819100aa028c0698009119a29fc5338af315722bbc0d38413149e02a4078868504a61d34248869b063a05f2004c2b1000231fc05180d3006a002c64a819100aa18d45728413015200243438a5b14f20dd439e831f1212241436b85730b21104e2068412801306ac57280090c8e2b82004c00b000231fc64a80a301a6064402a80a90d121c9c36682b10692069c5728ab70016000463f8c9503220c7c0c0824d00110ac602a800b000200d40518c7f01a60d9c15845918826030c05a80550c6e191c2cd859103562a145f783e71a122a0a2c8c0c3016a015431b8b0317de0f9c6848afa882718dc33f8413082206ac29442b997de2c0a158cc7f192a06444668a7f14ce2bbc0d38405149e02a407886850e9a1a6c129849119e9094e0c8840501521a1c39e86d718f6065617f852c80cf000463f8ab90016325406180b500aa18dc01b81df0026094c1bc857311f500d600080c3018218d401a85b901460ae401a8001018618d406085b9014606ec1ba8067032a31fc069800b192a064402a8c2f0016000463f8c950322015461b86350b22165c4b24195818618d406085b9000231fc0ca8af31572170c1318af1045e2a520cac2b1018618d406085b9000231fc0058195120a197c67c822712bd065615880c30c6a03042dc81951212198e2c78ae4832b000463f824d156d019e0dd8001018618d406080350b72028c1ba8c7f001618dc03382b912ce256c4838963049a2b1c5308ab90c8e05d40b88341158606d4524814503290ae61b58ad880cf000463f80c30c6a030401a85b90146034c0dd83750016064402a8067192a18d415c8967120e258c2cf8cf915e5019e1b58af3080e002c0008c7f192a064402a85a0806b06ec0008c7f0c7200d433180a30b9e0dd40698067045e09ea334c1451829086e6618aff08122c1a033c21b00cd083e57781b5149d019e2df800b000231fc64a819100aa019c334877900661e84133820f14ce0624515420f8c6a0dac1078879057221ec2cf8a728f43002c0da800118fe064402a863514c22ae4524818906d603c43c28195068220c2033c055006e019c33b873d0d7e0adc687826315711de60008c7f0016064405780550cd206d43bc8a45152a29745078c8f151e0c7c3c24779845e0002334c22f1535198e000863900f50a8634180a88437086c0da8ae084370514526420f86d60c7c4334035800218e401a8413185201ee10785d4806b16fc005800118fe32540c880550c7200d405185cf01a631fc117807a806b002c0008c7f192a064402a803501a602a4341874b0d7a343c56c40d39a260a2455c407b81521684341874b0d7a343c55c8263152900d60008635036606ec63f837706ba0bfc01a8285156d00d6005800118fe32540c8805501521a0c343874b0e7a19d436b86910ef2051460a8a6480032f9c0d3800114ee034c0058a5f00f219a40c88055006a2abc33182a0800319a406180c10c6a01ec2de851f17ce069c01a800b016a0154000821b14de2a1c03c80d318660d2c569836b18b6076c0f087a08697030c31a80c10b7a18dc2f785e70696153c5f78401160530ce0c880a90d0e1cf435680c1016a307c6588c4a8f43097c561421b8cd2030c060863500f616f428f8be7034e002c0c880b500aa18dc10d8a5b01a61e84531825f005a076c1f38c1f00fa29b2531cc9514c222760f08c1e8f4318dc205840f1931) (ReplayFast.packedGroup 6 0x18dc248868f17de2a142ef8a548d1f019c005800118fe32540c88a8314a6177e0a28c5883bf002c0008c7f192a019c15c819100aa05b419f8ae5052202a4342874d0d6a18dc0b881df0d1e2bea0efc1710016000463f8c950012019c15c819100aa05b40df833f15ca0a4405486870e7a1a4436b86850e9a1ad431b84910bbe2fbc5428187031228ec50f827703be063a2efc16f03222a0c2ef8a52867f000403380c301820ac456d406d8cee01b20dfc00100ce0ae463f816d001632540c8805503660bdc18f828f015206fc342874d0d3605dc001800b000231fc64a819100aa257a15cc0c3018218dc19f859315f632b415c433f8562101457d41bf800231fc033816d03660bdc147831f001632540c880550c6e02a434186850d121d2c3a687270dc61ad4366833f037e2bec587868f950e2fbc0c38189160628f45108573031e098412a41bf85ee0a3c18f86370922197c3238349037e2a0c5f78c3e837f18ec31a8187038606fc49987e709da054c519465f8c6e309a19fc0670002030c06086350b720ac42df8afb0d022a0a17bc63715d22bbc5f7849115d505b662384911585019e005800118fe32540c88055067e100c0338a7314c21a3c14880a880cf0bdc19f800118fe18dc4b2816d00ce24b432f81b715722bcc51b857315d5197e44d877880cf25940b6889b05ee064402a80670cbe06dc4668345149d197e4b2889b08060cfc005800118fe32540c8805515ca197c05482910db228960788a488cbf019c4b2865e80cf259444d8403067e05bc03381b70db228924b2c89b12c905b60b6889b05ee100c19f800b000231fc64a819100aa29445ef80a915021de25efc89b0016000463f8c9503221a143a6869b02f203c45264a5182da226c17b8403067e002c0008c7f192a064402a817514a202a436c8a81836e29a655c829115e51b660008c7f0322030c05a80550c6e2b941488a7914922b0c24885df157e1a4c1f3872706f21b641db4a5185ee0644343873d0d22197c25a81b7119a083e2ef820e8cbf1a1c39e86910d061d2c34f889b0016064402a8635037229f432f81c7828a071c6398c148cbf226c06180b50c6e295c2488a5507ce197c1c08a5091370bdc201833f0016000463f8c950322015409081b3041e2ae4579829101521a143a686df146e226c5754a378016000463f8c950806064402a82f7067e2bcc55c82910152030c05a863714570f9c32f838115cd05b61da85e70be205b451581a7035611d2515c067036e019c0d98778944b019c0d980010806002c63f8c950322015405486870e7a1a4453e8a1b8bbe2932033c2f708060cfc004800b000231fc64a819100aa2ae45798a7f0522061c0c480a9146a28643428277031e1d3454a82610cba1ad403341df84c2077a503c0c3015e02d431d86370c72026404f801d00960f9c1f9496583561de20efc00b000231fc64a825104aa077c54f85731a0d258e11985cc85ef00041da833f001631fc64a84030322015443c80a90d1e0bdc0d381ab0d45257e05488678d061d2c33a806a8d1f0cfc00580c3016a18dc47d83e70cbe0e0453442f78016000463f8c950806064402a833f10f202a434487270e021a1c39e86910d061d2c34f82f70d1e2b1c53c88670f0a2b0c4adc64709be12ea347c2f70016000463f8c950806064402a833f10f202a4342874d0d6a1a6c18f868f02ed219e17b800b000231fc64a84030322015419f887901521a1c39e86910d061d2c371869f018602d431b8a790f0a2b0c24884df157e10a41cec3e907c50bde005800118fe3254201819100aa0cfc43c80a90d0a1d3435a869b015e02d417b839d031a242418f886702fa00340778251146e09840258098921329e40c38a2e873b0bdc005800118fe3254201819100aa0cfc43c80a90d0a1d3435a869b073a0c7c0be868f801a09441308908873b002c0008c7f192a100c0c88055067e21e405486830e961b8c33a8009015e02d453c8189142609dc023809b151e0fa401b8429038201a217bc00b000231fc64a84030322015419f887901521a143a686b500120abc0b8895b073a0bdc0028037140e2a3c507868f04a10bde005800118fe3254201819100aa0cfc43c80a90d061d2c33a863b05ee13bc0da895f0316290c514814100d1257e17b84db000231fc0058c95067e21e4201819100aa02a4342874d0d6a05c4004895b073a1a0c3a586e3015e02d44b1818b141a026c1f4842885ef000463f800b192a0cfc43c84030322015405486850e9a1ad40b880090d0e1cf44ad839d02de1a4417b81b512be25945218a29028204a24b2c1870bbe28924afc00b000231fc64a819112ca177c5068a7912be29d24b2ca49141229144afc18f10cb077c43245df80aa0514094439d831229e453a81df04d6094217bc009067e100c005800118fe32540c8805510f202a40b8895b02de1a143a686b50cba0cdc06180bb016a18ec2ef86370c7217c40dc895f030e062451580f712c6286c4b282f708aa0e741f3802f07f2076c0c7801304c20df41288abe85ef03dc2ef85f305ee0472515c635147e28f426f86471265286e2ef85f301ee054c4b182f7022d259606180af016a18dc1f1809b143e12445104963800231fc19f88790806002c64a8191009e011c4338a1a92bf000463f833f10f20cdc201800b192a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e162e289408ef318ec31a84ef194a2a1235bc05518711ace200805519550ee602a83b88d5330e43548cbf07ab1d2c28f86bd07aa16d2033c06715c11a7e1308cca868b01540f5825f155e0794149800915350ade03586750e961acc0bac26504a1019e1a282ab0506031405b84910c6e019c17b8aeb07ce0de40ba4067868a0aa414f8283018a02dc248819d00f218dc31a8067056e2fbc1f183e707d20de434f851f0b6616fc0ce807900aa035c20280a90d061d2c371842a8d3f067403c805501ae10140ba889d15510ade02a8635159e2aac06b840503c202a460f86830a3e1d2c2d986bd0b7e099415b4067868a0a9405e8491033a019a34ec4df0f1d1a3e61282c68b3f003c1db406780ce311a1eac5bf05750d1631c833f010a18dc20c83e30c760f9c1c083fd0046000406380e311a10cfe2488adc857301e420082b915860a3461a42b9880201e4041825b188a0b2456941df81060a9412f802d0c6e10641f341c78a3e307a033c40f092201e4000863b0c6e18e4033800b80aa2afc04181eb054a035c0054067810a10641f183e7005a0de41c083fd00ce05d603c80d718c5019e1418289018e097c0718ab48017097c55581e505262a64004c0a9006e219a000c0d70002002c06180c10c6e019c0048a6b17de0ac447d400980ce002c0008c7f192a064406180c100aa05d400481a7035206ac10782b901521a143a6869b0d6a1b7c19f82b1038e05e40ef8a24838f18dc19f8bef07aa071c1a285de838f29640e38af287ab29241a2c0f1065205f219fca53157a2ba40e3c0f100db0c7c0be400982ea019c005800118fe32540c880c30182015431b8635067e06dc0da820f00da002434e8bef038e077c34d874d0d0a02a435b8cef063e24c449683450b3e2a2a0efc17902f603c418f8a4e838f0304061800100ce06dc107800b18fe32540c88055038e1a7c054400980da0cfc0db817500ce18dc31a81df00120f545f78cef063e24c4496859f0d1d0f562038afe8013077c03680c101860004033833f036e083c0da81750012002c63f8c95032202bc02a863701521a0c342874b0e9a19d434d86b50dbe1de41ea8bef0bbe03c40be831f14fe2bac0a283d7000e01a22efca4f14aa01ec1eb43d595d20c7c2ef41df80da0304061800100ce0cfc0db820f036a31fc0e381de80db0304061800100ce0cfc0db820f036a31fc1588abd0d3a2ba418f806c867f000463f83d5067e2b941488ab687ab0cfc000800900ce0ae40ba800b18fe32540c8805501520f540d98ae50016000463f8c950322015405486850e9a1b7c0ba86370f0a1f9c5f787f9001e03c41eb8a548ff329f4005800118fe32540c8805501521a1c39e869114351f9e0338ada8f0b000436ccc7f156d0f5634487270e021a143a686df0d6a1a6c64a81910c6e06e41ea817b02f2003c36c831f15d22bcc5f783d715d51b6634487270e022ae453c8ac312b62b1a1eac191015e02d431b86d90ef21e145748a7f17de061c0c48aeb146a28642b9804707aa0fa404d47858c6e18d418f85df126224b45f7864719151de65458af3185a0c7c130817d001a094236cc6370c6a2ae453c890915862b1c32384bb038607044ae89db0ff1062e34680a882eb019c005800118fe32540c880c30182015431b8175034e06a40d582f7041e05b415c831f01521a14344874d0e4e1a6c35a86cd03162b6c5f781bf08261b6407881768db30c7c36c8b030c8e0cbc1a446d9863e15cc482441394ae124452a41bf961e124432f418b8016000463f8c950182030c03381750352083c0c8805503560ae405486830e961b8c05a86370c6a16e415885bf15f61244215839d15f105d603380010322030c0608637037e06dc0da818b041e05d436c869d17de0ac4677831f0d6e0d1420946b794b2103452a434580aa0d1234ec1b5036e019c005800118fe32540c880551506294c35b80f1028a1a7236ccc7f157a0ac40e3420f841e0a3c1488ae905622bca107cc7f15722af4158887882eb062c0df81b5036e019c005800118fe32540c880c30182015431b80a90d0a1d3434d86b50d6e2fbc158869f02ea05dc00680f104ae326c52c4175837e062c34f86870e7a1a440db84b5032205d418f820f14fd1a7e343873d0d221a0c3a5869f036e000463f8ab90f0a29e235bca53157a2ba40788c50831706fc0da81710316029c03686b68827104c54546b780ce101c347c4010cbd198639e8660838f311c2068ac680db019c004800b000231fc64a80c3018201541588a8314a62af40a285df0d6e1cf4036418b837e06d40db800118fe071c0c5825590f229a20c5c1bf036e06d40e3817100ce0024005800118fe32540c880af016a015431b80a90d0a1d3434d86b50dbe077c2ef8bef03162a2c4668a8500f615cc1e9825507d2022c130809f1419177e5418187031228e450e8277031e219454b41df8016000463f8c950322015405486870e7a1a44341874b0d3e019c0048ab9188e29e45248ac7109e09dc65941c780ce0024005800118fe32540c880c301820ac45418a53157a2ba40c4828f143a09dc6468a96837f019c005800118fe32540c880550c6a05b415c81bf03720cfc572829101521a0c343874b0e7a1a7c34881df0bbe295c0e38a868bbf000463f806702da002c0df833f15ca0a4415c8c950322) (ReplayFast.packedGroup 6 0x117c07484f282df1a143a6865d0d061d2c33d807900aa2a5c50e803702dd024e03c805501521a143a6865d0d061d2c33d8909006e094c5558a1106fa024a129c05504a52426342874d0cba1a0c3a5867b00f2015454c8a0f06fa00cc049c09301191e5e14b80790336015405486870e7a1b5c55f8aa1120a2af42348796920b015465748fb80ce164c5838401158e020c0f58ab3066e0da40cd807900aa02a4343873d0dae234457f8469069a2962468c37d119b01541db47f98d0e1cf435686830e9619d4563808303d62acc19b83690002015463a829903ba09d412f8215027a008401482ff060204ec52c4593833601e400086370c6a107c26c84db0ff231fc15482b10b722af444d85bf0b26227e369874b113b1b8c21747f98002107c0cd83c910ce1fe444d846908be19fc5508ac11492051c0c1c3010305226e201840115f1219e144829315451fe600083c9083e066c03c80550c6a02a4343873d0dae1ab42c987e7157a168c1528cc48fcf107c0cd807908d219fc5508797869a292233fc6350c720a942dc85bd0a6e17522d1c05515522af404182a51969164e02a800b07fb0df41db43c98c6e18d420f84d9033601e431d85ef0bce0a7c2dc85bd0b96153c031846908be13cc07480c701062afc5508a49052610041a6c0f1060214b21a4c1e104a714bc60f410581ae01e40cd831f161e0a4431b8bef15f610440828ad304a60cfe31a86390b8a17444a0859b1279041631b8bef161e2bec208829100aa02a4341874b0d0e1cf436b81050d0a1d3435a86e3067e0ee4291823316190cfe14880850c6e0de400883e504ae0fa43fc858f085504165878afb082201540828aae855b148c49b42a38a5e24da139c29904e5019e0338ae082df21e404683c9012705bc009406781ae024c033833f055a0d2457282910b26067403c805501521a0c343868b0e961cf438186e30dae1ca41fe80a315960bdc15185c5069a168a1fec0670b2601e40ce8093067e0ab41a48ae50522015405486870e7a1b5c341874b0dc60c7431b8bef0c7618d41fe893f10ce0d3604280550c6e19fc2c6842b07d20edc1bc83e48693067403c831f01ae0d2414d828f0b2601540548ae50d0e191c39e86d706990d2606b828f0b26015405486870e7a1b5c1a48ae50c8e0d3631a893f0c6e2fbc2c980550c7217444a0858d0b8a0eec56643498b260154054868b0e061ca431b8bef0c6a18e41a48647127e0d342c6896312810d362d285bf0fcd0d262c9805501521a2439386cd0d0e1cf436b86830e961b8c33a80610c6e2fbc57f82a3069a0bfc129851f0452078c54f803700d50ab606b8067067e024c1a482ad010a18dc06283e706f20a0c2c9819d00f2015405486870e7a1b5c66d806715ca015417b8ae3154d0ab60428637018a0f9c1bc828317de092c2c9819d00f2015419b831f055a1e5c06b80a88f2f179c2f785530c6a1e5c323893b127e163416289408f2f1a1c39e86d70b2601541db8afe8693035c0498067069218dc19f8bef0f2e226c2c98079033a2b94148805501521a1c39e86ad113e07dc553489b83ee2ba23cbc0670b2601e40ce809306922b94148805501521a1c39e86d70d061d2c37185e70c6e0cfc5f785ef0aa618ec31a83fd063a24ec49f858d0f2e219e5748c5f150613bc65247978a5e1a045538c5f14ed0ff631b8bef05462b6a1a4c067067e024c0ce8079063e0a3c57280d70c8e18d449f85e70c6e2fbc2f78553127616344a086390ba2164c02a80a90d061a243a587270dc61b341a483650c8e18d431b8797010a000431d863910ce0f8c1f380c70702038c1fe48678c8e18d42f3863717de17bc2a9893b0b2602cc56d8635127e1634000852f085e1a0426d8a7713c60762151c055010a18dc25b83b708520de41f483e4812718dc19f8bef0002179c31a85f101260a8c63f8ab9054e10b61b1830b08e90a8e033809315ca164c0ce8079156e10b414182a305320bdc5538acb0a5e0354129442d956e019c572833f01ae10b442dc295154910b631b808504be00b41f283e904b609842f38bef0bde154c2c9819d00f2015405486830e9619ec371887910ce09cc42d84b7085a214e2c78595198e213e0b8885281270cfc04280670b26067403c80550c6e024c062828307ce0e044278c7f05362aec55a803901aa257a427c093018a0a0c427829901ae019c2f38637067e2fbc2f78553010a0f9c1c08593033a01e402a80a90d061d2c33a85970c8e216e31a86390ba2216c0b8893f127616344a0485b8c6a216a2cbc0550b2e2bda427c067109e2b1a049c33f00ce035c049878598fe2b1c32386350c720c643fc85d10f0a2ad23fcc63717de18e44b187e68127019c19b83690bce18dc19f8bef0bde154c0428593033a01e402a86350c7202a4341874b0cf61fe4323884f04b6097c130802d07ca0fa40498171127e24ec2c689410ba209cc433887980660242049c3e904c2015405486830e9619ec2f385ef0aa618d431c809310ce09cc2e8885b90b621642c6885490cf284450e88658a5e094a427c64700ce179c31b833f17de17bc2a9863502da2a84297831912751fe60428079000218dc563825b04be098401681e507ca2a7c1f48bc5006e024451147e78c6a24fc2f785e7128208cc2c6854912751e3e58385ef0bce18d42a988951275)) (q (ReplayFast.packedGroup 6 0x1b6c57288cd0fba05cc054892707b91f762f383b50bde154c49289628db7100c02a893f05060aac1528ab9154e078436d83b706f20df442d8aea8db718d436986db0e961c0c37186b1085e085c2df851f0b6516760b486350326167453f86a186160d8a2ccc6a10536000431b80670c6a024c26c825718fe136c0c1807900aa100c49f8ae50b322bac55f8c5f06c60a4454282ff0616064c6418a548b33015404980670c6e18d400084d909b61a8414d893f15ca100c03c837d076e1b4c36b874b0e7a1b8c343842f08520fb41e58599015205cc48b459998fe18d4148859914261f7407188fa927f100c31a85b90b7a16fc44fc51f113d216e31b83e7810a0f9a350c183076a024c13a8ae5082218dc03386350002136426d807900aa24fc1ee885b0a5e1a84553829118be02a40c98a7690b7015404980670c6e18d400084d909b60ed413a8ae5127e0f7420885e70bde154c03c885b12c51a861da8637112a14bc04283e7154200b435049638822331c44fc89f07750f7620883b50c6e1a0c343874b0e7a1b8c36b8429076e0eec1f4837907ba225249fc3b5012609d457284110bce17bc2a9863700ce18d400084d909b601e402a837d076e1b4c36b874b0e7a1b8c343842f08520f2c49c885b82e6216c05449398b7e18d449f85951245024e033841b01262b6a493c6870e7a1b5c468409380ce105c56e892700ce107c57280930ae6245a493c31d0127019c20f81830126249c63f80a31571249e033841f0c72024c2e88ae5082e106c1ff80c5017205a42f785e70aa6019412d8261120a05cc49189258a5e0cfc5514923998e24e2482c8cd00f2015449d8acf0b8a1682466c28b052a2a8a032c05500ca2ad4550852f1975024e36c818300ce107c572841708360ffc06280b900f2000402a85ef0bce154c4668925010e024c1398ab91542317c14a8905138a3302049c1831432024c62f81931419021e31d8639010e0fb41fc8922924b18d455f889515d6096c663836105a224e2491c635124a249c2cd8922919b0ffc03c817302e22334047809304e62ada049c067083e2b9420b83ff1426024c50848cd80ce107c572841707fe2afc5558093852a024a047c03306fa0fb4047867d0e7a1b5c466418381ae060a4afc30112bb15cc46248fb80c20a6c0634591958e09cc51142758bde179c31a896283e71a6c35a85908307019c00086370c6a07cc147831f03060f1c20b84d911f6257c13a8257056f18d431c840712ca197a13ac0850c6e019c20b83e707022fbc57a8001004601e4554895d04ea2b340f0803900aa0ada4aec3c712b9257e20188fb8c6e019c31a80010306105c26c84db010a0f8c1f481f3051e066c03c805501521a0c3a588fa84af021431b83e70702008c1f186390536031c0718bca830707cc0cd806704ae0ffc201895f15f211a422f8a551602051c0c182b1080e2c1a158c2a90561060e52a828f03062aaa4afc40104ad09d62f785e70c6a0a7c2dc85bd1212257a12bc1f3051e066c033807900aa02a434286870e9a1cf434d86b50d2209d412b859115f211a452a80f108be04a40a38b0084af09d40f9828f00f2066c02a80a90d0e1cf434886830e961b8c0338a1b144a14e41af8257069a2be42348a548a7318dc31a800109b2136c15485bd146a14e46694a2580aa2bfc512845f01e204a40a38b0a946b0a6c31a85b90b7e10ba12bc63700ce18d40008a1b09b2136c0f9828f00f2066c02a80a90d0e1cf434886850e9a1ad4341874b0dc60c7c1af81e104ae0f2c1a68a25146616cc2df8bd4946701540e34a2595fe11a452c434d833601e41a64a1b8836107c57f4a0f866a09424f1c05513b7001c0354591863e0a3c0cd80790b21259615485b90b7a14e42ea427584ea2b724b1c29f0b7216f44afc5cb0a9d09d60f9828f00f2066c02a80a90d0e1cf436b86850e9a1ad434d807b119907ce0cd806700f207cc1e3827512b6077c201895d880e197a4adc3c70806311a13ac637082e02141f3838106f2008c0168bef066e01544ad81eb03be097c1b4829901521a0c343874b0e7a19d436b8597119a09d4554495b8c6e18d4000841709b2136c04283e706f20f8c1f483c7188e2f0c46648fb8dc610a20f9c8fb080e23ec14b819b00ce01e402a80a90d0e1cf436b869103e631fc55f88d112832af42348a4901e2117c0948147158107ce47d82970336019c3cb80931282019c0cd829700f2015405486870e7a1a440f9835f80aa2aa42348a4701e2117c0948147155907ce041829700aa02a4343873d0d221a0c3a586bd066e07cc05e827508d2117c352835f04ba09841b382b286bf1a1c39e86ad00aa00b40ed82170a3e0d7a352c0551a022b445258147025509d604186870e7a1ab4341874b0d7a19d414b800100aa2b34352826104ba00a40ed81e5042a2a5c17f830104ea294c09e813a8d4b0a5c64241f38106000431d86370c6a18e412d825f04c200840ed81e5050207cc20d84d9018e117c07084f283e71a0c3a586bd0d4a0a5c5668a97006e07cc19582b292830a5c03c819b00aa02a4343873d0d5a1b5c1da893b1556225410b8011077924ee03c805501521a1c499c73d02df1b5c1fe4093810601e402a80a900ce000414c827104e6096c12f82610042076c049890902de2be2484c63b0c6e18d420d84d9018e) (ReplayFast.packedGroup 6 0x1ab43e683b9002208723e6c58b18be0a7431a851f0a4e16d454e8a888cf718dc0418d030fa10b065728aa70c6e17bc2f38635076a14bc2a987cd0f9e271c49589cd018e163c14c89c915720b04126889288530b4412d4179941e05ea005c00b02f210a41ff8403080e1004492865e885305e4553800b00ce01e400080550c6e18d421484d9124a136c1b48ae5127e18dc2f785e70c6a0ed401a852f0aa61b4c4e689c70e9619b62c7889c8853019c03c841b083e105c5748ae515d614bc1be86b310f21b541e4c74d0dbd05e60058067000205e41ff8403080e10041e4865e82f3066c005806700f2000402a863b0c6e18d40bc84d907920da405486850d0e1d3439e869b0d6a1b7c36b8691006a10a4512835f00c62fbc234845f069a177c279879701d2020c14c80c6885318dc31a800100ce0f2403c819b00aa02a4343873d0dae00d4342874d0dbe1a0c3a586e30cea136426d8aff08520fa43368af907c702141f1466d80ce01e44f183ed07ae28741398abc806b015401a43c98c6e09d414f806317de24241e4859f863e1e320bcc19b001601e402a841b083e105c1b480a90d0e1cf436b817915522344555417980f2066c02a80a90d0a1d3436f86b50d061d2c33a841f0836105c033817915f219b40e3c9e307a105e603c819b00aa02a4343873d0dae1a143a6869b00ce05e418f859f02f905e603c819b00aa02a443287f88017019c03c80550c6e002c0bc87d50cf62bbc5538ae9033a018c5f78aeb10c60da457280a90d0a1d3436f81c710f1218e0008635053e16e42de82d30a3e2ae414683448fab18dc20284010a5119ee0bc800b00ce00044ed83690cf61f5236ec0e9018d19ee03c819b00aa19ec05441c786f200440e383c48cf718dc5f786850e9a1b7c03380790c6a218c33d831f12622b941eb86dc8cf718dc5f786850e9a1b7c03380790c6a1fe444c867a8fab18dc2f785e70c6a2bec57f85530c8e273449889d30faa163418f89d5157a0a6416949db80ce000431b863504ea0a7c2dc85bd00c6147c16989db07762a824edc19b00f20a4c1a2c05501521a0c3a5867500d6001460f42d38106096c16980c682f3002c033807900aa18dc1ff834515de2ba40ce8bef083a2bac1b48ae501521a143a6869b0dbe21e4007817d065205e243cc3d707a22ae41f6827314311b763238b028cf72c0c56183d104e60fb4510434580160154033867b07fe01e40cd836901520d1436e407b8d0a1d3435a869b033601e432f87f900f621e24b1c6471a190d1631b8bef0d0a1d3436f80670c6a218c43c83451133191c4c9434583360ffc06280b900ce01e41a248798d0a1d3436f83ff016602e403380790cbe0f441f483eb07da2bdc511804b01350d161a28b0307ae2b0a431c6830e9619d44f146dd818a02e403386370bde179c31a8afb15fe154c323893113a6273418f858d157a12fc4ea467b83360ffc06280b900f2106420e8af915520a4c05486830d0a1d2c3a6867b0d361ad436f866d07a2001c03d8abd04e6096c50e8261012119b614980b3017201e41f483eb07da2bd450e827300962af444c809c801701e402a83b50806002c13a83690dba2bbc0ce866c8dbb0ed4005827506d2100c03c8055033619b605486870e7a1b5c01a43dd954209cc50843bb863e243a141c63b09de019c31b8b0f15161fe426f8862806b0ed41db83bb06f20df442d8895160d002e201807900aa002c5778aa7033a0a0c57283690a5e00d2141c0c50806019c03c80550c6a1064575837d05061acc28f85270b6a172c57842838daa1b5c3a6873d0dbe1a1c1e880a907da0a34034ca1904e62ae2005c403076a01e402a819b00160da421080a90d0e1cf436b86850e9a1a6c341874b0dc619d40cd80b30172100c03380790002015431b83b707760de4003800f07ca01a40be817907d204f418f84290ff2136c0e0852f03ae29da005c4190336031405c840300f201540c180a9051e0a4c0058aa106fa09cc12d83b71422098436e83ed0cda21e20c1c0550d0a1a1c3a6873d0d361b5c1db80938336019c03c800f06fa05f418f800a80cf035c1ee809303060a0c4e28ae5080e019c0518acb0516258a033c1830126019c31b8635000213641ee8283138a2b942038c7f00f218ec14d89db06c6317c17f830b0b3a286e279845f157a294c1488c8293b7024c1ee8283138a2b94203820f12c527161588ada8507019c000809305062b9420389c512ca07da4e2c36912c5259631b863509b218ec2f985e7053a317c1b184f308c20c4a141c3dd0126060c03386350c7224944b282830b7216f42ea85550a6e29c41438aa892cb019c0c18093124a0f7431b86c115d2258c5f7840115d51b0600080550c6a18e4155836106c616e42de836505fe16fc2ea851f0aaa14dc53886c11551258e1ee8067030601e402a893f95d211a422f8a4f15da06640a38c30924b18dc31a800109b218ec31c8275053e018c5f7845f121213cc03f8c5f14320fe457588fb87da1e8a375c6350c7225922ccc0a90d061a1c3a5873d0cea1b5c4ed83b687bb166431b80670c6a000404984d909b6060c03c805508060f7463f87dd15ca028c55c8acb0522171421786e70dd61cf436786d70d1a0eec0548173067d1f76154893e87bb100c2cc863700ce18d4000809309b2136c0c1807900aa))) (q (q (ReplayFast.packedGroup 6 0xdc03586750e961b4c1db416b818a02e4000863506c20d94047825b04c2015405486870e7a1ab461b8105800218d4062836305fe02e44508aa2811f015431a8ab515420a1c054834507aa1a0a004c419018a02e4005807900aa0414047825f03ca003c5538acb152a0a1c004400f801601e402a8867001d041620c80b3018a02e4005807900aa18d468980a90d06024c3a5851f0dc616d42df842b03060fa45758acb07da0fac2d08a190d3e2b9a047c41900f7002c03c8055156a2ae4144800f830602a2005c0010016003c1ff86370c6a100c20384010faa197c26c82b104ae2be2036c6370c6a0c7c3238930801f002c14d806100ce01e4000863700f6003c0cd81990b3a317c07487d1149e031c234807f010a1e345748a1915d605ac047400f80f6002c14d8c7f00f2000431d86370c6a003c62f836305fe0c2c0368105138a2b940c98a1b09b1064e03c80551586064c1488c88820b01b4007800b000218d414d836306160bfc1b08c5f00f631fc033863b0c6e12d43d084ef15ca0ac42dc8a830d1e137c3e5406d8016000431a807b00ce01e402a86370cd201b40828ae515c20a4426c80a909b61a0c3a5898d0cda264a082c5c315c101b600783b50016000431a829b06c60c2c2f385f1096a11d2007c07b00160a6c030806700f2000402a8637001e083c05486830d0e1d2c39e86e30d2201b4082828315ca2bbc5748bef121219ec5754283853631fc0308067000218dc31a817b09b2289412b824f063e24b43c6857312122be2127c055128105ee31b8afb15862c3c5f7831f18aa2c0a082c2b10a722bea036c07900aa01ec005829b001e083c05486830e961b8c63f80670c6e01b4127878280db01ec005829b18fe018403380010c6e0ac451a8ae9157a137c18f8a830f1a1b72007c07b001631fc03380790002015431b863502f60a0c12a80a90d0a1d3436f800f15722b9457783d709b2095c575400f8d0e1cf436b86850e9a1b7c34d800b18fe019c03c800100aa18dc31a810509b2095c1db8785001e01b2082c06700f22c3c561810507ae2c0a141c00b18fe170c1418aee8b87000402a86370c6a136426d87dc8507019c31b83bb158505ee03d800b18fe019c03c80550c6e05ec12a80a90d0a1d3436f824f15722b941eb8aeb010a28aa127c07b00160a6c63f806100ce05a400086370c6a093c07480c70f1a1f5c3238cf8849f1a243938701096a002c63f80670c6e18d41418647126212ec18f84df14f105ee03d800b053631fc030806700f2000402a863b0c6e18d431c85b90b7e05ec1278a7f01d2031c03f808514320fe4575834387da1f1a127c4b5049e11ca0bdc00b053601ec31a85bd0a3e16e42df8c7f00c2019c03c800100aa18dc0bd80e9018e02143c687d701260d0c054417b896a019c03c80550c7618dc277817b077629e20bdc63709be1a043e585c280f7002c14d8c7f000218d403d833718be0d8c2ce82ff061605ec33187a115c9064e02a8193150d1e8603c8055156e0a4405486870e7a1a445268d051829198e20e8ada82f701ec00580010c6a0a6c1b1830b05fe0cdc62f859d00f201540bd8ae50f422b8420b8669052202a4343873d0dae1a4433143d786fa0f5a331c3b7001e0df40968a5482f717c403d800b000218d414d83630616179c1da841f08e901ee331807b03361f4420d8ae880f7198c0058c7f02f6019c31b807b0f072ae45748ae517de1e0c575407b801631fc0bd825500f20154054866300ce18dc31a863900f61fe4432831f125a24c42b9858f0b3624bc49585cd0a762bec20b8af890cb2b0c20d8abc8ff318dc31a89628cc7198c0cd8ad88cc7002c63f817b04aa019c03c80550152198c342874d0dbe1fe45778ae5082e2bac1be88788ff3002c63f817b04aa01e402a80a90d0a1d3434d86830e9619d433180670ff20c7c431c17d000601aa3fccc7f1586105c3c2c6870e7a1b5c63f88d1157d198e0bd8ad9076a12d421080670c6e0eec3c2800a82f7002c63f806700f2015420f841d0fa2198c5748abd063e0a3c05486850e9a1a6c35a817b02fa003450747d183360674577466380f2015433180a90cd20a3c56c46698db2002a127c63b0376137c277824e8cc710641dcc18315b1093e31b86351252270c4df824f06862ae20c9c66914ad024e343873d0dae1a143a6869b0d660ee40498aea80170004005819307fe100c4b287d48327064c005829d000218d41b08c5f00ce18ec31b896509de1f4453b8aaf09be270c4df87cb0d1e16e433189c08fa3317c3e7829d000218d41b087f90f9b2b9416b85b8832702e4005829d0002309462f87d10f9a064c3e7890915051f363e8800b0f9a2b9405c8aa5053a000461287f912122b6a3fcc863000218d414e836305fe317c31d84ef0ff22b82431cc5f14f91fe603c8055052a019c31b863509be270c4df859b0e491f460058c5f0fa2064c53e47d18f9a2b9455280010c6a002c14e836305fe01e402a82950a5e1c9639280a88f9b002c62f841f0f9e10743e68ada8f9f06740c98a868f9b2a9420f8ae10016106405c829d000218d41b080790f9a0a343e88add06fa1f3c35947d18c6a147c29385b50b960b4412d8ac48f9f019c03c86d50e9a1b7c1e883ed156e09cc50b47cd800218d414e836305fe015405486830d0e1d2c39e86e30dae) (ReplayFast.packedGroup 6 0x2a4341874b0d7a003c00586390ba2019c31b8635000e17144ea892f06760aea003c0a30106000c1b4807900aa02a4341874b0cea0024007865f156601ac03c805501521a143a686df00ce00c4003800500660f440528a2307d2098405040a380060da403c805501521a1c39e86910d0a1d3436f86b50d3618dc0338009001618e42e8800f00f62fbc051835f144a1e5c234834d0bbd03ce31b8ae515d22ae42e28bef02d5029603c805501521a1c39e86ad00ce30dc10a82ff0679028e03c805501521a143a6869b0d061d2c33a800b0c72000c2e8800900ce05a40bd808f012733e4052408f8c6e18d42e2864713a901ee2f785e715fe154c032400f801618e400185d10012019c03c80550c6e18d45658acd15ae01ec0cd8bef052e020c0f58acf01522a8c343873d0d22024c5698647001e023a049c46908be1a92047c19b00f2015414b80a90d161c0c39486890e4e1c04342874d0dbe1a0c3a5867500ce191c25d85a5084a071a007c9d30b1a2752001c0090016000c00786630dd5003e005800f011e1b0437482870cfe2aa2047c0010c6a0aac1b182ff00f2015420f841d15522bec143819d188a02a45ee8abc801f2b3420e867f05621b040478ab480070024005806700f20154007800318fe1bac069841f083a1f445748abd01520c7c342874d0d361ad40be800d02e9000e0048003033606643e88ae9006b11a452740038012003c01a800b00f2015431a800315d22a9c33f82871572078451985bd0b6602dc05885bf0b420984133826314321f6c54a40038012003c2c5800b00ce01e402a86370c6a18e414480a90d0a1d3434d80930baa1554001831f125a24c40be800d01ea03cc051892b09f618342988ce10e31028e29b8a331551000e005807900aa0024007828901521a1c39e86ad006a000c31a82a50cfe16f428f85a2812701e402a8009001e0a2405486850e9a1a6c341874b0cea060c31a8009001e00d42dc82a5000500d6033807900aa18d405c80c5083e10743e88aa915d20a4c05486830d0e1d2c39e86bd0d5a00d428f85b50b7e168415d8261067a096c17f8c39157900d655480551962168a007c58b0016019c03c80550c6e18d431c8acb159a066c5f7841d0cfe2b3c1588ab5192e2a8c43381e1125a24c451980a90aea16cc49586850baa18343a685550a621a6c38c817d0e9e03d407987368013002c03386370bde179c31a8639076a003c2e8800901462b942a98065020a2a8c2978ccf138d00260058639001e174400480670002015431b8635006a31fc03d80930fa22b9426c85c500ca136c44f4093801e00d463f825500ce002c31c85d100f6002403c80550c6e02a434186850e961d3437186df01262b9455c85c507ae1f4c215839d15d5024e007803518fe095403c805501521a143a6869b0d061d2c371867500ce002c31c85d100f60024000809303070c7c05240938c6e18d456385c513aa10bc32384db09b22b0a01ac00b0c72003c2e88009076a019c03c80550bde179c1b48553006a02a40cd8ae500ca2b2a01ac6870e7a1b5c01a40658b8a041201bc6470a5e2732007c0090016019c31b86350c72162c0078337055616e42de85d50aca15544c98bb91321003e00580090dd6000431b8635001e066c3e884d909b61b6a007c00b00f201540078d130b31003e005800f006e219c1438aa6806f003c004807900aa18d4054800303be0a946628092800701e402a80a90d0e1cf435686850e9a1a6c341874b0d7a19d4033863515422ae41a2806b0a3e000c00285b302fa08542df83390575003e0058acb156a077c00740098016019c31b8639001231fc01b80a30ba201ec032819b0fa22b9455c84170b8a05ae5758573139d0196033800b001231fc01b80a304aa01e402a80a90d061a14343874b0e9a1cf433a869b0dae019418e80a580ce01e402a886280f718dc31a8c9715ae24b4498858f125d019631c85d10c6e18d455c8ab5158e17144ea89cf0c8e166c56186b3082e2afa01bc009018a000431a841f006e1f443508ca0806f107c00480c5076a00042f386350be210b420c800b00f2015401b8d13077202a201bc419001231fc03d4009876a002c03385ef0bce18e400485d10aa6019401b819b15ca04142e280a51595041631b863513aa273c2cd89c8814b015455181050a5e32fa01bc00b001207dc005800900ca00dc03c805501520ed42f385ef0aa618e42e8816b014a2abc5538ab3082e0c7c4938895124505ae005806500ce0294553806d1565029603c83450a5e2b92032c8cd15c900de31c800b018a02e40b4800900ca096c12f81e505020984016807900aa02a434186870e961cf433a86e30dae00dc052890511a22c1a052c63707ca0fa41f8842b0b8a165a032c3b50bce17bc2a986390ba201945634037954633f456b81dd04a50026062800b0002015431a841f001202940ce87d1155e2b4c1b0836306ca0bfc01b86a9158500de06280b904be096c0ed826118dd0026005803704960024374808f851a2a8a004c037000218d4062800906c60bfc20c807900aa02a4343873d0d5a24ec35b8aaa806f0314000863500120d841b284190172002c03c8055011e097c12d81e504c205ac0c1828715562a3401b806b0cea19dc3a5873d0da61afc35982bd0a3e33c20c1c0c5001601545678cfd06fa)) (q (ReplayFast.packedGroup 6 0x18d4561816d0c8e23c204ec5ef0bce2af42a980a301270c6446140078be6179c0068317000218ec31c829f000e06045338a6d13d6297c520805d01ce0c0404e841d018e01fc0758092800f0a7c006863b0c7203bc04e8063076a1074003890900fe0fe40bc8aeb11f628620bcc637063e1e343ca878b07962b72003c29f0be6179c18b863b0c6e18e400380e7018e01fc1fc817915d60bdc1a18a1882f318dc18f87770f1a1e543c5841307960c0455540078be6179c18b80010c6e27c44f489f91782001a077c29f0be6179c18b80010c7618dc31c89f315722afc5508a4900ba039c180809d083a031c03f87810efe03ae1fc83cb0ef902762f385f101ea11d2006cab7001a21ec04e80eb038a2adc006887b01d603bc23483b5013a039c02f808f0c6e05e45758a7f05ee2b9433d8573018e05f44268189143105e623483b510f6325418f81d903d605e400541eb863e11a4073805f0c6e10342b98793125a1e5424881f3018e2a1c3a68685015203340be8a2083b30c7c23483b501ce017c31b8a8b037e1e34063817d1042062451141c597b60554073805f0be6179c187813b004a0b0c06340ef8bce17bc2a9809d01ce07145758aa715d22b94160852f0ae603ba0e2c5e70bde154c073805f063e07145558af9160e14bc4918791038f0b1406341c5863e179c2f78553047a07142b9893713b22aa42918ab0838b179c2f7855315662bfc5888527122903ae0068ab70c76027407581c5083611942758bd2838b02740aa80b3084213140ec823d05ae2b742f385ef0aa607145538ae515e227642b985c113b9071618f8ae502ef15cc0b5c939127903ae55b800d07fe023c64a816b08d232dc0758aab15f207dc1a48b0681d7179c00685ef192a2adc04e816b08d2154c04780eb154e2ba4572852f0ae60194077c84f126d03ae18f85e70bde154c65b83ff01d615cc0f989370e9a1a1405480db14ee14bc54140eb87fe02cc02f85f30bce2acc54581e101b602a4342874d0d361ad41288261185a05dc07580ef147e0544187813a82d705ac5758b03160e0c7c0bcc6470ef105ae31d84ef07fe023c0b58aef155e2c3c543805901b633640f9416b8c6e12440b58a7f15ca137c2b989be82d718dc18f806d1252137c545409d800218dc2f785e713e227e44fe8a05063e15cc4968bc108d2154c15189fa801b2adc02f8001053e05ac074800d04ea031c234801702f202744f5417981d2017c621409d800218dc5e0859f13f100360b5829f000217bc2f38635083a00344f58bdb047a05e2006c41f15ba2b841ff816b156e023c64a8491001a1d3436a86ff013a071c25c417985ae153c2da409d883a32dc1ff800107fa27ea006c491083a107c1ff80b901d218ec36f800d02aa05e4574837d07a20fa41f68a19007e02740b082c909d607620bcc41f02f1003635a869b0922000400689f882d70a7c02f808f000218ec31c81c5030229b44f58a5b01ce036c0b58275018e11a403f809309de29bc1fc83cb09be1f220e2c29f156e023c64a8635038a09d42de84690a3e07ac5578b03150e01640f08401041f036c60f41eb8c7611a427783b5053e017c00081eb17820bdc24880e7063e2a1434e80c683d718ec23484ef053e017c000863703d60c7c4fc8a7f01ce137c3e580c683d70a7c02f80010c6e1e3449480c708ca039c26e89fe838b2adc0478c9507fe107c20e816b03d607dc0e280db150d07de06d8a84838b0c7c0ef8cb70c7613bc31b85e70be212440bc89290e9a11ac36a81590fca07141fe8a8283d7036c53f41798d6a1a6c248800d863e00340bc41df8002036c4f641c789b62f4a0bec0e7057e3322047c08f051e0a34553408f811e2ae20b5c41d196e107c1ff8c95015205ac1b9817d14ca0ffc20e8cb701521a1c39e86ad083e00040c989f9154e2ba411e8cb10a4e2bc20c9c2ff001e2b740c1c49115c105f61ff841d196e02a4343873d0d5a02e414f817d056a297a0bec3ff083a32dc05486870e7a1ab420f85f30bce0c3c61c8aa715562abc248800e801b00340f0817d15561244557417598fa16d20b5c6890e4e1c041ff8abf14c22b0c53c849109be12e207ac41f04e903ce1898cea814b029452c4003959e2ad42b98ad6800300040018a6481a7139c23840a79a26034c55a400180023172052c5731491028e563852f1541024e31d86370c72020403f808514160fe41a18a6c811f0a4c550407b98ca19d2033c19f0346295c0c28a6e80cb2a9c57286370bde179c2a98ae90a5e271a001c0d7000500d631c8c2a801f0cf410c400b8c6e14a2004c3ff03be19fc44d40038016019c31b85f30bce000c1ff80a70806101c20087d50cbe0adc360800f17de11a45758aab0012164a007c4070806100432f80670c6e2ba457c81df0776256a004c31714aa001e18f83011181000e005800303ee002c31c80030ba20024033807900aa18dc007800718fe0954079819b01521a1c39e8691006a1714047892f02f60c7c12740358006001c63f825500f201540338009001618e42e8800f01e6066c05486850e9a1a6c341874b0cea05a40494007801e002c31c80030ba20024033807b000e066c0cc80350fa1001e0018369001e002c31c85d10012019c03c8055000e2b9455380f30b8a0194041851f0b42307c1308ce6800f000c1b4807900aa) (ReplayFast.packedGroup 6 0x16fc01b8aab00b20a4c0758a5502c212fc55f4161860203c4149805903c20762075c3b50322069c0da8a8503ee2c0c3ea8472806f001c0618635018216e405a84bf0be6179c01b8317000e030406186350b7203ac0d5809102b30b345034155835601e40c88a791542292420080db00b20c0439240918c7618e41fc8155063e01a40ac830114ee0244508415994860244504415594f22a845098a4907da0624180881281d717cc2f38037062e00341da8007000217c40dc80eb02aa003c5e0803f02c211ba0aac0c30c6a03042dc82d1140d03ae31d863903d60fe4075831f00d204b61808aa481d718dc5508a1302da0fb418088e4806f001c0618635018216e405a84bf000e06d40d3800d076a01e4047803701d6055455781e1025905560d3849106e6003a096c059036a069c06080c30c6a16f428f81910696083c54340eb8c7613bc31b863514f205b456184df11da270c1a08928813b2884543809183120fb440f408d8c7613bc0008637178228044f684df125101a631b88c511820f2c45f40378272001a006cad90bce001c06182750bde154c06080b50be618d40068aab160e225403480c304ea2c1c44a85e70bde154c31b8635036a2c0c323878f139a05c442a400d800e030c13a83690bce17bc2a9821b196e01e40c880c1016a17cc0448317012206ac075800d049609c4139825b04be09840ed8037013a2aa45238a7707ba2a341be80f1031200ec066801303e6023204ec30114a6290c504852f019a307a01bc001013a00dc55489f10a4608f45584037813a00dc11e89d8813b18dc04e4037800227ec4f289ed0a5e062440a400d8bce17bc2a9800b001a08f401b8aa915422ac418f8573055903ae2f385ef0aa6000431b8a051566296457f823d06022c44293809d918623bc0b8881481231a8c044c5e7000e17cc0d381b5061e0dcc0c1800e80d30c5c52a8301118623cc47b831f0676163c55f88cf085223d201bc301038a0c7c524400d813a0c7c4ae400b800227cc18f817c800f2994006800701060a6412f8021000218e400589f915ca00dc1da8909047a03ac17b85cd15e217040824037800e092c005806904e22a5401d8aa700b200346778ae515d601e4041829904be076c574837d0a5e00dc52780f1002619743a686d5195500de553800d15ca2ba429785e70bde154c00089f9000e092c0348aeb01060a6412f8029004209cc31d85f30c720c3c09d83f902a205541f6818d1091002e03c800d000e020c14c825f0042096c130827304e2092c2f985e70c6a18e40cd8037076a24240488089062e03ac11e85cd01262c145558b0700161704292864713c1024e31c85cd0c760fe40f5809302b204b418081050b822ac20acc63502b223e42cd858d11f9024e5598301012503ae2f785e701d5024e31b8591037e0fb447240918002021c4fe4089800e020c14c825f004200dc484802904e617cc2f3830f027605440aa8373031a064c0b940878002281420689f100b2022201bc19b00f2003400385f30bde179c2a98037062e021c5558a55160e22541808092810f18e431d827307f2020c14c825b04c2097c2f385ef0aa632dc0ed824b012205e455286390c760fe431a83011412294c1f680870a5e0d044de417984e6092c31a8159043205e41ee41598c6e056447742198c6a14bc50e817987da23a42cd88ea82b323cc1e588e6812301e452c859118ea2bfc0788090806f179c00685ef0aa6086c65b800701060a6412f80290042096c130827304e2092c31d85f30c7200dc1fc817901ce031c187813b02a205640aa84c5031a2b9410c83dd155a29dc270884707da2b7210ccadb14fa2b7c29784e110a105ce31a8819101a0cec4074037801a001c041829904be05cc2f385ef0aa6000431b863513e228144fd8bc1006e2802006c00701060a6412f80010bce17c410c841f083a003412789ea801b001c10c841d083e020c14c825f0002179c2f8800d13f2093e0b984748433020c14c825f004218d416985b8801b01e4006800701060a6412d826104be09cc1388cb701ea226c0bc817304322aac52a8a1f05260c0407880d10a59086607a85e70be60c5c65b807904e6020c14c825f03b6096c130827103d603c410c84910592003a10ccafb15362884048c37d00760fb40688091002607ce330867c83d718e431d83f90c6e18d42098a0907da247c4dd834111c905e6000808913f905ce01480210be6179c2f8830f027605642354089800227c44f789e50526019e01d83ed01a201966668090800f17bc2f38007001a21ec0cd81990fa22bac5538ab915ca293c23485730aa62ba4032852f02e624da006c08914ce067c033800d148102260cd81990fa2293c006c46901e9001e64a800d000e21ec0bc8ad90be6179c18b808f0c6a0c7c0448aab14aa2c1c02c81e101e20c0446488c50b360766516821c811317cc2f38317011e0c7c0be80e7011205ee5528301149901b6096817b00da2b92096c49108260c045574089863e18dc3ba8777118223141e680a50ae60f3c0788ab303c20d3409686930e4e199435c801304a200c404482610132288a0e2c30114a6296405282a282fb00044f889e912be28120bcc00710f60034047800113e62ae45508a4900b203c4180812d0d261c9c357823701df2a3c0ee821481d708f42a540a38c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x28545488ab504d600ec03240a380ea2a8c5188a911a020774626803c812706145218a4b148a065c06c836b186e09841318ce91491023e00089f913ea3394144808e801331fc02d879f14a60024052408f80fa061400089f512c227a44f68057033e337c4f380ed027e31740d88a010816315a01ec0ed027e049a003c001000e08c44fb4037806e2b0a01ac03d0025001e0018ce515b2000c0b481850be6179c18b818106e6001c139863b0c720fe40494007800606142f985e7062e001c01a823706d2039c047813d15ba061403a8169030202940cf812d154a04ac34987270d5e30e407740698bce01a40c285f101f2305c0d8800d02be11ba047c00d00d3020431b89de806b000c0c285f30bce0c5c00380e7053e08f404e82cd19d20dcc00181850be6179c18b808f15ba003c02e818500ea05a40c0863b0c7201f41e683cb156e29340cf812d00d20fe466f803f154a30e43588703006a1a2c34a80a9024e03b406d8a28813b18d40ba4093801e2b741e58a4d025a01a603488ca80eb015c02c8a46800f05a40c081850102000431b863513e227f44f689e900b20a4c03e81970602001c502840d0ae627cc674827104e60a6412f826113de279401480cd0076019460b83cb036223c43238a00800f01f402c8001053e077c20080a90d0e1cf43568007043a076c0f0825f13e5001e14f80010c6a147c2da85bd0b961074501852713f5000e5328ad9000e31fc2f985e70c72024c04e831f011a08d4116837104f62b7405185d501d6000c0aa831100e9055631c85d50bce17bc234854915ca0cfc491400395aa000c56b85c1127903ae1548cd281470c7c31b8ac915c2124443682631525027636c80068127001c118808c8123069c063408d800227da03ac07515c9022606c80cd1429021e06d80d11419002620e82b0800f299456c8009000e18e42e885f30bce0dc45728ac9061e0d9c2e28635120e259c1a088d280d318d4034833b11d501d618f809280cf16344e640378ae62c3a01ac13d00e900b602c82168017020c31c8c6b04b50026005800915b9002e31c800700160a9431a8cbc801318e4003800b01060a9412d825f03ca0a0400480e10042031c20f81830119002600582a50106096c130800710ce066c03c802d15562b3c542805906d603640048c36805b001c31c800b054a18d465e863901060a9412d825f03ca0a040ed802104c2219c0cd807900020024016841f018e037c01b89f4805b0dd4433819b00f218ec31b8035006e037c063841d09de32dc0338a77005a2aba033c0790336219c03386870e7a1ab4341874b0d7a18d410b851f0b6a16fc0488a8701b2343a01bc00113e227b44b0805906d630da01ac63b0c6e18d453d8ad3092213bc26f895912520cec4e1400b8016030c31a80c10b7a16e400380348017002c56e400d80ba01d2005caa5000e002c433819b00f2016400680370112021c18f81e1013a098456482510d761c0c345840119a102760728cc8810f219c0cd8079156a03740434089896a0164433863b0c7209f41fc808900b2066c03c8401013a285406e80a9069a1a1c504873d02de124a04ec401063e039402e80d107da0d34435826704d6292c6518a908113219c0cd8079156a284c0678087880202a43f3868712662af201bc05910ce066c01b8089063e0784048840101ca01e456980dd010e02a2044c091158500de31d863904fa0fe401b831f01122884048c491011b17cc2f3830f06e2003a044c63707da21ac48f826709222b4a01bc6370be6179c31a8a13158612441f6891f13760d0418788e4801b001c005805d10ce18ec31b863506ea003406f803f006e107c26c84f3091201d201bc0df00b2066c03c8037063e078403380878d0a1d3435a825100db09846644067880202a406e80db14f500de31d84ef0c6e2ad453c8ac3005b0dac24884df12b1003600383750c7618dc2f985e70c6a18e41fc800d083e13642798461062e0242006c63904fa18ec31b84ef001a0c7c04e84911042247c494890110da022c0e18a0c801b18ec2778ab5142629e456183ed06d6137c4ab400b90ce066c03c800113e227cc4fa805901ba100418f81e101521a14344874d0e4e1ad4366825104c2099c13189e513de01fc024800b01c20262005c31f0336000431d86370c6a27b4046836b083e13641a384f3060211844f44007800e02d406081910016299c5368a5f00fa0164149800d10f629cc138827304b6103452e8a0b04c2019a006ca5f05260164536807d0322030c06080b50c6a16f428f8401005a09cc12f8a0b03b60032016ca6d0802030406186350b7a147c52f8191006e03440168a0a806f0a4c02c8a628017002c56c402d818618d406081590b7100360688c1e80172b7400380c1016a002c12f802d04b6098413982710bce00dc00680790322030c05d85ef010e08f42a583c48017001c03685f30bce022418b803706d2002a049c57319fd002e00585ef0bce18e411e85cd0a96024c18f81771566296418088bc81272b1c55081550a4a2b12036c5f30bce022418b8037001a0ed40038191018202d4036824b04e209cc12d8261076a01e42f785e7010e08f42a5809280db028c18f806d01d5028e5638aa114920c0405140eb8c6e23144608573037d00de0068079000e064406180c1016a18d42de85b90a3e) (q (ReplayFast.packedGroup 6 0x1cfa1d9cbbb0c550eae3058628873b171c337874687131d043778448870b10740b0438385162dca1bec051005d0dae28183698c4617ea167c2cf0b0e025413e433f882a0cfa1b3c34118190a7614e836286bf12b4279434d89ee14321a5c1ff17d90d2608980a8868f12b406c43458882053a07cc0f901450d0e2c7864a867f0e1c093433d8a160cee0ed871e867315f42ea431f875600741d9431d8bee03aa18ac61717f90c3625b84e282ab12a421d815486031bbc388850b0bb6111a17ec5ff0c850bee09a82f98c4a11d217bc6250621036e21c80da85a7081405342c18bea05f407a805107060eb215ec43902a90ae61d180ea856f189409a8310856b180c32142b18a0200ba156c2d706ed0a8e28084ff005d0a8621d812a853716bc0634297890213aa148c2d10ba10a3e1648370834701fc07080c6833f12ac096419b87c60f9c1c08bca8253066c0cc81288337066c5a281a116c1066e0cf819b03462d1a094c19d03362d4a03dc12900f601aa01fc03f01350a26267844102550a0e0d680ff0145040e08180a284eb110425384c1025509ce07c81a5014509c629e85430bf509be1c583890bf500260048b9884c7131c27542618b5a058212fc2e717d909760718c9284b7017c0d980c684b318742638158836b06d4082409180be024212bc57f0c8509460db825081cf039c006411f8232047c07d8bec84ab01441d64253842e0ec2128c2ab17b1093e1bf83ac846b17f432142318962190a116c8a900d508a6021800c843b18740b0420d81ee0412080c029020202a4106421b8dee125210cc37f0761085e1c283830bf5085630e84c702c1083e18685ed0629016e02d8cbe80d7015403541f780b208520f9c07d07a507ae02d83b68253016c1de405780ae04a20f0c7450e71077e3a2871a83b71d1438941d98e960a820c4c74b0311071636886c683871c3438541bf8e1a1bca0dcc7330e41069e3998714831b1d4c0c641978d9e1c120c9c74d0d4d064639d85dc831b1cd42ee40138cd6004a0c4c6590025061630b8632830718d46074181809a2fc20bfc08507bd028603f80a082fb17fc28b417b8c060bea0bcc08507c105de04283e482eb018411441738106097a0b7c08304b105b6041825a82d7020c12e41698c6a19520b0c6350ca5056631a865682ab180422b414f8c6e127a09dc637094104b631b84a2825718dc24e412780c60f12082c05f0275026e03f809a813301fc04c409f80fe027a07ac5ff0a2903ce2ff851c81df17fc28c40eb8bfe146a06dc60108b103663008454819b180422d40a98c060be2053c60305f902962fe8630814702040bf409d8c6e1292003c3c7000d024e0308bac800300044ff408f800227f2044c00113f5021e00089f480eb00044f9406d800227c2034c00113d1019e00089e480cb00044f5403d8002280a01dc1a700be053c62740378b0e09ea01ac03f00ba3072007c1ab09ce075a005c4d90882128a004cb7b06022d3a003c0030be6179c003818501e5001e001829d0c6a001c1b180c306ba18dc2f785e7001600244e9808d05ae08f42dc89cf0a9600d4572400980160604001829d0c6a001c004400b94ca000c003829d0c6a0d8c04680c306ba18dc2f785e7001e0b5c11e85b90015003e001829d0c6a00261b181b70305001e001829d0be6179c31a831303660d8400382c91879001e0468003053a18d42f385f3062606cc1b085ef0012001c0c0800f08d203d42a98ae505ae18dc31a803702d618d40b8885910a6215a007c181053a18d40d98361053a18dc2f785e70c6a0b5c11b823d013a152c572800f092200de4e98105006b16544e3400f955e2b0c5108a9b161a0a3413585250fb100262f385f30626289c00181b318f1001e00185e70be60c4c62f863b0c6e17bc31c800708d203d42a98ae510f615cc5508a7914262af40c4852f10960f2c1fc8848800f18ec0018c5f053a18d42f385f3062606cc1b08639000e296c5378a6114160fe427784df07da248412682c91121001e0018c5f053a18d42f385f3062606cc1b080090172001c53c85730f99001e31b800709221d8c3c6818914260934164876e800f02e431a8ac3006e001c51040098006317c3e7808d01ce179c2f983130366309414e807d018e0ffc0048a77150e29e45068059051a12442b98ae5083a021c54180a907da0df434683d10d9e1b82004c003011a0a7431a85e70be60c4c0d9836105fe18dc2f7800905ae08f404e800b8a962b94082858f00cd002614e8c5f0f9e18d41b08491155e288402c80cd0571001e2dc818905a21d943ad400395ba001c6728002800f2b640018007011a01f40b485f30bce0614188818106e2003c1e6800b18fe08b40538009014e2b2453e819f00ae03641b58c91186d002603e81851486292c049836b0011002e00181690be6179c0c283110302001c1b8800f079a023403e808100ea05ec433800b18ba03040578191006a2b2401d8a7d18d203641b58c37015222ec343824d0e7a28bc348803c807701a40014035830a290c52580d9178d002e1ba818500ea17cc2f38317011e01f40b4818110ce003c1e683cf0796024c62e80c1015e002c53b8a7506021b2c62486b10e06199c64380ed0069002e0cf8867030a01d40058cdf014603641b5806d186d002e044800b00760dac1378c368077) (ReplayFast.packedGroup 6 0x1a3e5dd86288d1b14040fd817c8abf15f427e855f01e91a2e31085fa8a9b13bc2a684ea8d1312a421d8051009a0332343c5670ba50a462c0829087670ecc25f46858b160852333c4bf085310a438b40a18142199619583330ccd028633280a08d07042c224467b872e0c0232cc67b0cb11a0625784ea8cc7198c38b467f89ee18245de42b181e605f41d382b08cfb0b5c1b8467b99ae175233bc56b0ba919d667d85d48ce711e441c46718c460c4a336c441094519ae312813508dd071e16c81c68cd3184c0b0466786621ff2050c7fb065a201a024c049014113b60e884ec8ccb0cbc19a885c8cc706fc2264661871a141a32fc4fd0abe05f232ec2cd0ba910561c3841502f1196620c85bc8caf18842a9465586522022329c55d116d19362718bf50c5118ee061810485e706bc1b042e185c20bca319c443005d18c60858670884713ec304842283df07bc0f2817c8c5f11e44cc45df89fa177a30cc5950ab62ed2306c1ad1875177e2b185488bbb10642dc45cb8e8218aa2e2c7410c5d10262048333065620c22cdc58f0b3626a22e1c4450bf51706222813705f116661da862c89c30b2414044cf8b3226ba22ac56302f910d62c78bb48813202c19788ae880b078438f43e78b2a0ef20d2c1a5018d0cee19d850c87c3210c1ebc55d10810f1623c8842877311e44d243678e8218a2190c19903290b2e309815884170b2c140419986560ccc192881a832b22ac19188a482ab183c1b3410181ee0402078c55909c102fe1f08454817b10141e240bb890a082a044c601099d01b62ac83b880d312241eb406587fe0552011c5570699008601080bd02e6007c05d8c17192a017c02e806900ca03c40318089004618dc05f83e7011e102421a806100da0a1c31a819900060c844b0819506c5150e24185428a5f14bc008456987220d1a22bc56908ad0f661a983d88b6b18740b442bd81ee006401583b1057a0eba2d9c5f70a9d00b62fc83128023004401645af883e06dc32884d88b4b187422084d108d5168e26883448b430c8c194882c8b3f2e8c5d38573171916762cc89ad0b1a26ca2ccc5950b1e269a2cbc62508d20c4a1dbc5570aba26aa06fc9a5076e267a01fc0df007d164e21d814e836306c407c45758a0a00ba29bc5370a3507d62d980c50b69064e0ee81f703ea064c355456f80960262270c60909ee13843154423884618aa2b2c4b1019915462578be4888f10cc22341bd8ce619220aac05f00c611b405f80bb02aa06f426c452d817614b22a6c48d03a903b65d28ba10ae62e2a02bc0ed00ad095e25782568a7b03d425cc5f50199062e0c58197097114e62fc85ed08e9082e312820a8a3f0ed444b443580ba021c05f806100ba008c42d8427800e023a211c18d0e7d0f3e27e817c873717d42f48470872b188429e42e58aa217a42a642bd89620af2109c6070c91084601180150afe15f41d741d98bf211d20dec61d0a790626254864280f715fc0bc40118022001403d41458c26029209ec57d01e9014e02983d10eb1049627b850a82370b441bb40ad89560ad2029c0bb015a007c00a813d00a615940c2811b03ae017c02e853882470c943c34053862a120c2948575028a1eb401180150ada0ec402f805d00a615a43ab877b0f4e1ec43da856f042608443dd842708462c6458f812502460e6c1ca8c60828b035c29485750ada0c542aa847700be008c00a83b10eae1eb43bd87a70f6215a42b787b50f761844109821109ee108c0a2805300720e54035867503b206240de82e5086a147c2714145969a0c040a283ce8aeb15d409e80bb015a018402f8b4b028a075c5b245918cea31940f5457580c2017458e45658c32148a2a1c6170a7b018c02f843908e114e60a48539162e017c02e813f827e2c6229cc05f0292017458d41498a7205140a48b3e8a732d040a08b488a5b02b40eb45298c2e0292293c619014908c62bf82308a4b1614104831d863a2fb2291c06100be0b9c189451f83c21c2228ec4fd0a9d016e030805f06a6083a016c05b005908b611686e683d307a4093451b883a049a1ecc61f02d10a2625583d90511146630584c70a3220bc25e88c68a3309643058329102e0d4c4174517898e0a5a28ac1b90df913863a087110a15137e2d384dd8c360582267c439098b18942fd44bf89f2142a25ec61f06a6056225dc44102560cfc23a44a58c0e18a2251c62508d50cf627c833d0aed128608380a6893f0dc415785c6893b2dbc5bd857316fd122e2458412892701fc0418585041209fa245c07f01060b24239c1ff04f1116e0ff80a68827104c3b483350eb9060e30d818288ab12ac22a44598c2e301222bc61501491156042807f004e005c22a83b107e91156042807f0b060fe2217c4870629104e1938412885b07441bb4429837e111a210c57d0c85104e194875a881b01fc04182d104f90ffe256848105790ff61a08bb887e313e428643e9886611221f0c085010212a41f043e589f209341e5857a838b071437a43e1887604b213ec58104f90f7e04280810882134404e43dd86521e221ebc1d1098e13b21eac4b7092d0f4e220812c87a3185c2458bfc841704d421c820b01b107b60f681ef0bf50f3e38384e2879b044405343c589ba12f21dec60d0c950eee0d480c6835703a40d580c6877315744d443b78ab615644d143b58c9a))) (q (q (ReplayFast.packedGroup 6 0x11c04d84b1023108b62c2820108a9037e15583ba80db037c03683b7136907de0f1837c807300e411640d586fe14da002c0d5000a07da2a3c5410a8e17ea048c0e90121009e1558537083a009c063437d842e0df2035c0d700d5034e069847488f71ba423d46db97da301c0268118877b192c30383bc88c7160416687ba88bb118c22e85fa85ef1bcc17b442b82720f26312846e845b035c116842a83e70fac21585730dca0f240f9442b87d610aa0e5c1cb09e1002e26c800b018d0cbe197832310391a964a6832312291a2e21c868a84fb09f43b683310d4a1e7424587728d4b09f4191832d0ed109f613e86db0d491e5611382468d4b1a943de855d0f650fee2c183fa811710cc084844881070934042807f010602040458b2f164e0f2c0b8879487bb0f743b043fb89620e8c1fd46af87961abc24a400b8c6e02e405a80850102002a3e0c5ed0bee152213ec2cd00fe020c13e46db80fe020c20985850db51a9635287c08b6717b42d947c98872120423847c7844e153c2fb830e8563160c15844b989620e8c25c82b88d1f1a3c25f42fd8b0a0bf23ddc1ff04f50876268821c81cb039411447a18aa615c23cfc40d08251e5e611850a847b08f41bb479383a20ab2130c4d504c11e463a285cc85170374145449987961262136c26d06851d8e15787628f1f1854017428f86a60a3a0d8c1b102550c0618083668f1b12c41d180d88e0b1c14017478b86a612f41ec837306e21d1620f87448f0b187426b81588f07189409a84708313180431b8188842712dc10943818e320e04001421b886613e41cb850b0796086a3c0c3ff095a120402780d88eff107c142452f8b0603ca110c621044216540174411882214ba065c0cb00d50a9615281728cb7089c12042b38e7a0562142c2ab0b71099e133828505650a2e145865a8efb211441c84b7106d1de60208bea8a5715f4295445589fa11523bbc58104f51dd60e884c709e11dbe09a81668eb7165437986b288571004215472d8b52152a352c5550a511a8e10286a517d9173e37f802f021a02a22cac5030782153a1a4c61f05ce097c6038353069201341888bcf06e504b62fa814f025a0e3435140238b2a008a2b5c1c906a20dba295c2d70ad6173a24fc20504bd0f9e19b875a8047155c01183e70e220cdc396849e87cf0f9c29580228127024c120476389f2069c0dc87630a190dd61688374815b18dc05640578342015a2c9c4a90b25035606a806a8ecb0c5c19b85988247048c3b845238c4a148a1dac4b507690e261c486288ec715e40f8824b04f51d762c082d10b9d158627e806300c215823adc2af06e11d5e0db83628ea707b40b942c58ace0b121fbc63508410ae62c182b8827f129c09f43f587ee19041fa474f809e2fcc08c474d809e0eb22d6c2eb01510a6e2d6829a8e971cf40b4815906e60dc43a2c29f03551cf61ab8355018d145e25685168ceb19d42e6414196862c840a08b50876b0ed4252473b896e2ffa39cc0c1018616e21fdc07f010a0fea39bc33f07e51cd609b8471083611ba382c6f30e0904be0978312858b0b142d585d28d3715f41d3869a8e6715f4608472989fe0e8407a472781e605f427f83ac8cef17dc2f483108cbf15f433b424f8ad615f432f84fd044e1a9c103824e8d8706dc1b046a78c46153a0f7c1ef02e50e3e221838e82931894353413f89820d12043c149163604fc58b4067810e1b0c03345c38c42170a262c6370de604ee22084c48017002c09d429985f6128a0b7c29902dd1b0e61e86c304ce01d2392c1e502d506b626c84a281ff06b407f81048e43244423c890c8e370b44140471990b6000a38ac2ab0b79106e20d81268e27146c2e9470d91ae236c23c88e28e17188c37985fa8e130dfc37f40af816202bc1b047058c4a170a381c17d0bee2fb2380c88308f221fa37fc2e905d600ba379c2ed0de51bd605880b30b791bce177802e8dd716f42e946e98dd21fac23f897a8dd311f423c87ee8c5b181c31641bd8c0e06f223dc47b13051b86312844505de17ea327c9b90dc226121dec64f077a272c25b89d68dcf04d410742fb85f6123a371c953128a11e44a446e188f2267236fc13905f1185607d80fd0bf515862b086150a9d1b760d483608db7080413f46d9866222da36bc87f08fa1f8236ac6210a9506d623881b508d51b4e01d84708da32d9c5b5857316d11b3e27c85768d9b091c11482408d2b1a5431446cb8d6e2fb21cec58f073a1292363c4c709bd1b0611783128a2b155c2c682648937145424d463b87c618ea24cc5770a2a126235ec6210bf615d628185748d771bb422442218a0a088235cc58b02c1166630385988d6f07e4101802e8d6b07c45f646b38c4a30221b5c44306d509a62d385cc84cb099439687110e3a0fc41348578867718a45dd83f08437086c387426d8a560fc2132c4f90b8e0994136833b0af313e42bc46b18aaa0512357c5150aed199e1cb86668d5b11bc238841b09b118b65db862c8d57162c25a866887c7105c1f146a9840a03ba353c4430bf51a962f680a48d47105c0bc42218442153a350c4fd01dd1a7e2be865e8d3b011412143698bfe13f41b443d588660f5234dc56b040e03ca23dc7f308f6266a34ac6070c16182447b463b97de0f8c31d8474884317fc21046938c46089c27e85630a951a4631185050bf5) (ReplayFast.packedGroup 6 0x199c2c5831a80af01b42b881a1037e0e5c02b898f135e26d44d483cb095e0cf4342862e80af0e5c02b899101e2262a02bc397032e02f421983970c8a1e640928b6300ae18345aa419784220c8c4a38323129e0f2c0cb41bf931226844d1899f0866163427d849b02e220ea0d0c9171226243c48c891507960e5c0cbc58d067902f6194883c80af1c5c0df870f0dee10cc22384970896068402b8697032e02f21a2c67b0b890c6e10a872086330ca441942e1921a0a5e1948834838b0ca441b412589ee04940e2870e84230c8c4a641c586360c640c68ba90c1218441a988e282cb244c48d88bd1222182c180412392320c9c445411d922a045e19388868217042c089c327064621d2085c869065a23fa06ec3271101021e486832710fd0196191894a80c712a40964061898613aa02fc0110d95017630e834501fe12ea02dc4a700a711dc141402d89a211ba010c59116250046010842f002100860088053096a0084091853917d90086008842f0022014c25a805b005a00840f8806300be1dec2a1861708ea14e429487a7086202a42aa810708921bc437681a70f0e0b8c02e87b50c22063427b856d0f61017600885610f620fc43db405b805a016c01081f10022018c02f842f0a86185c02984b508ea10c43ac87a70ef61dc40858683038a0b82016c011085e0044016805280b70f44008402188ee0c54008401f84121614381401180221e6c3af82c9023900560e883728023044c02d83ff0f7e044c02d84ad0f360084030805d003e0054008847709e6074408b82b5048e08fc2888395068e08442b840118226016c256829700b6044c03281f10f36018c030805d003e0054246811706ee1f4c10284e70ea21ec45c98b9f16422df406e867f050e100c008406580c2017411f405b8226016c032852d010d016e3df811300ca041c3d6806100ba1d64123823f08fe15540f8805b0ef62ec43a086c505c21dc43e9875f023b0cd43b541138226007c00a811d02321224402411d8f7e044c030805d0f5a04743d38247047e081429184790aaa07c43d8877b0c160cec3db414197a20dda08ec01f002a0472016c4b50059044e3df806100be017408987ad028205940b1847703761d7c123855500b61dec305864d096a14e4054881280b71e6c030805f041e016c0168337076a1f0a0a0c11300be017424781410eb1044e3af811310270ccc3b841138f36018c02f80a906ee17e42f680d280cb121408980648d7312d435c453980c6017c29c480f88fa04242b247d38f36018402e82c90fa512860f884a0891b1234402c79b00be01740e881668227044c09147d383fe08fa016c06300c2017c01682f8810f017c02e8163010e1d623cdc79b06461e1a3d0c58105691e6627b85570a151e3e0e783768e0b044c382845b0e791e1611787a08e7b0c9c3e94709864e2212382c11308b614f2331c86f066a208a29ec869066a2072203c583074612c429e43cf8c3a2034238429b86b61e120d2c29b0e7a16d2040c08103490a2e203828a81bb034406e8b3087630ec41d6807d8b060f3a03bc07700fa2ca22b7c3290f310e6e3128471073617c42fc814982921c1206fc37106ee073c06f44af8ab21824347440b88162f5a1fcc05d00821e3a1f9c70910520c9c4024169897a0d4c0b440e3895e17541fc80e307e515961cb86630ac9152e2f685f70a950fce1fc856f07e5203630e837f054a049a405c56704d1194e166865e89231324215440b88360e6a05bc0b70de6194a0c5c0790922102c0c546538c4a31c417b434788720d1a2d1c6531171040e0818bf901450a0e22084d10b461874141846e84f308cc63f8278900f06bc0814781897611862308283068917962f685e50be617e43a9477f864a0ccc41347798aba1a2e4898385865220ea152c4d5070907b62fb85ed0be617e40f68c7f054a152a118c6010461099e300868a819f033c13347778b0e02b2372c6210dc9019e63680668ca319443bf459582a21de2168c2d10eed032e01980ca828718842ca40578286015a38dc5810e350a8625482a084c3187413046a388721e022b6c56d0d45153e31a85e70bde07d42a7841d0c6e2fbc142800282030064080413b8c6e04ea348c2ed0d211ff60268c008bd712bc279402d8bd600b2180c39708f20c023fdc61318091fe627e851d0a920aa43f547f38446089c2db47eb883e16e23f3c4ad052d093e127855e8fcb122423647e18c4211c23c8c7910ba91f76192885e8fb711c407b81b48fb315f40be47d7847e1f5615381748fa70ca43ff449b8796126c2bb47d186a611523e7c16902b11f362c5821c8f97073c3ce47bb85c633823cec2d506ed1e363288715883e1c522e4c5c90c850a6e39e87850535132e30d84cb0e8b16c40b0416986e60dc43a281688e130cd419488728c67018c384459187da2c8a00dc01b0052046204fc0e1013d01ae03584030b2103f607e863287a7088c1a786e68237074408d41898b0206220d8c1b107a50e361c681768ee7160416885d48acb0e5c28543a5874a15923b4c25f009a301a374c2e7056d1b9628183c10a9117ee17386b289af07fc12f445585ce097c679837087770d4c12c414b8646251a0a3c4d70dbd05060a08147167e052c58c4147828e050c58b41f780c207da1dbc4390f190d8631a8cdd06c103ee5f680a701f6)) (q (ReplayFast.packedGroup 6 0x222427c87bb086204ac1e3821d0b161b3a089c01300c2016c0898777064101860308065852e016a030c06100ca077e4ba89b5084a266a032c06100ae01a402d81df12e62664317806500da186c3de81e102d2182c47041df83be11e4194883883bf0ca40f2406180ae01a402d801300c211dc0ef8973136a14640f0c9b5064e0c940f0888b032e22da030c4a700c1077e009806900b60ca442184a703be079641980bd8aba0d1202bc05700b501a61c2805b80d21fec02d406980b6244c0098635123201a448584ab017a22940e2833110d107162c38234817b01a44858777017901a602e842512210176253848700c1016e009805b00ba15fc056814a80bb004c489805b038a246c486890b03ca130c25384df097a01a402e41e592221c840328559122a169c10e4065872e0c042eb85d90852142a02dc91b1226004c48c816d00b6052c3bb8869122e1f34132405b80ca246c0b6890d0026242c02d84d10979016e48d891302ca22f4305805b03c319ec1b34065864223fc00981e10eee01920f0c90d1216078419684d710d107864898397123605b445e860b02e70ecc48b40978e42246a009c1c10026025c06e8011081a09840d280b1059e02540b981e50e35077e23b8262812f0b8404b81dd92320ca442041db864e1f7204bc09703831cf429e41178662229205ec91710d2145422b8914812f045c00980bd012e06461928654812f004c08b80dd179206442c381ff08b6138404b811e837f0ccc45240bd817a0f443f141918592116c0ae8376817b05142aa8bc908ee17f42c385511222244c40e890f0116070437886ef0e0e138c25a86690b1602f448b411785c2064408b4169802205a20c8c1910373060c48d419182da06361c2832907ad05b6489855d1231045e06e80130d16045c0b681838652210a0b6c01301ba1a2c08b8329106e0ca41928013101205b40b8c61f0fa105b630184330652204439e860b0652161c2a8883f107213e423c87bb06cd045e48c891b121e10cc08b814b914a0ccc40e41178f12068445e860b122e052c43482650b160c6c08b414b8f12068445e860b0c06161c2a88721022f0cec250838881bb015c0e240bd8cde1d8c2e34065865a21a202bc323065220aa009c0130ff6015a009c057002625ac485896900ca250c05e85a7064e0a4443e40bd822e10cc4b6897512de13dc2ac860912e203742c583d9017a235208bc7a305c6068446a40dd83c2063438f870f0af20fc4125824d03e20b4443e40658646242a009c057063e0cbc032814b0026169c26f83d907c6045c4bc899111b2182c0b685550eba03720b6c3010d8e261a08bc5a702e2137c25a85a70866045c4d883cb032212542aa86fd0eba06e4201411788660e5c0c1835509be12d42d383d9022e15543ae816d037e0f2c27c849517221bec126886105c6182c0f041bf8eba0c9c44441178022060c1ab85a707b2186c0df87b911be182c180899709960b1c34340138022052c00987ab12f226444c584f70ab21824180898704c2069426381d309e220dc244880f0fd9004e0a58117130625fc2ac8609002605c6193829110fd004e4c084f907961e943d4858b067a1b3c1c983990e3e076c0ef834d0a6214cc0ee8211086e004c67b81eb081e12640b8883484230ed435741178866045c4d889ab09f206442aa82110b1614841ec875d11c62234171840507c9084627c83cb0d5e1b3c25a871f097a238c171861103c1064627c8433072e12fc0df870f0c0a187c0c682e311c5045e0c885550ab2269c108858b0eba045a108c4f90866126c0b8883c832310cc1088397134e13dc304879706020b8c4cb83bb11bd052e4c4897d134a10cc4d083cb0296267c2d384df07b20e5425a88dd092a1bec3a183ab0aaa1d74384414b879610cc4d284fb0c12052c2c583d9072a237417187bb03221d040dc857b049a221431485550eb9052e1e586af0aee12d438f84bd03c20b8c46e4065865e052c197805700ca168421983b909be12d4191894f0796086c24a85550dfa09a40dc858107ca21d2201c3e511190ee61cb832312a6253c4a684af0ab21b8c342833d87960cf2032c065065d0e561dc821513290cbe02b8913121a243c48d83970866245c1e5832f122a169c26f831b096a111c5fd8494865f1564108c61d037d071619788fe80af00440e2805712d6242c4b88323128625a4219896d09f21e8c3098327064a1f3c43e88b117920d4c23b88d505c6115c4b7861108b6063408386ba838b015c1088395038a25e44c684f9064e0c9444088b31792051423b85550aca0ffe083845a876b078425a82e3097a235a0e2c057072a0ed40e2829704210ed602b8211065220fa1cac057070a084648b8913121a243c0e2c6b1072e0f2c10d86ab0679015e02b896b12ea242c4b9897112d225b421984f90aba1e8c19189430342235430587bb0b950686008878a817b0b8c211405785c20c7c02b80bd070a068419181c512a106fe1e58397037d07164c78327064a0ca444588b7032e08420d0c0bd038a0c7c02b80bd070a0c8c0d08327064a0ca410885550aba168c092888c84230e5c30d883f079606fe10d86b9067906861cb894f12a60f2c2ae833d0436162c25a84dc832f1554092c1ff0592029c12480f182b60dda05ec9171226243c48c891b07960e5c219855d067a) (ReplayFast.packedGroup 6 0x165412141d18bea119c3534189888219b4138863d0ba9033612580cc814710e430086370b2609c42e086df0145053e028869c80df16ac2d4822704fa1554107813900ae071c037879480e309f40898555044e16cc17685f70be6180431182a10d1212a420a83a507f217241214043844e188c13e8555026a1acc0fe86e70086152c03885a70b56091436e804d02c504c611386230aaa0622097c2f3029d010e2aa82d70f2a196c02182270c4609f409781310ad601cc10d834f0e5a015a0c4c2e70311072e18981010db506261878313015e06cc5f486cc8263089c311827d0aaa0c3c3e3820f0a96107409885ab00ae071c039879482db189c03686250312189c13e8555044e050c0c3816d064a168a0e1c4bd083e0f620dfc3610e31006e36d801b026e098a0dcc10f005d065e16a836e825f0bbc0974191844e050a0c6c32710ed062641d8779065224d20c3c2e7180e05cc07b831282e7040c12f4165888608420aac6d91115052e0e9879c8237022c0dc40bd85ae174a04bc1a90e62075a045c0bd01ba09940b9808b012e046c0a58329122211fc3f18705037d052e08d80bd01ba09940b9808b012e182c1948477122612b43008335066621a445289170b02190c0cb85f10ad20eca08dc0bd01ba09940b9808b012e207408d82970e0a064208dc3410fce12d428f8555023504962bf85d482370c9c3ff81250321025e00980970652004c04b8c030e92070c39f8bb31226046c488833510d20624487873b061a0cdc0dd83748237300c3a08711066a21a448b84f9066622940cb850b072204262408346812f20740aa84b50fce076c3be408b817a037404581090652243404b847d0fc60cd408d8868821320d440e814b08fa1f7c08d873c811705cc13280dd017a063419480bd01ba09940b9818d18061d240e187410df21bbc489890d0666229419a88690b02022c488819702ca242c056890f07aa0c340c383e88117046c3f181090116113448783970eee242a0c6c81d068218b42c582910e7905ce009828e829719cc41a40bd83720acc009828f04ca02f4194884110760f5c15a83fc817b02f438282650c16244c0b687e3029611dc23f8911068e0e440b9414b8296004c147816d04ca02f438287e3112e1d240e187410e3a2074489818d1222302c25b84b50c8e243c15083c70d9e245a0c6c60b09020d1c1c8868f122d052e009828f02da099444b873f176624643058343122d02f605e8191029602f60dc818d00260a3c13280dd039602f419488351082074423b847908fa20e43ef84a7098213b20e8c341086a20fa05ec01301ba244c4868919103a074405e833512161ddc43441cb8372072c0c6c18d02d9072e00980dd056211dc0e88329106a0f1423e883903961f7a0e8c477121a1c8423e87e30397074400a8377053a13240e542b180260a3c13282b106820ca45da8841056b163c41f42b184ca182c31487410dde243440e890f066a0fa41ff8868851f2474194884484cb0b1c45e401385621fec00981b883b7062439e401381ba0ad4009828f02e2076a110c8b50662221a009c01303220ad2009c2b50e7a0ac406e879f056a0b1c194860b01ba004c132870510721f7c5df873f0c3a1b2411042c78652204215ac0dd0f12068445e881d037e0994488881d0c161e2406e80130e0a1f8c5df873f066a1b24434861d0441045e0ed81168563004c158848317910ace0c8814a85630774159832906662294159832912361a2c2ae82b306520cd406e88690f12068445e860b0c561cfc36482b10c3608860ff8bed05be0882159c2b303222072159c68b07c2210c3b080dd03422044305862b0e7e1b2440e873d05c60ac430d8221859207fc22d822106ee056c19b8303047d0ac606e857102490aa63e58250854710e4108429790861f7c23f883880bb134402e41d581620aa40068242816702cc06181d485070a0c1f683eb16690a0e5cd83ef166d008601083eb07de2c520acc4cd02b109a630e84d50e89045e08b886881cf0914120804501cd05b60b6891a84cb145c00941a5803605ea040c26103490046008808084c700441cd425180221d2a0a4c0110291092e00887fc816f004405b422180221f3a10ec0110f21071e00881c681fb004407e421b802215d2108c0110d7907f6008875a834b00440d240278022009a0f5c01106f9079600882f683c3004438541ab80220a8a005c0110015068e0088220830700442e7414580221312095c0110dfd044e00886f28207004435b40df80220ac2063c011035501a600881a280cb0044128406180220b1a02dc01103f9015e00880c6805f0044017405380222eba009c0530ff6004c0298057095615fc31a82b50322016a02bc01100a6004c31a805700c2110430e84d107be098410e81590566137c1ab82db00ba18fc081809d082a169406f848e80c3014c00984c3094e137c02ec61d0f020a0a029c01300ba12ac029805b0c6a071439e405d80ca016c18c805307a201a402e8bc9028a11dc2aa8113084a1fc442081090aca176c03041138fde20e4084856509f2265a02ec05300ba004a030c667135d014e02d818300c2016c0098053064e0c944458777116d014e030806900b6004c08984d10956014c25e8327064a04ac30588610eee228a095c32706521574314874103221c7425587771022)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c0cc40db802200042aa80db01bf161403940db826a187c31a85ff02fa1c9c1608677009e0114025835306b2058c124875304fe0b72032c58300c90336000801104fa155414d80bb84c2071c19c40438002187c13e804302d200442c28664808700442aa80f301ea17dc27f827d00f6000430f813706220d4c1008664803300643508191008500661d0801881430044000827d0c3e08b40b4866480a7131c277400181420004008849f00a602be45b855b11690286050855b000200440298124814300043bf406f890a02ec03786410e5101ce0aa855b0441018613e855507a6015c03982d5039e065c182824680a718942ff827d0aaa13f411386930a3a050c2a783c30dc2014c03d80610b7101ee10381fb005d018614f86a1029e0752029c5550c4a089c28e83c30d260a14373405189fe140405140438bfe09f42aa80f50c721904066401989fa0ea406d400180a20044000857d0aaa17542e6804305b2006425680c3083e153200cc5550afa173433a857d095a006413e85550d1a014c02187290b5201ea00cc01907520284030407b8bfe09f427e81e100f606fa050c5550e5217fc13e80f50bea17bc2f480cc80f710e4240849080a3004432980110afa0004028807b0262010c050407b8aaa01ea028c55f049e0e7c34f85550afa175413b855f00a2189427e80e50bfe09f405781450336038a000c0110afa000406f81318aaa1a3413e82e7040a178c0be817b09fe028c3a640df8022010c19040b78c4a1cd2057c57d027a09540be406f887219ac20d878280c309f42aa80f302fa0ea40d5400180c20004008857d04fa1554346869b00de04dc01781ab073e04f2037c69b0aaa15f434685ff04fa02bc131813d06fe01ba032c27d0aaa03cc1cf80de80c301840008627002215f413e855508ee123c39483a30962101c312852f01ea1cdc02681810a0206ac05181370b8212d40328311066e16642044065826e1894188852b0dea0192030c01100c212141db40618022000409a857d0bfe09f42aa8061015e04f41cf83a70d1a01bc13140af89fe102a030c0110002010c313857d04fa1554030839f074e044c34686b3005e088c15b844500de1b0c17d406f8a361732030c1350c4a0004008857d0c4e155429780f50bea17dc27f86b3062208ac38982fb0e2a174a021c5550e650006313801100c2157c34f805109fa188c2be85ff04fa15540728001008601bc3948439028a05fc0f08381015e17540068227084d00062aa862309fa0394030855f0d3e014413e83a3073e044c021848f08f602dc1c08001015e08a205bc05109fa17fc13e81fb029101862af869f00a213f4311857d0bfe09f42aa80e5016e04c40378729087207841c0835100c21752037c6230bfe0eb4160848f02861b941e0806f08d504c634f862304fa157c028855503fa08ac19c40b78aaa188c27e80e50abe1a7c02883a3073e02dc247847b026200041c08c21045104c613e855f0d3e01441cf81130bfe13f42aa862306d21b840fb81d1062502de13e8113026a0adc05b8351026104e630f835b02b10496192891480f701ec2bf865901c5027e5fb86e08023004404f832b0646229c26b832d10dd027e04f8903064a22b426b818c802300442ac86a5013f05b4008827d0aaa062409c834f06a20b5c3b981250f260ab40e9809f00ae17542e986410f1a106420e84eb022e301c0ca845303720a0c4b641b98ab204720cac2e70b821b6a0c4c16d027206540c480110c4e155416b834f06a618940dc85bd0dea107420f813f06161b320dcc55505ae0d3c1a985bd0dea107420f848f0d9a0c2c236419582da15540dc8705032906e6313816d031206e4603810d05ce097c3b4860304fa155431285fb0dd2087c60987cb020603f4032826f053106e60b68555032b1dcc08b418982da155405e413b8e7a04ec489413f887211d209dc559107a0ca448a41398cfa05b2098c27d00c21e3c02b412f887612a40d840e58b520f0c2a440db8c02014c0f040a3822a06e203dc57f0b9901c6351820e80df151429f87e102720c2409d8c76802305b42aa82270086004416b82410f2a03941bb401182da01bc008819480df010c113855505ce04c42d384df0b2e0b92008c16d00861554113814304fa004423b832b0fd211fc23e8949128a1a8c1a383af0afe1a0410e85ea802305b4008880b0b021992008c16d00860bc42aa82270286188c19589550c0e1fa403780110a960b941e181db00e209d44a3863101b62512038c07b0b990046195806f02da010c3f4895518061cfc5d986070aaa089c0a1862304fa162c2d4864b037a0cdc25a87190022251c31889450c0210e43518481068e044c10882bd08dd00462d585a9094e04fc13a817909de049416c801080df25540b680430aaa188c1138627129201bc36a854b05ca17d40ed8071091e119418b83370b3212dc4a384a9058a04ba038c623044e05b42aa806f0a960b940ed83c30daa17d413e842b038e174a037c94902da010c601873f1766181c2aa82270286189c2c5864b037a084c19b84b5128e1104037848f00e2028a037c4410b52155411381430e3209f421581c7031201bc08940db8902036a107c3af068d076e25a84690ec9036e113855505ca0f0c36a85e10bea306c0a1862304fa11bc2158137038e086c0a780db0496) (ReplayFast.packedGroup 6 0xb61b883770352075c05580b106c61874082802d01b6036403c80a881b318743a78439021e1f6c06f83ce805b0dc41bb81a901620d8c082802d0c3a036425984210235036621c80d908de19040b2c5af0ba1041601d85ad0209058e31d802b02ed00be2e18165005d030e061820c81ab15fc2ea80d50ba1056606c864101d500363ce800c82ab097c1b140438086077a0a7cc8106e1051e13b8ce28027004c04b40d797062e045c28b8716e20dec06b804a81e702c41b740af81e602ba011c013004505165ce83ef1671008e4bb897312de008c4b640f788ae03da0a1c04307e5013e0278010827b2fb417480f682772d6c5ac8b5d00962d5a041c7b90f461e243b6876101061eaa060c28d052a0a4c5c740b1816203040eb41398b060e7c18e40878e821bbc22680868263189c0008570811726d44c189ab134a022c4ba411790d60ca4400406585560192079c59d01e5042e12387d506e103de3eb837081eb019c1b840e9812e0dc204cc7510f3a026202fc05f05a6081403e80d90c820c72007c37305960dc4074800e814717dc2818505014602a2079c59b136d031606289d081cf2fb4054804d179901f6289807c81c700dc29282090137026c05340af899e26ca045c55709ee1592016c4410c3a00b203ec07d17d901e6319807a80ef123c0da405185720fec02884b880eb1874152406f80f201da025c40103e5011e17386da808b11040d84005850e001201fc295082100d62448774800300d400082e7044e1aca000c10b006a1c14050848b0052000423b862108860f0423580f9007e011439083270e01000601a810b00960284245802907821884000803f006e048c02380b70bbe1f2c0718113051d00fe313822d011500d6085806f180e00d42b382d7055a056c3ca403580de0b9c311810b044e0c4c60380f7061e0d4c24f803f006a048c079807480df00fc01a806f0dae0cd4193881c807f00d401f80af01ce188c17382270396097a073c035007e02bc02380b6815f158c27e82050d520b4c04dc04f023d011e3138509011500fe01a803702160004310806f05ce089c24f825f180e0c3c05b81f106a60cec303804705ce1884113830f069e043c3b480e5030e03d401f821b0782114c64e8419071d01be313806f040a022a037c10b091610e4310862717da029c17480a307821f6c22981250115011e2b78766807f03940738567161100de01b8335064e209201bc8710652200a01ac10b0592116c0ff8037008e00d408f403785920d2c0ff8603015e00fa01ac45b022a0b2401b8035013631fc037410b822e042a092c5630d41045e11684d7008501862b18060812b161c04a820a808f011c0208279047d026e164845b03fe045401a827918ce026a01bc1ff006e31fc01ac34b03fe08fc01a800d08e602c42f2406f83fe01bc239403f849207b401f8472822716c4128404b8ace0b5c33e804b0b4e174a07cc4d5016503d63b482270c46061c10d83c10aa503ce12f81f105ce188c113830f0c0e0cdc000847701e6039e12f81f90ed2301c07e80e681e71ee413687b281cf1da41738623044e0c3c0c3821b0782128c328865680eb097c39282270c4626cc3e2888f123a061c072824d028608ec03a40e585ce188c11383130c0604dc1b5810281c710d41f3839c808b122424580a1085a0054014829d0782011206fc6030c66084206dc203009e029a066c269016502f60518103014d02ee27a85f70d6a1432014c12b0051017e2fc843f087a017a05bc7090cc502be2c380ae8053060c014805e8167187415440af8c0607fc164834b03da09ea050c2030799024e40381af01f202a203dc5f905d606d2022c1b7036611b200fc2e9034900063138555008a01ec000806d003e011400080930ab6048a049c887064e0282000c07b00021554057400180f6011409d80010aaa118c0ff82cd012502be10287d90bee306203dc04500f602bc19980b280f701ec08b40b3907a156c42040a19232156c48a407d87420ba4051407b8b02155432e40738c020a8a037c03504910116022822d0381019639c836280c3081403e404b86ba0ab40e483630b5602f2022c0010087189c045401982ba0dca008c615023100060668011000218d430f8045008610e42ff827d0aaa13f434886e10031011606680450022010e021849f015d011600880010c6a17fc13e855509fa089c370814300f61a841d880450489010e0008635002209f4050804b0872010c1d483a1022602240d580b7089e0bf4000804b00c2155400880430c6a09f41d483a10226022428780a100de038c3324061809610e40088043075209f400086350742044c04481ab014202dc22783f68097004405080010c3e18d42ff827d0086012c12c82150776131c09c880d06b2170403985b700c207ec03d81eb08860c1c17c406180c217042aa806501760be41608641016613ba05dc30b01cd01ce13e85550175018609a87e48097010c00880a105e20334030804b040201ca025c627091e00442aa80db01be1c9c02580e481bf037c00840e580221554039827f05020afc0f740e383860d4c2da87f301cd036e1cf8065088a02da030c0430022000431a85ff0c4e09f406d8201040e07ec28781490bf2044c1bf8299028e1354030866481b704d4066804300220284178800104fa036c1d3839f03ca)) (q (ReplayFast.packedGroup 6 0x97c0028603093e07e400b8253013e011c37485fb026a0d44049822b004a01fc00e40258c4a052407e8661033e0504356401d810a0fd200bc0010016127c2b8806d04be07e40b882e7011219840b5803703ea167a000c00107e5002e002801d004a15fc00b80d506ee0dc40d4800b067e00a42ea80270ba100a607083f4804b005c005813d040a012a00dc6030036013417a81f9005e14d42a082468037092429d823e802f007400d8005002e009405380a904ee0bac01083f5070e040a012c0050036007400b800b0049005e00b807f010a104c1fa84930431009619f82c904ba0094102820304320fd2012c33f17da00841fa401d800a006c245801d0afe02b415682d70cfa06a401480a90bf217b41758077007203e401240298afe05940194025818a136200ec01b0916007400280251832046a012c2eb0bda17e403b80a1005201ac09e81390586008e2b88068803b001400e857f055a0b5c33e8567101606a412382a706c50076310801b000a00740fc8203004602a42fc85f705d601dc06680250b6608ac112814e804b0334030862104721e1403283708047188430182f501fa0844086848f0fb5007631080a717da17e4175807300ee044403780f900460b0c00e87eb0f81008e11f836f044a1d5a00ec2c304661fac016401b800a01ac028811a80170014030811a800b002c12f82e70c4a00141e881850a4e006607386c0800b002c00282e70c4a180c1378769180e097c24f84d703f200640f4841b004a043c222810100f60f22002c00b180e041c3b4825f000a180c24f84d703f205c400c801b0e0a1ba409a8337003a11dc13187bd0f4610943d7401d8116047414786190245006e005849f000a006403685710ed2301c00e8119004a006a00ec0050016301c12f84d7009205c4087801d17c602c42dd8023015602d40eb402382e205cc1bc80af167a2eac06c8b24803b002c12f801d04560dda00ec00b180e043c17380890872127c00284d704be01240b881f903e21894301830f06a2024c0318023003a128c26c80b903d6051200ec4530289006626b825f05ce301c11380e50bf619c404280e7025e020a005c00b0032010c18a845f0c2e02940c283d1014e047c00e853702c200fc22b8126808b0a741b940198032002c021c617014a0f442b6801f84720ddc00983708033002c002818507a2029c08f801d002e2fb42fc801f062a185c2b680f705860b541648019001e09441ab84d5041a11d200cc61707a200fc02b858902f208d425984d308ea03fc04e400b800a015415782c305aa0064005805f0086011203dc603091e11741c58182808b0cfc24580a717da01a42fc85ed05d200842aa8571063a1904022807b0222060c1df8057016604cc0e4837302ce0cdc23b81dd015e171c397872b0e862ecc34a83bd137101ee247811f003a106c09380c308dd017e03584390032002c02a82d50586122c1578005014e2fb403481150bda17dc010812b0aaa15c40ac83bf08ee09440ee80af0b8e1cbc3a1869503bd002e00c805505920b0c0058069040a050a005c05f0032015416482d50586122c15780050aaa08e42b880a717da016c08385ed05d601dc03784b501f2002c1c880af00f61c34327860f0c921d5433785c703b901ee0ef80870d29002e053805b17da17b403782e90222060c2fb838f063a1904005406f80de11d2005c0f9082e0f8c269800a80bf01541618019000a017c035806997da0914174817480bf10e438282d50586122c11c8571014e2fb402f807d022a17b42fb845102560e3c0b183db08c2015c269813e8033122c00c83c100d201ac053874d010101a6051826705d60ba405e401980aa0b54002807b00d2046c10286210916029c5f685f905d61f0403b81130ff2019400c846a80f7122c02a80a304ce0bac17480bd003a01ec1158239034501ee24580a304ce1884382807b014e114c040c1250235015602a813d00d7081408d405580aa001403580810087081402140818c422fb4124823f0bf214ec1bb807397a21b4a037c15308d5015602a806b85a6046a02ac705000a015417482f5047e01ac3ea80f302e901ae002805505ea0924034c56302350156087811509162fb460c8073009707e42b8810a800b1164002403f818a2f8c1b9400585ae001200dc2e70c06123c00d4039806602a42fc85ed02ad00ce01d8bd108d900b6310821b0aa5008606d8632800b180c1bb8371000a00841a4825f180e1da417385fb026a0d3c0ae80790172089c11786ea804300141bb8371039e1e7c04081a906c60aac2e8857d023500161b88377035206ec2df83650c0602c45f181d700d202ac064802d08ee123c21c80cf05fe097c603876905ce18940d0808903ce041c2298273021e114405181ab025a0e34283838b0f4216f43758c3d09b201bc1bc8555045e0be4090802100aa001406b813b033a00cc065828b165500ce5bc8b7716da012c5ba400580660a1c15d86bf11522bf4002403380662e5401c8b96806700fc03580331665008601080b701761c5c0d386990e8e05343fb84a50fe9033e32f811a8197032c33c87230576033c1c140d9806601aa016c37106ee06a40eb80ab17c6180c016825f180e1da41738625034209cc03c8bcf026e10e4044824b0716018c0d640798c4a0c4c0f1826301fa08bc13785470e25) (ReplayFast.packedGroup 4 0xdb40008489006a059c099815480030014004836d00160b0c0538bed0bee17b4301804f000203ac320805309de13240aa4001800a10bc0008022801712041af40098586029c12e8bed05d205bc002814b09160bac2f685f9085e136c178801506e600ec13981cd01a6015c1e1833f077e008428d841b02ea07a403480bd07ea04a401885710a12038c076849d0da20164141811700122cb45af80c1171203440c54009851a064c004826b0ae62cea002c08d0009001e2f980a917da01340ff809905ae019c33e40038006023c033822b000d001600583d10c2e0614052800504be0b9c00c40058016185c18a83d1000a005c00780bf09560a2402e84610976134c00980b1018e03a2009c04506ed003e005856d0016061430b80a507a20014009800f003e026a009c1c503fe161c270809501f5003e005831507a2001400e800f06aa0d5c012801306ed00962458617014a0f4416a823900ae029c5f684d500ea08340ec401d8916185c05283d1007e0094058809706e20b5411c80c70122075c0538bed031e0072012c48b0c2e02941bb837305860b5411c829d04b6029c5f6818f036e00762fc8c4107e9005e22b800b8016135c00582e70ed2301c12f80050c06005c15682d704622f445e783dd00f1005e000800b02e218941738769180e))) (q (q (ReplayFast.packedGroup 3 0x2425680e68027180c12b862505ce004c02380e70056111418980d3045e089c38940138902042410b8070801f000424f800104be189417380050016003c18981e3180e10b43b48603044e004c04f80468027180c084810f0f92085c0f4400f86e20ddc0e9842d04be0b9c21780e706160424044850f0d9a04c41f9400b80021894005836d08a9002e00080050016003c244876e801f1894173825f01ce08ac1894009884215f419c84e909ca1744013846c80030014000800f0011000616b80050002003e102842f02350006002800905920002004c48b17da17b42fc80a706ee04f401d801b01a5000600282c30012) (ReplayFast.packedGroup 2 0x46a002c23701e1000e0008603014e2fb402085ed0bee046c1e881850021000600085f317da07fc00085f317da081400085f317da02a40a380f5000600042f98bed000a10bc003863717de17bc2f38635058608e42ee803d0a9201b2000c0050002097c173800b085a0dc41bb835103a6135c00780130842)) (q (ReplayFast.packedGroup 1 0x4001825f000a301a001c0030002122c60c820505a6016c2f685f702b6001c0af815108e2008411e80ee800f056c020800c80070004001823b0a52) (ReplayFast.packedGroup 0 0x566037400185f300022fb400280a88007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27559 : (runProg 6 (evenMask 217) (s27559,get4 s27559 0) p27559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h78 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4926 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),Z6020,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u40 (R u7 Z1981 7) 40),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5250 u36 36) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),Z6320,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2269 107),Z3380⟩,⟨⟨(R u65 Z427 65),(R Z5513 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z6660,Z1358,Z1358⟩,(R u121 Z2542 121),Z3754⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5668 u36 36) u100 100) u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),Z7609,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2813 126),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4971 u78 78) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z6092,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2024 u104 104),(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z298 u78 78),Z5311,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1167 71),Z6404,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2345,Z3471⟩,⟨⟨Z493,(R Z5535 u93 93),Z493,Z493⟩,⟨Z1464,(R (R Z6844 u28 28) u92 92),Z1464,Z1464⟩,Z2618,Z3806⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R (R Z7756 u28 28) u92 92),Z1746,Z1746⟩,Z2848,Z4467⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4999 u36 36) u78 78) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z6172,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z330 71),(R Z5423 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z6480,Z1212,Z1212⟩,(R u107 Z2428 107),Z3548⟩,⟨⟨Z548,(R Z5585 u93 93),Z548,Z548⟩,⟨Z1566,(R (R Z7072 u28 28) u92 92),Z1566,Z1566⟩,Z2655,Z3859⟩,⟨⟨Z771,Z5820,Z771,Z771⟩,(R u107 Z1805 107),(R u40 Z2884 40),(R (R Z4508 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5210 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z6248,Z1076,Z1076⟩,(R u107 Z2222 107),Z3321⟩,⟨⟨(R u71 Z362 71),(R (R Z5451 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R (R Z6560 u28 28) u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u40 Z2472 40),Z3670⟩,⟨⟨Z590,Z5644,Z590,Z590⟩,⟨(R Z1603 u93 93),Z7367,(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2694,(R (R (R Z4076 u36 36) u78 78) u100 100)⟩,⟨⟨(R u1 Z823 1),Z5867,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1920 u117 117),(R u121 Z2951 121),(R (R Z4772 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4940 u36 36) u78 78) u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z6036,Z908,Z908⟩,(R u7 Z1990 7),(R u57 Z3020 57)⟩,⟨⟨Z259,(R (R (R Z5254 u36 36) u100 100) u117 117),Z259,Z259⟩,⟨(R u7 Z1137 7),Z6344,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2275 107),Z3386⟩,⟨⟨Z453,(R Z5520 u93 93),Z453,Z453⟩,⟨Z1381,Z6696,Z1381,Z1381⟩,Z2560,Z3760⟩,⟨⟨Z654,(R (R Z5681 u36 36) u100 100),Z654,Z654⟩,⟨(R u65 Z1700 65),(R (R Z7646 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2821 u117 117),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4977 u78 78) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z6112,Z969,Z969⟩,(R u40 (R Z2052 u36 36) 40),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z5336 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z6424,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2380 126),Z3498⟩,⟨⟨(R Z515 u43 43),(R Z5559 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6926,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2625,Z3824⟩,⟨⟨(R u71 Z739 71),(R (R Z5699 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z7774,Z1758,Z1758⟩,Z2857,(R (R Z4475 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5007 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z6188,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R (R Z2159 u46 46) u58 58),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z334,(R Z5430 u93 93),Z334,Z334⟩,⟨(R u84 Z1219 84),(R (R Z6496 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2434 107),Z3572⟩,⟨⟨Z557,(R (R Z5591 u36 36) u100 100),Z557,Z557⟩,⟨Z1577,(R (R Z7192 u28 28) u92 92),Z1577,Z1577⟩,Z2660,Z3863⟩,⟨⟨Z790,Z5829,Z790,Z790⟩,Z1876,Z2908,Z4528⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5223 u36 36) u93 93) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1081 30),Z6264,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u107 Z2233 107),Z3326⟩,⟨⟨(R u71 Z368 71),(R Z5460 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z6576,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2493,Z3694⟩,⟨⟨Z599,(R (R Z5653 u36 36) u100 100),Z599,Z599⟩,⟨(R u30 Z1609 30),(R (R Z7525 u28 28) u92 92),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u84 Z2701 84),(R Z4200 u93 93)⟩,⟨⟨(R u65 Z847 65),Z5964,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1924,(R u121 Z2955 121),(R (R Z4826 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4954 u36 36) u78 78) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,Z6052,Z932,Z932⟩,(R u7 Z1996 7),(R u57 Z3033 57)⟩,⟨⟨Z270,Z5261,Z270,Z270⟩,⟨(R u7 Z1145 7),Z6360,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2310,Z3425⟩,⟨⟨Z480,(R (R (R Z5525 u36 36) u93 93) u100 100),Z480,Z480⟩,⟨(R Z1390 u92 92),Z6712,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2599,Z3776⟩,⟨⟨Z705,(R (R Z5685 u36 36) u100 100),Z705,Z705⟩,⟨Z1712,Z7661,Z1712,Z1712⟩,Z2828,(R Z4404 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4990 u78 78),Z35,Z35⟩,⟨(R u84 Z1002 84),Z6128,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2083,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z5352 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z6444,Z1197,Z1197⟩,(R u126 Z2391 126),Z3505⟩,⟨⟨Z525,(R Z5565 u93 93),Z525,Z525⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z6982 u28 28) u92 92),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2634,Z3829⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1762 u100 100),Z2868,(R (R Z4490 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5037 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z6204,Z1044,Z1044⟩,Z2175,Z3257⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5439 u117 117),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1223,Z6520,Z1223,Z1223⟩,(R u107 Z2439 107),Z3620⟩,⟨⟨Z574,(R (R Z5595 u36 36) u100 100),Z574,Z574⟩,⟨Z1585,(R (R Z7253 u28 28) u92 92),Z1585,Z1585⟩,Z2664,Z3880⟩,⟨⟨Z803,(R Z5833 u117 117),Z803,Z803⟩,Z1893,(R (R Z2928 u104 104) u128 128),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5231 u93 93) u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1103,Z6288,Z1103,Z1103⟩,(R u107 Z2239 107),Z3337⟩,⟨⟨(R u1 Z398 1),Z5487,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z6596,Z1288,Z1288⟩,(R (R Z2505 u104 104) u128 128),Z3712⟩,⟨⟨Z609,(R (R (R Z5659 u36 36) u100 100) u117 117),Z609,Z609⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7575,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R Z2713 u100 100),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨Z864,Z5980,Z864,Z864⟩,Z1957,(R u121 Z2959 121),(R (R Z4846 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4965 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z6068,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u71 Z2019 71),(R u121 Z3048 121)⟩,⟨⟨(R Z294 u78 78),(R Z5303 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1158 71),Z6380,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2319 u46 46) u61 61),Z3437⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u30 Z1450 30),(R (R Z6754 u28 28) u92 92),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2610,Z3786⟩,⟨⟨(R u7 Z716 7),(R (R Z5690 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1731,(R (R Z7735 u28 28) u92 92),Z1731,Z1731⟩,Z2834,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4995 u36 36) u78 78) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1009 84),Z6144,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3197 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z5361 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1206,Z6460,Z1206,Z1206⟩,(R Z2423 u43 43),Z3522⟩,⟨⟨(R u107 Z538 107),(R Z5578 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1554,(R (R Z6999 u28 28) u92 92),Z1554,Z1554⟩,Z2646,Z3837⟩,⟨⟨Z754,(R (R Z5707 u36 36) u100 100),Z754,Z754⟩,(R Z1788 u36 36),(R Z2875 u117 117),(R (R (R Z4500 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5053 u78 78) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z6232,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2186,Z3317⟩,⟨⟨(R u7 Z342 7),(R (R Z5446 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R (R Z6536 u28 28) u92 92),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2451,Z3647⟩,⟨⟨Z581,Z5625,Z581,Z581⟩,⟨Z1597,Z7324,Z1597,Z1597⟩,Z2668,(R (R Z4002 u36 36) u100 100)⟩,⟨⟨Z809,(R Z5847 u117 117),Z809,Z809⟩,Z1899,(R u57 Z2940 57),(R Z4693 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),Z6304,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2254,Z3357⟩,⟨⟨(R u65 Z418 65),(R Z5503 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6632,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u57 Z2512 57),Z3735⟩,⟨⟨Z621,(R (R Z5664 u36 36) u100 100),Z621,Z621⟩,⟨Z1659,Z7587,Z1659,Z1659⟩,(R (R Z2741 u54 54) u61 61),Z4319⟩,⟨⟨(R u84 Z892 84),Z5996,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1974 u104 104),(R u121 Z2963 121),Z4882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4933 u78 78) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z6024,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u40 (R u7 Z1984 7) 40),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5251 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z6324,Z1129,Z1129⟩,(R u107 Z2271 107),Z3382⟩,⟨⟨(R u65 Z430 65),(R Z5515 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z6664,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2547 121),Z3756⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5670 u36 36) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1694 65),Z7615,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2815 126),Z4367⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4973 u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),Z6100,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u40 Z2038 40),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z5315 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z6408,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2346,Z3472⟩,⟨⟨Z496,(R Z5537 u93 93),Z496,Z496⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6857,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2619,Z3818⟩,⟨⟨(R u7 Z725 7),(R (R Z5695 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R (R Z7757 u28 28) u92 92),Z1755,Z1755⟩,Z2849,(R (R Z4472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5000 u36 36) u78 78) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),Z6176,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u121 (R u107 Z2123 107) 121),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z5426 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),Z6484,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2430,Z3550⟩,⟨⟨Z550,(R (R Z5587 u36 36) u100 100),Z550,Z550⟩,⟨Z1568,(R (R Z7133 u28 28) u92 92),Z1568,Z1568⟩,Z2656,Z3860⟩,⟨⟨Z774,Z5822,Z774,Z774⟩,(R u107 Z1808 107),Z2885,(R (R Z4510 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5218 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z6252,Z1077,Z1077⟩,(R u107 Z2223 107),Z3322⟩,⟨⟨(R u71 Z363 71),(R (R Z5452 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z6564 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2477 u46 46) u64 64),Z3689⟩,⟨⟨(R Z593 u92 92),(R Z5647 u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1605 u93 93),Z7375,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u84 Z2696 84),(R Z4092 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5870 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1921 u117 117),(R u121 Z2952 121),(R (R (R Z4814 u36 36) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4951 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,Z6040,Z910,Z910⟩,(R u7 Z1992 7),(R u57 Z3022 57)⟩,⟨⟨Z267,(R (R Z5255 u36 36) u100 100),Z267,Z267⟩,⟨(R u7 Z1139 7),Z6348,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2278 107),Z3388⟩,⟨⟨Z456,(R (R (R Z5521 u36 36) u93 93) u100 100),Z456,Z456⟩,⟨Z1384,Z6700,Z1384,Z1384⟩,(R (R Z2581 u54 54) u58 58),Z3762⟩,⟨⟨(R u30 Z655 30),(R (R Z5682 u36 36) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1701 65),(R (R Z7649 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4979 u36 36) u78 78) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z6116,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u40 (R Z2053 u36 36) 40),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),(R (R Z5340 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z6428,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2382 126),Z3500⟩,⟨⟨(R Z518 u43 43),(R Z5561 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6970,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2626,Z3826⟩,⟨⟨(R u71 Z740 71),(R (R Z5700 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1759 u100 100),Z7832,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2858,(R (R Z4484 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5031 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z6192,Z1023,Z1023⟩,(R (R Z2161 u46 46) u58 58),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),Z5432,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),Z6500,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2435,Z3609⟩,⟨⟨Z561,(R (R Z5592 u36 36) u100 100),Z561,Z561⟩,⟨Z1578,(R (R Z7217 u28 28) u92 92),Z1578,Z1578⟩,Z2661,Z3866⟩,⟨⟨Z791,Z5830,Z791,Z791⟩,Z1879,Z2911,Z4624⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5224 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1082,Z6268,Z1082,Z1082⟩,(R u107 Z2236 107),Z3327⟩,⟨⟨Z387,Z5463,Z387,Z387⟩,⟨(R u121 Z1271 121),Z6580,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2501 u104 104) u128 128),Z3696⟩,⟨⟨Z602,(R (R Z5655 u36 36) u100 100),Z602,Z602⟩,⟨Z1614,(R (R Z7530 u28 28) u92 92),Z1614,Z1614⟩,(R u84 Z2705 84),(R (R Z4206 u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),Z5968,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u40 Z1925 40),(R u121 Z2956 121),(R (R Z4839 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4955 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z6056,Z935,Z935⟩,(R u7 Z1997 7),(R u121 Z3045 121)⟩,⟨⟨Z271,Z5287,Z271,Z271⟩,⟨(R u7 Z1146 7),(R (R Z6364 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2313,Z3427⟩,⟨⟨Z482,(R (R (R Z5526 u36 36) u93 93) u100 100),Z482,Z482⟩,⟨(R Z1391 u92 92),Z6723,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2602,Z3778⟩,⟨⟨(R u7 Z707 7),(R (R Z5686 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,(R (R Z7693 u28 28) u92 92),Z1718,Z1718⟩,Z2829,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4991 u36 36) u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),(R (R Z6132 u28 28) u92 92),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u57 Z2089 57),(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R Z5355 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z6448,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2396 u78 78),Z3517⟩,⟨⟨(R u107 Z526 107),(R Z5571 u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6991,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2635,Z3830⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5704 u36 36) u100 100) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1764 u100 100),(R Z2872 u117 117),(R (R Z4492 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5047 u78 78) u117 117),Z88,Z88⟩,⟨Z1046,Z6208,Z1046,Z1046⟩,Z2177,(R Z3258 u128 128)⟩,⟨⟨(R u7 Z339 7),Z5440,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z6524,Z1224,Z1224⟩,(R u107 Z2440 107),Z3642⟩,⟨⟨Z576,(R (R Z5596 u36 36) u100 100),Z576,Z576⟩,⟨Z1586,Z7262,Z1586,Z1586⟩,Z2665,Z3881⟩,⟨⟨Z804,(R Z5834 u117 117),Z804,Z804⟩,Z1894,(R (R Z2929 u104 104) u128 128),Z4640⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5233 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1105,Z6292,Z1105,Z1105⟩,(R u107 Z2240 107),Z3341⟩,⟨⟨(R u1 Z404 1),(R Z5499 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6600,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2506 u104 104) u128 128),Z3713⟩,⟨⟨Z615,(R (R Z5660 u36 36) u100 100),Z615,Z615⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7577,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2735,(R (R Z4268 u36 36) u100 100)⟩,⟨⟨(R Z885 u20 20),Z5984,(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z1971 u104 104),(R u121 Z2960 121),(R (R Z4847 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4966 u78 78) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z6072,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u71 Z2021 71),(R u121 Z3055 121)⟩,⟨⟨(R Z295 u78 78),Z5304,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1161 71),Z6392,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2320 u46 46) u61 61),Z3443⟩,⟨⟨Z490,(R (R (R Z5530 u36 36) u93 93) u100 100),Z490,Z490⟩,⟨(R u30 Z1453 30),(R (R Z6783 u28 28) u92 92),(R u30 Z1453 30),(R u30 Z1453 30)⟩,Z2611,Z3787⟩,⟨⟨(R u7 Z719 7),(R (R Z5691 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,(R (R Z7742 u28 28) u92 92),Z1732,Z1732⟩,Z2836,(R (R Z4422 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4996 u36 36) u78 78) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1012 84),Z6148,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u121 Z2115 121),(R u126 Z3198 126)⟩,⟨⟨(R u71 Z327 71),(R Z5418 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),Z6464,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2425,Z3524⟩,⟨⟨Z540,(R Z5580 u93 93),Z540,Z540⟩,⟨Z1557,(R (R Z7000 u28 28) u92 92),Z1557,Z1557⟩,Z2649,Z3839⟩,⟨⟨Z758,Z5731,Z758,Z758⟩,(R (R Z1790 u36 36) u43 43),Z2876,(R (R Z4502 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5055 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6236,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2187,Z3318⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5447 u36 36) u100 100),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1228,(R (R Z6544 u28 28) u92 92),Z1228,Z1228⟩,Z2454,Z3649⟩,⟨⟨Z583,Z5629,Z583,Z583⟩,⟨Z1598,Z7326,Z1598,Z1598⟩,Z2671,(R Z4056 u78 78)⟩,⟨⟨Z811,(R Z5859 u117 117),Z811,Z811⟩,Z1908,(R u57 Z2945 57),(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5246,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),Z6308,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2255,Z3372⟩,⟨⟨(R u65 Z421 65),(R Z5505 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),Z6644,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 Z2518 57),Z3737⟩,⟨⟨Z623,(R (R Z5665 u36 36) u100 100),Z623,Z623⟩,⟨(R u1 Z1663 1),(R (R Z7591 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R u84 Z894 84),Z6004,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1975,(R u121 Z2964 121),(R Z4921 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4935 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z6028,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u40 (R u7 Z1986 7) 40),Z3018⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5252 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z6328,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2272 107),Z3384⟩,⟨⟨Z436,(R (R Z5517 u93 93) u117 117),Z436,Z436⟩,⟨Z1378,Z6668,Z1378,Z1378⟩,(R u121 Z2548 121),Z3757⟩,⟨⟨(R Z651 u93 93),(R (R Z5671 u36 36) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),Z7620,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2816 126),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4975 u78 78) u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z6104,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u40 Z2044 40),(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z6412 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2347,Z3488⟩,⟨⟨Z499,(R (R Z5538 u93 93) u117 117),Z499,Z499⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6883,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2620,Z3821⟩,⟨⟨(R u71 Z733 71),(R (R Z5696 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R (R Z7767 u28 28) u92 92),Z1756,Z1756⟩,Z2850,(R (R Z4473 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5001 u36 36) u78 78) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z6180,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u121 (R u107 Z2125 107) 121),Z3211⟩,⟨⟨(R u71 Z332 71),(R (R Z5427 u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),Z6488,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u107 Z2432 107),Z3564⟩,⟨⟨Z551,(R (R Z5588 u36 36) u100 100),Z551,Z551⟩,⟨Z1571,Z7179,Z1571,Z1571⟩,Z2658,Z3861⟩,⟨⟨Z776,(R Z5824 u117 117),Z776,Z776⟩,(R Z1814 u100 100),(R u40 Z2888 40),(R (R Z4512 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z5221,Z141,Z141⟩,⟨(R u30 Z1078 30),(R (R Z6256 u28 28) u92 92),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u107 Z2224 107),Z3323⟩,⟨⟨(R u71 Z365 71),Z5456,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),(R (R Z6568 u28 28) u92 92),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2484,Z3690⟩,⟨⟨(R Z596 u92 92),(R Z5649 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1606,(R (R Z7413 u28 28) u92 92),Z1606,Z1606⟩,Z2697,(R (R Z4108 u78 78) u117 117)⟩,⟨⟨(R u65 Z843 65),Z5956,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1922 u117 117),(R u121 Z2953 121),(R Z4818 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4952 u78 78) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,Z6044,Z915,Z915⟩,(R u7 Z1993 7),(R u57 Z3029 57)⟩,⟨⟨Z268,(R (R Z5256 u36 36) u100 100),Z268,Z268⟩,⟨(R u7 Z1141 7),Z6352,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2281,Z3390⟩,⟨⟨Z469,(R (R (R Z5522 u36 36) u93 93) u100 100),Z469,Z469⟩,⟨(R Z1388 u92 92),Z6704,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2582 u54 54) u58 58),Z3763⟩,⟨⟨Z657,(R (R (R Z5683 u36 36) u100 100) u117 117),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z7650 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4981 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),Z6120,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u40 Z2054 40),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),Z5346,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,Z6436,Z1177,Z1177⟩,(R u126 Z2386 126),Z3501⟩,⟨⟨(R Z519 u43 43),(R (R Z5562 u93 93) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z6972 u28 28) u92 92),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2631,Z3827⟩,⟨⟨(R u71 Z742 71),(R (R Z5701 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1760 u100 100),Z2859,(R (R Z4486 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5032 u78 78) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R (R Z6196 u28 28) u92 92),Z1032,Z1032⟩,(R (R Z2162 u46 46) u58 58),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z336 7),Z5435,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),Z6508,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2437,Z3610⟩,⟨⟨Z568,(R (R Z5593 u36 36) u100 100),Z568,Z568⟩,⟨Z1579,(R (R Z7249 u28 28) u92 92),Z1579,Z1579⟩,Z2662,Z3868⟩,⟨⟨Z794,Z5831,Z794,Z794⟩,Z1885,(R (R Z2925 u104 104) u128 128),Z4630⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5227 u93 93),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u30 Z1087 30),Z6272,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u107 Z2237 107),Z3328⟩,⟨⟨(R u1 Z389 1),Z5481,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6588,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2503 u128 128),Z3707⟩,⟨⟨Z605,(R (R Z5657 u36 36) u100 100),Z605,Z605⟩,⟨Z1640,Z7567,Z1640,Z1640⟩,(R u84 Z2707 84),(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u65 Z854 65),Z5972,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u40 Z1928 40),(R u121 Z2957 121),(R (R Z4841 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4961 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z6060,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2016 71),(R u121 Z3046 121)⟩,⟨⟨Z289,(R Z5288 u117 117),Z289,Z289⟩,⟨(R u7 Z1148 7),Z6368,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2316 u46 46) u61 61),Z3428⟩,⟨⟨Z486,(R (R (R Z5527 u36 36) u93 93) u100 100),Z486,Z486⟩,⟨(R Z1392 u92 92),Z6725,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2607,Z3780⟩,⟨⟨(R u7 Z710 7),(R (R Z5687 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,Z7705,Z1720,Z1720⟩,Z2830,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4992 u36 36) u78 78) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),Z6136,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u57 Z2093 57),(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z5358 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1204 u20 20),Z6452,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2401,Z3519⟩,⟨⟨(R u107 Z529 107),(R Z5574 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z6993 u28 28) u92 92),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2642,Z3833⟩,⟨⟨(R u71 Z749 71),(R (R Z5705 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1765,(R Z2873 u117 117),(R (R Z4494 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5050 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,Z6212,Z1047,Z1047⟩,Z2183,(R Z3259 u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z5443 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z6528,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2444 107),Z3644⟩,⟨⟨Z577,(R (R Z5597 u36 36) u100 100),Z577,Z577⟩,⟨Z1588,Z7270,Z1588,Z1588⟩,Z2666,Z3884⟩,⟨⟨(R Z805 u78 78),Z5836,(R Z805 u78 78),(R Z805 u78 78)⟩,Z1895,(R (R Z2930 u104 104) u128 128),Z4646⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5235 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1108,Z6296,Z1108,Z1108⟩,(R u107 Z2241 107),Z3351⟩,⟨⟨(R u1 Z405 1),Z5500,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1322,Z6604,Z1322,Z1322⟩,Z2507,Z3715⟩,⟨⟨Z618,(R (R Z5661 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1656 u94 94) u128 128),Z7580,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2738,(R Z4313 u93 93)⟩,⟨⟨(R Z888 u20 20),Z5988,(R Z888 u20 20),(R Z888 u20 20)⟩,(R Z1972 u104 104),(R u121 Z2961 121),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4967 u36 36) u78 78) u93 93) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z6076,Z943,Z943⟩,(R u71 Z2022 71),(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z296,(R Z5307 u117 117),Z296,Z296⟩,⟨(R u71 Z1163 71),Z6396,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2342,Z3445⟩,⟨⟨(R Z491 u78 78),(R (R (R Z5531 u36 36) u93 93) u100 100),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u30 Z1455 30),(R (R Z6808 u28 28) u92 92),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2612,Z3803⟩,⟨⟨(R u7 Z720 7),(R (R Z5692 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R (R Z7746 u28 28) u92 92),Z1743,Z1743⟩,Z2837,(R (R Z4424 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4997 u36 36) u78 78) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1015 84),Z6160,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u121 Z2117 121),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1208 u20 20),Z6468,(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R Z2426 u43 43),Z3545⟩,⟨⟨Z546,(R (R Z5581 u93 93) u117 117),Z546,Z546⟩,⟨Z1560,Z7036,Z1560,Z1560⟩,Z2651,Z3854⟩,⟨⟨Z765,Z5746,Z765,Z765⟩,(R Z1791 u43 43),(R Z2877 u117 117),(R (R Z4504 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5195,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6240,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u107 Z2217 107),Z3319⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z5448 u36 36) u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1232,(R (R Z6548 u28 28) u92 92),Z1232,Z1232⟩,(R u40 Z2459 40),Z3651⟩,⟨⟨Z585,Z5631,Z585,Z585⟩,⟨(R Z1601 u93 93),Z7331,(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2677,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5863 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1918 u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5247 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z6312 u28 28) u92 92),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2258,Z3375⟩,⟨⟨(R u65 Z422 65),Z5507,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6648,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u121 Z2535 121),Z3738⟩,⟨⟨Z625,(R (R Z5666 u36 36) u100 100),Z625,Z625⟩,⟨(R u1 Z1672 1),(R (R Z7593 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2809 126),Z4328⟩,⟨⟨Z899,Z6008,Z899,Z899⟩,(R Z1976 u104 104),(R u126 (R u121 Z2992 121) 126),(R Z4924 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4939 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z6032,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u40 (R u7 Z1987 7) 40),(R u57 Z3019 57)⟩,⟨⟨Z247,(R (R Z5253 u36 36) u100 100),Z247,Z247⟩,⟨(R u7 Z1135 7),Z6340,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2274 107),Z3385⟩,⟨⟨Z440,(R Z5518 u93 93),Z440,Z440⟩,⟨Z1379,Z6672,Z1379,Z1379⟩,(R Z2556 u117 117),Z3759⟩,⟨⟨Z653,(R (R Z5680 u36 36) u100 100),Z653,Z653⟩,⟨(R u65 Z1698 65),Z7631,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2818 126),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4976 u78 78) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z6108,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u40 Z2050 40),Z3071⟩,⟨⟨(R u7 Z316 7),(R Z5334 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z6416,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2377 126),Z3489⟩,⟨⟨Z514,(R Z5541 u93 93),Z514,Z514⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6920,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2623,Z3823⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,(R (R Z7768 u28 28) u92 92),Z1757,Z1757⟩,Z2856,(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5005 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z6184,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R (R Z2157 u46 46) u58 58),Z3231⟩,⟨⟨(R u71 Z333 71),(R Z5428 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,Z6492,Z1217,Z1217⟩,(R u107 Z2433 107),Z3570⟩,⟨⟨Z555,(R (R Z5590 u36 36) u100 100),Z555,Z555⟩,⟨Z1574,Z7185,Z1574,Z1574⟩,Z2659,Z3862⟩,⟨⟨Z779,(R Z5828 u117 117),Z779,Z779⟩,Z1871,(R (R Z2900 u54 54) u64 64),Z4524⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5222 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,Z6260,Z1079,Z1079⟩,(R u107 Z2230 107),Z3325⟩,⟨⟨(R u71 Z366 71),Z5459,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z6572,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2487,Z3691⟩,⟨⟨(R Z597 u92 92),Z5651,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u30 Z1608 30),(R (R Z7502 u28 28) u92 92),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u84 Z2699 84),(R Z4120 u78 78)⟩,⟨⟨(R u65 Z845 65),Z5960,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1923 u117 117),(R u121 Z2954 121),(R Z4825 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4953 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z6048,Z917,Z917⟩,(R u7 Z1995 7),(R u57 Z3031 57)⟩,⟨⟨Z269,(R (R Z5257 u36 36) u100 100),Z269,Z269⟩,⟨(R u7 Z1143 7),Z6356,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2294 u100 100),Z3422⟩,⟨⟨Z476,(R (R (R Z5524 u36 36) u93 93) u100 100),Z476,Z476⟩,⟨(R Z1389 u92 92),Z6708,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2596,Z3775⟩,⟨⟨Z663,(R (R Z5684 u36 36) u100 100),Z663,Z663⟩,⟨Z1706,Z7659,Z1706,Z1706⟩,Z2827,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4988 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1000 84),Z6124,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u40 (R Z2055 u36 36) 40),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z320 71),Z5351,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z6440,Z1182,Z1182⟩,(R u126 Z2388 126),Z3503⟩,⟨⟨Z522,(R Z5563 u93 93),Z522,Z522⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6976,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2632,Z3828⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1761 u100 100),Z2860,(R (R Z4488 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5035 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z6200,Z1038,Z1038⟩,Z2173,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),Z5438,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z6512,Z1222,Z1222⟩,(R u107 Z2438 107),Z3613⟩,⟨⟨Z573,(R (R (R Z5594 u36 36) u100 100) u117 117),Z573,Z573⟩,⟨Z1584,(R (R Z7251 u28 28) u92 92),Z1584,Z1584⟩,Z2663,Z3875⟩,⟨⟨Z801,(R Z5832 u117 117),Z801,Z801⟩,Z1888,(R Z2926 u128 128),Z4632⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5229 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1088,Z6284,Z1088,Z1088⟩,(R u107 Z2238 107),Z3335⟩,⟨⟨(R u1 Z392 1),Z5483,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z6592,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2504 u104 104) u128 128),Z3708⟩,⟨⟨Z606,(R (R Z5658 u36 36) u100 100),Z606,Z606⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z7568 u28 28) u92 92),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u84 Z2710 84),Z4224⟩,⟨⟨(R u65 Z856 65),Z5976,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u40 Z1937 40),(R u121 Z2958 121),(R (R Z4842 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4963 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z6064 u28 28) u92 92),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2018 71),(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z292,(R Z5299 u117 117),Z292,Z292⟩,⟨(R u7 Z1149 7),Z6376,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2318 u46 46) u61 61),Z3430⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1393,(R (R Z6738 u28 28) u92 92),Z1393,Z1393⟩,Z2608,Z3782⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z7712,Z1729,Z1729⟩,Z2833,(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4994 u36 36) u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z6140,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2102 57),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5360 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),(R (R Z6456 u28 28) u92 92),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2404,Z3521⟩,⟨⟨(R u107 Z535 107),(R (R Z5577 u93 93) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,(R (R Z6995 u28 28) u92 92),Z1553,Z1553⟩,Z2645,Z3835⟩,⟨⟨(R u71 Z751 71),(R (R Z5706 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1787 u36 36) u43 43),(R Z2874 u117 117),(R (R (R Z4498 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5051 u78 78) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z6224,Z1049,Z1049⟩,Z2185,(R Z3260 u128 128)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5444 u36 36) u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u84 Z1226 84),Z6532,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u107 Z2446 107),Z3645⟩,⟨⟨Z579,Z5601,Z579,Z579⟩,⟨Z1589,Z7320,Z1589,Z1589⟩,Z2667,(R (R Z3927 u36 36) u100 100)⟩,⟨⟨(R Z806 u78 78),Z5845,(R Z806 u78 78),(R Z806 u78 78)⟩,Z1897,(R u57 Z2939 57),Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5241,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z6300,Z1114,Z1114⟩,Z2242,Z3353⟩,⟨⟨(R u65 Z415 65),Z5502,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6628,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨Z620,(R (R Z5662 u36 36) u100 100),Z620,Z620⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7582,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R Z2740 u54 54) u61 61),(R Z4316 u93 93)⟩,⟨⟨(R u84 Z891 84),(R (R Z5992 u28 28) u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1973 u104 104),(R u121 Z2962 121),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4968 u78 78) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z6080,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2023 71),(R u121 Z3057 121)⟩,⟨⟨(R Z297 u78 78),(R Z5309 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1165 71),Z6400,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2344,Z3469⟩,⟨⟨(R Z492 u78 78),(R Z5534 u93 93),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1461,(R (R Z6840 u28 28) u92 92),Z1461,Z1461⟩,Z2613,Z3805⟩,⟨⟨(R u7 Z722 7),(R (R Z5693 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z7750 u28 28) u92 92),Z1744,Z1744⟩,Z2839,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4998 u36 36) u78 78) u100 100) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6168,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u121 Z2119 121),(R u126 Z3205 126)⟩,⟨⟨(R u71 Z329 71),(R Z5420 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z6472,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2427 u43 43),Z3547⟩,⟨⟨Z547,(R (R Z5583 u93 93) u117 117),Z547,Z547⟩,⟨Z1564,(R (R Z7043 u28 28) u92 92),Z1564,Z1564⟩,Z2652,Z3858⟩,⟨⟨Z770,(R Z5819 u117 117),Z770,Z770⟩,(R u107 Z1802 107),Z2878,(R (R Z4506 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5196 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6244,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u107 Z2220 107),Z3320⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z6556 u28 28) u92 92),Z1235,Z1235⟩,(R u40 Z2463 40),Z3663⟩,⟨⟨Z587,(R Z5643 u117 117),Z587,Z587⟩,⟨(R Z1602 u93 93),(R (R Z7333 u28 28) u92 92),(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2693,(R (R (R Z4074 u36 36) u78 78) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5865 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1919,(R u121 Z2950 121),(R (R (R Z4739 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5248 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),Z6316,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2261,Z3376⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z6652,Z1341,Z1341⟩,(R u121 Z2541 121),Z3752⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5667 u36 36) u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z7596 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2812 126),Z4340⟩,⟨⟨(R u84 Z901 84),Z6016,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1977,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4925 u36 36) u78 78) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27559 ok27559)
