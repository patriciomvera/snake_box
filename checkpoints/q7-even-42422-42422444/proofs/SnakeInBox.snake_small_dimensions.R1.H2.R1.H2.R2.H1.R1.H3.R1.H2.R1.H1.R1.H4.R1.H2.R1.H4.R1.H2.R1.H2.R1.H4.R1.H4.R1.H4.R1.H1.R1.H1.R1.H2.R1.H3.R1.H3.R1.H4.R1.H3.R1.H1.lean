import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s39993 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3441003) (lf 114359947362336) (lf 155659)) (node (lf 3691372583) (lf 1143997876692058136) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 1053968763756265536) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 5682263782215928414216) (lf 7584194667) (lf 7584194667))) (node (node (lf 918813498284261508) (lf 963853892201398296) (lf 999903583229689918) (lf 918813498284261508)) (node (lf 4362477615) (lf 1053942375476838454) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 1144050653250650184) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 111059801817096) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 128652189450304) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 8855491097756464660534) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 9150566962934502342742) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243140798) (lf 122055186694156) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846491) (lf 1144034160575987719) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 1117018059967332410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024035) (lf 101164197519368) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 999900282413105174) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7305793448880598712356) (lf 1597603)) (node (lf 162730271342600) (lf 8855355973274968883224) (lf 162730271342600) (lf 162730271342600)) (node (lf 1695823) (lf 1053954470104891464) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 6493974564656153624584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433735) (lf 100064886734902) (lf 7305793463174249873470) (lf 1433735)) (node (lf 3691405331) (lf 918834384642572342) (lf 3691405331) (lf 3691405331)) (node (lf 1531287650685304852) (lf 9150566957436944203852) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 991349) (lf 7010438364923710062604) (lf 991349) (lf 991349))) (node (node (lf 6715326495144419672198) (lf 123154362794056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 139646432968762) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 9372062999808240975958) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 6125039689778361270292) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 1080990363735162982) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 125351037042752) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604253569890156580) (lf 720660610626617370) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293515) (lf 6125039693076896153626) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7305793449980110340134) (lf 7231862348606289805445)) (node (lf 2885984269) (lf 8486484142194890063896) (lf 2885984269) (lf 2885984269)) (node (lf 16040714443) (lf 1035945568885194824) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 7305658325498614562824) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 4295442443) (lf 111063962566726) (lf 9731940489)) (node (lf 101167016476820) (lf 8043735279319965663286) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430134471) (lf 9150666036628746534988) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 6125039685380314759180) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462601) (lf 954875280248963148) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047604256) (lf 1080976068271767610) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862871) (lf 8855491117547673960538) (lf 140202833862871) (lf 140202833862871)) (node (lf 3490077) (lf 7010555462912068419604) (lf 3490077) (lf 3490077))) (node (node (lf 123705863954585) (lf 7527091320773662916632) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 981901273039798336) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 855780694075883568) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 8191210137324945391642) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79174032212100) (lf 131950455947275) (lf 108863060230186) (lf 79174032212100)) (node (lf 7449468971) (lf 8855473066865280729112) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 1117015860944044104) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722499121) (lf 891813890416492552) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 4832362507) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150809) (lf 9371954912317672259668) (lf 14430150809) (lf 14430150809)) (node (lf 1040507) (lf 7453250294686092181516) (lf 1040507) (lf 1040507))) (node (node (lf 50031738740763) (lf 1117009263874179083) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 1144031961552699450) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 9372026976508780085344) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 122055723565076) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 1026904284635545624) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 1026940568519524416) (lf 129206509478091) (lf 129206509478091)) (node (lf 59930564976683) (lf 1071971068376105040) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 96767761055776) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7305658340891777351716) (lf 1138821)) (node (lf 127005875298467) (lf 981868287690866712) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531386380) (lf 1080992560946430016) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194661) (lf 81372987424776) (lf 7584194661) (lf 7584194661))) (node (node (lf 647199) (lf 1008889888743620632) (lf 999906881764573252) (lf 647199)) (node (lf 7583834161) (lf 100060390490166) (lf 7583834161) (lf 7583834161)) (node (lf 14698586323) (lf 8634031101774372962380) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 136348770959424) (lf 1237015) (lf 1237015)) (node (lf 136351858475160) (lf 9372026953419035902006) (lf 136351858475160) (lf 136351858475160)) (node (lf 12765696388194831515674) (lf 9150593984532266614870) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 7305586274501646270484) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 1035951066443415563) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1144040757645852730) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 9127813128) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 104463671476246) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 114360215797796) (lf 4630683653)) (node (lf 7181131819) (lf 8486457120597125791768) (lf 7181131819) (lf 7181131819)) (node (lf 7449747535) (lf 963886874261880904) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 7305631303900850290696) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695919) (lf 954863185621057590) (lf 8191246185913173721150) (lf 1695919)) (node (lf 12282388643) (lf 1008906378532159542) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 9150593979034708475980) (lf 14295916693) (lf 14295916693)) (node (lf 8523817079) (lf 82472767504396) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551422750854) (lf 125353654517832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 119852807815226) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 8855446081551400173658) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 7231844334202947633172) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627843104918) (lf 1144040758250029158) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 136347495497792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369781444) (lf 792721503602212896) (lf 15369781444) (lf 15369781444)) (node (lf 3457357) (lf 7231844337501482516506) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 3539325) (lf 8191246172719034187814) (lf 319495)) (node (lf 1351106279309082636) (lf 8412724187497681911832) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 1712209) (lf 1144031961552699464) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 91268592222216) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715081) (lf 123154362794042) (lf 122059347443786) (lf 10805715081)) (node (lf 65424633159703) (lf 8855392018564662329398) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038103) (lf 8855401042256591503444) (lf 14967038103) (lf 14967038103)) (node (lf 17114783927) (lf 7231844329804901122060) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780629) (lf 1026932874555457612) (lf 10805780629) (lf 10805780629)) (node (lf 1441187619047604256) (lf 1008922871206674490) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099679) (lf 9372026973210245202010) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 891813891221798932) (lf 3227943) (lf 3227943))) (node (node (lf 123156108132504) (lf 8486322012608304431128) (lf 123156108132504) (lf 123156108132504)) (node (lf 1477224663142154308) (lf 1053958868151468096) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 135805726941351) (lf 11812167728) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 114359544709146) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 83566776221703) (lf 855785096081817648) (lf 106507)) (node (lf 11879702699) (lf 9150638986443679940632) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 1080989262411497544) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792527724592) (lf 12349145096) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013756563) (lf 116557561364544) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 8634085132875273601078) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950549) (lf 8634112170965712289876) (lf 16711950549) (lf 16711950549)) (node (lf 1007725) (lf 96766418878476) (lf 1007725) (lf 1007725))) (node (node (lf 981871590588432522) (lf 1008923973335646294) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 1053962166686400570) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 9150639028225121796196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 6051252714582900473878) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 1116976278525132824) (lf 15235113123) (lf 15235113123)) (node (lf 129206509461699) (lf 1117012562409111616) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176133265261609002) (lf 5682227753418909384712) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 909828290536620064) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 7010555471708161441828) (lf 1204359)) (node (lf 1035927981061849222) (lf 1053925882802536472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 1144046255204073536) (lf 114912724082829) (lf 114912724082829)) (node (lf 893029) (lf 82472499068936) (lf 893029) (lf 893029))) (node (node (lf 1187975) (lf 1035911484024225803) (lf 13289062470) (lf 1187975)) (node (lf 16107577518) (lf 981884780365217846) (lf 16107577518) (lf 16107577518)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 116553870278663) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 117653516058682) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 8634112172065223917654) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 6125012668180596998164) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1144037459715145824) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 1117024657037197370) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007331) (lf 765688910319009804) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 107762206408726) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 828759099599880230) (lf 11074084997)) (node (lf 129204361715875) (lf 8043744270026546003992) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 1035944469373550664) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 828752500516749320) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731789) (lf 1008906378532012043) (lf 122058542137406) (lf 2214731789)) (node (lf 12416606357) (lf 1080963973643829302) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 9150611993433217990732) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 828747003226963980) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768329) (lf 131948912115719) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551833759) (lf 128649974579258) (lf 140200551833759) (lf 140200551833759)) (node (lf 105784551419033653416149022) (lf 8634103167064992415834) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 6272631656766815633428) (lf 3326231) (lf 3326231))) (node (node (lf 4362346521) (lf 1117021359777448042) (lf 4362346521) (lf 4362346521)) (node (lf 118211393151171) (lf 981896874993221696) (lf 118211393151171) (lf 118211393151171)) (node (lf 15369535652) (lf 909815093511405600) (lf 15369535652) (lf 15369535652)) (node (lf 3342673) (lf 6494019610548032061466) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 3441023) (lf 130853024677926) (lf 1368199)) (node (lf 1351139264657915916) (lf 9150593950447406153752) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 62128917192781) (lf 1053962166686400584) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 828759097586614280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 128652189450298) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 8486466144289054965814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 8855419056655101018196) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957162926262) (lf 7010501415318493364236) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 101715631349897) (lf 963886877550231636) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033730115) (lf 1117009263874179130) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579551) (lf 8855464099248444571744) (lf 140202699579551) (lf 140202699579551)) (node (lf 3424553) (lf 104463537258516) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 9371765728147973521432) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 981902372551442496) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846502) (lf 936853183950094398) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 90170691190816) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155211) (lf 83571943931928) (lf 7674728336952530599984) (lf 1155211)) (node (lf 11745452199) (lf 100059853570102) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 1080990361923141704) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507124760752) (lf 8191210127429340741640) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5704425491) (lf 119856096297024) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322647) (lf 8486529194683838267446) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354475983060) (lf 9150639019429028773972) (lf 136354475983060) (lf 136354475983060)) (node (lf 14093884496544902529118) (lf 999900281742016524) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214813717) (lf 1117010364392734806) (lf 2214813717) (lf 2214813717)) (node (lf 55530505150531) (lf 1026943867054456890) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025113761) (lf 9150639029324633423974) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 6125057705276382412822) (lf 3473723) (lf 3473723))) (node (node (lf 303109) (lf 954846689523925016) (lf 303109) (lf 303109)) (node (lf 8634004080183119200394) (lf 1080987063388209216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 6493884492663606050824) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539301) (lf 8191210140623480274976) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 891813892295540772) (lf 1335435)) (node (lf 2617548809) (lf 7896125281440327368728) (lf 2617548809) (lf 2617548809)) (node (lf 936861435992506508) (lf 981896874993221704) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574827) (lf 7231817306008113594376) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302667) (lf 1116976279532273688) (lf 13960151120) (lf 1302667)) (node (lf 16107577488) (lf 1053942375476887606) (lf 16107577488) (lf 16107577488)) (node (lf 8043744303020015894674) (lf 8412697194487219961932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 100615985504407) (lf 117656804573256) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104749883086422042) (lf 126450682822714) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489179290) (lf 8855491115348650704982) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 1144039658134208523) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 116553870278720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 855760902866583564) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 114359276273686) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 891813892429758502) (lf 13221601413)) (node (lf 128654337392778) (lf 9150548914451132366872) (lf 128654337392778) (lf 128654337392778)) (node (lf 14966989007) (lf 1144030862041055304) (lf 14966989007) (lf 14966989007)) (node (lf 132507192058031) (lf 6494001586253917896712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 1053942377423388726) (lf 8191291225207982391364) (lf 5435957257)) (node (lf 1515685) (lf 8633995060882726027318) (lf 1515685) (lf 1515685)) (node (lf 12618104422856248672326) (lf 9150621000632472748108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798647) (lf 7674539165976971395084) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462613) (lf 136347495497739) (lf 101715094462613) (lf 101715094462613)) (node (lf 139650795946142) (lf 981896874993221690) (lf 139650795946142) (lf 139650795946142)) (node (lf 123710025195727) (lf 8634112174264247173210) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 7305658332095684329492) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 1144050654123114616) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 1080976068271767616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400242012121219142) (lf 792723702625468452) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 882806692369694746) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899151881) (lf 112159246352395) (lf 999900283755282474) (lf 4899151881)) (node (lf 4228259887) (lf 8855464059666025971736) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1026943867054456904) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 7674638242969750470664) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 136348770959418) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 8265123229802647207990) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 8486511196778003169364) (lf 135804653068439) (lf 135804653068439)) (node (lf 206716307161204) (lf 7010510422517748121612) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6789122479188201341064) (lf 1035944471588290644) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6644359235) (lf 1035945568885194810) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918371161129118) (lf 9150621011627589025888) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 108861583835156) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 954846689523875864) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 1080981565829988416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 13288562758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 828755800662294560) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155085) (lf 83572212432920) (lf 114361021104176) (lf 1155085)) (node (lf 16040452263) (lf 981884780365168694) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1117021358502264904) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 8191237149027105013768) (lf 958563) (lf 958563))) (node (node (lf 10268876947) (lf 126452897726528) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 8634112154473037873206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354475983000) (lf 8412697199984778100822) (lf 136354475983000) (lf 136354475983000)) (node (lf 140204310388927) (lf 107761535320076) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 156132798840852) (lf 1035947767908483083) (lf 156132798840852) (lf 156132798840852)) (node (lf 46734143692805) (lf 1117015860944044090) (lf 46734143692805) (lf 46734143692805)) (node (lf 6913040483) (lf 9372026982006338224234) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 828759098526138390) (lf 3375425) (lf 3375425))) (node (node (lf 125355399856260) (lf 1035911484024553496) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1053967664244621376) (lf 1679437) (lf 1679437)) (node (lf 130857656139946) (lf 7453115184498247565320) (lf 130857656139946) (lf 130857656139946)) (node (lf 3457383) (lf 107762877497376) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548883) (lf 3457387) (lf 122056528871456) (lf 548883)) (node (lf 6912663591) (lf 918817891968155672) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 1080990361923141696) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 5903624711100845686792) (lf 7315742821) (lf 7315742821))) (node (node (lf 112159850864778) (lf 963853888912556043) (lf 12752191550) (lf 112159850864778)) (node (lf 532529) (lf 1080963973643714614) (lf 532529) (lf 532529)) (node (lf 6107619411) (lf 8265096220299510841420) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 114358336749576) (lf 974931) (lf 974931))) (node (node (lf 14295441557) (lf 131948912050187) (lf 14295441557) (lf 14295441557)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844703002698) (lf 9371927891819419615318) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140203706269886) (lf 130851279847436) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846487) (lf 1144034161180262490) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 1144039658134208570) (lf 117111747289283) (lf 117111747289283)) (node (lf 106993846205060452603936802) (lf 101164197568520) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522881) (lf 12349259798) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 162730942447624) (lf 9150503878454858579992) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436465227) (lf 1080976068271767624) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 828750301493461000) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 100064618348598) (lf 7674728344649111994430) (lf 1695879)) (node (lf 1499315) (lf 954863182198407222) (lf 1499315) (lf 1499315)) (node (lf 12544308434414017740820) (lf 9371927886321861476428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958565) (lf 7231799293808627335180) (lf 958565) (lf 958565))) (node (node (lf 7895918115861830975622) (lf 123151745351691) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823350956087) (lf 112155286896698) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 8412724223781565628506) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 6272613642368306118676) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 1117019160485757030) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 126450682888256) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 891797396467007514) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 6272613645666841002010) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 3441021) (lf 7674728331454972461094) (lf 1105927)) (node (lf 7315218469) (lf 8634058094784834912280) (lf 7315218469) (lf 7315218469)) (node (lf 14966972615) (lf 1053959967663112264) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 7453232278088559411208) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 9328656442) (lf 114362497499206) (lf 10805715085)) (node (lf 1499191) (lf 8265096208204882935862) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 9372062994310682837068) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 6272613637970259607564) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893321) (lf 963882479503720524) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 1117004865827602490) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 9150639022727563657306) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522845) (lf 96766955749396) (lf 3522845) (lf 3522845))) (node (node (lf 123705863905425) (lf 8043600154838469885976) (lf 123705863905425) (lf 123705863905425)) (node (lf 40136939708425) (lf 1008922871206674496) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 936845487368699952) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 107762474844186) (lf 3424599) (lf 3424599)))) (node (node (node (lf 83572078723204) (lf 819738704125280280) (lf 114360618450986) (lf 83572078723204)) (node (lf 4228243495) (lf 9150620972045170425880) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 1144037459110920264) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662171728) (lf 909828288926007304) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403111059) (lf 9328721984) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 9371927874227233570870) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950551) (lf 8855464092651374805076) (lf 16711950551) (lf 16711950551)) (node (lf 1007723) (lf 93467883945996) (lf 1007723) (lf 1007723))) (node (node (lf 50031738707987) (lf 1117009265149542484) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 1008926169741606970) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 9372063005305799114848) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 130851816718356) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 1035911484024504344) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1035947767908483136) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801099) (lf 1071978764957499486) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539297) (lf 855785095008075808) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 91270471270436) (lf 1204357)) (node (lf 127005875364007) (lf 1008889885857742872) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124496039062568972) (lf 1117021358502264896) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194637) (lf 5903633718300100444168) (lf 7584194637) (lf 7584194637))) (node (node (lf 647215) (lf 1026904286984699928) (lf 13154844740) (lf 647215)) (node (lf 7583834161) (lf 918834384642506806) (lf 7583834161) (lf 7583834161)) (node (lf 14295916739) (lf 8855392030659290234956) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 139646432968715) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576115755) (lf 9372062982216054931510) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825607806998102042) (lf 8486529212276024311894) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227907) (lf 8191029990041315360788) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 1080987064931844192) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1080992560946430010) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 693631316683603980) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 7305793441184017317910) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 122056797306916) (lf 4630814725)) (node (lf 58827831894059) (lf 8855392002071987912728) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 981901273039798344) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 7674566185375712411656) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7600842271574581133446) (lf 963870384875814966) (lf 108864402407486) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1026920777310076982) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 8486529206778466173004) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 6051225687487578062860) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 126450682888203) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 123151745351738) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 9150593986731289870426) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 7305631310497920057364) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1144040757645852683) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 139646433034304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369781412) (lf 101165808132128) (lf 15369781412) (lf 15369781412)) (node (lf 3490125) (lf 7305631313796454940698) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 3359103) (lf 108862791794726) (lf 581639)) (node (lf 1351139265060618276) (lf 8486511163792654336024) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 53331750412361) (lf 1008926169741606984) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 8781397851398063046664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 123154631229498) (lf 122059750096976) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 9150539923744552026166) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577650887) (lf 9150548947436481200212) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 7305631306099873546252) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 1035940071326973963) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926222913568) (lf 1035944469373550650) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 9372063002007264231514) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 936849887495585812) (lf 3260711) (lf 3260711))) (node (node (lf 123156108132496) (lf 8633895965198249279512) (lf 123156108132496) (lf 123156108132496)) (node (lf 1477220814650114056) (lf 1080980466318344256) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407143297191) (lf 104465953628222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 6125057710773940551712) (lf 3440987) (lf 3440987)))) (node (node (node (lf 221195) (lf 83571943882776) (lf 909828291610361904) (lf 221195)) (node (lf 11879702695) (lf 9150666008041444212760) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1117018059967332424) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 7231979435594699227144) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 117656804573248) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 8855446061760190873654) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239449) (lf 8855473099850629562452) (lf 15101239449) (lf 15101239449)) (node (lf 208915397509228) (lf 855785093665898508) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 119857371897994) (lf 1035945571099918422) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235375299) (lf 1080983764853276730) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 9150666049822886068324) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359035) (lf 828750302432985110) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 1143997876692008984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 1144034160575987776) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176133265261412394) (lf 5903588682303826657288) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424613) (lf 999900283084193824) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 7305703376888051138596) (lf 1335431)) (node (lf 1035927981531652230) (lf 1080947480969412632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1144050653250650176) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 5903651732698609958920) (lf 893005) (lf 893005))) (node (node (lf 1302673) (lf 1053925884748972056) (lf 1071965575314260038) (lf 1302673)) (node (lf 131953275027600) (lf 1008906378532094006) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134419) (lf 8634040108973627719756) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 116557292929096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11585104751532957909034) (lf 119852807749690) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 8855473100950141190230) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 6272586620770541846548) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 1035953267681312868) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 1144046255204073530) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 792710508083281932) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 108861718052886) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 7305703377987562766374) (lf 13221568645)) (node (lf 95668988559498) (lf 8265105198911463276568) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 1053958868151468104) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 7305649318299359805448) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 1026920777309929483) (lf 8191246189211708604484) (lf 3288473613)) (node (lf 1466533) (lf 1116992771199664182) (lf 1466533) (lf 1466533)) (node (lf 47834326425623) (lf 9371972922318135263308) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 7010456379322219577356) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 131948912115723) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015575691422) (lf 131948912115770) (lf 105015575691422) (lf 105015575691422)) (node (lf 105785658228184424395685918) (lf 8855464095949909688410) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424537) (lf 6493992585651732906004) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 1117024658043895920) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044291) (lf 1026932871938015296) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 936836691275677728) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 828755800259641370) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 3506559) (lf 7010555475006696325162) (lf 1630343)) (node (lf 1351139265060569100) (lf 9371954879332323426328) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 62127843418129) (lf 1080983764853276744) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762365821102) (lf 7010555456314998652936) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14027202705) (lf 131950455947322) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503480342) (lf 8634040096878999814198) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976631447) (lf 9150566961834990714964) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 90169349013516) (lf 2039929) (lf 2039929))) (node (node (lf 10805780617) (lf 1008922873824018516) (lf 10805780617) (lf 10805780617)) (node (lf 6644342851) (lf 1144030862041055290) (lf 6644342851) (lf 6644342851)) (node (lf 9371954918371161194702) (lf 9150612004428334268512) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3457321) (lf 7453367392674450538516) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 83567179153432) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 1026938369496236096) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071983720075411622) (lf 12751642686) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 6494001599448057430048) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1269899) (lf 83567178874891) (lf 107763951239216) (lf 1269899)) (node (lf 12819226795) (lf 100060390441014) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 1117019159478976584) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507124760752) (lf 104462731952136) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5704458261) (lf 123154362794048) (lf 5704458261) (lf 5704458261)) (node (lf 135801968320663) (lf 8855464076158700388406) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159665344664) (lf 9150666041026793046100) (lf 123159665344664) (lf 123159665344664)) (node (lf 14093884496544902529086) (lf 12349177868) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813709) (lf 1117010363385823243) (lf 2214813709) (lf 2214813709)) (node (lf 46734412161093) (lf 1035951066443415610) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 9150666050922397696102) (lf 15101206689) (lf 15101206689)) (node (lf 3506491) (lf 6493992586751244533782) (lf 3506491) (lf 3506491))) (node (node (lf 827429) (lf 981868287690801176) (lf 827429) (lf 827429)) (node (lf 8634058124478226456714) (lf 1117015860944044096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 828739306377019400) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359079) (lf 104464342564896) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597579) (lf 3539313) (lf 12349374500) (lf 1597579)) (node (lf 3288653833) (lf 8265060162915189489688) (lf 3288653833) (lf 3288653833)) (node (lf 114362968260748) (lf 1008918473160097864) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856929871) (lf 84671522357256) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 1116976279800709144) (lf 14899675230) (lf 1433739)) (node (lf 1466419) (lf 1080963973643763766) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8486484170782192386124) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 81373255860236) (lf 1859763) (lf 1859763))) (node (node (lf 118209782161559) (lf 119855827861576) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 128649974513722) (lf 1564735) (lf 1564735)) (node (lf 120410617757850) (lf 9150639020528540401750) (lf 120410617757850) (lf 120410617757850)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 1053968763756265483) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964839556) (lf 117653516124224) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 59930162520133) (lf 909804098797781004) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490121) (lf 122055857782806) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 909828290939273254) (lf 11074183301)) (node (lf 3288686629) (lf 9371909843336049639448) (lf 3288686629) (lf 3288686629)) (node (lf 16040730831) (lf 981902372551442504) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735759) (lf 828753600028393480) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288604689) (lf 1053942377691824182) (lf 114362363281476) (lf 3288604689)) (node (lf 1515669) (lf 8855355989767643299894) (lf 1515669) (lf 1515669)) (node (lf 12618104422856248672278) (lf 8855491109851092566092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 8191048000041778364428) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 136348770959432) (lf 10268893333) (lf 10268893333)) (node (lf 1144019320927797406) (lf 1008918473160097850) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862875) (lf 8855473103149164445786) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 91269397528596) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293657) (lf 819738698957897752) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035945575395639430) (lf 1117004865827602496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400242012121219110) (lf 792724801734443046) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 891813891624452122) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 117656804573195) (lf 12349423658) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 9150611964845915668504) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 1035951066443415624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946257) (lf 96766150443016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 139646432919563) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8412697182392592056374) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 8634085149367948017748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25233924212) (lf 7453232280287582666764) (lf 25233924212) (lf 25233924212))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1053959967663112250) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918370892693662) (lf 9371981940512506298464) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391789) (lf 7674755343157132083220) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 963853888912834584) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1117010363385823296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 936859781019861066) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 93469226123296) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5167521805) (lf 918817895927611416) (lf 122057602613296) (lf 5167521805)) (node (lf 16040583343) (lf 1008906378532044854) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1144042956669141064) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 107761266884616) (lf 958547) (lf 958547))) (node (node (lf 117108257235091) (lf 126450682822667) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 8855473083357955145782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354475966616) (lf 8486484176279750525014) (lf 136354475966616) (lf 136354475966616)) (node (lf 140203773386943) (lf 8191246158425383026700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 156132798840844) (lf 1080983766396960858) (lf 156132798840844) (lf 156132798840844)) (node (lf 55531042086981) (lf 1144037459110920250) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 9372063010803357253738) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 96767089967126) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 1053925882802470936) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1080989262411497536) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 7674476113383164837896) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539303) (lf 8191246169420499304480) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 130852622024736) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 954846689523990552) (lf 56628003266595) (lf 56628003266595)) (node (lf 12249124497688531386436) (lf 1117019159478976576) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742797) (lf 828743704423596040) (lf 7315742797) (lf 7315742797))) (node (node (lf 112159649513604) (lf 981868290710913048) (lf 891820490707484740) (lf 112159649513604)) (node (lf 925745) (lf 1116992771199549494) (lf 925745) (lf 925745)) (node (lf 6107586627) (lf 8412670172889455689804) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 122054918258696) (lf 974899) (lf 974899))) (node (node (lf 14295408773) (lf 136347495432199) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297241) (lf 9371999931821271629878) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696389844703002650) (lf 8486511197877514797142) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1148553160883421374) (lf 5682272796012252938260) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228128799) (lf 1144034161448697946) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 1080990361923141690) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 855758703843328008) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3506547) (lf 7674737337554715590692) (lf 1409359877)) (node (lf 162730942431240) (lf 8265096191712208519192) (lf 162730942431240) (lf 162730942431240)) (node (lf 5436465223) (lf 1117004865827602504) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 7010483398720960593928) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 100059853537291) (lf 107764890763326) (lf 1433759)) (node (lf 1466531) (lf 963870381587365942) (lf 1466531) (lf 1466531)) (node (lf 1531287650685190164) (lf 8412724216084984234060) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 958549) (lf 7453160222693544607756) (lf 958549) (lf 958549))) (node (node (lf 7896026202252887867526) (lf 123154631229512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576148527) (lf 116553870278714) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 8486511200076538052698) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 828750302298767380) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 1117019159478976523) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 128649974579264) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382180388) (lf 936833392740794394) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391821) (lf 828750302701420570) (lf 3391821) (lf 3391821)))) (node (node (node (lf 73735) (lf 3473789) (lf 107763280150566) (lf 73735)) (node (lf 7315218445) (lf 9150566928849641881624) (lf 7315218445) (lf 7315218445)) (node (lf 16040714439) (lf 1080981565829988424) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485263) (lf 7674593206973476683784) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456909) (lf 9060286522) (lf 122059079008326) (lf 11879456909)) (node (lf 30239992635415) (lf 8412670160794827784246) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038151) (lf 8486466160781729382484) (lf 14967038151) (lf 14967038151)) (node (lf 17114783975) (lf 828750301761896460) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 1008918475777507404) (lf 12416393367) (lf 12416393367)) (node (lf 175926223028256) (lf 1144026463994478650) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862815) (lf 9371999951612480929882) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 855785094202769428) (lf 3178785) (lf 3178785))) (node (node (lf 88521290481808) (lf 8264961083723387158552) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535120453641) (lf 1026937269984591936) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 936845487771353136) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 108861986488346) (lf 3490135) (lf 3490135)))) (node (node (node (lf 83572548509830) (lf 819738698689216523) (lf 122057199960106) (lf 83572548509830)) (node (lf 7449468967) (lf 9371981900930087698456) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 1035953265466703944) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171696) (lf 936849886690279432) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013723795) (lf 112155286831115) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 8412724203990356328502) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255833) (lf 9150611997831264501844) (lf 15101255833) (lf 15101255833)) (node (lf 1007707) (lf 828759097855049740) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820755) (lf 981902375571374166) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 1026940568519524410) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818464) (lf 9150621013826612281444) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408183) (lf 5903651740395191353366) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 1053925882802421784) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 1053962166686400576) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 5460866824533992112136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309923) (lf 882806692772347936) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 93469494558756) (lf 1335429)) (node (lf 819750800901554310) (lf 1026904284635660312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531337228) (lf 1144042956669141056) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 925805) (lf 828744803935240200) (lf 925805) (lf 925805))) (node (node (lf 81605370723245044590002182) (lf 1026904284635267083) (lf 936857586492899398) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 954863182198341686) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 112159246352456) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576115739) (lf 4832362554) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 9150611998930776129622) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 82473304375316) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1117021358502264890) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 720652914045222924) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 7453367393773962166294) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 130852890460196) (lf 9463472261)) (node (lf 58827831861283) (lf 9150539907251877609496) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 1008922871206674504) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 8191075019440519381000) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187857) (lf 981884783653765174) (lf 8191291221909447508030) (lf 1187857)) (node (lf 1515699) (lf 1035927976699035702) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 8634103159368411021388) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 6125012663782550487052) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 126453166161992) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672815) (lf 125351037042746) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 9371954915616207143002) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 7674566191972782178324) (lf 3227927) (lf 3227927))) (node (node (lf 4362346527) (lf 1080992562489983082) (lf 4362346527) (lf 4362346527)) (node (lf 98531217821735768226848774) (lf 954875276826345536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909249589412) (lf 101165808181280) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539277) (lf 7674566195271317061658) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122439) (lf 3383707) (lf 114360350015526) (lf 1122439)) (node (lf 11068532859376584917004) (lf 8634085116382599184408) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 53331750395977) (lf 1026940568519524424) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 7231889363602151653384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940553) (lf 125351036928011) (lf 130855843250256) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 9371900852629469298742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430036119) (lf 8412697198885266473044) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 7674566187574735667212) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876937) (lf 1053954472319729740) (lf 10268876937) (lf 10268876937)) (node (lf 1597507) (lf 1053958868151468090) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 8486529217773582450784) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375401) (lf 12349243412) (lf 3375401) (lf 3375401))) (node (node (lf 1008894837821472912) (lf 8855256894083166552088) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1477224663142154248) (lf 1117009263874179136) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 135805189808295) (lf 1507445) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 6493992592248802672672) (lf 3473755) (lf 3473755)))) (node (node (node (lf 352267) (lf 83566776221707) (lf 12349472816) (lf 352267)) (node (lf 12819243183) (lf 9372026936926361485336) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670284) (lf 1144039658134208584) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175186128) (lf 7305766411889671651336) (lf 16175186128) (lf 16175186128))) (node (node (lf 7748434236364146507923) (lf 117653516058635) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711852185) (lf 9150621005030519259220) (lf 16711852185) (lf 16711852185)) (node (lf 2089087) (lf 882806691430170636) (lf 2089087) (lf 2089087))) (node (node (lf 119857170497674) (lf 1035945568885194763) (lf 119857170497674) (lf 119857170497674)) (node (lf 8338874188302428700867) (lf 1117012562409111610) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 9372063007504822370404) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 7305631311597431685142) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 83567716073496) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 1026943867054456896) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288167125515646877738) (lf 6124949611188743929864) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457381) (lf 12349341728) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 96768029491236) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1116976278525247512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 954875276826345544) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6125012661583527231496) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1080947482513244184) (lf 13557497930) (lf 1433745)) (node (lf 131953275027600) (lf 1026920777310011446) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698569923) (lf 9150548943038434689100) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 116553870278667) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 123151745286202) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489244874) (lf 9150621006130030886998) (lf 122060489244874) (lf 122060489244874)) (node (lf 3482023) (lf 828747003763834900) (lf 3482023) (lf 3482023))) (node (node (lf 10805829787) (lf 1035953265466703883) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 1144050653250650170) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442787) (lf 792710508485935116) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 7674755344256643710998) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 7453277330577507614758) (lf 10000375941)) (node (lf 1053937981793255562) (lf 8486466127796380549144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448523) (lf 1080980466318344264) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735783) (lf 7674584199774221926408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 108864805060676) (lf 2214731785)) (node (lf 1466517) (lf 1144014369366540342) (lf 1466517) (lf 1466517)) (node (lf 52232641372183) (lf 8634112166567665778764) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 7231817308207136849932) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261025489527668744) (lf 131950724382792) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 139650796011694) (lf 136347495497786) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658223678075989245982) (lf 9150612001129799385178) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490073) (lf 7010501419716539875348) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 1117024657037197323) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 1035940071326974016) (lf 127008023109831) (lf 127008023109831)) (node (lf 65428391780423) (lf 10738376736) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 96767358402586) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 96768432144426) (lf 40133852274697)) (node (lf 3288719403) (lf 8486529178191163850776) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 1117012562409111624) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 7231916385199915925512) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1543675923) (lf 131950724382778) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 9150548930943806783542) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 9371927890719907987540) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161204) (lf 6272640659568023879692) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416458905) (lf 1008922874092453972) (lf 12416458905) (lf 12416458905)) (node (lf 5033746499) (lf 981902372551442490) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 9371972933313251541088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522857) (lf 7674728321559367811092) (lf 3522857) (lf 3522857))) (node (node (lf 3422871587) (lf 83567716024344) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 1035945568885194816) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 936857581996605510) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1400971) (lf 83572212367384) (lf 8191246178216592326704) (lf 1400971)) (node (lf 16040452267) (lf 954863182198292534) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 1144040757645852744) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16174940336) (lf 7453367386077380771848) (lf 16174940336) (lf 16174940336))) (node (node (lf 5704425477) (lf 123151745286155) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867253227672) (lf 9372026969911710318676) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14093884496544902398014) (lf 7231979437793722482700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812111373) (lf 1144031962157006934) (lf 1812111373) (lf 1812111373)) (node (lf 55530505183301) (lf 1053965465221333050) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 9372063008604333998182) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522875) (lf 90170020102166) (lf 3522875) (lf 3522875))) (node (node (lf 15369281699) (lf 1008889885857677336) (lf 15369281699) (lf 15369281699)) (node (lf 8634058123378647646346) (lf 1144037459110920256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 7231754255613330292744) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408231) (lf 7305793446681575456800) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 7231979450987862016036) (lf 1335443)) (node (lf 3288637449) (lf 8412634115505134338072) (lf 3288637449) (lf 3288637449)) (node (lf 112713499443340) (lf 1026932871938015304) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574823) (lf 6051252706886319079432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695883) (lf 1143997877296545816) (lf 1071978769453793374) (lf 1695883)) (node (lf 3959873587) (lf 1116992771199598646) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 8634058123372137234508) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 5682272791614206427148) (lf 1728691) (lf 1728691))) (node (node (lf 118209782145171) (lf 119856096297032) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 131948912050234) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 9150666042126304673878) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 7674539170375017906196) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 1080990363466727526) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 119852807815232) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426180) (lf 999876090942701580) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195211) (lf 130851950936086) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 12349390886) (lf 13221666949)) (node (lf 3288686605) (lf 8265123213309972791320) (lf 3288686605) (lf 3288686605)) (node (lf 13893198023) (lf 1008923970718318664) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735727) (lf 7010510420318724866056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436088337) (lf 1080963973643681803) (lf 122058944790596) (lf 5436088337)) (node (lf 12416491669) (lf 9150503894947532996662) (lf 12416491669) (lf 12416491669)) (node (lf 12618104419007622332438) (lf 9150639015030982262860) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114800375) (lf 84671790792716) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715631349911) (lf 139647037456456) (lf 101715631349911) (lf 101715631349911)) (node (lf 1144019320927797406) (lf 1026932871938015290) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195679) (lf 9150621008329054142554) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 6494019607249497178132) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293649) (lf 819738699360550936) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035945575865442438) (lf 1144026463994478656) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400238163494748198) (lf 101166881873968) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539285) (lf 999900282681540634) (lf 3539285) (lf 3539285)))) (node (node (node (lf 684626317392527492) (lf 123154362793995) (lf 7231979454286396899370) (lf 684626317392527492)) (node (lf 3154468903) (lf 9371972893730832941080) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 1053965465221333064) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856946225) (lf 855785093397463048) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 139647305891898) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8634058111277509328950) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 8855446078252865290324) (lf 15101255893) (lf 15101255893)) (node (lf 16712130745) (lf 91268860657676) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959676955) (lf 1080980467862077524) (lf 3959676955) (lf 3959676955)) (node (lf 13624713411) (lf 1080981565829988410) (lf 13624713411) (lf 13624713411)) (node (lf 9371950412022486253726) (lf 9150639026026098540640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457325) (lf 111060607123476) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 981868287690752024) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1144031961552699456) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084363) (lf 999913474338046032) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 828759099197227040) (lf 3440993) (lf 3440993)))) (node (node (node (lf 630797) (lf 954846692946640920) (lf 130853695766576) (lf 630797)) (node (lf 1450033) (lf 1026920777309962294) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1117024657037197384) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 108860778528776) (lf 958515) (lf 958515))) (node (node (lf 14295408787) (lf 128649974513671) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 9150620988537844842550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 8634058128869695373398) (lf 1794139) (lf 1794139)) (node (lf 140204243271902) (lf 108861046964236) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 156132396138508) (lf 1117012562409111563) (lf 156132396138508) (lf 156132396138508)) (node (lf 55530505150469) (lf 1053967664244621370) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181492323) (lf 9372063014101892137072) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 855785094336987158) (lf 3440961) (lf 3440961))) (node (node (lf 3691307043) (lf 1080947480969347096) (lf 3691307043) (lf 3691307043)) (node (lf 44535388921869) (lf 1117018059967332416) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 8190984947447971807240) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359083) (lf 108862389141536) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 1106053) (lf 3162479) (lf 828753601907441700) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 963853888912949272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12248998395249496195084) (lf 1144040757645852736) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893035) (lf 8191020976244990836744) (lf 893035) (lf 893035))) (node (node (lf 647185) (lf 1008889888475185176) (lf 936856486981271620) (lf 647185)) (node (lf 4362477585) (lf 1144014369366425654) (lf 4362477585) (lf 4362477585)) (node (lf 14430150867) (lf 8486457149184428113996) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 130851011411976) (lf 1007715) (lf 1007715))) (node (node (lf 954846693886673028) (lf 136347495432203) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844702937114) (lf 8855446079352376918102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 828744804740546580) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 1035951068658057312) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 1117019159478976570) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 9127763976) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 8191210135125922136086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3539315) (lf 108862657576996) (lf 4630585349)) (node (lf 1400875) (lf 8412670144302153367576) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1144026463994478664) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 7231844327605877866504) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 100064618414134) (lf 7674737351848366751806) (lf 1695903)) (node (lf 1466515) (lf 981884780365283382) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 8634085144969901506636) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 7674521151578461880332) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 125353386082376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638576148511) (lf 117653516124218) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034719) (lf 8634085152666482901082) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326223) (lf 7010483405318030360596) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 1117019160754192486) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 131948912115776) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 792721503199559712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440973) (lf 7010483408616565243930) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 3506557) (lf 7674737338654227218470) (lf 188423)) (node (lf 3288637453) (lf 9371927857734559154200) (lf 3288637453) (lf 3288637453)) (node (lf 16040845519) (lf 1117010363385823304) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 8191102041038283653128) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940557) (lf 9328721978) (lf 130855172161606) (lf 14026940557)) (node (lf 34638307581975) (lf 8634031089679745056822) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716439) (lf 8634040113371674230868) (lf 16577716439) (lf 16577716439)) (node (lf 17114783959) (lf 7010483400919983849484) (lf 17114783959) (lf 17114783959))) (node (node (lf 88520954912905) (lf 1026932874287022156) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047604256) (lf 981901273039798330) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612375) (lf 9150666044325327929434) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244321) (lf 882806691967041556) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821472912) (lf 8412535036313332006936) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 1035944469373550656) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 11812118576) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 111061009776666) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 819738704393715736) (lf 130853293113386) (lf 1138699)) (node (lf 7449600047) (lf 8855491081263790243864) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1053967664244621384) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 999900281473581064) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 116553870213131) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 8486511180285328752694) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711868569) (lf 9371972926716181774420) (lf 16711868569) (lf 16711868569)) (node (lf 1007675) (lf 7010555458514021908492) (lf 1007675) (lf 1007675))) (node (node (lf 86871821664394) (lf 981902375839809622) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235342531) (lf 1035947767908483130) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 8855491123045232099428) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 84672461881366) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 1080947480969297944) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 1080983764853276736) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261609034) (lf 5534653800828964536328) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375461) (lf 891813892027105312) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 828759099465662500) (lf 1597573)) (node (lf 1035923583015338118) (lf 1035911484024619032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1117024657037197376) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 8191029983444245594120) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 1035911486239457304) (lf 999907981276201030) (lf 1187979)) (node (lf 11879694480) (lf 963870381587300406) (lf 11879694480) (lf 11879694480)) (node (lf 14698602707) (lf 8412679180088710447180) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 828743704692031500) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 112159514787912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 116553870213178) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 9371972927815693402198) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 6051225691885624573972) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 1117015860944044043) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1144042956669141050) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 720652914447876108) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 93469628776486) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 9371900836136794882072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 1026937269984591944) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 87970057289736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 114361960628286) (lf 1140957193)) (node (lf 12416606373) (lf 1053942375476953142) (lf 12416606373) (lf 12416606373)) (node (lf 117112082825364) (lf 8855464088253328293964) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147447) (lf 6272586616372495335436) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 128652189450312) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 126450682888250) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 8486529214475047567450) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 87970862596116) (lf 3277079) (lf 3277079))) (node (node (lf 6509830175) (lf 1080992562758418538) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821735768159698950) (lf 963882476215304256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909249589412) (lf 855771897982861344) (lf 125909249589412) (lf 125909249589412)) (node (lf 3178833) (lf 87971265249306) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 3408255) (lf 122056931524646) (lf 1237127)) (node (lf 1351139265060618252) (lf 8855446045267516456984) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62127843418185) (lf 1035947767908483144) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 93467615510536) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879587985) (lf 126450682773515) (lf 130856782774366) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 8412679167994082541622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650839) (lf 8486484175180238897236) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 87970325725196) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1117004867103031372) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1080980466318344250) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 8634103170363527299168) (lf 140202699579599) (lf 140202699579599)) (node (lf 3408169) (lf 8191210134026410508308) (lf 3408169) (lf 3408169))) (node (node (lf 123156108083344) (lf 9150404799263056248856) (lf 123156108083344) (lf 123156108083344)) (node (lf 1477224663142137864) (lf 1144030862041055296) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1108016365720846534) (lf 1507451) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 7010501426313609642016) (lf 3490139) (lf 3490139)))) (node (node (node (lf 614411) (lf 83572212318232) (lf 104465416306736) (lf 614411)) (node (lf 16040468655) (lf 9372062965723380514840) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1053968763756265544) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16175186096) (lf 7674701293364533772296) (lf 16175186096) (lf 16175186096))) (node (node (lf 1220629) (lf 119852807749643) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 9371954895824997842998) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950489) (lf 8855491114249139077204) (lf 16711950489) (lf 16711950489)) (node (lf 69826438225983) (lf 891813890684928012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590588432522) (lf 1080981567373705302) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 1144034160575987770) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 8855491124144743727206) (lf 15101321377) (lf 15101321377)) (node (lf 3440955) (lf 87970996813846) (lf 3440955) (lf 3440955))) (node (node (lf 6778298403) (lf 918817891968090136) (lf 6778298403) (lf 6778298403)) (node (lf 8043708269824413548682) (lf 1053965465221333056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 6272523563778688778248) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506533) (lf 7674701306558673305632) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 855785095276511268) (lf 1204363)) (node (lf 3288653861) (lf 1143997876692123672) (lf 3288653861) (lf 3288653861)) (node (lf 114362968260804) (lf 963882476215304264) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929895) (lf 828747002958528520) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1080947480969019403) (lf 999913478834339920) (lf 1695889)) (node (lf 131953275027600) (lf 1035927976698970166) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698569875) (lf 8265123241897275113548) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 116557561364552) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751532957843482) (lf 125351036977210) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060489244826) (lf 9371981935014948159574) (lf 122060489244826) (lf 122060489244826)) (node (lf 3514795) (lf 7010456383720266088468) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 1117018059967332363) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 112155286896704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8634112179769926238370) (lf 101164465954828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424585) (lf 111060741341206) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 96768163708966) (lf 11074117765)) (node (lf 128654538793098) (lf 8634040080386325397528) (lf 128654538793098) (lf 128654538793098)) (node (lf 14027448519) (lf 1117009263874179144) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058063) (lf 90169080578056) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473609) (lf 1035927976698888203) (lf 111063828348996) (lf 3288473609)) (node (lf 12013838485) (lf 8265060179407863906358) (lf 12013838485) (lf 12013838485)) (node (lf 65426780905495) (lf 8855473095452583051340) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 7305604284502109274124) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929301) (lf 136347495497735) (lf 88520954929301) (lf 88520954929301)) (node (lf 139650796011678) (lf 139646433034298) (lf 139650796011678) (lf 139650796011678)) (node (lf 123710025195735) (lf 9371972930014716657754) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522841) (lf 90169885884436) (lf 3522841) (lf 3522841))) (node (node (lf 6509830161) (lf 1144050653250650123) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 1053954470104891456) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 10738425888) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 855785094605422618) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899086345) (lf 83571943604235) (lf 909828291207708714) (lf 4899086345)) (node (lf 3288719399) (lf 8634103130781108699160) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1144034160575987784) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372022478413690945710) (lf 7305703361494888349704) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1812127763) (lf 136347495383051) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 9371909859828724056118) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 8412724220483030745172) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161204) (lf 6494001588452941152268) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416393353) (lf 1026937272333533268) (lf 12416393353) (lf 12416393353)) (node (lf 5570617411) (lf 1008923970718318650) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161194654) (lf 8855473106447699329120) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195179) (lf 107762072190996) (lf 3195179) (lf 3195179))) (node (node (lf 6644097059) (lf 918817891968040984) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 1053959967663112256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720617126) (lf 13288513606) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342687) (lf 91270202834976) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1663115) (lf 83571943997464) (lf 108863462883376) (lf 1663115)) (node (lf 12819226791) (lf 963870381587251254) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898653840) (lf 1080992560946430024) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974965) (lf 7674728314962298044424) (lf 974965) (lf 974965))) (node (node (lf 10182981044251920580612) (lf 125351036977163) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 9371972910223507357750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136353804877976) (lf 9372062998708729348180) (lf 136353804877976) (lf 136353804877976)) (node (lf 140204310388959) (lf 104463000387596) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214764557) (lf 1008926172627337306) (lf 2214764557) (lf 2214764557)) (node (lf 55531042054213) (lf 1080987063388209210) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 9150666053121420951658) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 91269531746326) (lf 3350935) (lf 3350935))) (node (node (lf 15369281669) (lf 1026904284635594776) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 1035953265466703936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857656139978) (lf 7305541231908302716936) (lf 130857656139978) (lf 130857656139978)) (node (lf 3424615) (lf 8191237162221244547104) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 104464611000356) (lf 1597587)) (node (lf 162730942447652) (lf 8486421091800106762264) (lf 162730942447652) (lf 162730942447652)) (node (lf 114362968211596) (lf 1035940071326974024) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574799) (lf 6125039683181291503624) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302663) (lf 1143997876691730443) (lf 15973417070) (lf 1302663)) (node (lf 3691405347) (lf 1144014369366474806) (lf 3691405347) (lf 3691405347)) (node (lf 1531287650685304900) (lf 8855419052257054507084) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 135255098540210) (lf 5903633720499123699724) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 118209782210711) (lf 123151745351687) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244527) (lf 136347495432250) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 9372026971011221946454) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 6051252713483388846100) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1080990361923141643) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 123151745351744) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604257418382426148) (lf 936831193717538838) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244363) (lf 6051252716781923729434) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 104464745218086) (lf 13221798021)) (node (lf 7315267627) (lf 8412697165899917639704) (lf 7315267627) (lf 7315267627)) (node (lf 14966972619) (lf 1026938369496236104) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485287) (lf 7231871349203642138632) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436219409) (lf 1116992772475125814) (lf 130855037943876) (lf 5436219409)) (node (lf 1351829) (lf 9371864823832450269238) (lf 1351829) (lf 1351829)) (node (lf 14967038163) (lf 9371999943915899535436) (lf 14967038163) (lf 14967038163)) (node (lf 16712130791) (lf 6051252709085342334988) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780631) (lf 139647305891912) (lf 10805780631) (lf 10805780631)) (node (lf 35738356162593) (lf 1053954470104891450) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162959) (lf 9371981937213971415130) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473693) (lf 93468420816916) (lf 3473693) (lf 3473693))) (node (node (lf 87046201075363972919787536) (lf 819738699897421848) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486466157489704943750) (lf 963886874261880896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012120989734) (lf 101166881923120) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359063) (lf 12349292570) (lf 3359063) (lf 3359063)))) (node (node (node (lf 684626317392527492) (lf 126452897726475) (lf 107763548586026) (lf 684626317392527492)) (node (lf 4228243499) (lf 8634112137980363456536) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1080987063388209224) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 882806691161735176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 9060286528) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 8855419040162426601526) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711868629) (lf 9150593983432754987092) (lf 16711868629) (lf 16711868629)) (node (lf 16712122552) (lf 828755799320117260) (lf 16712122552) (lf 16712122552))) (node (node (lf 6107389979) (lf 1080980468130512980) (lf 6107389979) (lf 6107389979)) (node (lf 14161584323) (lf 1117010363385823290) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 114359142055956) (lf 3506477) (lf 3506477))) (node (node (lf 15235063971) (lf 1008889885857628184) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1008926169741606976) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030211084331) (lf 13959651408) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 7010555469509138186272) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79174300680324) (lf 954846693215076376) (lf 891817192172601406) (lf 79174300680324)) (node (lf 4362477615) (lf 1035927976698921014) (lf 4362477615) (lf 4362477615)) (node (lf 5704933443) (lf 1144046255204073544) (lf 5704933443) (lf 5704933443)) (node (lf 1007735) (lf 7674755336560062316552) (lf 1007735) (lf 1007735))) (node (node (lf 10268876933) (lf 128649974513675) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 9371981917422762115126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 8855419057754612645974) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204243271870) (lf 111060070252556) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 156132798791692) (lf 1117012563684425818) (lf 156132798791692) (lf 156132798791692)) (node (lf 97926090784102505085681668) (lf 1080989262411497530) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 720650715021967368) (lf 6913024067) (lf 6913024067)) (node (lf 3473729) (lf 882806692101259286) (lf 3473729) (lf 3473729))) (node (node (lf 6912532515) (lf 1116976278525181976) (lf 6912532515) (lf 6912532515)) (node (lf 59928551710789) (lf 1144039658134208576) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071985919098699946) (lf 76974940848136) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391851) (lf 111061412429856) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p39993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc1fa421580a20852108c0510421083e028820e84270144109423380ea08ca11ac075046908de03a8236a1ff01d487f423980ea08e21dcc053077104860278120824f013c0934129809e04a2032c04d00c902060388080810701c40414125809e0492091c04f024505a6039816882cf01cc0b3416d80e605b21ddc05307750ef602983bc876f014c1db512d86c644b2030c03100c1073e01981cea1bf014486f4137832e013c09b91a6a453164c011475d902e1d7203fc07100fd018e026814b00c5489e095913aa44b00dc911c071018601fa910c57303910efe02983bea43f15642ad921d891e146a90dc62f0e051e8e3bb87a2a4330354096810ea42f045c076475783b207e2117c757045d440603a9100a22700cc8894725963a30441948a9a811b1c94046521581a610e40555213903648463c287830695483e3c6879d90761e72906c07504d202aa1f9c07707e5482e06781c6a36b02348da811087ef01dc1fb520980a209ac0555205831601ac902520788721572902c0d7058e471a22dc7af08b51c9e393808ca4070af417c5201895a04ec27d471f8e3e023240fc841103e1a428ffc30105f147f61908a78a357001404691ab0e1147ee1378656a3f3013c0d284c902451e2e414878a8e431c8404651f784de19b28fac7b1069546c60ec91b0a3e7120c2908504a33701448cd51f1833e47be1368338a3db477410f91eb8ea620ca8eec6a123b947a6141834aa3cf0c841a151e5909e1db6420876ca3c7031414751bf80e203148df47b1905e1df2388c7110f611b5e36b91e18dd620b4420883e8ea7205c3a9405d8126027c02e46d98d4211f436c47178e2e1eea8cdc26b2335477e23b8564a3bb1aa436b51db909e1f2642087c8a3b318542e8518d85160d0a3b5c76b109a4632417c831105d475e3e287e110a51ed642087b4a3ab0d0c38dc71b0ed5474e23286728deb1acc29486f4a3a3067c19e51cf853a0ca418a484b909a212c8c251cd887602aa533c0c114cd472e02781a305ba04820a8c151019207123abc08d23561d5a8e4c03122751d264148748a38f011c04691b502294716426876a80bf00bc02f51038d221bac881881ca3871bd48e0c6eb2206212a8d2c691234a1f9a8dfc03700fd299e038802d00fd1c4604687110e4d1c8e391808c8f1f20a43c74a6194c229b43118a66a37b035c8d951bb8062446a02ec02f00b946e603b8435015546de8da808ca36746cc046472d90521cb28dac72d10521c8a8d9c725226a043a8cfc071233d46c613b805105b608328d7c189021d46b6026805ca35720ec390416b80e605aa8d4c093051d469e06d81208e5f1cbc404874a8e5320ec39451a5909a20728d0c075234144ae03b912aa347213c3ffc8410ffd4686139823682df01cc071816ea33f00d403f519d8126025419e519b83b208328ccc3030dbd465e028827703b2083a40ac6650e2b1c5440a51958d521bcc877d0ef0da944560199114a1e301cc0b743378d5243c219ac337014a0cd28c9c0a706711da631a86fe8e331c643b4519183c6079434f46d989421eec36c87178e2e20d28c7c1b30ac946363bc8344a317046c17d51898d561b528c3c15f02f146163549170a2c345843b54713905e1c4c3be8342a3071adc1d284b8a303069c19c80a90ab545fe3ef871722fb1e041a2517b83ba008a38dc71b0ef145e635a86f4a2ef0d1416791758ef21d8e4268762a2e7158c3da88410fb545c637086f4a2df1124336516d821a0b3a410c8210d2145ae39e87b790621eda3e3c7c7109a1ce28b4c6bd0dfd1cd638b8734a2cf1f3c3f08772a2cb1ecc8b1c84d0f8d4586426882aa2bf033c147515d8e261d9c167515b8a0a1a443e588311041456625c91578f661efe42687bea2ab1a7c8a9c01d003e165a8a8c1e904ea08d28a7c273046545361c48416a2970f9c20b51498dc21bc4331884b109a203a8a3c6d5228b158c23bc82f10621f72236c46d012e11da8a1c6b506460b328a0c6a508f6127a89fc00b003e0e4a89ec1db046544ee0268062a22f0d8c88b5139812e029c0e3414780a60ee436583b680bf0134064814700bd44de3c8913590121cba899c09d0146008a898c6a30b4a44be37587eb1062210a0eec1dd03be1a7a896c053087a0eda895c43f07ed44a635e86c10aa5449e336867504de449622380aaa247038424c5121833615520e7c0c9009a054c02f41c9839e024c0e4511f887211d288ec0a50395018602680cb00c1446e0268060a233033c14b511780ee10f41f7511180ee0d74888455780a60d6c1dc45538aae029c2a95115809a03340305113809a033402f5111881e10d41f7510f886e0eda886c6eb068620fc420877aa21707dc0fa8022a2131b941ea8605220f140c882c6eb0f8e440e426883ca20309d411b50ff83c208ca87ec6e50c0a0f542f550fb8d421b5c2cf90f9905a1fa642087e8a1ef092c87ac6eb0eba205c42250f38dca0f5428450f18dae1bcc877c82b21db213442550eb8d421ab436c416981d605a2874c6990d2a17542e7827904191b6e35086daa1cf1a8435786d8a1cb122c2468022a1c718341448668a1c31b9c14e831d0625437e0f082710429437637285210906140a86dc44d21a143663058404a1af0a24306824aa1ab080c10f46d58d421b52869c44f08aa32a2868c3a50791) (q (ReplayFast.packedGroup 6 0x6ac0bd47ad8f5a1d8412845eba5c2262429d899f0c1a4c1428a85eb0dfa1a9c35e89a525b24b522f5d2e1131214ec982851507ce266c1ef899f0c1a01bc03686150ca217ac13d88050e021dd435e92d513494c1697089890a761a5438086fd04f64c141f383df0ca14c1697089890a764c0e97f8518a6030dbc20b52ff8d2a1c0497dc19f254d4be697089890a76267c244851525f21a9c35e89a50daa20b43b687a525f6252c1f392d50c02266a97dc60b25f54b5635083e713361b8c96a92fd8ffa209296ac06f00da17b434692d5119d4bee03780690812113c49552f9a5c2262429d84890a2e145438086fd033e09ec22086510bde4adc34f52efa5c22624035806f259a14244ad848309ba25b2970d2ef25c24bde3088994a5c34b8446752f5a38a1ce2970d2ef25c201ac037806d0c26181c306894b1336267c2c3862f0bee1bf437f851f06360f9c18b89790ee61f3c28352ef91f64bbc46752f38dd619fc36a52f18b0e16aa977c06b00da4bbc33e83190ee61d0497152ef8dce1bac3a192e2a5db1ea43e652e580de01a497252eb83e60942974c82f10014b9e96b873ca5cb114420452e380d601a496f52e18d7a269436488b700da23ec873882d0eda438446752df837205ea96ed1a725b74b5c3e552d98ede4b5e41786d4a5ab01ac0368318a5a710e423580aaa5a301bc03686150c5e17ac4cd52cf88821942966c47d0a11474613991d0a5971b1c38252c980e2030c05552c786b60eda3f2c5bb0ff21f92962c3f307ee0d7420f522f81a248ba961c58d0bed00b60168080a58309bc335843b0ca14afe00890f0a57b06740718166a577143c0b452b98b1a194a95bc0e902cd4ad606592b38066446a958c18f058e043a957c48f0a6e1452956c4c902514aae06e92a9832a059a953c16702d603ac28a52a581960192951c0d3052d4a863358474a4531654914529f84de4a5a2e3c5c10b8e1a7a94ec5970d3d4a6e06781c4a53302940e252978cd60a5a94ac6c90df94a4e06781c5014a0a3a12fc36706ca1a7a117c06d04be0c3c1175291a1b20e4a947c43707714a3640187cb0a054a2e13791e2a51318ec37e528788fa140a942c0a523514a0e062919ea503013c0d180aaa4ff1b1c2a08700a4fb45d41a1527b8c8a1bf20a5c0cb029549e6003807ea4ef161c2d4523d834609b491e52758c5e17ea0a5c02f029549ce137828ea4e309b48af526f84c21c8a936c0a908dd49ae0d38332a42b09b40d39214a24b069c89252698caa194c933c58d0bf9499631880aaa4c709b41475261a1b20e5a178c2f105d21a7a892c27b2249497e2c385fca4bb16342ea525b88860eda031c02f00c54966017913aa44f00bc913525782ae44ea92ac2af0d3d494e0889251a26a1c32927c43708dd49368e28826a49700dc41c524986b613141db524786b60e4a922c0210729490e0ee81f888b71c7c22d52418eea1a4291fc27b0ca9052e0a591aca47b0b741995231a4620cca91dc6fb066948e618891028aaf11142ab5237806246b291ac6fb067148ce19a83330d8e48c613d86fca45f15c40e5522d8d8e1bf2915c7830dd5486630487e0a40b44bc2d1481d8f8a20728e7d1630a05470e06384150101465637591798f060d1286cc36106be1a7a426c6c71093150437e4847805e46b2422c83f10871f7c2b148418256472241ec0d108dd0bf617e812290771eac41f4839818e01fa17ec6cf05ed0bd617a869705f920c606181c490531b848e1482184c6481219bc6e1066d205e0c19218901b1b9c8e7480b8dc2465202dc6e122f10116022805a8bd71b8c2f545ed8dc617b22f4c6e30bd1179e37185e68a171b9428545078dca141a281c6e50a05168635185a08b471a8c2d143ab80960eaa1ecc06f07b10ea602583a8875f012c1d743ad80960eb2103c049040d045602381148223011c0884113808e044a087c047021d0f5e03783d6900f114486c44a58d4a1292251c6a50945128635284a087b701bc1ed46f18dc21bc2189c6e70625142637285088a0b1b9428243198dce0c6218bc6e7062d0c563738314893f1a9424f46f38dc21bca2d2c6a30b491676351859c8b3f1a8c2cf4803906220823fbc8310fed1f0e41887c28f2f20c43cb476790621d9a3a8c8310ea11cce41887328fd720c43f547e1908220f23d2c8410f491d6e420875a8e77210439d470b90521c2a38fc8390e3d1c1e41c87068f0b20e440347838f0a1e0a3bac7850ee91d863c287608eab1e143aa47438f0a1d0a39bc7850e6d1f7e3f087de8f9f1f843e747c58fc21f123ddc7e10f751eae3f087aa8f371f843cd47418fc21d023fec81710051fe640b87f88f53205c3d44799902e1e623f6c8170fd91c3e426870e8fe721343fe47d7909a1fca3bbc77710191f563bb87d68b071f542c148098faa202a3e9c8090fa51c2641d87088f1320ec3c446eb90921baa41fc8470dd520f641f86ea904f20f43754825908a1baa411c8430dd51a464138690903b209434847e590461a42387c81d0d21160e3f28582800b1c3c002470d8e1a0012385c70b00091c2638480048e0f1c1c00251af81ae011c8d751f3818200b48d651a78dca47ca37ac6e10de905460cc8150a2a301d48a8514f80ea453a89ec0752279443e029910e87df01dc1f7408580e20212106c05104190fc603b83f087eb) (ReplayFast.packedGroup 6 0x5c04c81210252026c199938b1186228404c80170252026c199808f00e201cc09b81cb24fe23741918fb71dd605d47a2538b80e24e2c9c7831d27194e3e77581731fc54e369c580710646237493f88cb03723b140ba813b1e494e2e0398fa51f6e06e418e8323119649fc46e53898d8e1c029c3c27103c2083a9c2c26b26f94e0e30382292703209c8e28312a6ff079c0f4869ea6fb0764107537b8ab6024c2395379885a0d542db83aea6ef02cc05d8deaa6eb1ac43795373819e4dc60cc80aaa6df033c0cd80aaa6db11141de536b84d244f29b4c01f268643940835367819248da9b2c6091311212e425882aa6c743e436a44d78922135c1b3869ea6c315ec2d1535f807e49824a3d35d121a0ddc4a3535d86f60dcc4934e9387fa0fec74951e18d424784873535b851244329acc66526af1c5441951dba3b61412169c4450df90b2e165868505a5170626283670dfa17041dc535584ee0cca9a9c7df107d4d4613b820ca69f09b4199534d81d243c29a5c19906654d2604a8332a36b011c8da5347807e008a424c333066a09ec42453458a820cd29a1c58f26831b3434f533f833a038c094533d898a4be622183bc9e1710f497c4f099e16131478451b7830646dc089533b833e09cc19952d1a5a2158a14cc4dd07250a4614c809505214cde2388574935743b437849a5874a430a4c4c5790b3d25b623d84a092b71594495c7df10a523ee3db885091231b0c36f450b891e145a203d33b12b6101c4d2806b00d2142c4c484ef09c622444b680f308f605f48b584a08a17142c97188fa8a17101c4d2850b13561cf43a187b70f861f8c49581b31122139c4b6852908f6450499b856292571d0c3f1873d0f6e1ccc20389a50a1626ac2b2856b0a5225b42738891125603cc25283c702694cee20389a50a1626ac035806909d2137c276898912da224429481b3231e05ec39d87daa6730dbc24f53378a1626ac35984b9078224aa97fc27522794be61b183b8a5d71fac400439b80d201b497543918722003c1cd52f7904a1c54334499f818e02024cdc35d0725265615c85aa92f31eec41f4407880e20b497c440792f2101c97b49798a1626ac35086e10fc1252e3da87e90b3a1a2c24f4407a5f220b43e4840713124bfc4a5882b21da1cec28589ab0d521a84370806b00de01a43f0860d0c0e05ec4cf899b035611942ba851f0de2141c30a897907ce2652996c489095d4c461908316a5ff4be4416850b13561a8437085eb8c261f82203c40706de4be4416850b13561a8437087e10c0e49dc4cd440780de4be441687c900d64bfc3d2840712b64b344bc882b21da1ffc3da850b135601b424f84790d1617ac4a593110d52161c1f38515265a17da2f5d2f9105a1e9403780690c26102a203c06f00d217ac257836f071224ac4a5844d080d4cd62449333871212ba998c6cf09b54cbe36782f8a65b185428f86f0a65720943fe85ec86bf1a642d585a9007e0d7c1c9532985460b02993c7f30eb14c961c485aea64703740b353218d9e046c17c531f8a3e145a98ec7b70edd26563088607132a266c98dc5870bed4c661f38514a62f1d0441f53158b16008a989c5250a0d17ae035806f08f212242f553119336181c2f6530f8f6e128297fc0ef00d601a497c882d0e7605f297cc50b23ba26aa970c82d0da94b463ed87dd0f6a20bc25086830da944160dd856a9d77162c2c48022916f122428a450b8a161f343ae88b725a2267a45bd2f913364b844c4910512f214ec28587d10eea01ac0368ebb116e1c0a97cd2e1131244144bc853b0a161f443ba806b00da4bfc4a592f9116e486a97cc99f0c164be2984c6950a294416882899f0a161f343ae92d18c1a4b4297cc50b0f9a1d74968c06900da0a141275105a5a24b844c4910512964bbe232866ca20b142c37292ef0d7a2694350861322094bbe37f831b0a161f443ba806b00da4be2968c62f13363aee28587cd0ffa181c96848b786364be2285c06b00de22dc23c850b0bd714244bc450b8bd64b844c4850b116e1a5437e862f0c7618f4380885f00ce01ac0348495091e125c1df896d25de14641f884650aea066496480ab1d763adc0e184b502463a72977c4970d2a1c04973c19f02cd22de973895b0bd64b844c4850b10be019c037806925de25e428b88b70892118c23584651256252c1b984070f4e1edc8a0896d0d8e1c0437e819f119f18f405548b7a5c22624285806b00d215d40d5817b119e1cf4380882f0d921af445b90e71349233e18d806b00d201b40bd8739119e471418b52e7a5c2262428592e70e020c6c98485750356137427488fb12da2694986c6ad0daa4c2e3d88344a61317ac97089890a164b9c37e863b0c7a1c0442f806708d602ac0cf851725de25e2973c6bd134a1b2445b85eb25c22624285930d25ce4b44381930f26124c2c3d3530f8aea19cc0cc84eb25354b9e97089890a1617ac35e89a50d4e01ac0348613129611942ba81ab25ce05ea986c6bd134a1b2445b8801261720bc873530980de01a422484650812252a983c1ab0ae94c16144824ea5ff0f9c28c92ff0a29142e035806f0a3e14ec2a0897912da120c28552f9862e233a96ac27b0ca117ae4cf92e113124bbc4bc853b25f2256c35285eb1296182c970898925aa1b9c46752d580d601bc034883f0e821eac20484490aea))) (q (ReplayFast.packedGroup 6 0x1347178fd7282e086c1a4866b28330c6c8b452978142024494b541780a201349c1d3831c5d50561478674a82701440268e83209a504610c9028a81f0164711540d911e21dc1d28880a817086c10c900ea8131af436f540780a2013c15182faa7ff1af4455c3070dbd22a645388af11564ffc454540584323a0aa01c05300a250062c285d4a033014c0268e610432406240ec6b7103a460a9ffc47b2306158c3df87d88beb17cc2fa85cea7fb45d41a24423806644ea1bfc42307f60f5c1bf878b8f161e7a9f8c44507714eb62c685fea7073f8410d8fd6a60f0d741f752818d921bfa3d0d1910419189e1ec862710121e826b7c18901ae0452675c491196f0dac34f4b5d84ba081a469d30b0db50ba635586af0d061a845ae927f109a150418d827b05d213745c288d511a62a0c58e8b4f0c9218fc19880ab17162ccc65b8b4108ce15d40d581c3135a279a65bc6830cfe18149d649ad81e60d1425089a18f6e1df2174cb5d24fe213413d86ab135a2684357930725020cc44ce8d6f0c8a02ac1748d3b0636150434286830cfe1a840af83150ede1dcc3ba87b70f9e1bac28483d109ba33ac9c193f1196d26b65ae927f0d5e1aac426930725020cc4174831b0d0a1a0c33f86a10c9218fc6a0815f062a1dbc3b987750f6e1f3c375850907a249fc426827b135a26bc05585410d061374677938319764fc623385752592106a9c1c3ff093d4c1e5ae8849a4fe0c6c9f842e996ba49fc18d85410d0a19fc350850b02b60c543b6877b27062d7442686ab05d22122940cafb0c7e2c02424cc030c7e3022174cb5d24fe1504285819f06361a9c42482e9260e0d12174cb5d0d4e3b0c24785410a162134957844124fe067c13d82e909b64f6c02983630c7e02ac23383f085d32d74426844124fe09ec35382e92502119c9fdc69f27df11042f7836b07e12d7635586ad0d4e344c9f78cff0a761c0437e831b0c7e2d749f88d18a7f31a1434085170a2a056c1e883150ee2179a9f8c6850cfe1a849c153ef8d561ab468986850d4e1a0c34093f127de2d729fac58d0d0a1a0c96185f907a2089c281916706254fbe9fa86fd0c2a18fc9f753f7904a1ff42f353f58636147c0af831527e71dcc3e78504a7e31ab434086a70d0a1aac68986ff0c2a18fc9f78b5c8f9b1ff43e653ef9a32057c9cd53ed82b60c529f5c2290bd14fa6028820f003202aa8adc6e5053a057c8ad47c78a0a1f1c0bd53e78c6a4f9636286fca7c7121c9f0c6cf0d3d4f6630793d8a7bf0ddc9eec57b0b394f6e24785151e16136a9ecc3750b394bfe2c3925f25fe17da9ebc5790c1e167420293d58f561fba4cdc5ab0b5200fc4cd53d38c2601f49e8c8250f52103241dc5250a05201e41d8806a79f185c2be85e6a79b18440f9828304a54f2e1918344a79300e4042526780ee01d493353c78fd6204a9e2c20320793de67bc9031058e41a29e1c0f312d94f0635c857d22054efe18d87698d8a1da29dec31b0dfd4eee14e83291d8d4ee63f5876ea76f07cc2d253b586363b1a74ec6051d394ece22786629f1f15e435191029d4f3e3c75383fb1d453e3e1fe84011f1d4ec635f86dea75f114442253ad86e63c5a9d5d3530ac94ea634c85aaa74f43b437948c380ee01d492f80710036002446153a58f76127a9d1c3d521b925263098948a74318543794f158c5a19ba747cf251e2a05cc74748c3872e107209cce8d11860c3c09c4e899e3e05cc74443378d420ca419b413980e201cc09c88c2a717090411d8ee6a0233b4411e9010a2db01dc038846508353c8e35086d69e2715ec2cf4ec380ee01cc29d85189d1b01d47898e8d02e605d47914e8d9e2601c403a8e8d02e23b0a4a4c07700ea181c3088948a2af0f542814fb788fa1282456c07700e622b27b2c6bb22d93c1635d810d01e612ec8ab84a09d3b15ec11483d50bd922b6244851a82734e8c1638f051eca05dc74e4137a74222b409b801701320484094809b06664e9409c84e7053a01dc0398fb70eea0c540af921d12fd3ede0398855271625fc0af8fb6a71701dc039848f271614744dc851f00b54e9600b8099024204a427388be827304f409c88c2a74322b409b80170132048409484e727414e8e03880731f423c440bb8eaca74322fc18e8908a73f20949cec7150cc54e6e3038229063217a43b8c7fd0ee1205640a8824a73320947d1c7ed0b393c4e038807500e63abc7d181771e254e563fe85e8a72715f430392fd8452470697e85e8929b47043794667904a1c543334949929a497c4a4538b80ee01cc24785470a3945de03b807524e93c9e303860d135d3b1e3739382918701c403988a19142230a456c1370132005c09088ad028a04fc09d9394915b005c04c8121025204ec9c588ac91e31abc9c948a191423c9c0ba8ec6915b04dc45686af053a042404d809900e20ccc478831d22ee0b3c450831522bb1db43b24fa7a2ba2142461c8c31f4d4e5e9c882cea72b057c03880731f4a3ac40bb8f14a7270b3c36a93918e3220da926c15f249a0c529c7c47508354e362928504a71701dc039921ca2ef1abc14e831d22ed237638b84a0826f237409b4eb982ee05c475c530f8e2a20927a2d30f10453c5e4bc849e9d671a8436a882d1d231fa43f086870b3d237600b8099028a0482461cf1702ee3aca450c17102e63a4209bc8c31142) (q (ReplayFast.packedGroup 6 0x3ada225c1c70ad213e20e3c861078e18a42b48053009e112c09581c712d638b47c581311fe9071e225812b10c218a404f8091009e25ec0e3887a92f704cc0988f0890f7014c0278f6d025e3caa225c861078e18a40298051002a001c009844b10f613844bd8397208208640fc902092f725ec1e38053216925ee02980512826412c26384bf0432409c2d3925490f70f1c314844d08aa15a444c887b0db620b4419882b0fd21fe4876897b111613ec4d9c48726652676365940292f722544ce888f12f6185431a889d13571aa4378499d8d5615e42de82190b4125ee02980510d9617642bb858d0b3a180c449496f87ce17da225c861078e18a4225845708aa15a40a78899112a1b6c416882b106a1ed487687df0aca215c07784b108920284048805300a2013c02184a510fa12b48598f8b208225748509185113a1bec147867292bb0b1c13191b690c3014c314804d1cf9217e36d883510b71f7c8c746298ad2115442d89b30db620b43da83c1078a112c22b809f01220134a098e69280e39ec7168e0901aa217c31490cf025a505a314c04d00a20f14724940710c2028c04f8053025613840aa896f0ab623e41d28183133a18a436285d704c6384a42fc3c10896113422a856909f613c44ae812b0962127c6f2847d12f5216e1e2844b089a115c22485690146027c028804d282639a4a038e4910be12c442d84fb025637942ac866d13561bec70d88211ce5216e2b4941310be01341e284e1078239eca038e2d1c12035425880511c921124051809f0cda25ac47c8183025a216c6f282630ab2384e37d8e729bcb0f140268569078239ec7168e09280e504c04f80911bca384c47c4e2d829e12b427d4de5830613f406a81710222386c39585110f3a3794740485f809a01441e28e49280e1124051809f0ab613e4278812b029e055470488f901aa060c3bb885f1ce61bec336485f80860b1c13191b310b60e9442f47778d8a507a314c6ed009a0144724804323661c9c16387771ce618a437d8e869c2705540e643d7a41e0f5a700c2bb095d37961aa83d69357027c95f48eb858e46ca438c86b1c0637940b98e0090d721ac6f581751c2521ae0bb81711bd12166026806900de21646f984131cc5216e8da885b09c2215a431d0851cc115a62b4809f0122013c431812b039a21ac26f903310e223ac4909427122615943ed87d90f6a43b4a0d94211356151c48d8e2d1f6d508649e942900b5506e0959427013e0244a0bc1cd11f123ae04f80910256073447588f9280e04b478388a2a82b013473448a3809a3822438c09f012204ac0e688a7114623ac47c486b90c621ac4389415021a505a94bd409252d5056435891890e321ac04f809110c604ac0e69427009e3dba435c09f0122218c09581cd0ad2028c0298051009e504c435855b11d623e4a109407021a228c43885d50bae1a6c37d82fea80f013c0268e1091d7014c02783c51f2604c47fe487191d6027c048812b039a016447c81bb284221c44c348f9809a38ba438c053009a21c2475c053009a23ac47c887780b221c61d28e7c90c7218c183940690c750542b48877282621ac04f8091110e0734867941f10e20144819886303723f5aa0ac56910ee504c22480a30142027c048855b09ce50548675407a80e21de05180a1013e506ca049297067624f445388df10ee0c8c273855b2101506e1838876a76f18449db5417a066229a842c3c5078e4212a09c053009a4ae486254078ad2013436f886b28264ae61e28e84a19f221c22a8894a0671b0c1819406a0130a2c1a54f8180a601440268e411c0f402410e903290d7028c04f86c110d5218ea0d88629353175495c85d690d71af42ad45698146027c027804d0ad221ac09589a90ab6137c4b58e071e0e383c7c08e05009e01347cdc12d1c193e060278e0f009a388a783c011000e041a707ce0f026204cc7834e0f9e4a04bc7b54e0790d604ac4b5804f1c0e383c0998e2d825e3dba707c86b025625ac15d8e071e5e013ca124e0785760134704812b12d6381c0508091051e505a703c04f009a04b470849a990d6381c095896b13560aec4d44e0790d604ac027896b1c0e3e040988fea9c0f013473349ab935604c480149a9809e013470789a91c5926ae0278f9a935304b4703496b813e02440e648a9a09e43142db90ce90d721ac18388a8916b26ac3ec48a989ce13b42b49297276225ac45488b492d715a49d89297013e028c273855b0142504c19d9081135250a435c83a512d550a649e832311bd26a647c8323135125ae04f80a30ab601444ba896912d6158c3ec90ed0de216dc827541380a6423a435c56910d64a5c43188870ad22274438832300b6210e4218852a52f028404f8051009e0ce417a486b857215a436e9413285221c413e889d00a6014494b85d7111e1ac4435942d22e150be191805b285b0d0ca15c78310a950a6443809f0122073443881b9282d22be10b8e5a90d70c8443548a3915e06ec4515427924221dc0dd88dea84b04c40998f0ca8470b1c7f9542192d206ec475541f80a6014431a85d68ad34ffc2b4541da8060e5aa0dc203111d15a62b4941b036206e4443541b91e606cc4384569813e02440e680a3009a400423a941b0ad2237ca0e8870a837507c4434569a00215a43f187832835507e0268921283b0164717541b80a2) (ReplayFast.packedGroup 6 0x86c1e28f7f20f13a567bf821b20e1399e3da849e9cc7126434f4e61882237d2716c34b0ad638a63ef87809c1b137427588809bef13ac0e24d81809a36047344d8380f210726c0c051207a086c7bf906c934712d4440499d832212d408843af80a60ebc8484971800e470a087c191021d25ae2b98efa92af42d41e390c29147157c45143d782ee00021d7c3d705723dfc1d749538e5a035440b81fd0e150ebe1d780531f02254610c9012914715840e343d791460f5c4a3c09f01220712451c04d00a639840aa83d7800201340298e2900a601340bb83d690c316a442cc699095d212e1c4814e8f3b13ec27c878f890e12ba3c6c053009a389c71583c11c511c4673d83c11d0518a61e08e44882b37ec1e08df4858b39541e08e588003000402682c51cd10f5e2258df6858b000402682bb1c110006029805100020b144259038858b000402982c51e920afc80c42c580a60aec7ac414f8b0a16a2057c8330db5000600080531d6e00041e182bb1ead000e29887d50e6100060a780a30122013c00a8007000600041c984ad015e0f147868f5f096a11bc14c84eb0ae622040988f2e815f013400a8007072612b4704400180020f5c057429580a2013472280bd1c3d02be050809100a218a405788a31ebe3cec232821b052a3d0a057c003029e013c05784b51e1902be314814f0006228c1fc842f01460244028804f1ebe3cec786840f082a11d40c88f5d1d360d540579379058902be057806f00a23cec050804300261e343c7879d0e460f6412e85db046a3cfa314c003009a0f14704445d8e2211722ebc22921c10d66029804f0d321a4c26d400380020f5c2eb400190c250540a7842f00060054003862907261054051809100a2013c7a68f83207a3bcc0c884b5015e0d6423a8001043641b2000c051207a013c7c18015000e0e4c2079095008619ac84f8f0704ca4de4095800086b30dbc78384e509de25444b883590db518a62568f4c8007014c0268003095a38147a483c51e95000e84c814f128e013428f83c51c0a254c71180bd0ac215d402689531c46013c70684b503220054003839307f221646c18d8100a238ec217804312d23c1c314812b09ce385c4ae898d01ae000c088880b0a671cc43ea8532928f014c4a3908c92a705244b54947809a014c4a98e6090970aec79c45dd8142027c19943af84fa086c7c042c9844e43820ebc84b23b9053e0eb82c9009a0ebc0a7856d0576399a0a7c2c9075e17744a383c112ae053ca0a4957809a0aec4b58e5e928f0b241d7804d1345250673f84011bf523ce4a3894106ea255a2eec3af009a014c4798e60875f075c164805300a20ebc1b783c707861774731904704320af481245dd80a615b415d908e875f075c16483af0ada17740a7909912a7014c2f1c3c5212117760eb82c9075e15b402988f312d6421484343af875e17741e285e312a625ae2568f0692a7053c0a48fea8bc742e42b98ff68bbb014c859908f07af12b42f143af80a6004400383d721660ebc84743d7878a0f5c2ee84ad217917762ee90890bc7053c78345dd802a001c1c984151e0e053c3148fbd02e63bc21ebc011000e42e484b83af895a053c08341d7859217740278569131a0ebc1eb8987074a1aac4b486d5105a1ed42f183c303ae254c27d888712d63b2a4a9c4e1094a254a2f1c5e305910f5e1d783d7059123ce15d82c887af0f5c2f1c04d057639a21ebc56900a6005400383c50bc63adc25684f1133a0e5a0ebc14f03ad0ebe16483af0ad213ec0a78860875f0ebc16485dd0206075a1d7c2c90bba014c0268e61029e221c029804d1df638a40d888f286b320b43da84a486af3c6c79581731d290b262eb85dd0146024402888a3078a0f0c7af8f571e763d842b6847508de0fe42078f5d07ae261c2db82c59e123d8a0ebc059110d07560eb81d50e1d000e2db82650e461e3c1d7800306b20d5c8e382c9058a1b54387882a8f231c5c36a45dd8abe177471688a280031e443c791350e4600040884e2d8abe0aec2ee8e2d009a0afc7184fab8af6180c2cf4f6d8db62262716c5dd01460244028804d1c5a11d47b6866b115d3e2e2c285aa9edb3db47bfc0a101220a3a7b6ce2d014602443378474915f22bc7244e2d809a071c4d1c2bb1cc9264e2c285ae92f7144487849598af216722eec97b057617722f1c05100a6174c2b480a3012238b42f183c3208a42ec23a866b043641ca2f1c05100a6174c05180912186412c23a866b043641da2eec1c70ad2028c04880510bae0f0c7af8f3b1ec23d5c23a846f081e19641fc8f5d08560d541eb8f6d1ec609942db8627134617742f192d10db6256441683890fd216744c94f6d80a23cec784c66b04363d0a1ebc3550856028c04f85b30eee156c2ac84b109fa0f5c1d745d780a63d622e9c5d70d26174a77dc15512d525ee4bd8f4c9d9712b47bf81311fc93ade84583c32121398e8468e138786421a4bdc051207a086415f901a8c53027c99141c7838e18a4430c0532121071e31482bb00a6071c7ac444b812249e20e3c62910c2112c0aa8053038e3fec0bb897b1df5379628a90f092f7014402990490142086c8f19074838f071c314844b02aa1124051809f0aaa25ec04f809100a60044003808102ce21ea4bdc091000e01fc029841b0a2221ee43d8fab02ea3b2a43dc17702e2)))) (q (q (ReplayFast.packedGroup 6 0x6fc1cb839309ee13ec43e82590daa20b4419882b0f6a1e640e3889d0dc20a64a01888f073e0e8c1e7802505aa06440c781d685ab157c25880510086044439587310faa1c2416a896b081e15b47eb90031ffe075427f853085ab014c028804f209a40040ea856f08f2136a14cc015000e06fc1cb8693053106fe008889904ae004c0df88871eda20d43ef856a84af004c1b7801100020354096818304ae157c16a84f909f63db4258849b106604443cc872b0e520f3c01280f685ab095c2af8001025a00441d78015000e15a428f84b51102137c1ac8397053316ac14ac2b91b01095e000812d002236041d78015000e221c12b86dd09c613a4a0e940c84af00040968011110e060c1b780d5075e00540038899037e0e5c27b887d0962044439887d504b2095c36a842f0a6220b423e8e6684b31a9c3559403111d095e0088001025a22640df84f7096221f442b818300260dbc06a83af0daa20b4419882b0f6a1e6487681c7113a45c4378843104ce46d405a83ce838f014c02786c70a82136c23c849e837f06fc0098011075e014c02884dd1c1a0e24a0684b5096e222c2e986150daa20cc415871521da1bc444e8777112a182433141bf80220ebc0298051002a001c1c98395053213a4706940d113212d425b85d328061854362889d010f43bc3784013802236041d78001002a001c009812d1146221c0438395053250342c28994810f0004009812d0022228c42b83af078a014402683f91c92021c045c12d04ae071a043c3af009a0f1400081771bfe02848f18e5a8103085c70f4013875e00441e2809f0122071447c4011875e00046c08f0700260204043842508920554028804d01160a5470f8e43114601bc0088f7f1c710046026805102aa387c0c1812b01aa00440df91b504b238f40b892e71c2906fe026805102aa387c09580a1013e12d472381bf04b2096c71e92351c9506fe0c180d500a201340218745236606fc161833f0bba38f2045c013002a001c04584eb072600041d78d811e0e020404384490896106a0e3c0bd0306109406a80430e8a0b5422e408b875e00046c08f0700260204043842502aa04ac06a8043011612c427388f9030602f4451811110ba2634396895d236a1d1c12b81bf01471c4c36d408b811636040aa8f0711f1022e00083af1b023c1c0098081010e028c04f88a312d20e9425a84b7130e022c227898b28261ddc2ad408b875e00046c08f070026020404388a30ad2263436a88370f0620b43b6885d017a060c212812b01aa010c0e3841508ba1d1404582d5851606fa0e3c001075e360478380130102021c451885d02560354021827d011609741318171062e2322045c0bd030610943a291b3037e0b1c1a14087810e055402681771c5d02269a9856a810f021c02689711bfd021e0aa804d1c56021c7bf8e58810f060c0268e7f085601bc0288e450256035402180bb04ae46cc16182c70bba39ba040c0131e0e36040aa8001014602440268015000e021c044839307e213ac27081c7011602046fd41c7875e0b544a28943096a071a16ac05300a21134227896913160e944c382c58c5a174a045c1771c5502267bf801308263c1c026808900d237fa044cf071b02055447c80130826021c7838d8102aa04ac00080d5075e027c028804d00220f5c6fd8ded1be2109412b8e19096a37f44bd886a810f103c78d40139e0e36040aa8001075e3dfc16288eb11f2004c051809108de104402681771bfd004e0958155002623e404380d50ada13ac0458089009a104416a842f02ee37f216ac04d05aa05dc6f842d581aa014402681771bda1c846fe4089800e267c044408b830601440268e3f1caa39e412b80bb096a10bc8da4089814600541f883ef11e61e342c385dd0a260b7c16a869e810f035402680431bde0d3c4a9808b0112021c3a28e351c9a37a47174e4d809a396a71ac04d1ce537a6051809f01220134008833f037e157c0bb817102ce11bc2088de89bdf0354051809100a201340218e3f1c4e39547358257030602ec19f8745037e157c0bb8e6108dd23ae1d78f0700263dfc6c081550256000406a8051009a010c6f78e3508560d544a98e3f1c4e39547358257030602ec475495381aa0144026804312a6387c7108e2504ae063c16391b308964dda4a9c0d500a20134021818312a6394c71c82c704c646cc058844b1be1254e0148051009a392405d81830086095c4a987229c6b01347404def9bde360270cc183017646d26f7c3010bb91e36026886a8e43064425a80bb04ae46d220ac051009a396c12b8e48802701a403680a1009a004c22582331bdd0b1678383af009a0b140348414858b0ebc7838629009a3dfc16282571b0205543c680bb030604ac00080d500861c8470c804d008639dc1a780290e12074415c8e348e431cac79c87209c330ebc7838629009a3dfc1628d8102aa1e34095800101aa00441e088a31c9a0cfc735817125ce3862726c2570176060c0268043002606fc3a387450e5a01b49588e4d229e39aa20ac44b08291d163a387450e5a1c7c79cc3a1022118a6028804d0c5238fa783cf071b0205540288fd71efe3c1c6c0815504363f8278dc0a301220054003846f09d60e4a783c0011e0e112c10d81771efe3ba2784c1771df13c1e225800100a23bc60bb8edc9d970ebc1e28051209a) (q (ReplayFast.packedGroup 6 0x1f420553778cda19bc9b9c26b26c3034c14747218fd61c82656c6110c2632b29a9c28f25a14cce87a82508f5701f441f87ab08154cae1c985aea62f06e48ca530b86464652974c36b0b2d4b9e96883f0a5cb06e481c52d1886a110433952bf886a0fc27dec6051f794aee4bc84a4a5630dec8a052ad8a524eaa94ac363087a0fc293cc4410cad45e68bc8854a4932b041918cd49243000449052358dc615ec301922fa25e167a907c27b0ce547d6371857b0c064fda8e5c6c70d3d471e41687c921b946de35f85d8a2cf06e40d88a48a2cb1b2c2ec51518a5e140a87fc6b30a5e20a2877c3f7086a107a867c1b3011111de2b284770da942e60d89088a16706e484bc31d1c8d423e0dc90898646391a843d167063141d635686d6a0e3067c19c50499c520d2a823c6092021410e0d58344a08309f41a55039a3ea1b52819c6b506461bca812c36b07ed40863dd87ee9193232433c867b0bda1f3428448c9904e38fc8b188c8a0330dac1ae85a892bb07a40ed85aa90af1aac42b895c82df06740b7501381a211d2808c7e1200720b436d4ceb99d60fda7b6c5851ed905fe0dc817e9ff74c5c0bf4ff78af218249cc4ff58ffe20443314fbd8afa38fa7c0c6b10c3a1bc27bac2170b753db635f85ce9e97302430e8c009e7f18643118c70907711f441d4f39893e12e41e085629e37124c34f4f0988fa4b348b2849e9e0f14bc6824f05892604749984efb9aba14946a14ecb817e116a751c60317d93a568b187d88db303cc36c4e7fa4560d1a330c7df0f0615ac330834a9cf315f49204e67874a16e2730c321170139661bb91409cab0edc2ec44ff89fe31da726c0a10045392e0dc8e47a616439a722c61d26e9390e0ca80aa9c7f1b8c9954e3d8372022271cc6e10fc238d641691dc9c5718243754e278c0235aa70fc6a921f538561bb89689c1b06cc4fb49138002244a6f4c6a31bd1382e13a866e9c0f03a40114dfd814a059a6fdc6bd0e0137c60dc8c0e9bdf06540e54deda3ca1bca6f4c6e30c0615ec99546279aee18246b4442d885a189a2e0c4cb0b8108be0d292ac8317062c117437f86a20dfa6f3d38b20212d761ba93d6934710e49bd498d819e072a390c6030e411c36356870c8c531124314498b8c064f7a4c3c26d26e525ee23d8f0492e3182c972486b83c621aa14cc1a1053125ae062804292d3180c9b0495d8c024f3a4a9c32300b525460cd922e902f011c40b494584e644f24a1c1a1257523e62f8915091e709c487f48eb87e60fc4244835d095d232634585089147111c13a80aa913b110c924489988a2158a38bc71721d5225636f85d10b9e09dc16d8443098a4b1c2d6889383b20832447d0f5049d222e35986f0910f1d6c127488583e618444c4488184d6084a43ec7e90e9d21ae16b821090bb07641084857a5d21b523eac6690f1f4d5c36d478d8d3a0bea3a3c0c701051d160e98b5c8e63151c2854729a12a427c2f2905a8e430dec9b047138e261c84305860919591c863898d670c1e32ea389c6010c0a180c65747118c1a33ba386c47b0979193e35b86ad0d6635d2326c6cf0d9a0eea314c3c512ad177627f8c750c2e31ea27fc61d0c3231ba24ec6cd0b0a173a14bc0cb052d1176676837b197103069e38664805b0304016444b83b607e2218c4890a2d10560d0932287af164401140878d52021a1e7c35b221d0ebe01f81f886b3381c10d8950869f032403242d586724a541994299887e14442ac429581c6472a12cc59307ca17da12bc64d0152193a0e3c61d0de621443b387f7059a1a342dd4043807201fa009c0652276025c00783b68023183c2ce40019b02000477d804f009a00440098e0b009a004402783d70896379a009c04f00a23ddc10c82b91ee9000600883af0002004c0218573009e3dbc1e1804f02ee071c2258ea2838f013c4b88ea88087013c02680110896379c027804d0022004c2b983d71c15004e0088ecb280d00461d7801107860f14009804300a23a5482140439b0225ac0008011075e0f0c0098ff908963c22008c013000236041d78011025a010a045c2b90b5d010e02687110892071a008c01300220ebc00080430116096427d856904ae147c1ac425981de1e3a12bc04d09be21f42d4888b06ee39ea045c25909f1010e0098011075e0134021889909c61c44440856d096a3a12021c55f0022215c00983af000203bc0298051009a1b4c0218881281a13dc25a84b7095e1b5434a8699106620ac2ec871521da1854378889d0c6a18fc44a88930c02198c33284490782113c3148e79011615bc71340438022004c00080d5075e137443e86db105a1ed402183c1084a06fc258855f009a221429b8e790322000c4ce40438022004c36d88330f3220ac00084dd10fa1a8442b80d5075e01440268043079e0d3c014849d06ee222c14a889d0d520a64722856d04ad0a6637090ed03aa1c3489a899d256245c214ac01109ba21f41bb888b0026150412bc359052a16ba07bc1110e561ca407b41bf88fa127a009c0131b02000412b81bf025e071e0268e8312d638ba0dfc011075e06fc0e384e909be09664d18568838f36040df86dd04ae004c1b78011075e014c0278015000e0e5c43e9403281a138c44385690a3e136c23c849f0f6a1f6c2b541bf8022215c12b801306de000406a8d81075e005400388990d42) (ReplayFast.packedGroup 6 0x2e6c544810d13d955f654c89fb021a2f5aabdc6a90d5a347aabcc6b11a29403e1ad83baa00f15ec2f34e319c62401c10d900eaaef13ac1845575a94e1b5219dc26d067555ce1918342aae311f423d8bd0aadf1a8c823555d86f65572ab6c54127cd55ae18d927eaa2b15eca8a4e678c2e399aab3c6b50646559aa74d4e9104d475e35991d70de155a6a958252aacf18641449488aacb1acc35a8ad4aac750ac3795179864645e48195561812e1572aafd1a526c955761bb8c24aab70ddc9db555786f6555aaacd3651809555e1bb8c18aaab11f42418ccaa1f3185c87c555388ce117c05547cd8f9a43ca83ac6a120e9523e371948eaaa31b2c34f83d78b1e0f5aa2ed45d0045553e1c184aeaa9b121c257954b807e0e54aa4c02103f1475e8eb84baa86315ec3019430a7af1ed49eb5547815e167aa61c51f29853dae0868f6aaa8b00fc921554387a2140aaa0c12b0611509ea1387e6aa7f1d6c3bd553d8c6a4f9c33792150cd902be3f680aea1f3184435187e1104e48d440887f30cca08eca974f139e261b6a390c6a30dc61c82789d0f91e2554ee1bd8377184551ae241946aa74f0dec9d3546ba8d614129d3c37718354bb63f8875521a910169768404a39f473c3f3480fa74e203aa0ec3230c325072298c08d0fa614c28edc6b3090614bc8ed9170aa4337eca908554aa731fac9b2479b8f361fba4adc95b22e154de35f9535860a1b7aa99c6c32331359e3038d66916b1acc30c88b50ac933fe292852919fd54c62928529146154be2bd85e8aa5b1b8c89793dcaa571d843f8488f8512223aa94d5070cd1484e9098668aa4f0a248719507068551de144935b0fc20c6c408947722d14e56412857b272954962be86b90c2e548e10185baaa4345a42238dfaaa3f152c1ef8518a8d751ac25d551d887e1552a8dc441196e0fdaa8cd2cd0f9a179aa8bc02109311c863908822aa2b1aec8814cad8c0e32b2a89c25f077d54463519234aa1f0deca21550d889e1012a85c2790f41542604b855aaa0f1c543bf52dd8d5a4b72a82c0a708dd540e30994f0aa030a0c86a48958b0a2252a7fc6150a3e4fdaa7ec491221553ee14587d4a9f3039c09246678512199aa7bc6a529e1506636286fe8ccf199c8868615283153d63bd91e8a9e712448e546678512199a9ebc7db109e4f5aa78c1bb282e1baaa77c43f07e553b61428664a9d7124434f54878c32521a40ac289102953a68b18504a9cf1b7c36084f2a2e70dcc2269173037d53963e587b7037d4f5e359852927ad538e2948f8090331f7c40c54e18a3e537e18d8dfaa9bb0f5487985070d16147c2f3861527ed536e1b781bea9b31ac462054d785121992a6ac36f1e2d1f5e3eb880ea9a70a0ca1754d183b21752a67c3d1081153363f0884f0de1532e37086e31af5532621f83f08f231ab43c89140a98f0dcc8a054c5891e5212a61c6150df91e1e0ed94928e0f1c1c3c38380a983147c38054bf83760d2aa5ec6130c0e2ae2a5dc6130c0e3222a5cc47d0a093c261ea8f08a96f0034010839289a7134c34f54b58d063c5a9a0c585268151fe371947ea71b11f49c64ca78c0e184c65347118c0e1c42a59c2850495071e35a81c6a9630a0c1a154af9a5611f466f54ad887e156a9c7c07100ee023c04e938ea95711ec78b54a988d2106aa53c6a90d5e1aac57f54a5887e11049fb54a38afa185c2f454a1890e472aa4fc0970aa952762908d1ca93728dc1ea8a18a9330c6c38054978dca1b8c6a152f3906e4bca877d0ef0839525620e80c708e9524e1348234a92302a42aa548f904e458c879548d86ba0fc265fc6070c2632faa38c60728e132ee3038cbaa37b011c8de4d418c1a181c6a054738c0e51caa45c6070c2632f2a44d42d0de5222e297888a935714bc4d55487a6b24772a42c5d50ba2520e22283b6a90314a4043515189064542a3fc6e10dca3512a3ec6e5286951ee3f094798ef60d2aa3bc6150cc951d61b585a8a8e718346bb54718c1a35e2a37c529231d32ee3068613197551b61ae83f4a8d71f0c3e54d678c1a18446b3546985063f72a33c28323d951962418502a8c7043474f54618c72174c135866ea8bf2b845f483231a955176366945b8b221a7aa2cc52f0a4a3422a2bc82f2311515602c8134a8a70c8c4145451889a158aa27c6cb0d3d45f63a0917c900320043fb85baa89b122401f803b095d512e191910ca8930a0c88654378c2a09f43395145a28a47729b1c60326c64f728d1d37b234650daa23c7ed1109511630887e0a8874f749d2d3a50fdd510623e91c788f63402404d1c70da91e4e4048792a87f0dec1bb8c20a6a74d4c1f953d78de24f5c2b1543d8c1e0dec78b5429886a50a2a1dc7eb0ef950e601f8396a86f188c35886f0a86b11f478b543386f6252aa18c1f321f550a623283f2a4f347dc93c542788f61c3aa10c5290de1507e3eb882aa62b16c42d5838d262947de8fb8674a83b50b481951fba3f619d279cc7df0f8a1eec359847b0a523ce2a0dc6cd05f5505e3c191e8a82b0c1427950418f064102a09c77d0e6604d278bc6a51e2d503623285748e6f1ef439b8134a80f06c48f4540383724b7c11e8346a7ef1af437e53df8c2a4fda9eac40b27aa168a9ebc449279f185433653c7a6a60fc29c5c037010932de1b48cb6a6a702a404b9352a6f715f431185e6a6f3))) (q (ReplayFast.packedGroup 6 0x3e4c55c84651602404445c88bb2aa6151454c8dfb06365a329abca991f262ae42329688a0233e4c55c8fc508ca11245818ad321d620cc38a968515313f167c98ab908ca11242718a9916061b6c41987152d093e4e7c983f909ba2b1c54086a50dce138c58194bd20213e4eb4883f9089222ec45c8ad326ae11ac5579695119e18d42a28af9077a0e947c984e9158e0dcca6387b90f3243427c9d67f15a604ac98690c51ffa13dc7e296091f2604c409695b3108e3d627e2d0c51f8a10c456e83f30a0243029abd6930c2a2c043058ad308922abc9ab8b0309d22b1ca63939d0f714d5e331935721d55a56b3f884d15a65a54581856d0e060c6c54c90eb106e1e0c0d88344ad275a4cb4ac56d27ed5a4e580860b08922c0ca7d8a98ad231124b3f85430876213437e93f727ca2abc56986a716062be41d286d510661e6402c83ccad1f1b1432586fead1b1124a93567f939613bc581967f15315a2ea9e8768ad131124b42567facfe11244e584eb09ca2b1c5578ad30d5a1b5441688330f6a1c54a638ab908ca5a168718b00acff272c986967f109a2b4c2ba853b09d613bc56e8ac716062abc24186ad2d095a1e01e8392acff59fc2778b02acff59fc93f8ad30d5a13ac5638aaf08f65a16970930d0f6a1f242ba851f0a762b740df850306de0dcc1e8841715715a062a28574acff4c34b3ec6fb0ae9473606891cca61b59f49a58a990a822b4c29d8add0906147c9868b0103560a2c1a5877b0f9214140af8a80a61b59f40d588bb11724c3456396810a76151456e967f0dfe233c0e189cb2d0745ac540567facfe5a06b3e934b8dfa1c0413d934aa61b59f40d584dd15a615bc380831b153213a49868b02acff15c42a188bb11721bec4c38672acfb2a6435386bd160606acb3dc6d5282f505c41b567985120d1a467c63b119d45ae23e80f3094245ac8c3567784de4dbab3ac53b0ae959ce0dc8564a3f747ec3365671ace235dc3058cbcace318043028cc0acdf149402d566d814a029c329566b8bf223cc2ec566980e201dc20e566780e601dc28d55c5ab72571216fc2df0d3d599608b82faacc71a5434b80ecacc316241c385a8acbf16c42d585890725393604d8e4caaf31a6c34982f88b931aa4abc40158b921a7a003c007002a0e4ab2ec57d1809596e19089baac03161c4cd9600acb3069c19c5657ab220562b2ac6cd0ba925764ae8234ab535164ad48d2aabdb57b4609532b8b164caab29c203176953ae36794eaab1b193cac65651a06219cab27c52910895396a72883aac9b07648c5564b85464d0ab24c2e50d3d591e31996230ce55916114824a9f3714dc2854e0f9c1e388c7cd8e04ac8701641e55641874a3482b1fc23b068558f637386e3171d58ee37286e716dd58e61c3848b095d2cfe3098607167d58de31685f8ac6b1a148b84f1b8c26181c5db46cb8d963c6ab00d5e52c0158ce0cc95c9039958c611395f4ac0b01dcb02562f86420c52b16d5b927c158ae21c855aac53023c04d828ea98b1a54a6256278ba65604896562584d208da9f0c48f27c15836054960cac4709a413785f8ac43161c7c5862d26d617e2b0fc99b263558761348232ac3708a4189550581265412b0cd0310cdd06760ce8122ac2f41a47758247202d585601f85a8ac270a0c1125611ab92498ab07d03124e5583604b828eac17076c11c5609833a038c0905607833e43c2b02c35d00454b461ae92d107dd580e1fa858906ba16bab00d31b0b0e570c995c00d00424caaaffc20319b157f606a8110abf70da41f755f985f60bdc0d18122abef578ca7ed5c529f955860499560abeb18542fc55798c9e55e2af9c11b23164cbcaf8c277041d52b6a56851aabdf110c1dc55ed972a0c7458555eb8d424042af4c3210689579e1e38224abcb161c98d85fd03b6570aaf1c2a327c157861f6931a85fb0bf417a55df9522149454955dda992146a8e3d555238e334aaddc6752b7619ba9cbc6a9272e4772ad6c6cd2b721a7aacdd59b2b59576eae0869eabb30c8453955d7863a2e3aaeac61304a538c63f985e8845f08bc0ac4991932238c2ae9c28304915746141821eab9f2f341908b50ab9b0becae5c0e70d3d572604a80930671571e6bd822917294ae686292b9219557163678f1aab8717f43198232ab830a941538022ab730aa4adc51c38072470aadfc2d90d3d56f626784c30d3d40c604a80970cad26464c89030ab7710ec23755b98556008aadbc43908dd56d68378e73043640faad9ce11096a39f2ad8c279041d56be0dd95aaab5b2c7c1948a9cab5711342b555a98a52340271dca990c462a5a4c8c21d042e38ea4bac991130614844ba55a79cd241b410d903cab4b1b3c24982ab0d3d29e63798a790de1568e28f808694f340cc1908a7b0a4a29e28c5c6cf231529de190832314ed56868708b50ab3f2db48708ae0aa630c84189540b863a27aa519d531147a14bc5194a3b948e148451d5031a062502c728559d961e0ca4546559b86460c845425599823e4cc2acbcbe90a4a2fcaacac76710a1037e06f80e10d3d55963549564ab27066c2ad559183320ce28a1c32120d12e4e101914296132c2418e8b92ab1f080c6ac4dc39b864bdaac6c6ab1a2d562e3058f22ab1312541f843dd88364b141ee912aab0f0c8c405558586ee54b2ac1c47d29d1560636585d0aaff) (q (ReplayFast.packedGroup 6 0x1044063843508e15c163d89188a34b46942ce57038af24e62b80c6032a595b86467884cacef153c9444a3bacee19b2519ca331476294ab66c6cd05fd548e35a86e1065225328ecc58d0bf13e0e35c95229e2718bc7034e558b5216ac157803f03ea1a7c86c84970045381e33683d90cdd2926b5488810cdd27d6a52901907e1222681e8f83058e420a3c2c58d0e3b18fc2fc4363834e1552013c889149e381c5249701004e22245278e071492476436286ff0dfa0a140f989df06c62934b22952b1f550d8e2c692c32dc259ac2fc836303c210ac2688e548b4b1b9c88640af889e4bda013ce07149207cc7038a492d9a47641818a5113ea3c4c4448a4f0516381c52491d90b661bb405785a50b3e1a0436a88330ea61c54112821f0cca19a405c802704ca10a438e87850c555c0631f8a4d13ea277c0f982291f5654ac86b56ff84ee1e82b7ec1f31f555b36b66940914a15bee1988122adf30da428683f6ad9b5be452696fb138a277c373858d0d8a0a8c34f863f258647647038a490d461bfc37e83310a3e5b842868a3d0aaa4f8cb668a24adf75be4526863f0b1a17e44fa86af044e1b54416876d21c2277ab7cce07149248d635181f32469105628d84150a294ef61a1861527794b864a592e0adef1a7c2ec96f1a3225bc2b7ac615273d5bce31f85cea48b003492256f184ee0b9c10656ef806a0212b76c27705b61e82444c88912425a2ab75c1f3015e3eaa8ecce070c222922703c88912425a2c527860d12422224b458a4f050a2484444968b149e5bac8ec8a51008a18542c285a9071213cc332892111125bac2c285a9071228947c581ed071a0e141b786c51022204c3da8751037e087c51e81fb298a1cc434f81dd1c0d476649088892d16293c2c28f8b03da1b1436d88330ea61c54142821f0cca07ec8ec56ebadd6286c49088892d16293c505844f08da0a4483c56eb92422224b458285149d01168b4804527ed5ba62278668ab8b57140115677888e59dab73c48926315b9631f93f6adc71b1c2a88700a7230ca4357900b27224772b70c447087e4b0aaa3c6c50c7e1742805c2032a8d22be80588af1c6d402e805821b04324052805d00b043a40da3c5c4892d5d0f669fb921522d10d461a883d90f160e02b6dc037133d473e23e857b06f600441ea91cea2b3450423d9158ad9f0ca414e8312a2af120c8ab56378b1a58da758d6db2d9e3ac2070c0dd01c2145ab6fc465082d5b7631692c2adb705dc7584ead82ee05c475656d9980e2c641948a96adaf095c32884470e015b5613a8234ada71ae410193c0886f10dc1de56d1a1c20c748ea4fa9a03641b410b903c9e2350ac9e54ec98d4a1f8275aceb502ea05c47644eb59d6a05dc7d44e8b9e223a2a92ec65324ba1952790cf1902e63ca2788cf1102e63c82758cec502e23ac2b67c1751f493ebe0bb81751f5d5b360af9582ad97086c76e56c98426083cb63c2e323213d7e9bf82329eb33d7c1e28f58ad8b10fc9834f619ec212d47ac442ba6fe453a1d5c35508560eaab61c6af0d5a2a92b60c093014e11c2b5fc0e70251523621a948cad7b059cb5ac00b2d695aee14e8314ad7306840b356b7834a049ab5ac01f07295ace066806484e3033423a8a6708da10d420e41e183c209c4106542d8752084c07380a502410676071819c839b03240e6443d887a0d8c1df4e459c8a0a2ca1656b1ad622fd40d98a00ad6306e40d88a528b5b5a7c28d85170b5a49461ae94c882230b44088804724a15abe1f3851aad5b14ec28b56ab81b60492b54c27904255a9e0d18126ad4b18d42e756a381e61292b50c5852bee3e2ab26c30105465934af94eb38d463acc340867f245d5a7e34c85170a360daca644111859a0b440c781108e6f1cdc252569d8d8e1bf42a3969b887e0fba77ed0ab20ee3bf48a7823d20c15a662c685d0ad2f18c42fc4e398d4238e27fac29d25be0c7439c91c50629179e7fa85e6ad2b00fcb0255f3860257caa6fc7e127561dec28f94df06894e563519394ad271b9c867539da73a4772b48c5b721213e9e35a8fa700b50ea68c88210846f10ac1aa83a883d308dc11981e90bed5a362c385f8ad1318bc33756858c5e17e2b41c2030b7d1e563da8794a9830c6ca60567f8a3e1592403c60b100d58f6a1595e8ac770f442fb51a782be469a06cc0d901aa1282aa3c29d059954be1e190ba92eb24844ba85290a4a2592a5ec9190a5224f2a22c48f0a8e136aa14c6112a8d4f76097812d1c5d237646e86d4a7830a7418e82cca73b20b49b4c7b522814d5e34d82fea61b21642d752c5a8524b12803c603200d4b5e301952ea577180c9ee51b38dc258ea8bdc6e12c793f1601093689f271b8c9e04895808e46ca022c6bf1129009e1e3802700893a46018917a95bb1a8ca224ad38ac624ac8b84ac78d4a4aea45cc6a31d211f2e98688b92cea2b747c98b0315023f1456384dd0aea2b4c28f92d70f96120c0af8504a5af1ab496b4fc5a61a22e4b3a8add1f8a2b4c808c5410ae93f167c98b030d5a1b64b3f4f93953259fc0d884e9158e22e498685750a762b74b41967e960300f489f810695f3174c2e8858f076d2ae60d8916a91733e4c55c8465155e2c047e28ad320222a649ab881310361f0c3c188b91176147c29d8add0906460c57c864b22d20c6c8c648bb8d7a1bf413d8dfa9173) (ReplayFast.packedGroup 6 0x60e78982c703061ac4378884f0f6a15246168c3d03aa45022a4c6b10de2213c3da854917362e5c5d092b11731152635886f110a612de3ef9672830730c40c18c1f06f63192259c6c32a690b1e61c8c751892309c63682a988f60dec2bc849f0f721fb4008409f800e147c36084e709be027c33a8f130552318c50b827d04c62eaa154c66d0c5a185416382a91416316c62586b108fa1bc442787b51d190aa6336862d0c2a0aa45078a090d6211f4378884f10a61ed43e487df094214140b8856485530aa437886b10d6a466455642c7986230b450286b10de20aa642d885283ab4e9c62c409f89be013c93b80070cda18b430a851f1e26452c04f892d127e245c494890f0d620dec30786f11296213a04fc00709be013c8a585490cea1b0436f84c9097e139c336862d0c6209f48fb80011e2602acb64809f03a9098e0dd90490ac9075636082ad27f6487204fc6150a3e0a64ae4809f03aa098c5d58b99172e2a2458686a50c26548a131c26318c630e46138b370d4a184c76042638dc250bc5548aa315421a94a8141d5942e27b4a1789be813f4d5c34f82a92b85013e336863123ee19d40008f13121a013c0d0891b0156031404f82990ab6156420d8262813f013c0d0890d0cda18c478984e3013e1572027c66d0cea24341b780070c5a185428f8f1303aa013c27184e9013e12cc5078a05142e281c50486b7058d12ce78984b31872315c63a8c4908fa06fc35b87b30f7e12ec0869533156912ce13e84b30ad21bc442788550f6a1e0c0df8c3b173a11ec1a591d7025a128a259cc3118521adc37888550f062e648f38b24809f0754336867506de001c316861504fa147c789804f0aa6137c25988a710421bc442984b70fbe30b42b281bb1731229e2b4882198c630e462b81bf0f6a1f6c2b2874d83762eaa2b4c6b11862313c0df87bd17465ca459744b790a61f7c42787b5037e312c2b281bb173912ce5078a05142e282435882c78de223ec0df404f8cda18c48fb86751e26013c2b491a91235098e1c886c10b0e395436f41d58cda3c4c45384ed0ad213bc31891f7009e19d20c1cc5b188231d4618847b27ae127a003c675127a4ad4003818283a30c8453f4183830619b4316933d118a25d41e28e10830719b449e890d0c6247dc0008f13034a13244ab80aa800f0004336863123ee19d4316933d118a24f4486936f12ea0f147178f13000e39cc89281a7018a467448d8dff0d861b7c489803d02ee3822003c66d0c5a4cf44628975078a24f433a91f703060b1c72480071cd1060e336862d267a23144ba83c51cd219d4336862d267a2314000863123ee24f4486936f12ea0f147178183017a36246c38425009609f478980071c92098c0e88e1b0342246c05580c51bfe244c034803d0e463824396881683a3098c025806b10421c8c1d284b3096e1d2410381d103aa1d341124975a3ee19d4741828f0cea19b431690990c6247dc49e8f130126031448d80071226413401f941092af558404f855a927b19b4316933d118a24f44a390bb07863a0a4a3c3c5078239ea49ec6750cda18b499e88c5124e42641e0908a924f032c0ab8064918b0004336863123ee19d44628e7d12ae18b478988df2122246c48680ab018a39f4003904b122600fc10c9026923713a426f855a9227244c48cc2b925e1244e1c8839706ba106a486c00900365c3cb8e839691bf4a1433a4007800e129cb6448c58cea032c03281572121229e27784e70aa5027e3368675000213a429e9127018a027c2b4c3e727de014a04fc41b07224bfc978405393360e42027d1a9243d001e9c292f1000e08540068021072d001e36186df041e21ac006926080030004789893d009e19d413e8007013e4a5c029409f800e013c33a8f13127a09f436e88df285e46644534053914e50bc46f404f809e15b40008f13000e24f446f80a1013e0ce446283212161001e02784e31e2613a40008913127a246423d86e100a61194003890d24ee4d74493860f1e2d014e02784ef0a3e251c2ba404f81223c4c02789751efe56ea027c5690a3e2484029804f000224f4a5e852509b6123c48d49758ad2147c34a86c1263225d2789d1770c5e3c4c9fb866d0a3e15b42b4572f86421692a47c605291d5cb60dc9186ae3f161431a86c52e3e173a44ec5850c6a4f9c362889d0b9d5cae243944eae531e0c8f3572786024ca2b92c29d063a3b1ab52c6990d2a5a928b0c2892da13b8623e8e8d81e6128246ac8d51d193abe873916121c12346114807700e201d4039807d1dc23abc1ea815f11a15c8e1c49668ae4308a446c489d913a053a799c241047a3ccab8fc09d003618d442683b6a3eb1a8c8fa53ad80ee01d49d64f9f8d2e1a6c2e74e31ac8a08a471887589efb18349ad4f1f80fa1032787d1c521c104c67f181311ef93a267448f0e9d7f3afc7cf81751e3d5c7604e8099115a13a426f85549d831b9c0dc947a90f705d4760435790f60d5ab8dc07700ea17f24d7c4ad072d23564d7822911a95c6604d809906655bce362858d2de55c5e04d809906711476247851cae2b0e2442c9324a8b71b14a2d5713803e1254b88c51b2d721452b87c07500ee497ab86c5472459558e19095632bd154ae30882532a56168ab85c27b0bf148fe220923eae13147c98c47fba412174238cc7190ff5009e0138a4aae0f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c3f055bb8d8a1c02918d2310e014d560d19354ab072cac0dd8b0caad30c741948baaaa6b10d41f7534983324d240e5551d811e02640e5550784524e5a38cd00b0e323e0aa81c5e90ee20c4aa2ec2a32c965172200cecf08023fe276ac07d0452080c76a540584be0eea92ad2550dbd499624b849522154146317902b8d8e1bfa814ca77151d3f4e3098ca09f970c74870871b068d38860108233047209d412c4e1d87ce49d2040ce1d0102388410c8fd2810308740404e1d9f9a387410d8fca9a77007400581f88183183430e80c1110934a6ab4859e9a4b1b9c7914cfd88a2198a67dc36b07e933e6828902d04323a1a5e8cbd11fa240ac2b0902897a32f4467c82191fae15848274cf99c5e15847424bd1a80a41325aac62f0dfd2b6618e89838362391a319c63324c900461bd801092ef0e2c257492185460c0407f82c08f1f1abc3c7898312ca2b64490928092cf0a8c1809320924325944c189770d56349449089672d161834694496792ca2f7c5b1831b0d420a0c2d2496593061e3c35686ab0d0a1a9c42686ff12ca33ec4b3831b16aa2f4469d8cf92d1634a414583430ef61db418982272d1a08a467e54d9836246528c5c6830cfe3d124c1c6a9130634dc69dc68103e650a24c1c6a90d5634fc3578ae30d5a340c4c289831a712126151830123151e3e354878f109234b24c5d08320b60c3c7df48498d5e1aa457189850d5634fc3568d03130621246a4862d1a8a137466a86db105a1fa469c8d371316315a69cc2a32d41349e00a82fa909318543548beb05161b6c41987150c1a19923c7cd3b109218d4694878f1a4e180430a86811a72199440887ff0bd208a45b14d3985122f7a521c41f08360d741fb478f8d5a1e3c67e927f06362f942728a430362234a3c7c6010f1e34e426e86830cfe1a845e084e5201a27ca69cc78f0d5a2f423c7c6ad1a721e3c93f8b548f1f1bec18d878f294615d2a5ec2892cf2541c332478f8c021854224878f0cc54fae41786da9a73185430086810db620b43ff93ea909334ec3558d25109234e2a51c1ab11a5212635586ad19f621245b3500d81e63d1269dc6ad0d5619fc350863f0c5e34ec6928cfb24fe0c6c7be8be29a530ba46944ee3a01a3ba4769823b1dc5347e2908d1ea91b33ec2948d24a84734a467f8d48a8230684a8e540ba272156a9fdc6950d3a0be29bdd5b10bf1455e1d285be90034dec2be88009ff702941074d8f9b1a363c7fd44058c0a0f542029156a41b014490647ab8c261eaa9ebc61300fa4cca9cbc60129454e5630a968c8b5b4bc42d6537386520a740869396a6e308a4b67531f901a0ca40ad931f03ad4dbe19194b0a6bb069c2ad535787ce17f29a3c4171072107294bc6a52b05487e34d869305ed38c630686170afa38c25b0c27b26e1246e48d8b6106460ca44e9500da01a41541209014a01b091c11e900c933f10444cf800f257d0f861f092c2a43b0254106520d83b23ac28d4c13f0245463e1578eb0a26f09a41475129a322083a892cf0b251e0d9c2fb50bb8b0e16ba267c1450246048426184cf2b7d412621c87d38ada155229ac7d30a69409e2f785cd8a2e0fda11bc5c50b9a1a7a08ac115226e08da00ac5c3002917c637c85f10d3d3dfe37e86930bed35be15580e72c911cbe89b8112888b04ac03243ad896a0eb21dfc445077d0bae02882eb0d3e436407390e50931081e103872f1add039607295ca9eb7013406580aa9eab097c8874eb1a1b24d1a74cc09722353a5e21f96f89d27046417c4e8f881e5232746c56f09b5398630993d09cab02ac4679289087219ca4bac6e312e9362611493949b0f3ac47474b899cc22ff257fd6d917120c7457f4c2795ee2ffc18e8b8294fb29f454a8329162d29f6191832114f90746b6c832303a1132e26584c10d3d2d8648d940b1401246e48d89d0959b566caf6497b95260ca458a49758dca1b9c5b449579d263d524a5c94b1eb6100474c494b88060fec74b445d88ba359244ac0d5112924fe2a19288873300fc1cc493d8c5a5a62496d01b207a086473449299dd25b2c6ff491bacb626f2489c90d115d23167b794231fad15a6190832314f515663589562813f0f0c7fc4001800e027c2b686df0ad200049b9866f0c6618b4b648a49097e5052000c007013e1b7c486856d0872000478988c50cd6034cadb92850ab248341f385fa921b055cb5948fb9e86382410d8f3a918b027c36f88a7857222ba42dc20f05fd211e066884690431844886409f800e3c4c2b6809e8f170c8caec474d959a2d4c18e8bce8c632d8456b831d17b915a60038f13087213a426f891b0aa654140d0878a8a93120c25c41d5ac46060e319866e813f1b0434a84392252156ca8281a12d5d013e37086e7166d001e003866d0c5a185428f804f24ee027c27184e909de060c37085490de2213c2b495330a3e1bc442786e103aa283c5028a0d137e1a9423d8579103e0a744ea456995ba30fa0eac51f0de2213c3f481d51862221461741d58dc211ec8eb810d15ba2aaa0c1cf131872312450b953312f62ad204fc04f24ee001c336862d0c2a147c789809f0aa6452c0c184ed1e2607546318a17184e31b430786a3166e1b9c3a693aa83ab1524378884f10a61f7c0ea45498d6653620eac6e103aa0b1c8c78a0c858f1b8456e41d59836316430786a30fc1) (q (ReplayFast.packedGroup 6 0xaad9d5b31d0960b647991a105ed228e03a88a2b05702540549336990f307c6438377195560a604980a708e9609e292852118914d8e3559362b04b011c0248f76a43b487488d570ba13e5a4481e4f3384e65c2a391cf331d350b7eadc82de84ab01b412a8722b047034c23a582188ca19d420d80c53035607e0d895629a53184414181f31a51607634b869b0ba1606e20d8043082d6066308861319611e5630886071ad10f268a087950791605e2249674b02b182c41358138af24f62c08c6c90a761c02c07c51f221160361f392c28e3b1a64244848b0e3a0fda40ec4830a42207290bc2ab242d45ce2929172ae775cec1a25599ab325f8ac05c6091f1d60260d9916ab00f06e4c02c15f0ed5600e0af97d8b0031a8cbffc6092b7d49f618e927d2da55ff618e97fba7fa5b4abfcd7d92fef4574b6940eb82da05ac0b780eb003e029c1dc84da827b04f40e457f58d465c02bf9c76d0f920c543478504afe306840b557ef88fa1b9c7a2476b863a1dacbec57ed8d8e0d6c16983b8afd72a543078a8aafd3114433457e78f162cda8c3c51f2ce545f68be91869d2b52e474a9672af5b03248dd559982da03ac00f86cf2f5a05ac0b780a7034256640cf97c5077110b613085df08595f9603c92deac6b115471e520f8fa21f3c3ba88532c690ce619c826d241d5f8e34d8699023a03b2bf0c2272c6d190e32192c2a7e7057c23e93f32d751e369fd82770f194d169a29232a7130c6c28f9388afbf03b41eb57dd8d0a58babedc3212c6b58d4b174daf9b5e4652becc31d2d755f5e2a387310d8e1c04bdb97bca7a33b243ed86a506e61134563856b02ee4f42beac1b92bd14dd68769374afa73cbc9ee8f6eafa31a6cba157cfa56e45540b357cd83724eaa138c271083d5f2e8f984232d66107abe4c1b92ac55f1e2d790bb2d3d5f1611b82feaf87119433a57b7891e151cb8687312f6e145422092bd0b824cc2751cea317dd5f062a387310d8e5efe38097bd833e48c2bcfd6b52e212936bcf8bef03622932bddca4f037227f26f8cdf11abd5ee69f78514af6f123c2a387310d8e1c048e597b5833e4adabd9d3db184f132495e850a94fb29f461357b1891e151cb8687310d8e22dc95e84db27b618fc94a57af8c5e5c32169c54f05a55eb6074816caf570ca402d4ad78d5e1aa456b57a9aaca1aec585575f86422c9a64bc521089a1012080c455089e325a07dc0fb0202008ab89c60d29ad50ce3079432acef0344baf43ad885e0eb2a10c6b328410f8e1f19712ac8b181cb2254c58d3253123bbc7770ed14a8606992a092cb157c4b2535585da4d5294fc0d3253d46a60cb91a8aa8f1634aa345c98dda1722ac6c6d32b19573636396769f8b006c7e254fd854653f2985c6e12615562e355958a9d23013474848c98dca2322a9ec2ab2b99543e301950e8e43183c39052f38d424bcaa21c60328854f5630793d4a98b1254a6250f98dc643e23bbc7772a795636354958cabfb30ec62b85291895000e00195fc879f44b41e7841a9bcb121c6f254118a225042bd3c03906ba104c1ca508d8a2244aa3c6c6950f19218e431908caf4b1a4c34d9404af4709dc10957a1a7ce596c3b4579f836606e44fd579d8dce39fa970c37b25c15e6eaf487b18f624772bccc68f0629436ea5a8f229c5b06e4716479b8f36436abcbc52915a55e5618e8f64852b1b042a387311bf60a549ed57938ece0b32bc8c5292ee95e3e35d83a50af2080c2de578d8d4651ee145947aa9871f8422a87db273e530c2b1578b8af216043835789a38a5aea805c6b920155e1e2c585aaaf0b03cc39b57838c2244be8978884af0314a41948828aeff1aacbbec6111e45477e8ef90eaa513152c944577b8a4a2b4abbcc6bf1eda50047c5827911255dde3ae8252a817066ca05577583723c42bb9c885287647a267ec60b19f95dc60dd8564aedf08240f5576d8d1a0b32b41c6bb074a5a0a7b2c29d1ec95dae3528f44a8571acc19091e7285645c2bb4c15f29d14d669ac86d4aecf06c4af4500d8d4a4032bb2c0f311b95d8e3068e388cbb19741a157618c1a208abafc43b16c1493614e924caebb1a8c2bc860f225e4f624d0c9a12bd11c5e079871712d95d6e101904a9e233c444a957598912513492157578a764fdaa59c60d2965521e3009486800f001c8fd575587220e5c01c841a826304c472e52a188764a82ba9c0e925515d461f3816aae9f02ac2a5974da54e146287ac07d21ea094a060c28501815d2e31f92c2adf71b2417b96fb05f55d2635186a5185d5d1e2c6859104695d162fe85f704ea1952407c80f0cc528ee51d8674935f00f44d7544f8b0a513aba1c2f905f609dc894574184ee085297ac15f03620c748c392f52d755cfe145906cae7b057cb5d55f7854657daa70c6a50dce39fca7093aaae7745d4166573986361c12909c1b92425207e373829d103d5cde2a39735891e4c62b99c7f71f054e862bb8681274217e2b98d3570d325abab94d3610cd95be619086f4aa7748a42fe4c8baa7630d41ba8c8aadb31324b5b46918af21adc34855858c065612b65c6c50a8639de32486fc9ceb059c0b681a10a290ff673b83fd1ce93e367538f8cad43097c1db5699801a0074083565b84ee49aa94cc0952531592600e8021296e4c541cb55ed807a4982061c0c30105576601c9260ab7f) (ReplayFast.packedGroup 6 0x18fc8db96f122d118aec2e94a507de0dac75e862b186a5d2402785f90c2a44be40a8b988c576174ba4804f0c56313462795572e0518ae82f862aa16f1e4c638505f86f6617485b462bb0ba5d243154ebda94a0fbc01085f3229e45a23c9c9590fde1eec0df43ab861a445c1d58c251846307430483d30d565bcc60f43d3809e3c8a1d5c30d222e5bcc0278ebd30ba013c3c9985d30c60deca3e430d861a0f4c1d5905f217f308c60f8c1d0c1a5d2485f505f87a6013c75e985d07a65d2482f8979186242fe027912e92f361741bd804f12f206fa85bc04f03e644c282fd85d2e9230bc315cc691742013c333845118b21f84408883f0f7611f4b89861527ee213428f8c3f220e0fec8a043ab861a0f4c02783ab184a308c60f85b58c1a61821d5c3d30722013c1d58ebc87a7163431f85fe87576174ba4804f30c61e4c2ed86ed009e11f41bd905f30be3f0c85b83d30be20c3c18890a50df617fc85f85770b2609848d295ef216a16d431583aa8be32cd459786ab25c10c362f8830d0d7a45a49bf8fc98c8e08ca7e3c04f1f3d0c36ba5804f061a309460e977f183d0c362f8974b009e0c3475ecc4d1856314c62795571f3d0c36c2e974b07225d24c31830d164a057c03e8fc31f8e3af41fd87471f910c3623e837b214a3f0c0af983706191e4e61b9861186118ae3c9862a861b013c5998c7d18e20c343558579234960dec1b8b2eb0c761740278c6b18ca61863558f22b0bf42f485b85011f8517c6139823303d2079c2f8585d8c16183c6344035810a4f2401a84aeb0b302149e48037217520660dc8818a5f70f9c97d8518b0af30dcaae8c6aaf6314ec34c86930a2a17bca7d574f8372282a914c04d245159fe0e19674a9f714ec37e54cf87d65d3a990c5932d35477e1139394809f1b9c0278b0c9b5b18fc9f246e9a7ce2cba027c6e730ae2cd43718b310dca2ca402786890cfe1ba46d68b2b0a761b5441687a50f6a477c0d581b12cea275422484eb164a12840bb94fb166650343178b23299e3dfa8efc6e730ae2cd4374804f0dca2ca46d68b2b25e61e0c29d86e3166219fc81c83450636486cc2c4dad8dce06e46d68a730dce615c59a86e31662013c33f86d52072391c41a828b06361f7c599967f243536b68ef83011b59477e373855f30ae1b8c59886e51652013c27d84f92e6e5ec26d6c6e70546013c36481b90abe615c59a8dad039261741a2831b0e024c8428f91df164d61763739857166a1ba4c2dc78325e5615e02786bd1156615ac2cc28b1665615e37389d530ae560c0e48db6b0af1b9c3728b29009e14ecbab86e3166218bc5998dfb0636185414483430efe1c54b8948198ad6206487158558f460f6ac29d17f0ad561465cf853b1755441e3729106a413034c9044df581b6048a072c0e502450ff61fe8df49ccf15f473348dd8cfe1a2446e4d8188f65daa478c6091d910c9629097688217042c0c988f0838f080c0e34201853a080419282cc814311f480640918db620dc3c1940680a31e0ca58404d9b0202840488051009a0a3c45353839fa238bc10c8fd692534e0c0bb8928b09f185cb89578b8d3a12bab1fc53727b5451e18e963f21c138a630486eb0d0e168a212c425228d0d267148348a5c3183c9704fa38af23e8aa97c31d068904c618e81308cc7180430b8662aa1725bc34c9318a18715fcbc54ff78d920c227cfc6a31fed18a63148e832a5e430a2eac69b0d2e1a742ea950b1f3d251e2fb85fd04ea3d7a314c629128e39f2c26c63f0089612eb6c96a71bf521861c48860b08344b498d53b39492495e1018e48a1bf182c9d94f2d84223b362c581d90b553afe19896e29d334aec97590069d133a647444eab9d5605d40b98f2c9d573a6c0b88ecc9c8701cc7214e999d7e05dc0b88eaa9bcb3bcc0bb8fec8e531d84b22449d9a6a14946a941e38066495c019835b05d6013424e8e9921be403caf783b91e16155c04e80a9014e085400e81e303ca59246f285ff090e472c19e898b2136420c84f87290dde2e3a74cc42300660bac74c835b243a13841db521d9f160e5a24ec03322360d6c019804d011e025cadc83b9076e08242e294ea85d7013401881d9223648740478095012e4df417585c530960d6cadc94eb076d0bae0ec8031243a446c04a937d093a170c17580312236013404782a30d9a592c8e498410d3e4394066809714ce5724b79984b14864a42c25c0310e5d61260af8b9c85d7013401881d922361274047921d012a4df42e182a329d61b34b2582eb0e5f16a40fc449d8062446c04a937d03b2127490e43ad832212d439783aca37b01ac8de51db8a1a10fcafd4ee982be476a3c4cfe11dd205cc7da43818e561e241c04115896a0452200c4011ffd611e5ed8c130a5e2fa2c22c6a30d4a339256bc6ad15ad610e87284aeab8b0ca458e54eba9d65712c20c6cd23fd60feaf8983dab624a02c1dc16b01d947fe15191feafbf120c5e0564b8d3e3e5624b849500453e365838c0f063a2e421b4c3692c953aa67548f6702ea3c32753c6992fbd3a967538f8d1d4a100c7ca58238dfe157224ec49d0ead4a8e95180a930455fa630597e8b073161c3219744b06f1b947fb43cb86ee15e43dc87ed0f321fe42d083cb043216f2c1ac0a707dd60ce04980950a760b5438158318dc21b9c5ca582f974e06e462f4003896a))) (q (ReplayFast.packedGroup 6 0x11f4146c04f051a1bf21ffc04f104a1c5411643d388fa013c1e987e10dd620b43ba83ff0b6a439c5d445b5809e438411391e10f0a31ca1ffcaad2e9618fc1e88979220d0f4e23e804f0af20f4c14e86b922050f4e027986115650dae0278b33208e2cd212acc4d165a31a412a8c650c1a013c0af8ebc84ab31a4635804f0b6908ae3068f2282c309540b09749045630645918c15183a11f41b58c210c060ffca9983d28a0f22140f98283090b1ca43f843d396461af455083d3183e18d4bd0981d0ba6110c26296a087ff180c2bd804f27ee185497e43d3853a3e4a1b5c6bd0c5e2d549fb829b87a609cc0f48793085508ae12a86bd02c25d241158c2b185e183c14d8c3307fe11e42418c2906d630c431a93e70ed21314a0496ed0ba50dae5928b9907fe120c61483d50c1e013c2738a0506d6150461681bb104a209c7de91950ffa458c18794dc87ff603c1ea836b8dae4fda14dcb2518561af4317837d16aa4fdc0d383d3044e09cc9c383330c5e4fdc28f86bd16aa0c6c1b5829b0d0a0c0c17d810909921214614436b809e4e02115c25502c25d241b5822b07fe3f1c62843ff86f6183c42b422b86f6183c35e862f06fa2d549fb831b034e0f4c1138273066618ac11587e70fde47143dd83130d1e127a115c0110aee08ac2fb436b989a11f41b593e706fa147c8848c6686d7313423e8c6506d6319c2be83ff301e4fda1ffc3d50c0a013c9ef436b98ca2cb45d08c4d0d7a18bc5aa93f70636147c1e98227270e0dac34286b7062630fc3b984e7109a1f7c506977118b10dae31793f70a3e1af45aa81a706362cb423e804f06d6141c1ff83130aee1dcc2fb87cf2a85141e28f829b06060bec08484c9187e12160af946a87a749d4990968486d70c6c596804f15560ccc14e827307fe15dcb42425582c25d2412a8c15183211f460e8b23009e0dac9f3851f06fa3084301976886fb1da431a86c50b1a141cb6e436b984a307460f86ab06d6308430183d286d7013c6128c1d08fa307c1b58aa1121e18bcb44837d0cd90ffe401928d0ede0f44189822724e90dae3558579053a0daa186c6b91005095612a8c4d185631543079557009e436a12ac30d2e920ffc307848504aa30cc1ea857b045238fa36bc61523e912161ff860f061a0584ba4804f090a30dc37587750c3630c49f396dd0ed258dc28f83d10636089c883868f0625186e02794571045141e88b87932ded121612a83fe88a70134317866d2d1245dc7bf85f7242a1a4c5aa43ff861a0584ba4804f185e31ac5d0847d07fe319c30283d5291e442428f93e718ca1aac2be92391f790ffe635847d0c5e0ffc63293e72dba1da428f83d10636140c9fa92da87ff1aac229862f08fa4624416876d0f6a1f240df83ff0a06147c37e86930d925a141648aaa88a7013c36b437d809a1b2494092150df90c365968b29164a09561bd860f28f908ae15187930d3d058618687130456058460c8b23172e308cba4804f182a11f412a828d8a3e5da212ac04f104a1c549fb822d8c2a535a0b1c0f31405058618697490e1e058461595572e0231420b0c70f061a1c4c11585072e92250c2298c351732114c488891507aa013cc0a882523ea37a48b187f30e2a185430d822d29ba4fdc0b081630a3e140ca3284851852213461688072fd20df4146870b04a9250e387830d0e2630cca1f885788fa013c78b470f861a08ac2839749128630ba283cb31165a2c94594845386f60f548e794ff1d3108ae1868713045630941b8c04f2bd508ae18687132e92013c3878c2b164a24546198c35122230bc61b83d510ae30c43628b9907aa6054a968de923ea458c8e2837106fa08b411586150c36114c82f948f0a0e1a3c28f90b7ae720c5282fc16102c646aa229c453051a4bda42bc85718693f1e1bd97008e1f5d24186870f12861c4cba4804f104a208c3f6882f06f64aec0088c790d021b524bcc51f27c9250e6338c4d08fa057ca47470f96622cb4594847d2a1d0eae30a884c861b5d2418683ab0e1e308c60a8c1d172e182460c815b009e209494b87150a3e4fdc30a97128e1f417c5cc905f185e0c341d58943186230d4615985d0e1e056cba4804f302a4714bec8979102a2a8c34786151f8e4a0282fd05f30ba0c341d5815b2e923134634804f104e4a5ca3e91630a3e4b349fb83fb2de93f1e18d83148e1f0c341d589430e1e2c8a4a1c6bd2dca16344a181a1269a1a7a1d5d27b07553af694b851f1b590eae8db985d1d7a6174c3183ab06f642dc62943ab86f6013c7e39435189d0c3618687932e960eac85f45f1863a2ab21d5c5f130ba0c3423c9749009e0eac6158c35185e30c45cc89799f3e199c1fd91a48757617418684792e920eac1bd8979189e4e944ac43ab8be21c3cba483ab174150ce00e95168e1f2cb43878b248be349ec2f8537fa866400a93dd6f3222e5d2a2f8c5f1236f30946118c1d183e1aac30483d28be361742f88ebd986e30c435583d28f271a54afd91db24f517c6c2e85f107225d24c31837b1f86013c3c9970318e11e4e0278f9f02be313a2f8cb2d0be22c92387c37b30ba18ae5948793165d0eae6328c69009e60543b194092da60c0c555436b8e1e20ac8c4430dae92013c18683d1222e0eaca5283ef06d63af43158c191846305460e847d0c122e5c8d2c81529fe441a75ec6bd0d3e) (q (ReplayFast.packedGroup 6 0x1a143568c45091e5cdc398851518ee056c1e8860323ea209c30a91c5216d3ede116804f2ef924d65d3831d305e391a385c04d174e24d47db870b15613ede17490e7105a1db4bec90e102b6089cb56973108f231dc2bd881e98a3013c8f0470b8d9253ec380831b04f60cc4aa994a32ce91ba611683d3809e55ba1a8d2a72a3d0956116974904aa30d43858c3684ab08b402783d30dd209546118c7d1916617486d4255ae92013c3048255184a0d4463046e9972e4dfc5d443d3809e0f4c6118c7d05d2617479143d3845a5d24385860902c214ecba4804f30ae3e7c4118c730fd636b495d8c78845b05841168c690c1a31a4635804f1e460f4c3568c672e6e30fa116d74902c22e8460e8c6930ba013c4128715045a31641a8c4511c7908b6c2e8c6b18d2013c8f08aab0d9208b4a7d428d965a0a34ba4804d118e5a2c1a88b2e851b2cb4599828d164a5d2458686e90c12013c59587e10fb6205430a918727ed1ba6304804f09c613bc59389d50c5711ec806428d965a0584ba4828d166a2c346288b231f6e18ac59586110dd118ae02686c9251214ec232862b29f65034380836f0c7a0cc4964841e9f6f2cd45398f7fa1ce20b40278adc98a34dfc5924c4f85465a82315c53b29f64f9c3178b2f26c62cc212ad7490e15058612a974902c230bc02689172d1630c41a8c04f2f050c362bc8c5082c305841a882552e9218aca99830c954f0a0ca70430d9d320c345ce8c4b189e2a9c0dc97fc900f080cb9d430d809e11f4403830d17462a243f2c579053a1ae4101915b29fe1f92186c30d1d293a66026968b2e321da274acc5b300e2ab2186c47d009e15e40af8c51155260244df84e7061a3a52628c29d0d724904bec462b809a013c4638b2d2d165e0c5974161809a18ac0b0835104aa45b4b4586bd127e11947bf8e99173a313c2bc850703e634a462880790c5e096430d8b55083e4fdc33981a7072e57b44c3816b007e3a2274cc04d22da5a2c2778e99174627b444290211dc13a6623e8e991572283a74cc57908ca221474c8d289f27057cbfc4f7f989a2e842778ab9141918ae0b08255165a2c34026916d2d162cbc2bc84650c2234a403c841f06de18aa75ed6290cdd3a663f780790f764ce420f4c2b83b65a1230dc6970d360a945aa914f2d090d4612a9749009e0d446158b25185e30dc30886d70c3630c236bc827238a057c9f387690a3e0c6cbcc94e88b6b013c41193ab105e147c20cd18927ce30c21a8c25502c21b5c1a89749009e10646268c55173a312c30887e1037220b42da93aa88335d2420c8e9892cb20b428f89648833184420c4d89809e4f9c75e8c6f0c2a362275ed3e70dfa1b245564e99809e2e8462c815f1d2a147c29093e7187e319436386fd0c2a18bc9c98c66983308d4b6a82730dfd16d628f918927ce313a20cc47d009e10645d48c6102be38f4a3e88270dd611241b791630e8614242da92de8833013c20c815f252e208c28f882f12cb4f9c8c48ba2883311f4027947d10460dbc417918908321124bb48e3d0a3e4f9c62d4419809e1bac3a1882722c6057cbb485090a3e0f449f384192fca316a1a8c6d704aa0584ba4804f06a2184460c8c5512ca3c8a60cc04f02be3062614c4650c5e19b2296c58d2cd50d466268c6b02be11f41fc804f1832181c633862f109a30fc35686d5105a1ed43e48fb7037e141428480f50a5a0d4260cc47d104e3c5c8b1836f0a120f44b6f46d784aa5d245968b35161a184436b8b2b0dd306e437446d7965a058412a8b2908fa119436b8b29009e2b74416861108fa478478b918914e60dbc597841727ce0da489546d7965a1844594825502c25d24027862f0dae478453946e9809e208c9d5882f0a3e4624374491582be3b84488d31d2d751ca611385f8861b1484552425584aa0c3461a8c2f0c125d243948b988ee7013c5d08aab063a3df2186c25502c25d243b9830d189a314c5ce82890c12013cc0088150fb618548b493f70636147cbce96730362312c2778a08890b12147d5430d809e11f44888915174e184460c8ab1053a0c74b928c7702be4fccbec851f0ede5b94638857906193066181847d009e2094bb587ed01de4ca40f697692a22262428f897998ee5b946384943853a013c2bd822927360c6430a876f109a200c35d8b9a922b182423e804f104a209c3f69163238a057cbb492cd0a3e0f449fb8dfb0c2a0c6c9cf831508921a34980859c9223013c6348ba10c1a51da42bc31d26b5201e5d08c5902be602450684e71d2a148461f4773965a2ccc58686090e53013ca3b471382be5e22387c0392445095612a8c35173230bc387923518651c3e0278c2f0c125d2441288150c2a07cc3ae87ed0c12435c2cf822707ff15dc2fc425582c25d2412a828d07fe31346298b9d18a2182402788252e021d7438a836f051208a4871824f1bd211242dac07907a210621ffd74904aa0a34387871318fa182463c8ba92e4a2acc1ff85b48e270954387804f0e2631dc30195ea8e275d2412a870b0e1f31a463383d3809e1804af58c6a851b5d241b58b2c84ab5d2412a828d18a61c2c62a428d84aa1844ba4825506d60f4c146837118e618fc2da470b809e411a36bc04d04b21b2446192810dfa0cbc198851f2aa6441c1e89755082d0a361b583d308fa186c63e8ba907fe1b2414645b58d92) (ReplayFast.packedGroup 6 0x174c16d940884a311ec30887af174a2e8c2bd944306de08a40f988850fce1fc43f987610bda09441e88d828f5f06e4553427fae920584015816306a2070438587af04fe305c7e38c428f5f18d49f3876909e61534a9b83332f42025413685d3249e19c213fc27f08f65d2402788231e2e1fac1bd8885190d1c7e0268b9f124a3174b45850718b51c2e02686bd251214ec761870127ce199c2da8465281a261c33a4667833e059c24b97ce8b6b14ecb5695890a3107060268351005605848bb84192d1607021bfc60f262d07063089749009e07021a8cba102c20a340b1835118b206e41bf8c670c0e2a9a1bfd74902c200ac0b1835118b22e840dc804f062e106428f8c1d0c264eaa1a8cba10d7a14ec2718701187e13bc18d847b141a06c44d641c190461fac3db888506a1058e2da8c2f02c200ac0b184191866180c61b9749173207041bf45b582c200ac14381610056058c20c81c1051a5d2402785b50cce2ea46238c6118f211ec3018e3d1e2e11241b7841707a208a46f44667809e184441187e1105e1f6c385871f0c222e6c8c386668e3f013c30890748e1730f462e86ad286116d60b0802b02c6013c6358c3f0d5a106463384598c0e3c8a0e0c04d0a763b0c23293e7281a098427b81c30382233c33644198c5e0f9c70e896f03d21a4c12ac27316a9058e015828d02c25d240b18c2f182a183c61b8b992b7e20b412a837f985a06e42da42558a7610620c6d12d0bb1058e015828d02c25d240b18255031a0dfc2a393e708b1199e8c490e71b111166027974904fe208c41784592e92615cb808c7888b346249bf8c1e86ff09fc02787e10fb6208c3db882f06fe46241a893e70a3e1c2c3339673274d0636ba48161051a00ac12a917708b20632333c04f10463c5c3db86831e460dfa0c6d7af0c5e013c308818d1045116602680a9012e029ca67418d8f6e06341bfcc252562311a0c6c7b7105e439c8c4818d0d92313c2968351983e4ac462043178c5e486c37e86950d261b2428b933b2d0909566358c1d04aa30fc143c54727ce098212ac6ad0c2634920b1c02b051a0584ba4853b01124f9c1308cad02c6095213fc60f0c063082130c6c72f65058e026853b01123b0c0b186c9251253ec380863d09ee0cc4055846b2cfd0956656853b009e319c632857d0452470471f861507a208b698494fa82c7013c41188270f6e47143858163045243840c6caa125622a920b1cc212562310a044c62f0a7653ecbd8921b0d2a1b24b42933b2d5900ae0448c35185e18240b1822d051a058427e9749009e2e6412a88230fd6063461992bb2a2200ac304866704520dfc6f4418d986a013c1f3974b18623e7c1b7914b031a60a42a5835084ab022461a8b99185e182411681610d7a14ecbab87010c2a13bc18d8a05036252f20c6c3e7292a452a044c16307f208b41469749009e09541308933126231a45d38c5f305e18443f088270dd61dec8e28743011253849d5828704fe147c2138dfb08b60c6c0c69403062d09860b181612e92013c1308ba10c121bac41287610fda18240f994b32a22167c1138ba50aee4d5a130d74902c208b40b183f9051a0954306826103720a2ca704261809e1bac3b087e10ef6247c49182890cce205430a842922d25c3418d8c3d2cf211ec0da81ad1e8a11640bb87af049e098438f44778af21adcaaf425582c608b40b0853b2eae185427184ef04aa11dc5d38a13188a06c4079896d0f721ef43fe874302f2056c28c83d107ce401c63b495987ce146223bc22d02c20954ba48476913308a4a8148039ec23c32374c2dd2d4d11de30486bd0a761c0418d84ef09c6013c23b8b9b29b2281a23bc6bd0a761c0418d97570c2a11ec027939f089259d40d59195201a27b212ac4ef09c6013c6348c3f141a18343154163845a0584ba4825502c630d46118c8b30ba11dc5d38c5f009e60bca6f4477984614ec2718c4508f64ac43dc87ed2a1e25644bc416384aa18240b09749009e058c29d87e1102211dc027974902c2058c12a86090a8e208c3db86e90e172e5c9588b9a8dd309540b081630a76151c28f9749009e182441187b70fc21f6c374967318351ba69588899187911de60a8b9908ee30b20b1d74902c20a34116825502c6013c30493f70c2a1f8440886e9172e33f45cf46e9845a5d246fd831b009e3df20b1d3f70c2a182402784e309de44bc6fd831b0c12013c41391c50dd23c5c1bd8163182d1ba623c868f27da5ab20b1c04f10461edc23d92b102c63d1212ac22d2e9230bc5d0804f183a617463487e11022095462c847785165fa212acc1d30ba013c27184ef187e18ac506422d851a0584ba4822d04aa11dc63e8609009e2ea43748c610fc21f6c8c38609009e31843f0877b0e162acc3648701063606e4b3c470b809e209c8e2829d2fb243840ad82270e62145cb988c4708f2545463c46e99752182461b804f0a76600441386e90ef6471435386850e020c6c18a918b02e259e2374c04d0a762ea4304893b009e1f8441188270ef647143748ab30d9253ec380831b04f60cc4aa990432ce91ba6027829d2fb243840ad82272d5a5cc423c8c790af6200a2cdc6ad08f63c8c36a882d0f6a207c2cd914088ef1ba40b0870b0a3e14ec2a38c450d5a317cc1784768e170a34374816104aa08b4ba4804f0e1624d455886c91f6e)))) (q (q (ReplayFast.packedGroup 6 0x13c6358c3f0d5a3c8c08a86130c0e148a38ed0b70d460a742af86ed174a15ec4a182292736120c18c8615173a1dbcc2887670e060c6c7b246618c5e0224293cc2905372d5414d86fc8a4730746148c668807056c0af8f0118a90f4eb6b86fe86e3121c72a431f82be43ca08ac31f28120452128ca0b187a2aa40d88f6a822b00ac027825109c204545d08ba717522e6c304907486d7040cb934115926a013c33086a3022a31f4630860903721c749d593170d92530208ac9350cc20c7c08a83d3305e3fb218fc4030606100c1808251926a13e402786610d460dac1288ba7208e2ea2128c6610d46094463e8c610c120a2c76042518db620d441b87df0f060dc4c2e816304a21824b9b8933126260bc62f8c530aca234c1a5856b0a4e148c18f8eca8cc3013c6358c691742316436d81b9106a20dc33095ea926b100c015804f09d624d45d08ba72ade2ea249ac02b09ba24d41b586110d4613743648df69e031224b564df7809e57ac3f08a15188e1dec0d8834506361c0428f853b18aa120cbb4436b8d460daa49acc6b18d230fc50686ad03620a2c81c4403822a00ac20184df09da13a482f984b126a27b45cf957f03663dba49ac6a3126a18245998c4518be284c8218ab0926b24d46fb804f137e2aa40d894de926b013c4ea8b2b2b06537a201c403009e391c35189352bd61c72723cb2d17423164555831d0372391a77ec2891f95100e01584eb09ba2b64351861108053aa607689770045100e02788232bd61d9c59a8a15188e2acc2018f6495b32cb46358ba1141a2b645554df7863a013c3f0877b068a4434145982e9a4f23acb884c4f834e5244199471d809e2ea46308403262d09862a382608cbf013c3f042e7ad8215d211ec5752d8248c208ac02b022a08f417381c90cbe1b2409f81492e4e0a8c8ff82fb244a06640ec83fd01a2107c1c581f88cbf00ac11e82e705da07240a991190e3a4d242708149022a197c37f471d8d8a054232fd34905da4464a8e802b02a21b14324865f05821c040cd97590aa9197e34e869b2a9e25dc71f4403966a2ea418e8ab2875b058c3008c6685cf08f401584eb0ade4a6488c82e70e0256ec34b86c902a24d9c02f82c085cf00ac11e811509d64a642b790f11bf215cc0cc86f907fa0ccc48f808f0836107c1ae84a7071625e434f85ef204e194495e8d26847b00ac872815503924a6426e856f21e237dc30a81ab0636403430694bd17522e6c35681cf850a4d6208ac02b21ca030c08a81c90292055409f8153039e1b1438e84030e3a0b0c01590e5022a07240a484e102aa04fc0a981cf0d8a0bb488c812b08da030c0d5831b03320ff404b95a704120b9cb50823d213241b4806865f213d08f6479831b0b6600ac37d8015091205a47548efd075a419483d823d1e011c7601590e5022a07240a484e102aa04fc0a981cf269250649a482ed2232569c32486c52b76066c2aa84890f41073e176911908da030c0d581cf0d92100c18d909920da43a432f900c88070be4ba9840285db025488e41cfa232054610995a6822b00ac87280c309ba13ac2b792991bf244640a890f1039e1b14add8dad033244041fe833301920a8c62795a7002a12240b484a90e3a0b0cad382ed1d52426c7a69091022a4252878c70303320b520e7c02b21ca13ac2b78151253244640d58615039e017cad382130d9243c438041cf80564394275856f02a24a6488c91090e021a5436484af248a073c10a95a6a213185401590e5035643c618d90e882a34a646fb819902a2446419982db114d43a64a0804f201a52f45cb8ba92b162e8a872c4ed09d207227fbc6c50c7e1c126fcc097014e07126fbcff70e012506c2e82511839100e7798f4d02ea3efa1fecdf703950fee1fe894107f6100c6fc50e3ac0e43c473bc5450e01153e363854f1ced42fe197968ea16f0c74bec915d1ec9417e5968ba118b22aac61f8a0d20870c740dd93fd1ec940861f3974a926b18245998c7d126a2ac2723cc6b1742391c55541158322035408a500d974e234c63e500798b230fc96e8c4c9f8f03140414fc580fa34a27dec1f3110a0a0c976404d809a610a451c04d1145390e0268e429f6f0134b254f95809a3e52753c04d1d4d3d8602694ea81f7013407d42df809a0b7a7a2c04d2ced28ee0268a3a9e1b0134a9d4d39809a34e275dc04d24c93ac6026964887af01341eb4e55809a554271fc04d2bb538f6026945c8c6701343194e1d809a46e2703c04d1d6137a6026918e9b130134b4a4b61809a2d826c1c04d1ca933f602695ac9917013475d43d9809a0f62643c04d1c0d30b602696e0983701348e648cf809a233a60bc04d2c09305602694fc954f0134b164a07809a57da4d6c04d2b81261e026955292f30134adc4925809a4c52491c04d1f89247e02692c88fe7013496947bd809a449a3d7c04d221502ae02680aa80470134011471f809a4392385c04d21d10dfe0dc900886a306c41a5428d8b2653ca128c60f0c12308a0e0d00921c606acc0b41638c06182463b41618a764c62015c1c1173230bc0b1802b02c25d24027825118661c2c3018c2d04ff06e4a6f425197321af4027808908322d546168c1506360dfa0e0c02b02c20a1c1a8828d005605840b186bd25120704385871f04fe0f8c1db87af04a22e6c621850718811ebe31a87691d32) (q (ReplayFast.packedGroup 6 0x1dac30786030a5214940ad8c2518f2311c62a848f2d5d058e06b8c6b02c618440158c8117522cd43518ab3126e24e40278667035a31543f28c36835b157c35183290d6a199c985910d2a46208c41481ab035a06d412d84330f6e147c298940d2aba450206bc02b061a035c32f81d7126247742cd882d105620dc3b687c70f065aec0af8b9d2faa312a498c65f00560c348ee882d10561db449887c72d7661248ee882d0eda5aec41587c7211206c40af84eb141124c6275894083af00ac0eb84eb1269197e0158ab514e62a24bcd81b1037226fc2758aa881af00ac186816312621abc06b86d5105a1db40eb859b2d9e3dfc4b2459b961a423c59541d79756392c63140d7926200ac186804f01ae166c8ee81d7105a147c3b6865f2d9e2b744b2d1dd106e1e0c416804f185e2e847648943847e0d0a32fc04f165a2c945868ec92112183c0d5865e8b371a84015804f166e31b461c859b09ca312206bc6af061a24d48ee81d7101620b4415883708661db43da87630f06250414e880d2d9e0b3c166806b01ae09744a1908923ce42e45028e1902e225b24a1c15b2afe057c7cd8b9c92832c3485c89d4926b2eac4c18a16926300ac1868ab5155629cc54486a903ae5e6c28f8d25035606e43078aa9281a2a82478c3ed0bed20c6afe85250a5e30f232fd40d1645058e015804f02c6197c6408c6b18fa2acc59a86a30c12199c62a87e5904e1f1e19490ed238a016c28f876f2d751dce788876b0a3e1dbe0ad84308ccf057c3b9465f80560c343b786af0cce058c36a882d0eda5aec0ad87c70fca075c28f84310cbe057c629465f8d42182432f47e5b00231fa3e3cad909d6391a3b7c02b0f8e2aaa333cb2d166618246288a72875b0784b134163ae9200ac027866702c6320461b8c6b18fa2acc59a8609075a1dd440696cf02b6089ca9186150c3a18646398c790b1a5cc42ff955d184a0f443d543ad809e1baa0b1c6672e921dbc3f291dd105a0eb40b197ff1869058e8ee882d0eda1aa402792e110622034b67815b044e23c46118ec92e62058a478d1dd105a013c47843ad8eda013c6178c6915562034b678ec902b6089c4a09731075920c602788f115611f96015804f18da2ad463f86af0c123c8a3b7c02b165a2ccc3b78b368ee7209c8e2880c8ccf00ac18687e500560c34ba4804f0cce20b43b687e10ee618244188b332e7a314a418cab1300229ca3b9d74918d21dcc59647e5ae92013c6358c7d15662cd462a860924991f1e55a8ab10edf182471c46678daa47743578ab48cc318443068c68861b0c34544830d2ad22c32186d7e7063a1e2c55a418d831a4b0a13fc22906f909460dc807d1b1d0456351939880570c34a998831061a1af408a802b09da198424492890ede5f04bac812704fe0ea41288ba3151255fc10181f31ee109460158115061a1af433092892f8209fc41887e509da1dbcbac86670d46094420c86111266316c2838c5c84ff1af431a97a115f1094608a830d0d7a1f9401586610ede1f1c418861109da5f04093928909121a8c02781c92f9e146cb4f88eb0d3e0ac413f82508f8f48c43178b550666025413695b70ce5199e0938b0d165629cc4ea8b2703e60a0c0dd810d1ed2482c7b94661861a1f944188115126224d43e38661173a199c5444935861a137c015466192621a8c3e386110cc224ce1418ec08cc3316c6258661155124c6351804f161a29cc30881f305061bac8868755063643543b48b2e906304541868ba1165a20c444cd533155520c6141831d06865b443be822704521d9c63396d32c6e31923f2c30d09d200aa3e6c31d11311f1e9f38c4f0ed11dbe2a68dfb0e3b067c21846d7a7ce5c743bb46678cc23a545d1466182be1a8c02797f90fca120c5cd45f182be120c3e6437d87aa120c0af90870a110c36186837d18d618443518b3518c256fc3bd8ba90a4706e48f4430d86fa00ac18684eb14290df62918ba10c2200ac291804f06fa138483a8b9a8a470df43b785230c2200ac08a81030d42013c3f0882d231217c4b9384e10cc241d498b93bf1881198636481150056013c5958c5b0dae5d6462545f1822a1a8402787e1105a4624330931706361da42f88b2e8cc33144554452386fa1dbc5968c59022a00ac29186130c0e3074633841909c231340af90068a471a840279075262e30fc18d831d12ce2aaa1bec76f022a1a84186804f13da283450586110fc220b4350804f262e462418d8769141d0c36186837d18c22ea463586a3009e100e30894f086fb1a841868115009e100c1be8b9f0c222b740d9896527550df60d8837d0d8e1844350804f0fc24654416831b23121da43808c5b0a3e4eaa1bec61106f9100e1868ba118b206c414181152072098c355851f27ce31921bec6a3009e06c43f09195105a0c6c87591890ed23102186c5230ede00ac59a840309ba311c08a830d01121224b56853b0e3a4f9c55986c90ccd0c360158b3508062ea40d884dd188e04ac08a8c5509060c3463c871d0f9a2acc61286c908ca24fc52180791062147c3e3430d805613746238c5509062cd45d486a3022a013c614866106fa1b24639830d1565199e333870090631b24380940d066220c23b7c02b09ba148c308876f02291f363e68e9c8edf1a8c02787e1105a43ac8c48b2718821b5c362863529f630ea291c02b09ba) (ReplayFast.packedGroup 6 0x3de436a882d106e1db43c1928d16fa0c7487089432b7d4a3630886af0daa20b40f988b89ef34a343578c889dc315dc2d74e0d837254ba5dfc57d0c463e0a5d6cbad037e2ec256cce0d12d923f62c292c890bf0e240fa81f700991e76ab88bbe8e6b14ec9f241798a8a057656c87bc8217463c3d7892481731224aee843081234ef405c8a990122272a05cd3bd0d5e1b5441b8783017227eca58831d13c902e635786d5106e1e0ca0393bd0d5e1b5441a87df0e6a20ac3b1882d0f6a1db4417914b1636080405c8bc901e64f0c77084a117ae2f9423c810b1f36056c98f96bb2ad63032085c0f311fe23f439d86a1149a2fbc0bc97610bd6217c2b5815d27f902e69de8b1b053a1abc36a882b0ec61b4c18480b909ba55f45eb82d1059e4dcc0fd82030636303460087690d8a4e941488c09050a3de205cd4370d5e1b544158763277a2c6c100829d229620b447f88fd106a1f7c39a882f0da61a845268bef0bd6217cbb0856b176e042c21380b9071203bc3ce5437a29650d694695ea82f329340bc5403a5ba2e2a5a6d4b1063a2d329fec42701714fd62c2972aa7db0a1483653df8d42425e3719096a77f0194ad344598d5e1b8c22c53bd8dc6181caf553ab870e26b29d3c203074a16f29d2c1092db2526416741358d2a1c0205cc13528aa02e422d4fd584063f529cdc7e92df9383670697d8a2a7454c8e54c89a2963c8a619cce91912604c6195399909a2bfc21d8df92021198e22a8662908f211c9c9c3c31cd1436e309837321b5459e09396b7032e15d284bc6070fc1417e992972320be5c52706c171212d2fb61d290908b83459c7068bec85a70b4c2e052df8d3a4b7a539c69314e54e0635697a8a6f75fb48074eb180323ac2926c69724994dde232841e85a71b1c1695369ae3e1dda636c02b18d9463e2c4918ea6cf1a84c2253638916553a8e0c6e323811c6635c87189003188c40045e78c02179a60ac69918291a4635186909d630034758491392263ea29acc2a32be5399e35b8e669d47293430191671c1a3a8a9a6d08b21220f0484c50c5a17a43141e18e84a67742ac73983c321494c0634e82b126013c0672a83f1014e4c8c780533992ea57aa344c6892bd5493634e924d2d594c860538e949c971b14725531d8d3e43642559686a5b3184453e52bba5b24aec5644e4b87ae392a98ac58f29e54c2634e9301aa9e4b7a97ec4890a765efcb5652ed906e1e0c419871505124ef4b8952df854a24e44bb89aca5bb0a241a195732bad4b6e5eb879117912efebef8bbea5ab14ec9a596748d131b9c33f86890dc62d34bb289e488e711cc32952d38c325082964c6c51f6d4aee6778cf526e22d3a959c02106ca1c2a916c4830a5e5da27d0c01f07e13ab613c8ecd04193a2e0ad817a95ff49fc96a884c8ca710ec32945518aa248b20e8c1d115fd21ee7458ead10f63e8294bd6e3119e40aa94acf2324cb1aac9324f07a91a149478349358ba64a5428a869512693c260af8f08a51b18443038bf88c7318e42e9527b83725e7293cd4d10e15499635686af15a1490603e9240a34b1a4c8d2437d853a0df2610c6070c26308206bc6d301ad493e308860718cd493629d97b50e0149060798e9aa473124c3d752158dce1b8c5c550dba39e436a8fac60d0c0e31da8e7c689093d473614e827ea37317541d989aca2170a8c88551b78b4e38628d2c6990a765ee4a7d518f870a16a2749c3311d25462e32283ee81bf037c083515d84120bda8adc58528020d6ca42512f890e1614af143d38d920f4c89786fea2971b9c3718b1aa25f09e417f5127865e18f49405109870e442288ec3890b5144663098bb8a0bf162482f5117814a0a4e0498292a16f1a4c34d86992e86036c09180a5034642da239c095015211ca885c1f503ee1c7c9a051098b0a0e3c62850f59bf215d2879c53d0ae943ae16c9290a1d30ae4b2f50e5a0ca161cad250b9a70e4dea85bc58b041e487a5a9c6e716a5426e0d881b91495423e0dc95aaa11307dc4905087ab624dda83dd1c9084616c2832c7af0b12281a492c5b1070a249282fc58b1271411e0fb85b081f759841c488610b52162c07d503984d65b22813c46908c202aa806c097014e072a803c585140d3dfe09182f89cef1b241988e769ee711eca1e4f71a5de119493c98209edf18444114f6b8c0a0f540af95189cff1b9c9d594c11cfd3da6010800f03f13d9624384da9e0310c421f8e5483d307a42fd4ecb82b24acc2574e95a65a5af42184e5589121052725c71f0d3d391e95e851c9c7b024ca844e19894e1a7a6fbc62d0cd9363e244869e98a31c7c67e4c4fa6d2213a625c2f702820bfa61ec155027e0bea61dc2732e8d24f6b1b88f3127930e669d84989853125424b83f125521462491c00f124524e608289389847156c0d0851a964b105caec841a964717142654af9aeaa5b7a56cd7c3018a0f72539c6990b8a136a4c1c1a70155259e06e816c85d30ba4abd49658dce2b724a6c1c316c1250630990f4927303f401149378506479a49ac6990ba124c615596648fcb0824b2a47c79f2a38f2333c6e11299197e06d82fa8b3754f4afc453192f21a7a248d54704b723cc3c241d7a06650dcab941b5892239520d6c3292cde14940af97f3109d058e06b8b35156631ac0158c811752058c63081b90d460ca402793172eea))) (q (ReplayFast.packedGroup 6 0x8a45a8436d8b1e0db42e750a78b26388671090a6a74b2dec5fa831d15dd29de04a80970ca918c653b8630a0531ad4379979310a129de814832914ee2c4284cc6e129993c1e7839098a7134b6c8454c1d8c22184c60e537399be33cc2288c8c9feb057c7fa50a99ce642bc1e290aa9ce339c485483c521594b76679861919ed4b6e96d92dd19c930ce35188232a2244c43f5943f18651d363a6959d06420c8c53a53438d2648e27b9ccf1197a3dcc68d531f8bfa341c2fb52dd86e60ddc65852db86ea0ddc6464f3fa1a63cfa964c6a30d4a289a95dc1b303622fca94bc6992e361c7a946ca51037227fa086cb07021a34727f3c3c31fcd49e65a18abd19424bd45dd5267ae9e27b28a5c9ad1c42452a917c6a3245d07a61dc93f11e1602a40f45239ab8617da90acfab26ca35c28f0c6450e052e3e5c78ce4a29b1b943738b6c99c7338c699514b8d36429c4d650ef8dca1b9c5b250db8dca1b9c5b550c79aba14a468d50c19aee54446b550b799e62c1c6a393f31721429e1f285fca14752b428b4a6394c633b40508d3ca1431b9c5c14caf8c1a18443098cae9e0f3c1c69f85211a2d42667838d5aa12733cc6a38b9114d660246af50678c1a18446b54d338c1a184452c4ce38c1a18446a88b7f19c660246994929a4ce24a2800cb010c513d4e1d985d484cb59843d7425d84ca09748334cf9898e1a7a12bc4ff04ae33e2580c4ad16013cae03e95d490f721ec4384cff807e33fa794d001078a3ff2736d4252fa539ae8e594f3247139967358e6507860f1c8534e6ba14639ac1e290a09c2339b470849298b1a06d247dc92911f53c661ab887107863ad474d8f2902e63c620dac6cb036a008a4abcf0b27e24c6a07bc0d501ed252e4a589571ea53ca679483c31e5508ee71b8e5b0476393a842c4171e1618a2830c01f072d40ae26286289ef3161485b4f3f98fa30942288c609e374f7470843ad8c5a5b741d696368a5b18b42964e899426280c2288a0a90f73a2410c887a9dc315cc3144e6f83e62502736cf99078e3e42732ce6d078239ba527c4710c512886c2a872694372884527844f1435384eb4b83ee8183284c5068a170182283a706d4830ce135e664a8cc30a5e32826b0ca39148a14bc53745dd807e0e5227fc5dd09fd2886226845514410db634a836c9a3f24bc03a844b2452042cb0f4d19889624ba683c275046524be2fc85fb00ee48a248ec03d01bd20762be829d1039243e01e8396918f24bc48788c711a2247267fd549072d33a600f800f020d302612f91332d4120c641895fd304e318a2eec5dd1811331e34c869524f1179686390c10bca4182431d0991cd20f1c845480f8c32203a19ec863067a384c7324b69896a424a2f1ce690bc642625adcb5b16d132d697c936d27ed324eb538c89ad6e1c02604cf3f18fd2e3e5c08af527e634d25c5d66d088e156a5bec44d19812da66838d610a5e508a5adccff1a3e508a19ed0850782397a0d3c1a726ba02a419e4b4d8d465612582c6e72ed5167635288250fda0ddc2ce868b1e2d2b6622a969289ff13fc63d4a53a83e1b5240fd715018f0e24b1c90ef006e01fc04b80c707ee4532388ce770d9214eca7d974d08820fc42da8505803e059a22cc6c929f5109673b96cb217e261cb3f80aa864f122405c835d0a3508fe9a183d719f9075e3648700804f009c5294091a77a02440eb87cb160a2a648ee88370f0624dc54041d781224ef454c8ae90372505c36d41c184f21bfa056d78b058102465be84590d5e024419386d5105a20dc3b68783084a03ec0eb80ad25ba500c95d917b1d9235e4870823f23cd02b6048845916fa02b4193842503ae03ec35786d5106e1e0c4198715105e1a8427285051046070490a45058d5e1b5441687b50eda18343888b8b15b234620ebc09116fa109407d86af064e1b5441b8783105643b441687c90f6a02b422c846509ca075c5a694b123d20c740d58b5b281a11ec4b6851f171e59d40b8850516d1109635783270daa20bc05684590d42109465d88231c721b9c5c786af19761a8436a882f10461b9c41b878310661c545c581c1838225d2212c3270d5e1b5441b8783084a52c418e8b3e884b116435786d5105e1a844118e390dce2e3c343809108b22df405684eb0d5e1b5441987f9105a1ed444e84e5009e109486d8c93274e32d2212ccc7274e33a2193cc8908b21abc35086d5105e0c9c604914b2ec10c9e35786d510661fe4416809116fa03ec22c80ad09ca11945eb92db16362e941b7881f26ee053c8df8c010ce61854b4140ad88b21abc05686d5105a20dc3b687831e3647841938b75063a250c87043278d5e0c5636a883704031e0c29140fbae4603ea056cb7d1c1a11643578091025624045f7914b16360a7407d8bc91e461b54306882d18121db43e480ad04022f940d691a702be30345eb8315271252e2100c459012224045be86af01f61b4c36a882d0eda2c6c75d931f181a5f5c27840ad8d5e2f2436a882b0ec6080441987f9105a1ed414e88ff12023e2c60093910406402c60682d106360c9c06c881f09621b1c81592970e021854056851f0b7e10948da481f97921abc3508bd725b611ec1b78ee1103d383622c86af19121b5441b87831e36478459f8e0d194d3c6e35786d5106e1e0c373852316e932263578f1b19112df622c86af0d42) (q (ReplayFast.packedGroup 6 0x55266b48d6b1aca4a5c9cb48c9995a32c46b48b811a6a4a5c0af83d5119152465fe8d6917025c9457a5297a52e35a29a5d34b298e346ca488ad4a317462c57a54178912505c99654918bae2d7a8e6ccb11ad22e0457a8d35239a343213fcd151a7a09fc65c518b9ad2175c5c04def98e630dc63c8617292103460688dee842b403410a4b138dca1b9c5894ff597fa30145dd8bdb05522f32780ccb117022bd46a98d3500fa3fd22c9c6990b260e542574e558bfa17dc323913c996f3c0465b8e5484a30724128423d8a7608f2468c9b111b2253c468897e9e1f3c3c4134947928e17e40568645260d08f6a9b823c90cf24bc8c585fc8273219c09c886ea8f351e4351952ea8f3273c3f081b128f1454e2499152aa874654a3d8f8ca48349044ff5463826e518aa9ec07d1919518eb8c88d9027222fa790d6d924613ad675a8f211d354e968a68acb19a6332c6768ce516a24d2caaa8691853a1dd4348534b959633c42eb8b5092d3168c4b485791ae10856890934a83830854ba081c09f43072454e8fa11775094612889fe9f432f6ca4a807d28c53a7e3739316985314ec6fc8c290b6a14547d092a888a7114c97093a50d265a126f5c07d1d3637ac0978e9ea08732a45a18abd20863252a9dca9d17762f6c58f8be9239a302aa9bc56f269549065dd924117990946511825114a15456996853b2a2954d66bb8cc1160e34746a391cd172154be5fe85c12a1d54b60e486a30b8236d2a8fc6952d595466351948b0dd620943ba87ed1fca4f64c09857b1ae1545e37386e3171943e66078bfd21f23012a8ad01d116d468688091a10dfd543e69a8b81300a2bd24e7ca51139e4c5aa57cd531aba337ca57950e9f9708a47e54aff95fe49fc2a080a724650b9eb5b8127032e0b9aa84c16b032a0684173550393fe2c7c5f48bcd30122fcaa7fcb79063a2bb2a7ed4fd1ef929ae5c88a6b181e2c1c68e90431abd53ee119914f014a02a432394faa9fb53cca3d48f98466453c47c80a5015253eec118704a9d72e4453594eb181d53ce0d889cea9d72c1c97a8d46a16f3e3485b4c89801e0034323864504660fbc2fe46e98dd23222a74c16b033e0684380526ba29e09cc19980213069273e4f4831d139d3a26309860d19810fa61f486450bed286e93586fc8df3286c74441a98c8e1bdc37c81a90ae953861c38938a9434c84a504f318e463cc2731d0d91cc547861f796c523c1233e73b88cea9bb59d41fb4b7f8d4220fc79187410f761a0c3558b7ea43f5c5c90f54d98c6617e2a52c611294938869148e2100454d0e0a48574a0e341c4b2c85169e1b008c1f68f0c91e324bc03a922911e2008a230c62f26864b8433986932c3a5a121b1c62f08ca1184a6b96850d262d541b186fca9af44f48a780a529a3155490d5343a5c254d49a154cf87c6165c9f04fc9a4523f2434f802122453f269148023196e17dc7e485fca99b5664ad24383870632dc9a35499915a5262967ceb321de57aa5a5d2cf0db5237636a8f2310661a1c37388dd0ff216ec5a5543f888e5d12976d43f263d2dfe2508ccf178e2d2cb968cd8968319fc3738b4116fd4b3e41788230dca1b9c86d92ed16253abec088e770a76116419792cf2e99250e757831d12852fee5fd8f22a9832b0453a815f0a114bee65787e0959f0244567973721672d9c6a84b638c222d8a6a8d4c117f61b54791882d12f62b746a890b325f5530636d95eb105a2b745b14b678dca1b9c1bf970516cd2b3e9328dcf0d421b5441687c929721f844bd8add1aa22d8c8598adb234e2b3aa5cc76d01221a843f0897b15ba2d8c97d94adafb252b48704b638c1a2dfa1bfc6e70dca436c589837f16c535463068d5090331b9437390db16722c4c5b1845110314e9631796890cda58740109534a5574c8c95596c12ce94bee3068af2853718bc36397af05354b86317829a82c314ec0b092fb02692d065a092e1169d2fee35586af15e219fc35586af2ade2bea4bdc60d0c222fea2b4d3a50ad225ea8a3c5790d461f84375877b0eea451c91754ad844e056cb9854a58c2632ca7accf591c11528e03e8d8c89af3c2c45b95ef09ae4be2a4cd2291b1d525695d89fea9231a9440a42c9abd2558c3bd86150eda0b24b4650f9a1f2302aa47c32106462a0aa46c51f28ef1854a854ea595ba20b24a5ccf116a22b2c2eb8bcc87f7252c1fd812f1d4951ae256890ea8bb3c2c2ab85f6a15f39cc85283c7215d3e267a88f89025a3fcaa2bce6d1235510e2279526a87f0074b88543d9ad63df45fe5437899613daa12cb91160e29ac67989151a8d508e52d8ce51a6a2e0455c8bfc835315cc0d48986821b04345354f1b94d63df44ff4e6d9cda3c6c704541f9ce650947f95417a03a5e7aa01d36d086e19b27e0c8311f814fce0b280eca74f3d4477b81771fe548de70382c099d348dc03093f2921f33a44874fa3904a3e8c9d353fd8c5a58dcb0e866ea7e711ac33a53e582ca145a7e0cf4f1fe205c47e053dd9c7a5d329d5d33d086e43d687a83bca6430e3c9d5422f845e15d2321c58d0c8644f42fe529784522e02928d297095d417620f841d3052033470e4e71946639c280ed46d24a24c844754fe7825205627f2d3dd16853bd67118fe71fc9090682e901d04823bd29eecbbb157a175c65e53bd99e233b43118cf6a74f5fd46b8458f99e2) (ReplayFast.packedGroup 6 0x1e0c11592298a464ba4a58422ba4ca1b5441b878306fe08aa8f0c46d1e7e0a2c83c4ed782aa055c47d4325a29a2fa45e68bdb163e2fcc3ce86a50649050615c81408f971f2c5c64925840601f476b48f999a62b2c6768f9316a1050606392f1012225d4a39814120be5524a2094d50b6105060a092f1012251cc4ba88d12a7654d447c95490d4a1bacaa187752aa2249430b8814924b06e46ae48f9a61a0e3c2d586990d26322ca74814501d9217e93591e082830a44275885f0b6216ac75886990d2623e410894e9028203b44928def80e23b8a0a0c141115d217e978809109d65524352947312ea54eca9a86eb107e1dd43dd8fe5269651cc6f740c7a452031c18482c110be52ea68ccd3b1a31217e27c853b10be34ec6148465281a4b54a8ad2a92a3d30a6044951509ed217e29d8ebb0a2a30a442f84f69853022461484f711d6118cb3a5509aa964cb2a6bc3e725fd52ee18482c12452031c27b829110ba4cb421195a6a45301cc038808f013207141848d869ecf2b8469e8b6d1a86080c114902e993b52ec3098607037e3272086cb911a8e04340af8f66a2cf01f465c4f8f8d0a09fc35b86b915a917c66848b791a5635742f88ca89c630a147184eb7a452219a68fd14d1a1234ac2418aed1ab22de46a986b9053a3e3a063c0c709f130ae31783e91a763da46158eb706c6003468f4eb78ce646fc9b5841f007e24ba1f4c62f03ea161cb46950907d2535a615d2e108c21a4c61542e7ac723da2063c0c706120b047b4963909ed031e27b82e706120b0442e956f018e0c240b191c9077639a4a60954b1d6d031e18482c103ea07dc3d780c70e3e44ec9c591670ae655c409392852b4d55c6076816b250a23ea8b3c67522ce4a14c1d556f86120b0442e82912392569a173c2e709ed5426230859586c65a14b23913c85cf0c2416082e70d321a4c2c38595095e34ec91b42e786120b04ab782e703f234ec018803f006e05b42578695280a058ca9b8f1885cf0c2416081f70f5e013438f83890d3e114c17395092cc555be18482c110ba00340ed9685052244ecad34fe987aa3fa256ccad902c554be93f8f9b033e4d128b0cd6b252e2ff45c0916115e92b668a6952f0d462b629f2d3e524613bf66b592971aa62ff45c08af503723bf2212cec308b2109431f87108f971f2cc018d42aab3545c41f87bb16be396401552f5971a1f2c53492f51a8549e693c8a22aaab5b2c3629554a87b3f0ca1e50439776410c511491593fe2a7448a8b1eaaab14ec2da97bd2b7545ae2e089f717c22c5c8b58bc4a42b183440a50c18dca1b9c4ee4e27930e106a313c6270c06389a6b4c795104643043f59215170235946b482891c6155265a88acb179a33cc2c79160a3172e447c68ec71aed1dc65fe918b0ee25522a9cd64119013a4e3648e92a98343c4c105463a6ce52443ca9365229a00ac1bb8fa283830a940e09308a6cb1e549b3951716a22b2c5e6858f1e1d44aea8d8b24a1e344ac1fb940d015218ec8784e79a29a4d9c5fe8b811aca339457a918b1ad2510435c829d1cf107060e094629f873f0c5fe4d01a29a208c680883e9b47453441286eb0fda1dd46d1527b9cc616ba7cfd36720ce20943f68f9f17fa30149b28c0e9f3f4d9c83388250fda3e7c3758775298249ec4c48d72a4f74d9457e8d59063a0a2493d54c195ea52b4a484f9f970e2e049b28b909baf44c45fe8d651ad634346a983a51bae58d2680c7b70f9e3e7ca6097ef12da3402a60cccb19a6469c66f4f9f96a225b45af4691a29a35cc68e8b9119e635ac583934d08f61a424a5d551229a00ac4a58f9f06ee2d44565980319a5368e9a68da32ab22ff29a6cb911f1a2c1cb9e8d46971f2ff47e18b8ea12700ac9b3914d104a208c37587ed0f6e1dd46d18bfd17b639645e64da3aaa226244a5cb8115ea600c69a491182060b0498484eb271d105607c80ff0a763b0c0a48c8b0aea16bc20793030829128e4b380ef06de403c6d18911229a208c37587b70eea252ca2084a292230dbc488900f12ce368c077914d21262f6c6c08bcc9b471a945a88ced1996334c61b83a502be368a849d14d104620fc37588150f6e1f3c3ba861526365a341e882272b3e555425195a12981244668e8b911f1a33cc5838d472282057c4884a63a6ce419c8a690932846298ca9c8822908f42448458847269926b634d89ad071a16ba55ccc0b171a350c6788ab914d109568d08255143553ce426927f0a8218f41998199281941c6aa194f31ef92b66833907113fe2c7c5f98ad9181d41c64e781b12a85245648a8be884f709ec838556b85a6132aab4c8bb0ca1558e314802aaabf1a945e252e996ee2fc418e8aeaa5b74ba434f4f338d261a5479990709f471a8c7d15239a5b6615a709ce1324714816351920497132e246b64f7397762fcc5e693d117511c86a459517104e3dcc8e28fe50e42252aaaed2db2a7647349d2944109461ee43d987ed238a3f94c099550aaaf5f1c2d780731915554e34a86930b5e1054a5b8c1684ff09fc5c34a1b8c5e286c5aa42a9970e2d7c5a18b8105522d42958cd1519da4ac465c52ab8a764aac28b869504793be601592db1df155465c38d3d30062bf223bc29d08ed553e2518cec8e2745346588bfd170235ac57a8d351f861c4cc0a4fc397020c7457a4ef99df23f0c0b981491ff1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bfc148885d011649dcad3841305535eb405ccde51e99022e97f858709d6266a001c0c70116000c15480b90a96106404887952a2e0ae426b936726ca5244390896b953a30145ed8b1f053a1ae42bc942711091c861418d2503723b04bb98b8689af024426b815502ae058c524896b115e09f4684879516be06e46da8ec08a9702e415480c70116000c2a5936716820244a4881f30e4134965bc8b5f96be35725a0c0c70116000c1548b411a4a37f415c8317282218bc74f815710f53a7e7e387470ce537f610881e103ca5a12692c62f26920bb48af921b12a219ca5a0c62f24ea17dc34982548a97505c18b862f0a965a24336854381a611ba05cc0c70116000c2a180b892334af428d85190a9a5afa3f1c951147502e6063808b00060aa448c84f100064cb4b1c815502ae4f2415c92f10172056c9e384892e22007411c82110fc62a746028b1f17763b5460547e3968206e424488b72e22147c00e82112ce6020482087e296832bb46ac97f916f12466048862f2d1a078498d9859062e05540ab82b9282221ea193d13d265608ca154c0c70116000c1488327055223ec048947321f24584a8b8919265a0dbc7d148fb85520a441f38b4111f624645fe8bcd153a30145ed8b1f181e11ec14e86b90dce602a48cd367123250f40f98f9e96830aa493286d5105a1fa45a0897b1a4a2c5c4428b1896830a44a5c89198506372247dc4892e22055c00e8d3b12490aa61488caf123223ec9b382a90dce208ca1e87eb0f6e22149584919a4ca1b5448c882c924b084445749198d420a4447d92fb16820a146e448fba65a05540ab92452792084447d4327818e022c0018919012251cca8b832701f6552435287e10fea118c0488a9d180a303ca928c0a88c70244a8b94732a8637c40dc94ff26b50c9e14883270122545ca3982912a923dcc35291e11be2550a193c489265a0c9c0aa8157279223ec10896c9003a37f20bcce89028233cc7c68b911abe1a9474f41419d120a2c0a081b91c5a0d2c9b984510ef61a94adf8b4282832bb46ac89251951000e27e812b0abe14ec2758141011202440bc846308ca16d499f8ed7086e0e4491c90b51eae42f47c8842f0322000a76bc465234a26520bcc1552ce90506275814102f20584015849781225524048877106ee545ca398fa282f30a4429d81552cea60ac3a382131dad050629d8ec31232050415c810b0b56125c34993e4828314ec11e81550d2a59d4c158515086a11c432898328117050404581791a0317c404881631492500c6808d09953a301440e8bda9a031e54141885f12d62d7c76081b90d46543a5afcd590a0e354a4b5cb87150a2d7c40ec3a52eb517c631796890cda583494280d324c653421f4c3e9012225d43ca953b1e021a8c2f8820184021baa1f4c62f25c21a4cb4285f724d6486c21f969b0aaa0084052823282f30504063837d07d211948b6815502f250321f4c14101160df4048953b07d239e4242c85f0af607cc14184851f8a2d0a1f4c4eb018d0df631792ef08a5022e0a080c701160fa4048897506fa03ec4b58be9179a2a746028bdb163e2fcc5d48c0b0d4a20724b5c28312ea23e4352885f0c0e25ac7608bfb9a562bb47c98d5892d72db45af8b790a425f3242fc85f17190df604580c702820fa4048948b2a764d4c141896b05724cac10888f90f961a9442f8ec1045234ac5768d0906fa32a24b5c943261a07b442e80912a760a0c3e5885f2c8a08a43ac9163238a3f94870959f15da4e8c56a4943812254ec1b7896b0122250a4b5cb6d16862d7c5c68b79192e2cd24a1c28310be08a4b688aed15662af456a8c9715c1217e4b58b0287d318bc1f490bb2d1a4c6c1ae885f0a8703ec278408b8282031c04582b912860554a06854317f60e14a604bfb8b5e4094b6f494b92d62e324a1c4650c5e161cb2390bb263619cc109915f08264ad494289428117031c0a0894b011613ac1854b399672217413f4b39a656580c108827f850623e43e58b39053a25ac2eb97f704fd2ce65598abd15c22c0c1b98f0892d7350c7c98d708f972e1c5428b6d16862e3410183d500fa40d47e38eda861754ec8a6948b050623e43529441104a1bac41f910d0eba1dd43dd87cb2aa23f947c7857d269601f48818b350616093a4a5c0910c5e161cb4681e10116119415c96470ce642ec8af928512d64ad44a1c16b10f5022e317931b2d1a161c935921b2d8a022a0a0c14112864534833894b1a3e11dc59c802a88ef45345f48bfd153a30145ed8b1f181e120c351847696732ce46b98df12ee635aa59cd06708aa2ce47e19526968f45345a38bfd17761a8c0f9894116c70a146074b47a0ce45347808b398d4606e4aa1494b928645340a080c709d64d9c348943d16724d9c4a54b39953a30145ed8b1f0f3a11de0f984769297419c8a686eb0eea252a589c97b1e452bce6578f22928749940a082911626436c4a1897b2529250e86d86d51e4620dc5b187830c22250c5794b138d421b544168b39162625ec3f04b398c1a0a246e48bfa8023499436a8f23105a1b9434386e721de1fa45a3801116712fc65f88d47216e52746af4bf197e218341924bf1851618348a688f90d4a3404412947b02ee5dda115c09124ca161c72a83d10daa20b441b87c90f0608ac1bf8f230c1a2f645f890dd17cd08ae93286d5106e) (q (ReplayFast.packedGroup 6 0x11dc7b386a303164e9434882892ab2057c7da418b800605e4048829100221a7434b83a92aee07bc34b9537038105e600186970c360a4434e83a9055a0acc7d4401188a6000c34b801102f20244656818b04564a24128837da6ce0df2128c091054e1a74b8888eb0562040c128422b8316004422983e8831700440bc80912a2e114c77e9519005505e6008845300061a7434b83a90c360a440c5822b07d605e47d443eb85221a5cbac8fa884570ac447d830883170044001861b08a632bc1158b471a3d00462298003249a004404891cd090a54ea008c003249a114c152869b0d2e1a7430d94fb052200441f5847708c2062cb9f869088c30adcb778ee287d7118422980030c3649341f544618022114c001861b05220a94926869729f61a741d4869b031607be15b8fa8831712bc4a382e70bb9004622980030c3632bc14882a5249a1a5ca7d85db054e05b434e83a9055e0c242759367002211dc8a686910e260a24886947b102a405497b903720aa3ed405e842903de01240c5445380060acc229445da66a207a229c69b0b55112e1ae93c6883301f464a405da6ce2ff458f8bcd0dce25aa001c00300b9031e0638c0a88275524352846287bf1834193c6d5106e1e0c914425183925aac07796ef208609447d081b100fa3b120d4cb010b5d017602e84f082a30244581894b1815022e15f905e8007000c02e810309f101760458327000606a429d805d011202440a884f7268611940b183912711054627584ad2756211c0b1405d800606a4045805d02c64aac0b0849680bb0a440d4853b064e000c27584312646029402e81508353000c15f81a900060f7c081808b01de058c209846525de60849a1862f0dee546a209c453012255721f5ccaf002106a600183df0206022c0b1849700060f7c07f80f902060c9c04583eb11863f241488967027605240d4892f03c23ea21f5c9672dde32bc1c880111df10f7e00182bf00060f7c1f597c325de6084b0692830c5e4b121f5c08b00060c9c077829107d6024423b973f29d50fae0019259064e104c49681e12d5217e21efc327000603bcb7783df08a610621efc003064e022c148841307d6058c92c83df087a4004888884688271a6434983a91f510f7e0b185fd0bee191c9b68233248a211a045c003082603fc08180f901160afc20a83df089611948b6934319160f7493d92830dee19ca225c3df0122000c209808b057e10540819473094616c2045c003082603e408180ff07be022c8d282bf2aae554c98e408b8122545ca45953b11f21a9442f808b2a6a4d4c59c408b8506022c41244138006104c15f905f09ed104e193800301de5bbc1ef8413083214ec27b80e1020a0afc58095568833024493c953b26a64bd4141844b1102589420c82290f95106676f841920ad112e8358ee508330f5413f4413a5560fae14880912a2e522ca9d9535051636f483843df80060afc97843278576000a185c5f1064d04a60f9812912d109fe03e8ca083874bac74e4129910a1172063c2850c2e199440888130ffe1fdca8395251509022e38a808b0cca08a430b8b8681171d743fe824f272e459a001c0c700060b0404581c304fe4d9c185812901220df6a8b9365292225ac04887950e410c9e0489462825334ec3178c2b062e34642a6803102520564176895122be19ca185d36703da05e456790671b46373c7cf417990ba4e2c18581791fe90c2e65792651b9e3c8a13fcd3b04fe0c2c6808489265a5c44207867523ee4a14030915f1fcd0c2ea8483e884ff3da469d81ed04fe058c1dd830b09124cb4b88836f07ce0244a3995171bad0c2e7b483bb052221740f695a72376025414895a714ce058c82e836f2166419c8a68dd684ff07b4a84827f012243e4a8b8efd0d4635a213fc2911ed234ec42e95a70062112c0fc80191d6d08ae932881915e5070e04584f10386000c16081f703ea022c06380fb2c7208ac9e3827f091222b499688b7123246dc3f186f70cda19bc0698eca84ff02444688943009908ae2c3968503aa08ca0e1c08b00060b040f680c7038603ec1158bf129ae09fc154cb91160e33cc14e86a5231509fe13f8c05163e38c4605427f85220a2c11ecdbd08c508ae04894d7045505e614881788387000c160938b0522217415495a68117000c16080c7011634ec7b481c3047a119413f92d52a2a59d213fc46506fa43c42758af8847b031c00182c10116070c7b48d3b047a14ec04493c726065c4211ec0c700060b0404581c310ba0df404893532a7613ac13f41c39ed2217414881c309d6569c53394392376119c20f41c383da070c275823d01221dc4a8b8caf186508f68d2853b1a7639541f5823d0d2a5ab4954816701264cda0e1ccaf03da13ac00890928117000c16080c703ea07dc045830b08ca45b4c108413064e14ec75d967507be070c28b4327864e43c2209c465003e0d749bb8a67244608ba185c30b1d8614ec75d80890a2e145499f93c7003e4aa40b38159012646ea185c4eb10ba0c2c048935304fe54ea0e1c1c323ee390a193c5870b290c2e27581f50c5e161c230968d003e2514193921b012a0294b2391bb025215c40ac408b80060b0442e80c70522022c185918f2b4e299cbd691bb011e0254049809708ce5374713430b811613ac1858ec30a763aec8d2899b0a290c2e048830a8117) (ReplayFast.packedGroup 6 0xc24363884d24fe15049a296a90126085404894e904aa020c0a8822920ae3ecc76f90590a0209fa10acb43170e2a145b68b8d04060f5481d4137818e08540014131818e000c26e8131050e08ba098c009011e026404d813722ee54748d6809106120ccc48488d9117e04c444d422f818e1ddc1174239963e4c5c5bc422f8006121c36383a9018e53a426e83090392095410a809100ba08ac0bcc1c902f23e947ec8dab02be0c3c1888ec71a8508ae58f8b87150a06e47ea42158d8e286c828862f04da19ba0a0cb1f16862db45c681b91fd103d60e481791f4a3f646d5815f061e4c5c5f440c78006031c10a80f504e60244a8b86271f1a303c6b586a3262e357c26e822a81eb03d410a80c700060adc0a08b071722303c117822b9f1a54bc27294248283000c06380f50b0a1b1c048863f04b65a340a085d881eb0854063800301ea0aa460740f5842a031c00180f504e60244a8b86271aee3e345c88cc11ad61a8c2bd93171abe213426e952f0c2a33cc7b58d4681eb0854063800301ea02445838b91045608be6af818b02b6057c3988d468457085400180c701ea0244363884d2a5e53a41489101056903d62c286c70c7e096c98d80f50bb108560638003063208e413995170c4e0854605822f17f9085618c82390006031c13986272a2e08f411582a526ce085442b822f15e90a962708309039237347f681b1139d08f6001927f09ba0c6c9b38f7c84730c640638003047a545c1938c0b0c0208e415b8ba9179a1a941528bf308aa0a1497b42a5a4fe54bc272831b122908e611c8319047a0a14152423986320c9c11e80030d8e54bca7491a105220a1411c4327863208f4063800305160dfc1938413056f161499289b3056e5caa193c00324fe137418d9473064d0dfe1458319047a0dfc14582a5852259c4a8b82a486ff59c4001927f09ba0c6c193d517221a1a94aa4423d818e161400186c70c7e096cb46931b047a176218cc0c700060aa604882738b1a18fc12d9580847b03d40a0c14104e615441994141876618fc9d6858d0d8e3fdc26891cb1c7e07dc4d640f5876618fcb4e40f18c1618245d940c7800603c457f8091018e2c1c5c88c0f1be235dc1418fca818f03c4048947301ea031c60240f5800603c457f809105220a2c20984e1061208f2078c2a9063203c47c68d73160e2e446078df12ff503c618c82a9000618340a083f92e6e01748a68285064e2c7c6028a9d120a241c5f4829d0d720dfc5e686a508fa5fbc41192f7220603d407887b708aa430c0df437f80065cdc18c82a909c20dfc56c432785520c6400181412e6e18341ef82a90632000c0a09737050a453430684e106fe51e20a0c319055218341488141163e30145f98a9d17761b9c101828508a24bdc3518dbb1e5a2ff20a0c2a90632000c306832705221b1c1ef848f075205049c5802d115d0f7e02e81c1229a06e43529542864f0aa418c800304c20dfc5a3805c86330aa400186a107d20f7cb9b90db06320fac411431980060f7cb9b82a907d2114c1938c0312f62f2c54d8be7163a46240af829d105a1db43e48319259a089c1e8925e864f0c9c57d8aeb08c31aac18a43278d5e0c9a229c3e900060f7cb9b90db05520dfc6a843df85520fa435083df07d61df441186e716ee148c58e43eb8d4220bc8c48d57170a24cc60143df85520fa41f583df22310fae3098aba87bf1abc1ef43e9800609841548b670c1a57aa1bfc5872e1e528493b42a98006150493f923301262134b54829109ca0c249df422b96f22e445c08b1f03725e3210ac8571605043634d8ea68007000c74c810d000608541bf822b055251cca8b954908260a143528a9d163e2f6c60586eb053a08a423d87610eea0c64127817516090dfe36280910c7e096c048818d8b1a0632128d5eb25e61e0c1bf42158522043400186c52d9608548d08251249a14ec96a95552b7648c40cf96a12d5a14642088cc71dc50946148821501221b148d094e9056a552412886a50c2a506418d837daa2e0a147be8238856b2e446bb8c0f1a8e08a40af82831f61094604895490d4a51cca8b8291050a205411ccb1f181608e45f4410d821a3a64001422f8af6055e0f9922e821b0434115822f00061b1414882b5091222b41288103265a0c2cbac941712224c240ab945b115e4d4400a86fe861722b42c293211b1d0ad6086822b045e51cca8b82b51dfa1a8c41391c5269a00aca8b86a3104a1d4c3f6828503e64edcaf392f6856b51cc12882912a2e03eca9d953505160a962368f3f1b85094614894732a2e0c240e48a6b050a36f47ee94fd2929043600186c5045e13ac97e94e905220c2464993ed021908e6114815f1f6108be048822b8922000a10acdad0a8a18fca0c833304e647620f7c28b2425070647c8bcc80bb01745bc418b83721daa0bcc1b9292901765fd8bf28023004456a86b715f9004635c86bb1a29000e22980030d3a00440bc809100ba062c1f1966725be0df20c5c0030d2e114c008817900ba062c048830b042a0ad40e0418b81221a7487c818b07c6599c96f84128317024477e86a30f2a07cc6d1405d82f20244008845300061a5c153924d031624fc232916d055a0ad45219537261201e45338e7900ba08bc55c857b1a51062e00182a7249a05b40bc845301221e5415282390d3a1a5c1d482910ee2))) (q (ReplayFast.packedGroup 6 0x4904141923920e508c60f48003046205a2125c2a320ca0f4c50342318d920a8c15c82f705f60cbc264811d2b7a1bf48328587046107a60f482912f9622ba0f4c467195e05a4beb826103d2094453181f3284507a600181692fae4ca4151884d24fe15049cc82dd051a07a499886991912092a233c2610b56161c0b4939909f50f4e36497e3023a05ac19882fe84c305a4243826100060a8c9f186c907a63afc0b597e308ce077c23b81f91ed204a44bb829a88ef573426e800313664194047962908de19d2233c003224e121c15193e3265209fc16982dd26621bec229d7290cdd0f4e0b4848700060a8c9f183d303be114c0fc845d92ee5532229c169090e000c15193e30827169c25743d3852205a424384af054b108c457416982d20afc15284f6870718d475e8776854b000c1528169054603f4082841320be0aecb7d84f900060a8c364838322da008c10483d32321104e0b4810501fa000c15291270d920a8c2098cb708ba4f9c3b4863512460cc42298209127244cc0478555051e118e2b6867288bb05a400186c9054a449c229820f09524642229c00305461b240b480fd057657e2209c10501fa526497042a5854a13da1bed36705222d2c1be82b4854b13e400182a30d9205a4254869f0522041407e82a50b1a516c9a08e4b234207e46f742a582d203f40018e77024612a436482a305765d0a12ac0170036126211ed3670fc21dec3ed94b10636461c0eb422b9ed230e20b4c4f9047a05a412a82a5045613dc7b496cb000642fc73b86990d920a8c25391c92d4200aca4286290eae00244c3422b82d20a9469d8f69047a09541158003082612643c28710882705a49c580031cee0a9469d81670d92095411e96cb0546129c8e496a108250a9611e822b07be0a9412a8169047a5b2c9b4822b07be000c38884f70916129c2468265076e47240478a4f118d0f7e31f968c847b13e411e816900061b241518d3b08a660448cb83de88a7114c0b4823d1a763da4001825507a61262229c45d000639dc0b4823d1a76059c7b486c904aa0a8c9c587110932129ca02845288bb095411e81691ed234ec34c822b000611741e993570931117612a869900061b24151845d1b1e13da22ec169271608f412a86990456000c73b8d3b02ce3da43c984990bfe129c1df8453a392104e0158ee11e3108f612a816900061b2434c8e7701ca07d415c86990546166c3c6820e82d313e41158255000605a499484f72d9639dc34c823d0d92122c24484a7290a00ac1db82db2d4a1c0414887d3082618a20b4c16909f110ae65c8cbd1776141c5a143f392ea57ac468416984aa000c11e816909ee0f4e73b86c9094e59a401597cb210a15b44c3832f0e0105a600186c904aa39dc11e932905460f4c49f8c292a2605a427b823d094e00ac1f996b3124e19d21f9cee10c521d1c78c43d389ee000c12a82910d921a6473b80e5265208ac151848b091212341f983d305b6073c209d1f31dc50fce2fc8c8910cd0c6600182a306220c621f5c0030d924644ad8831887d30c9c2aa828f013a360a1efc2b92bf1095612a84f68767030cb3e8e9e86ff00fc3ab43278126527a18cc00326520b6c940427f8d920bfc8fc870084ab13e413f80030d920a8c25795452652095416d919125020c4600a95b084ab108c12a96cb258e174c31a81ce84ab000c36482a321b2108c13f8e770d3e09542cb97cf248a5ab4a6081ce84ab000c36497b1115e0954148430f851e031443d42b7abe21bfa13fc00305461b2434f858b268260fc13f84f8855323444a495ea84ff000c15186c90d3e161c13f8711054b117427b427f80060a8c364869f04fe169c143c4af09ed09fe2d8827f08460a1cb1488ae850f000c36482a3127e16c434f85890b0e53049e491271cee05ac055846b0cea4a6c43d427f8b62108c0e74231813a1942115c0030d920a8c4798273045608c434c859a84e7000c36491a084b736b4286974a84ab18bc293424ba276073a118c003054608ac34c88f30d92092c11881db227a34ec8a780a5099e0bfa118c003045608c424484f51cee116429d85f32e9908c6001822b049623cc03a86c929f6003400e80210462126425384f90006551c3648e77275644ec0158629130e4b840e7424b80ea000c364823d03b63aeca7d423d8d3216bc117c4a709ed08ae364842b1ebe191c940421588da558a100c3591c82085c72b41cf852222ba0e1d5111172302c3bd94b083830a0c5b14179849654fca58415181f203fc01141418c1a073a016c02d2db618a209bd00d224104c65dd8c0b07aa2fa2094c1dd253903d632386450155031e0e1812880bb1a941458f1725ee0f1c72d400380061b1c02e85470e0248c40cf850a80bb03d40638003026e25d4048805d27ce227428f84e1171e058c9b287950b39017609b800301ea138427286c701220704352805d12ea0544303814102622a740dc82831cfd04c6352829d026208a43038f0f2cba47020a0c6070d4a080458f41318c2a4ed437f40f580065f5c00180c701ea55b409884fa81eb04c406380030d8e04dc04881c101ea53cc0e4805d0282024418494e904aa05e20a0c309163e27a411581b901e60844b4c8f2481eb04dc04889750612031c00186c729d257341f98215039201740a08255291603d210ac1370006031cae683f30122) (q (ReplayFast.packedGroup 6 0x1a84b1a413780061b2402e81d703d204dc0ab842509e1055e081975906164cb209bc1e9057e07a411e82eb03ae000c02e86c9054604dc00a85c30b9618fca8d8215045608f40eb8003054601740f482eb026e005436483010b86172c31f951b042a09543248615041623cc749816b02ae045c8ff8159063606ac60d9225129a290c65d829126720c94a5e82b4842b0bac1288757006e00fc20e84eb042909468db85a8826f0c0436492810dfa4d540ac856f026d08f611e82bf03d108f6001805d06021b2449881e903ae0a8c11e81571ed2126412880092485094600182a303ae017418086c9126208f40f481571ed212641488e912b4d055e2c281570b5108f600181e903ae1b2411e8019001207e4125c58522b616a211ec00300ba0c0415181e905ce075c3648931290a1a642c88e07095d07a60eb800300ba5c9c49080f9052207a411e820911e637bc3e3423d800601741809727054604eca0d41e98006017418086c903d20a8c74981d72e4e092c104810304a2054412f836901f224841eb8e6306da19242aa870106363f2411e8d6711e64c8c1be4251813a09542aa83110df907a612588f3052237bc02e81d700065c9c08183010546248407c823d04965b2c47982910d920f5c731802b2d4205340f4424b8006017418082911f5108f636493410b0a49ec2d7825b25221094c16938f2ede23f20ebc1d700061b24151805d09c24d64b26884903ca5c9c7668291001a4e1c0a684cb005657b40f4c62910723b8a0ebc00303ae07a48cb81d9307907a6001805d03ae08e418082a31d265c9c9918103124207a40fd86c902765d0c24a84f102924d9c07784591d5e0584b3a83950c2a32bcb7784491df2237433f939f05d108e6b9381030d9208e49aa86ff2b6250cc8c8423986020a8c8ff9743286657c20f4c1d700060a8c02e83011d261b240f4919703ea4df40fb91ff2b62026c05481170e0a1ebc6459823092a1a7a0f4c00300ba075cb93892101f216ac0efc1e51916026c10741d780060a8c364805d06020a440b4c2fb02860c04ad341578b4e398a051c143094e558a02ec0a3070605a400197b7000605a4051815700ba077c479878503d208e40b480a3000601740f481df03ad07a6001829102ae23cc02e80a3041205a41519315127208f46f741df8d920a8c2c293f501be24740fb85ae83871bfc38084bf0029017602e81df09f5017602e81df038501760ef800302ae028c0b482a3268211e424788f305220f7c4ba8f8b05d6305404780991e4e071446a84fb0132023c0e2927f26aa39b443f887500ba21e20efc0030146055c1048169090e08f418c415782ae05a400180a30d92077cab693e70c6a07a434c8585248600ec01f885909f5077e0b480a302ae08f400197d70496077c6b386c905460ae417b831b1a7605b4b05837c8497000c0ab80a302d2161415182b92b7a506a11ec0030d920a8c9fa84872486041422e423992ea4d9c6b388250fda0944a1196fd1571070e051800303ae05a20abc1c3014605a40ab956d09f507a6af184d122c9055e00181690146070c0ab81d709f5077e2c6863f2b01075e36497d729d2213493f863f22020c6c6b3837c8387000c0b480a305464f8c2c893150386041449c808f2c5246b415d89908387000c0b480a305464f8c36493292fae533413f82d305ba3d9437d85d282af3e2c051c16900061b240518157038607b40ec937d232e56c404d80a5224e49fc965854702d60cc41519065140e047490197e28387000c0ab80a302d21b240e19127041e5a648c8932905b612fc0eb41c382ae028c9c3829103865a641078095233e3b8a0e1c003014605a436483eb26520b6c25f870082af028c0b480030d920a8c9f1848703ca0c4415b40a381460afc05182bb24b224b2063c61102ad028e00181df224e031c89e81ed02d23afc13086c9054608e469d8f6902ce09fc18d823d014604a424781e90f2a070ca1141e992ea50d40f488d281474d9c0b4829b2e625a14b44857704fa028ca119503229a2082051c0a3285245aa11ec0030d920a8c426862f0252130c15c82fa8473098427d816900065edc063816903be21343178003049625d48b682a883d33a8caf540c783d205a400197d703be098436482a3018e13ec42684650c5e44aa063c26103d205a400197d703be449c151829b04e6454c13f831b063e25d46569367065e508c55c8239085652bc11e80c717d10cbe6569338863f213418f90110e8e19ac771431fa2be0a362b9867484631b6caf58835096e329a0f4c16900065f5c0ef95cd224e3afc13081e909f621342a084650c5e503448f8a4283d3098427d800302d25f5c0ef829b04c23afc99486c9109a49fc2a0861506360b74146846b076615d40d582312bc616bc23c836f03d2490455c831f0ef60a0c1a0431f8f6a1ffc24f8c8d19a6163c87e428d985a0024b2f41e9a4fe0c6c2a0829b0d9211ac2ba81ab11a608c40f4900284631a641698e8c83d3578c2d7847906de1ed43e4849f175a2f04587831f1791077e0f481ed04c2000c0b482a304623da4146832f06624f84b9b81df299d0cc667192cf14c50cbe73b884d2732191c8e4802b2872230c4c39084851b07a41188f691a7607b4130800302d20a8c9c58399051a4f842a3827f2e1a0cc49f781670a390a366578291259e) (ReplayFast.packedGroup 6 0x197cafc458f85f20bdc7fd8df489873a6c39182471e790bc626182f08ae35f3c25b423d847a12dc99181670016164a2a8c6e70dc6279212dc19d04b612da282c6a30c1214122a6c3750f36604a2a5c3752fe9151ebe183910c5115163708b528a5b1b84b274527989e508228ec6e10c3a4e7a283c5070cc5141635b861d0a09143635883a50a524562283c7d71ccd141629490988a033cfc6af8b7d18f913d624492891a4d135e98c896f26ae5abc71e81a11145134ea9c8d7489a332541d28cb8896f122485144a3a18e35ea083c107265112661d28dd883d307a4b6e44978546005c04c97171efd12568cb82fa892302940538656875b16341d6448b819e390a242d43f0bed0f961f2802288f3057c9c643df8c120f7a23bd1b32ef911a685585b7207d119e3c1936e889740cca468952885725bc98c86152b4510762449708826f04dc8ee436b93124dd43f342158da604141f9841d1766085465281b9000632ccbcd8b3c842b04141f9841d0da6000c6598e39195a107408283f30da6000c65982151766477441b8783085632141b59407143910ae20e810507e61b4c0018cb3042a477441687b50856323c4b6871701de5c9c50e442b842a107408283f30da6000c65986a909ca112c50e86d91931107608283f30da6000c309841d1c72343c356842b1e4511761e882270bf9107620e861307e6041436980031c72616c22e828309ca0d4452e445d9c72616c2918d5488970a8c9f0858d055110ae37090a0884b4e4458b441d820a0fcc369800317fe105635486e10c263c8a1f9c61107bd0fae03e93cc842b1b4c10a43e98c2238e21efc1f31d650f5e113953087a701f41ea8efe877f0ddc3c843b3850a39ba1ccc4b127010df6277800286db182c9d74369a6c63aa21b1c7f11c510d66359978086831b34be24189831246f2198c0a930710cbe3599796864b1ac4400431f8a0a4afa18cd03905fd0176004805c8617187486f42b586e60ad208ec11d2e850ba686f950d05cf1854b1d42b78c26327a15ac6a103ca20b436a867f296907963da81e485531b3c613963e83bf1a4c34d82f704fe045c0ef429b8152464a100c359040238ca13fc6992fa108f6244823d1b1d09ce0ac811b09e1098625f857484b7069421842558d9e134c99742518c5e5a3211ed2b7214508e6ab0940c84630f9c4b7974514ee10ecc0d41e5a39e1f82082cf8b0da6000c0f28105046216aa082c5b1020a4bc411e86a904a208e48ee882d0f6a096c369800304a9096e369800322f60dbc89f844b04b6123cb88425b993a3c8a128c423020a079415186d3039e3ac4107809b012a02a427b86cf21b20ee4128838d021601fc78284fb0a6e15b41ee4251997638e211ec10525e209443698003047a09567b884fa84a31b4c00194710d1108e6369810509ed08c62c5858906025c9c49080f902a2077c90f410584624c3408280fd2176417c36985af1916252445683f284630794151825504a238e412891dd106a1f7c97881e506d6108c1c7836f0dc2417c151894918422cfc11c86cf27c6162c64594e1023a533426e93db0392329c28f8e6d046251444f74239a3ba20dc3c188330f3224dc3098bb5175e2e5c11c89ee84ab1b342c28e1884a34bc482f823d8da6000c8bd8cbf2bd508e61d2964284575c3c048421583ca000c10a8e3925b21aa4370977d23ba20dc3c18caf012208ac11c91dd105a1db49c896cf044e58dc3098caa847352c4bf5422b8c262cf210ac2150dce529479186810d5e2afc54f8fc515ed0856a528b8316422a1c5a28fc50d5e1a1c79141e9a25a14b20f2d2f1012105a6094809082af07cc6b6413780a220da094c62d0b1a19bc0ea93611bed03fe351944881470a0c829405d8132023c04d809d27d246b4457400381fe0e0c02e8003014603fcae6811b10920c04270912705463a4c3649359270e4fa4ba181e5091e5a146758ecd025211a459241298006017418080ff0146138442493592c9a0a8c08d86c92e865c9c9c381e52d0a123c2728ecd01de11e4656936712ea04a4464976b104a511c676412992ea2dfa051c0ff0706000c02e80ff0146055c0948d3b0d920a8c180912726fa0bec09b975909e104de29d80890e2246a4a06412980061b2402e80ff01465c9c15183011d264c8c094810309e104a6944853b011216d40a4940c8147017407f8157026e05a400186c905460c04893937d05f63da469d8e9302860fa437e862f077e04a424c80a32582569a0b4c0030d920a8c49f95130602449c9be82fb1ed234ec2758143093200aca1c81dd025218a41b192e0826f000c151805d06021b24b938239026d055e0ab82bf02d1075ea0685b482d3017400186c905460c0407f912702ae4df461e89311d26059c0b491bf1b0d05a636482a3060205a20abc00300ba5c9c08184f100ba000cb93810301fe449c0ab820f0472105499541578006017418082a32e4e1b2409bc13b05f503fe02e81d7026e000c424811b09ca082418082a302ae085417581f901fe00fc0ac900d202607a4015421583ae017409b815700060a8c98a884904125c9c0a8808f01f2248489984e5029a26bc015847503d32c8c314415780060a8c0eb805d026e212447987850236139418084e126823e2c23c848f05d630544ba8f272a3a0564077976b12c623a44af8955122e)))) (q (q (ReplayFast.packedGroup 6 0xae405140c1839200ac18680c110620cd42a987992c123e1c7a7812d1fe10306015830d066a1f4a051c3c90146030492c91f300ca004c2118093019a0324996816b0e0903061e4830901820c3c3b586dd108e0aec3e384a707520c9c980840f0f221da425b9711116e21369f9962a8ed30ea409384f5a50a22ba25bc553066a1da2193d6b52a0a04940b384b71e2613d41939230896f0cd425b85530ed31da4519891b21611f1e15d884706121b743b581c90792028c060830f265a21349808a490f221f1a1ecc66b07b1213621b9505064e049c918833528ae4cea423c3090dba1dac0e483c9014603041878847280618a4253884d260219d433691f70d3e4a1414791e3295217bcbe78700909b500c31481c92d6a4f2411e8f1309ea53a4380423d8c525ad44269711203a237c11e484d824a07247368818908f0ac4a3594050c51207e35e92309033154c19a891b1ce11dae1e484e906110c9e19395b68793030440c84f301460c24060830f0dba0ab4a018a4907921194be198210c524a4c758857500023a5c96d43c987221dac224856d07921bf433588ae87930cd499d81d10e9a18c453e83a506ee0f223b5c62925f243d2051c76b061e00ac18480c101460e4427997c31ee2119494980010ae9028e187802b05760cd4186876b08460c2425384e90dba0ea445792852c1a156c85888311d2a5b9c05147d38392154c7e0476b81820c3c015830905760c3419a87d309e6206452488af0ed64bbc94593768ed700ac1868335115e4a4c9428127183a507c3b54819924e243433a47d3805613a49968553106242c23b5c04f141a26fc50789ed228e2752060c2b9061e0304211836f0fa61daa40ac00b20c1200635e95368fa70c24274952d03920a443e983350ffe15a448d81d114fa4b640d98db72e051ffe80f8e73043a41ba3ebc793115d1dae7588211039d030615c830f0576030448691f300ca004c89d809501260324005833302ce1c1401587d681830c3c3b582bb09e60c2436e80c10fa6073ca16886b280a1f8e19a8629267615cca2b47d38f26073a060c02b039e50b410992991cda03023b5c30909d2072436e830f05764cb43b587d3121a47cc03280132276024c00581670e0a0cd40e487d7861a22823e9c30909d20c3c36e82bb265a1dac15687c78f8e0cd48d99405267618a496c891b14fa15a422486a3219d1f1e19a855310620c34858476b805632d43b5862900ca025404983332a411daec14904924610c3e18487c70ed60c3c36e82bb0fa60ae42798a4908464bc42d5879b1ee21a648e18e8f0ae644fc73a887a8fa713a49908387071e0e2425391b70d3e4bc4645879b278e5414093962b01db4a9c07647cba272404a3e3c76b06121b7414887cb05720a4421187c68f97108c99084a7236e0ea445747c79d6224923ddc09524d91e6e336960f0ce91e66504877102be2752187c309061e1e4ebd196a922d10c3e3b5830920f60c3c3c9856d27ee4a7c45347938d7a13cc9908389236e11b43c8cc87253e22ba187c30f0ed70ae42d8430f86121af43748cb506de0c3c27984a726420e3c1c484ad010a1a7c8db858b0b0e322c60c80ed13ea056ca748165254e073c0e4866d24761dac73687708f1b06cc0d88b9e8ee326fc50589ed031627523b5c1c90ed23d643b889bd0ed627e23b8c771118a1dac84d47718aa226ec4e089cb00fa27142268e61045236423b5c8c504063bc23b4c1c91cd90c3e18486bd0dd213a415d953725aa1daca5b913f21c637a43b4867523ee0c3a380c8710e020f141ab476986121af437484e905764b543b583090d7a1da23b5c10b29d20a9c15c93a901d91da6a5b913f1bd2073a2b8ceef1be60f0c77642ab9e9238141e18f46823b0aac8aa40a3891215c203ad62900ea24244dc88d9023a0c84051411dae4226c201dc769007607d408e8a068ed30a8c16081f503ee04747b047318d9a1b7a37fc4430ae90d1ec1883471a42320437f8cc2868f1a94c188347184a1c845d443478d4a60c441f87bb0e620a0c35288250eba094c3758783128232545a18d81064205dc1a347319776531c5ed472399ee60c45e68c8d2b9e54f414189411b3258446c947218506250238bc1d5227a384a2cac4ed09d2165436182a3058207d40fb91b70099166e6b68b891dd22e022c9c1b90ad5163e15186c30b26163c151859a84ff1a4c13f45e78afa179a389d56927ed1c1675a835707821c067558fad1d563ae478e411d8d3216243678979023a008a32dc6e120ea520432d91448dff0dcca5546fb8c1a446237bd2852c1a157236cc941198110f697c843d07760d9428a46c78c46181c84c46919af6571c3488d748d770f9cb8846918afa4702345c36f24ed1a266e28dc28d0337246e392f68a3b115428e467f8c2a19ce2c3896e8cbf183430e865e8cc7183432fd30f29d9194629486468c935e9480785a88c8f158c4958f808c8b536c93b462783b242e230dcc6d0a4a313220fd027083d17fe1c2838d12f114c6361838f094e0e1c29845f388ca290a2f8c6330cd91776190852508f2057c90745d98d9a24f224bc4df0d86502424b45cb854612548ff41159e2e1a2c08a45938546164c2cdc2c11a7657e48cb937d05f2029409145978aee57d22cac2a30d8613cc2c7c58f01fa12a48c895f88b275a642c7c58f2be2) (q (ReplayFast.packedGroup 6 0x1848fb936b289a056c0fa8f0d01c2059407180ab0572033c17a81591c1e178c3b843818a5250aa18cc0dd0b564fbc33641dd8d261a6c18c9578829707742d5807702963aec28b41dda0321a642c394c90a2d052e28891db0b5a051c06e812d00ee19b48fb93ef0b520d7401f8e3f057e1ebc147966309b238f20a3c0dd00ee19d433691f708824fbc2d485ab260e052c0a38a3b057e0ae40d5cf4d1f7e05c47f6414b8a22122c2ba4147a2be15d206ec077086a091c2c3927725e206ac983835d01ba11ac02981d5086238740b287ae81d34dac33740dd848e49dc978803f06ba10d498381ab0b0e01dc02987bb107a11bc2448431019a03a40a381d91b12037407188930a622a9c171815909f1051e12392f1035610d493b93070b0e014c0a3843103ea3624071814a828f091c93b835d086a161c978930700a612240d5843101d2051c162846f01a6033409681dd0da21b74ad341dd848e161c93b92f1086a4c1c0298489035610c407486c108de034c06684e10612569a074c69f03ba03a46c44247a57e3a3ca3a41aba4ee4bc401f807706ba161c0d5812d048e58ac8ed84c71c7d091e0ea87f2835710d493b93070a7a54120a5c2b905e904b60968b550d7a000a096d01907e253242208702824331cc640862318f1032e09591f3019604840a58841035604b41238ed11d420b8410b8ed8848f05dc0d5c12b23e6052c91388411d36091c79a414b8256032c8f9892724b23b9c0bb8f408243032caa08121019704ac22291f31082032cb0b41218256472409591f31dee407c090824720dd048609581ab02963e2418180652276024c0058120804f000c1e49409060e0e9c0019409060e16cc1c083831f16028c35e84df2fae00ac14886ed1a664304964802729865eec52c810d03e63f321e4c3c90256000ca0486bd066647cc21196b307023e2c051802b2fae53a438243c9800604ac0cb83811cd9065e35e96d9032e37ea1d3c4e301450e0640081c88667000c18380a300ca13140cc8dfa86630c0c99443279a7a080c570430fa7e24a3c336418383b608cc9b581832c150b561149645264e4b5a149c60d0cc658c487b426d8d1a0f5c9d0425ba4be0cc489e40c39b4e030c6c9423d88f61ac429494210a4e475c427885110a61ed43e187df12da12e42b28029102e0e9c1c04211844e52ca106d12d086e403c20b41e9845227a20ccc09501260cca0cbc1a31e4105b630995ea827306640cd8dfa824f0a141418bca821b0a1414189fc81834d3c136829281470ae415d80a3027204347c580c0821b0c2427480a30d7e0194009913b0846249c48680950126025c006932d041a155491885d30cea4972060c13906120aec05182ad0d7e05b425380c12d4208dcb0688ae818305b425386bf0d3e16342c884e90182065c148810d115e170c1e4410d821a096c19a8291039222bc3d080a50152156cba697a71cda246c9d3410d8b1a07a4236982912ee4e3c093816b021907a60e488191cda0494093800b2d6a024c053807f1485065e35f869f0b22163406084e90dae518410685d30c6e065c12d81e90cea3a3c28a884d2e2107a695092850ab60cd40e48bd10ad242a20cbc20d115e4a848f18a430479030627480c10056493c19a830d032e0a443ff4197861a0cd40e49461041a174c4578ff30c2a18dc95092852d6229342ad8bd116562e7c50593f9303d05b627481c90d7e4cb425780c10d324acca7c848d064e05b40cb912d2d423d54a4180a9014e110c20b866d07920b547368400832f1c2c314800d10723c6209cc2bb0612028c35f81e9027247cc03280132276108c493890d012a024c04b80c90baa0034005820d02ce0c9c2e997cb0cea5d1c9f792690e0a00aa09cc2ad0612028c15d81e9027213cc35f82111d620e4440a90d924c2049401c83cf0e161a7c2c6819707f60a4418796cb083e15b4add9351115d107e96a8a42861f0cd41878e8f1cea39b448d88a0861f0c3c2ba43fba81a1194187d6b90e01084615d8309014607a409c84f30d7e084418783fb083e049c37494f9014a029c3d089a8883f13cc35f821107f618a42b681e9061e0a443f192312b76024c0cf88af26a2003403f8f1887f75a847aa86fe861f13cc1088383061e18a43f196091e3211943a3430fad42097c7aa960d061d08466fc85732d4218a20f4c6bf0b62456c758820d04f202a49638f6c82730ab415d802b061a0cd4279830901461afc09c90d91d620e4440a926100720f3c385869f0b1a065c0f485751d1e39d445041e9861a0cd4b5c88a0832f20546fc85730ade4aa42e6975482730aec015830d066a04e4b048125024e002c049819700fe228209cc2bb2e92013c0f481390cc208444ea8a1310ae26fa108c02b061a0cd4a0f81390cc25d2402781ab232907a6015830d2e92013c18480a30d7e07a49278211289227b2108c2bb00560c3419a84f3042215cca0f4211857600ac186833509e6028c336867523ee58a49499285051e478c20f85752ac222842878511002a0fec10881b1172d12de141828517b105e614181788803246c51986f921590f268b4965b27ed0c9e34f92b329090c3e7068546842310044628aa08273013c4f68ba1174e2e645cd86090c55028e051809901360ccc00b8125001244ec00c8211011e071415d8e6d02710176b14805c8147) (ReplayFast.packedGroup 6 0x2b0c357828304a32b0c5a4831d2da20d0c2cb82270ef20944b4690ed19c2185453c4245969254cc12247918af2031a122ccdf00060914670477185061dae19194888427084c36287a08ed341f4743821d205917c635585f08e073d340bb8ef28dff5a4484f46f9959a3f8a2b7c09504de1fea0e5c56f03951ba66118552882310443a3426984d24d82299c0d5096a14cc4ce46d78cea01842d546d38b0a1b2a342c66d0002502422393b123f519fe08583928cc7526c51845ff829a49622e4c1b91449165e18e91d529590d06a30981d099a0d02189d43b110909b615c93b084a70a0c93e424f8d86053c2c2838d0bfe1a7c7db8ecd2989092ea0a8890848b1ec449b42439e6e382410c8f3a80f32e1c33182450ef243b43bd875b048632e403c8c05064207cc141861300fa3594adf824f0cee089c11486f3272a35c2122c9371809090e03c81ed180a0c84373893703e61dec3bc8d650eda43b482f8ced1d92090c3039311062635c40af86851a7a19fc3794079980a0c84125893705061dec3bc875b0eda43b4b228d7104da3cac65c85971ab2094c3088d650b0e01e412482272d1a4d5c30a8d3d2912057cbee4079980a092c14189370ef61de4876876d06421d6cb228d7104da165c6ac82530c2235947958cb90f6a01e4122937726220c4c1b7838902ea1a3caa742538eb63cac65c87e90dce3b241298ced00f24ddc1b783890b4635922cbcc05050624dc3bd875b1e5632e4b228d710ef243b419085972df2259469e8d150cca35922cbc52502be5fca125cc05050624dc3bd875b2c8a35c43bc90ed06421bb44d38d730522435c306822704a601e412585872d1a497c30a923f291240cc6f385c9140e2bf2125cc05126e1dec3ad8d7321ae089c30682832c8a35c43bf87150fd2359412585970b3d1ae66e085a487671b8435183b28ccb161c1f3848f25d90b9e292883b05ce4262331c0031ae9193e19081788c7f1b84a254635a13a2da47c245f18d721ac458545cd99a632841b98c548b8714a442194208a231444b4d45ad8872260a261c4c31e61155e036926e8aab0d6c93b417382e63bca246c01b1ea606d2182c60d29d9095e9789277007e07d48dc892880a3014463e8ba7000631fc8ee88370f0612320f0c1e12d1901461828c5f04ae014463486a3009e2e9c3309316860b014402784ef09d2138c5098c3501ae1984315425796660c1463f8321174d01465d3830518fe01441908b3280a3095c50984e7174e0c1463f8257142613bc62f80d70dea014442a448d926e2cca12bc48d060a0cd4148830518fe2e9c2468ab10646095c1419068891b2e9c0958257060a31fc14882831666123462f81bb1fba58cc8a145318d6a0b34aca805a8753161435f9485112602a413c83b71ed9095e1828c7f06062ac435a8ba7064611143608307142641ec2718c5f0376256c2928c53091e14c41d4825724aa161c27f917884af4bc412b45318b0a49547c5430596660c142aa8ab0860b0c142988a128aab2e9c14196d124fa08a46388c7707f718fc1fd4305860a5022298c48d18be06cc0958303174e072414894688a1f58f4b7c448d891a13a461a448d86d631fc2778a13174e138c06b93c3036226821b5c3030971052e24686150a62052c639850f1015052e298848d0c2a052c5d08c6b10160c84596414b8a6200ac06b864f0af207cc0a5861121f5052e5d48c7902960daa2a3d11b12420192298c02b01ae193c298448d81ae00ac327848d0a6331b463d9431190112362468c6b246a31e2246c48d213e0c0406b802b0c9e1b54405808710661fe4287853106422e84a188ba48a632cc406b852f0a3e15f42dc84f7096a3e740ce84311651143e5d18321165d123606b802b0c9e04842468c65286231ba246c0d70056193c09086d5105a1fa4311888518cd0dae311860306d5035e5cd80d718820a0c2468aa524fa2c9a246c50f1736035c62094b10efa54cc417848c8a1f2e6c287975f1891149e15c81048a1f000c26cc4b9098f0c0c22244b9a812000a246d189188d122e194900a8803181c3e6424b8c2253b206bc24b187e07cc06b8c4707eb1afc0c6d5330531035e1258c3f031a1b4c06b83f50c5a3112125c4010d9a2e6c141841f188e000c0828c4903da47b40fd824a883f1b348cc4401883e10046234445860e028a20fc41f188a063430a96c30281107e552818d0c6a312435a862d188618545939371065237b21facc430b3215ec301802b1c3e31220c6cb9b031a0a0c1fa84018d7e0a621fdc04500550fd65cd8aa5188e000c62483198f6255ca0c6d533188e000c0c6831918910f3ec208f6c86331b345cd8585020a17440f681fb28cd0a6645580a30dbd06366238c3f005631248ee882d0fd220cc3a996fd03e622146218c410d9a06345cd81fb2ba1035e0158c49188e30fc06b91dd10661c5414c86150c3a18646208c430b1a1b342e7912d25850a66304866505162e6a0a5c14b190104b636a91dd025905966408ba902970c8459a412d8d5631d206ec07701ba406409683f507de025c05385f0825b037433a9019028e04b403b814b0532144c18c8165029e161401f8cfd233658841f88441126905960b290192c0258341f8410f81aa043a1e4cf291c5d059618c93850296051c096829901ba01dc33691f708824fbc32b85a90aae))) (q (ReplayFast.packedGroup 6 0xb5c2cb415d821e0afc2d5410f892e01d2050ca0914220f54501408580ea138c21585a880eb004403a807f820a4e2c29b82b9057e02e203ac003005a00c400480110a6e031432c807f0aea1d1c26e807506120cd45668eeb021e420203fc00328fe522c03f8085148a334c2e680f3158d0216a458085142a28b41b9947c810b522c0428bcd186e0a0c0d8805906a235fc9154085a916028203fca2319420284646402d805a1a4c2d582b9005a01fc36484eb00221a4c2d4869706be4d0406294b7210e0214818803124e6569a042c07f207a13bc01686c90d2e0044275835f26821a4c2d585a900660e4c1ad834d13361a9c06286590cde1bfc3c380790ab2425482d909f0c2610b203fc4eb002213bc06284e5005a1a4c2d585a9006602448e3949706de07b403f86c5291602140ae407f89ca00b427780030da100b6016801109d60d7c03f402d867200c40ef8537005a05bc0ac84eb002243a20efc33909d6004415f965e805b13ac00883392cbe1a6c948858509ca5e94062858b0b120d7c27780310a6e077c011921701220d1c0168f18868f597c0f68c3718f230943028003068d077e2c297a506a602442c2800306025c5c0ef435380e23c6449d4339a08e004401f80390b1213acb43800b006214dc0628cfb06be39d42c2858b210e21ea019d6150b5500c60088339006216ac2d8869b0d2600cc275929080630184018867508d6446a19cc0090a6e33a42d891130ae9057678b872282433b4c76e82191bfd043e03e8d788013043c00481210eee1bdc2b68674824305740878009018a136437b8121092219ba0aec003021e558400886f70106002429b80c50cde04840d084911f160ae415f8d868243558490387bc821f150429f80c5021e15b48fd410f829e3e2c00884dd007e16141c9835f296e578c2464009818a0044a77812109c61504b148009021e118a004c071003600240a783d3072644bc04841218132023c824866d24e619d203fc5ab05661a7a008c53708ca0044b3a9681281a45b4062815c802314dca0684650022138c263868480230d7429b940d1f164cf423280c507ba0d4c03f8a6706ae467c007838d087e5c541fb841321e613dc0828921067200445668e65024210a455943dd86ba14dc232940d018a3e2c20d843f23f50d7629b940d08ca45b4062859508364ddc1ee835d1d2e423421f85a7007e43cc3de91fb2b9233f40488acd057e22822cac465237e19d22c1c2290c9d1566a3f8f2287a726c44a783d312fd14de2b9867509a347dc8af449789c610ae349818c87df0cd406b863121510a3e0908c811752156459a42618d625222128c0d709a23202087c09b013a195a062c10f2f860314087858708ca591c8af40c587de161c0878251237e03142d7838d00fd09461f7810f08ca161cb23828f021e119420d83e7281a4ddcb8782612ac218bc1284261821e0e142c384652e1e0982214cc810ee22ea21f7d7c3021d0986100826084f7013c6128ba900fa0a0c6c98720821f4bc408792fe828f01f4511410f821e19bcb87867508d618cc2c381d50b52051c02992d10b5a1c72087d2f10852051c93881f72032161c2d496232e1e014cb069361021e0fbcb3a827b0cd910a62c385fd26d64bc2209c5370ae909862ba826119f103a6074968c87e3588478a41739f7e05cc7f6438f8d621b1a1abc41b30360d4e0629650846b08d4a498e0a854f304c0dc8d6284030a9c3d789ac83bb163439441858a5222d205ec6b30a5211ec37086a5255a3604296883f213220a40c280bd0f8a10a41338895097502cec1083e71ee102c605880b31fc106f60de856b017e0d2a0d4cf950855060e6da94de8103445436b407583060d4c00180750306020436685850b5e0a8c70c408183060d4c03c81a900060aecb1c930d071e5e1c38f842301024a6494996c9115d0206040900f08464f241ab92bd07e2077410043f1841e56c49c380a92d1a0fc42f290871aed020621193c9082602041708497210e0142040c41310f64af404081dda50a47bc0ee85aa89a32ea4a158b34892f0e942688deb1471104e20983a5142a06c45d44413947206c45ed41a9a6523de40d443538606125c7c585948307060c18184970e6216520c1c35305720afc00191c903ea07dc15196390826160c0c186d90e3e442434f80792806421c27c903d0dfe1c1c38b85fd1e66051a383d60f2b4d1b660018075ae1e01d22c1c00303ea07dc026925100eb5c5c03a44138d32104a1a9c1ed0052330437082b9271601f46cb81c10db1043e34c871f03ea16aa014c0031af9001601483530e12001438385830e560e9408784bc8b771aac52985ba8cbb477441b87830cba202a3c2c6152911165e0a78f8b2ef200fc9234401860641b2122c245178509466438002848b165c1228ac316920c74373840119ae1a8c12894488b2f09441228ac316920c743738cdf0d425122200c24515862d2418e86e70506165c2008cdd1efa5b441a18677044e08a43be8cdb0ece1e14aff93c08b2f09145618b49063a338435a94892da2185411382292d1a336a200c24515862d2414e89551e261ddc6438cdb19b218542be840084a3091456186110c0e184c3068cd719b6320c66e859719be4bc478992772bca338420786b50cea09f412845978c1a33743098c830c0e336c3088cd7048a) (q (ReplayFast.packedGroup 6 0x2e840288c6d165a0c841258c6b0cba38e2125c24b0cc20942125c271165a31b419080510056316412583030a1e035c14584e703923f8c7ee911723dd09c65968163155619841388c650d7e0acc62c84e305310ace6368321009e5dd498b81b90c361dccba4427198da0c84722805084a3013c1288c6b09de138c2748a0d01ae18ac61742519c7231b2125c1b918b103a607492f0848f563c576422d8cee5222110cf8b231e0ea20efc05920f639220cfc6d5105a20cc3ad871521ae477cb89416fa7ae11743d5416d80b20e9421e8e7c825f0f9c32141258ae61f2a087cf7b1cb604bc7a140f5a962221c3bd40ab83e62832044cf631e0605dc802402d805a2de40448b7700065d8c5bd4089805a05b4278802d011200b45bc80f516e61aac36a88370f0602ac082964d162a501c4ef40f582da00b45bc82450156232c3bb814f16f60dbc9ce8b571a720222016c16d015600b45b98f8b01ea043c125402d8b6605bc595802d09ce2d5ca0183a5060e4242016c16f005a277c055816d16560164092907b021e38da0b7c02d01562cac5bb828502de2dcc0cf89df00b208943a787550eb6206c58a90d7309e5c4c113939516e9067e5bb828505220c1c836416f82c202ac0168b2b13be01640b78993084638da0b7cb2b16ee277c02c828523920a4472d402d83da067c5bc8b1502da091459581df06de05bc18389df01e600b20b7c19f16f2077c1b780ab1f1605b40b794e683bf16c4055419f820a02aa0b6c19f16f22cac0ef8b730d561b544198753015604140018b1503da2dec14186e1044a01644ef80fb02da2cea0efc1df033e2de405588cb221604120efc089033f077c05584df2cc254cc09a819e83bf2c5411081df14f602ac07a8b7304062ddc1458b2b1676113c305866910261d44111805909da277a110cb7705162cac05586c309da137c4ef8b5700b2077c59d844f0c1619a440987510f2e088c1e681fb073a0e94a008b7283bf2cac27689df00b22ddc14580ab07120a4472d91f304e102ae5b880ab16f2000c1f48b7a81572dc40558b1516560c0c0ef84ed13be07240d880590442388a0efc30316562dc4122837703be277c02c82051cbe08868e492590661081618186c3054657b49af82c083bf2cac5b8824506ee139c5ab81d7a2821ee43f693b6833f067c0558b70833f2dcc53d84df165619245ab83a514925d6a0b7cb731656139c8458b57201e2fb2055cb2b07e62de40f980ab07ea137c0b7419580b2396a0c3c4df088905be9d8859902c21afc0b7824506ee05844ef81f300b238dc211902282df2cac5b8824506ee277c8e482af00b24d7c73d40f5829e5de41ad813509be03d20b0c6bf1155057630a83ce826b0ea47c5412596e6277c5ab8b2b20f6500c43b410f8d821b7c1818b2b09ce277c02c91c914f603d45b9885d24ad03d636088cb0b0a053c2cb977900660e142608e3e815729ec5b980ab0fd22212055c2030e9e1fd441682212f1e462402c8b5716f2139c4ef4089800629ec5bc8b7b23ba20dc3c1936f1629014e6be8321181d004600180530e6a192c29d8dad2b765b2c3628ec309d213bc2718089015600447a280c9249a5a8407a8711049e00ac087890f06060cf2087c0530d8a1cd4b65853b1b5a13a4761864b011202acadd80111e8a493407a8711049e00ac27196a101920c0c198935f067903d6029853b0e6a3b0c00886c52b763d1496a40119d86014cb6587350c96022429d8dad2cea261c00885b4811313bc2718e7701465022029cec30a76014cb3a80f5024a000c35e8dfb1176043c335846b1b06067c044410f8a76014cb3a80031bf603d4389810f0d7a54cc918410f833e2564b6040f58a7610d421d822c819f002423840898a7602240eb40538006043c2b984590a7639dc76184e909c632d406797b101ea0584064974d00a6266cab140cf821e3abc7618459119e1c4406797c2824b14ec092410f8a76043c28c8515032a1a54918410f8a76043c092d3f70005043e29d8441021e0494049881f00050496761853b1c862d8409a96ac821f14ec45d8002813f027c7fe40c59ffa3fe41e18e2e814301f4305844f06ea4f4c20686870f4e1fac9ec40858c32170a03fc57b240901d6145972e80230c7c953400980ea002400880850a2a14ec0048011010a01d403f801f2e2101fe00480750022021428a856d0012004404280750a2a14e495783b7014214f428f966700fe03148fb867523f609f47ad8f8b029e00fc0b7839309d60c242f1825080eb406403a40a18022002404280a11f160acc9a040a18022002404280c50142091c2b685148143002429b80c50aea14e48fd408589120d7a03fc01100fd01d60088537018a532495f8574805b0164016403181e600b60d887368013077c1ce810f00660044062808528da0dbc03a84e3005a00c400485370abe05bc0ae84e907260d3416b81251cda061cad982d90142081486442d9874a0f1452f8a41143e10141ea8205896a3e5a0c3c18701ad049689f84e3024a224436190ea830f012c7368663146a28dc4418a1921923ffc7408f97074618140c38025016a03548da8533064a081492942d7a27e51b47ae8f4d0dba4a4416c8e6d05ad0b6616c812485af200c33141df810a01d4271810f006605bca0184c7212105be271801127621afc274915b2522) (ReplayFast.packedGroup 6 0x80436540e981d2038400289eb013e00b44e981b922f254cc4dd41838c221672074c18303b61f6c3f489e301b2279c30a800513d6188c4f280e9110a27820edc9d70c2a00144f589e30c4627940ed809f005a158c22489e301b24f3c4f341db813e00b400289eb0a3e1494a8589dc8307278c06c89e7013e00b400289eb03de185431189e5008a113407489e116ba604c2a683d10fde276c0ed818283df027c01681ef089a01120f7c09f005a00144f589e30d62170c4ed804503de147c378892b28a107be07084df13b2027c016800513d601148b989dd091e0fe44f180d913ce060c1e88f0b16ba136c4f086df01ba40644cd923d0b0e4b9a0c1c0e109be276404f802d000a27ac022917313ba123c4f186e11c8e136c9e8975d0c0a27844f2855512ad036604f802d000a27ac07080d90a52276c26f804513b21a940c189d70c1614720c1c09f005a00144f580d90a52276c02284550a4a2774247851f0c3a4c6428a89e507a2179a06cc00513d6027c016804508aa191a050c6a32431027e04f89e101c207cc3088045000a27ac37084e913b20ddc898409f93a6027c070800513d61b8400489e70c1a4854a24861d1236107c4f1409f81420382002c0e1013e00b400280a18d4a0362002c09f005a038400289e70142036627489d88143027c01680e1008a00244f08b4d1e262792002c60d008a027c0168011218202844ec8823104a1edc3e187f70e2a00144eb94c721be0eac4ed4005813e00b400889dd08fa430407086bd10da21a41fc84e313b639648a08d8113c20dbc0a789e31cce0e948c186b7097a147c06c86fd0c2a455c2dc968303fe0012050c09f005a13a4070409f813e279c05089e50c02060a050c0e1013e279c35e804508aa07bc4f086a30c120284a6189d72182377cb9b902107c6443c4ed849913c507be04f89e7008a11542af80e1309a49dc4f1937b03de137c1c489db08da26920f7c0e10abe1af443782d509e5060e022845503de274a050c045013e279c35180a0813f0384789809f13ae2794302855101c2274c2af81b905ad027e4e981b90abe072443780e10eee278c17489e50afa154404f80c713c1027e2a88777190e18ec31e918f12ba41ec0c1804507723f6c71783c90bc2027c2078ffe85d33c4c07041db8fbe147ca2840e193d203841f989e081c30f5c4198715063a279c07089e5000627ac30c830481c301141eb88330e2a20b43e4831d13ce0f544ed800313d60d7c4eb90df0c2a4c6c1e880e122a22772070c9e9020a0c744f383d710661c544eb90df0c2a5a340ed83d513b620b43da94c713b2000c4f5830b13c6161c41590ed0f4a21bcaf0944d18a2038428f891b230903864eb90df0c2a23c430580e1265a0dbc174435f87ae20cc38a831d13ce0d7c4ee86730c2a0c121afc9e907aa276c1eb882b21da20b43e4800313d614bc4d5861526360f44a32431d87aa276c00189eb13d20f5c41a87df06be00240168529063a52044f2861526360f441ce89dd0ce6275ca28804486bf0d7c4f043d587ae20b41ea89d7000627ac37089e90d4217aa1ebc00313d647744f443d587aa27944f48003063a27aa1eac35f13c2161c4f4886f020a07d450390a703ee008c4dd82010d96278c3138203061240f21afc9e900060fa44f54341863a27a4302852507aa468c4f1814f06de53944ec84df008a325c4ed407b80f606dc0bd431da7be38d2189c31329610b562c3803325e249540fa84931c420d7a022c9ed008a285416a8137015601440048003142e499c354967a808b27b40228a110156014416a81371e26285ca9989bf0396185407442d5815601440f980451422013c0948611141e15e491740ab8156285400189ed142e0a2c8ee88370f060f72055c9ed051619640228a110c1a0a444ea80ab137e49f450783fb13aa27b44df831d066a1ae2055c659052227b41458400808b0b544df80450156014418288110eda27b42eb89d4808b02ac0288619008a00ac50b42d58156014414283d705221002022c0ab00a20f5c30a86190c2e011450b418d8c0e160a055c0ab0c2a0f5c43c8607031a00ac09b8a170d46188c50786bf0cde19b413e80d313da4d84942960d24c609aca30856f303a5a8434c83410c7e26fa0c6c0ab0c2a0f5c43c8c870cda19bc50b8623141e4d84942960d0d7e16142b740ab831a02ac09b89ed05060b544ea418d87ae063450b89ed039654cc4df418d87ae1af40c683e113d906363528a0509be06321f0c0091416181c1eb804f24ce537a022c045141d0f5e50a800313da285c8ee88370f060f5c1eed1e713a90f5e14189ec87a70a2ca4343cd88aa19421d4c58722390e8e2d885a90d260ae436f403ba00e00ea0e5c6b50ee1066e0cd81ca873b1ab4404438dae3653621c3c61326f10e162c887e486c719041f041c38d8a070a1aec72f2e4d079635281e485931ad416443578dca48b21a9c6a306c503aebf880ea869b184c78f43478c1a4c1219cc601101d0c96af491752f290c7e18184e30889061e181818685b3138c1fa42d78392060a159d6272635088615784ca826b08840a78135070e165a138c76d07ad09466308c81166a2ea4125c1b90a1d04de5968c6d17420c84125813718d5092e5d08c6d126e1dec3be876d0ece22641258c6d053a43845c985d7044e3194b1b8c668497))))) (q (q (q (ReplayFast.packedGroup 6 0x101c2bc8d2883df1a8c71541c3920e07bc4da806900da0d1c0e1875883df241c0f7898f25c61ce40e1d1c5038507be48381ef12fa00444db8009132e01b446b81f30c22193a0f7c1ef0fa21dd40e1c1c311ad07be035806f259a14244b0848309ba25ca0e1c90700d601b498881c283b701a4036860d111d0736037806d0c0e17b433c86ea838f0c8c19488c08387000c4db41b78d9e121c4d989772485065e151819705e212520d7cbbb037232a205dc3350df102d605a80bb1cb5069685e90cb078e3a1203bc07707c906869c383110bf5066695d928c832f56f49974189aaca0e6469041858652071a09cc1b328a903a6370865e804f34342cd8d348007000c013837d09720c0c1d340e182ce1c12060d24b1b0d02ae6de910c804f000c9ff84b90572009a015c28500a1009e25c82ad000612e40d280ab04fa028c0158423004d00ae0c2802b00061af425c81a5032e028cab59445015609f40e494e9018224348f992590e09030600184b9034a22bc09c8792804f009c3eb40ab81c2069425c80a3000602ac35e80e9098a13041998dfb01825bfc45740e981d203840c2c1890b6103a600186bd097206940cb80a3288a06148f980e9033253a43c44185805603840c481a50972028c00180ab0d7a558c0c29829246212fc88f80950426244a0c4c1a50972028c00181870d7a0624157935f0b4e39ac34f8099097e48c20c4c003034a12e405180270f26108c0c4402780061af40d082d30996130492a82b1004d068600181870d7a175498a81af2802513c0d08eb10e1506bea1c89af004d02160d98084834b0dac00141a180060c0c8d887932d1e224a0ccc0ab00060a5c060826f22d1062605581ce8273000c18180270562061c05586bd014657b42a78185115e070cb7f8199091e11d409c418580060c0c05586bd222e4a8c815923082731a6495991230996558a074c139039902ae1c180030d7a12e41818307055a3c4c3c9818701d20384051802b052a02acae68ceb030a58a41ec92a50c522c941c84185922619d20aecfd11fae085c7f040e9800612e418380e10b62108c1818f8b0f2616ac2c585770d7a00240e492f1046a057413e9629190e18540cb82bb2706293473680e90c0e08a42f488050ec2591481782191c9d057600184b906060c1c07085b11f161e4c15240f18d46557a070c2b9097102f62e489f08157000c25c8303060e028cae686bd04be0ee426293e6810b0724711407b8a521b84042836d010a0fe43058451017a188430f855f09621acc29480ab0cb21bb40708553134613f403d81b3036e06bc078935d0ab637440d081a5065236940c48d9e81e310fc2218ddb1baa01bc0258355144101ee25886ed0abe03842a984fd010a0fe432c89a30cf6182c22880bd0c42187c35985290156159c6d987db0fba1f64ac9940b0e761e943e190ed087e110c095897122e25eac6ed8dd50656012c1aa83db0f3e1e8c396872700f646bc25d40e1810a0fe4228855f0a5219642368ddc817b14a435991488157196437685db0c32426405589a317163782055cde308e63772042c0e103b614a435986e1010a1a8c30480a1105242643ed83210c3251bc0558c0b09da27ea055c0e1010a182435183590a521acc41483212132186437080a10fb651bc47f80bd1791021607080ab026e1154042832f06422fe2070c0e101e214a435984b1030a05742c683630d7e07fc351860903de42620ffc0e1030a057435f80f106c6163425880ab026e11542e181ef8c2a09642fc85f7076e17d20aec15d015607bc42796f917ee1a8c304835717c507be0ae80ab0dc21f2405091a71a5d061607080f10156196437684b10abe0f9c0c282310d324c6471e81a7a23e606a0c2c3e70b1a0d8c35f84d70d3a1224592847530524f72070c0f102ba02ac0ed86ed0962157c03c858d01c20f9cc0684d70c2a1a5434e8489164a11242e140e183b614a435986ed030a1f6c427917117121a8c304835701c231520c2c1db0dc21f2405091a71a6905760558505079a04da055c0f102ba0c8419481db0cb214a425880ab08aa0f3404285c30ac61f6c3e491a70c2a06145f486731815061630a818512023d2c5f2824f1531061633983cf17c502ae078815d0642076c29486b30dda12c42af80ab109e538c37892d30c2a09445d283cf174502ae3e491a701e2057419081db0a521acc0d380ab28de06cc0c287d921da1bc430a8b9d0ce62e920d3c32106521664376855f04a22e74471830d049e13b45d18b990c3a08f20aec5290dc21bd442788530fbe51bcb39832f08aa011407d8b990c1a3b22078c0f104960572078c24b17662e5c07886a308aa14b20aec1ef0962069c5cb8455010a170c0ae8bb683df076c32c855f0a020cbc1908bba83b714a432d41a78d66069c60f861d2f922e5a0d3c455079a0cbc1908bb481c311542b140d9863e41b204fc61111710016002809f01c203a435f86c10d861b744f189bb005a27ac4ed852901b2279c1018a49209e069cb6c888881d3274c07489e10c221a8c00289eb0506076c31f89ba83b754cc07040e9813e00b40ed89d701d2279c228860b13ce0a44086868081d3076c4eb80e90b0a038404f802d000a27ac43793b11f160fc401989e50682277418182af03ea3e54a27829883b703a4425809f09e621bc2c2918f0216) (q (ReplayFast.packedGroup 6 0x171c8268c3b1f323a0c02481910349012602481a5219a418c21987450e961d2489a855700aa044a034c00300820a6c1db84c5098212c41dc85b301920b7416d81bd05460b0c26585c7187601a4b0890731cf6086c8224069878e38447248e85304a06442138e8704ba393c3a281d30e92081c2ab8e1b017e47c472d4041838e0edc05380c906060c0432684f7008203946fa8858808303241808303038e13dc1db8421014e025c04e912d00260eeca4181bd0c9a0a8c16182ff046e0824857871f095258343388e11008200dc0e28067031e01a47368089021a099c44a8f4280831c7c02084170105071e32682a3099a130417f81c3077202a489441bda21e4a3c0de81c38546133426585c52d9906f6001961101920ae406482db019a22ba0dac1b50b0a07e2064c0c9037a4a3c88782a3164506f6947910f05461334a0d40cd819a01aa064c64d0006218c035809707720edcae482a3265e032417b41a9a3b201e20bed5c5182105ee0018334828f000c5774139827206cc0d88bde827327cc0dc8a3c821306e490840fd98ae042469b80fd07e6352a084c13903da03f46a581090d5e0b0c36d88330ea62fac0489501033e34fc1d68d48827303f40828d4a821304e469f8ae301fa352c36d88370f0620ac3df88330ea620b43ad810503da2fac1418343044a087c18d805903f6291c42483011a060bd41d281091e561c3465180fb19a904e607e8d4b0db620cc3a98139148e016408281ed02f504e6571830101fa352c0828beb130a0a8c844803b03ea4d0438f828309e241b4004829081fb051c07e8138828f34fc0a38d3702fa016452384e71a0613b41d286b719aa0f2c72c417d828e34dc69f81f3110a1fc43aa817b844a0a0c5f5408d811a051e0a3813882a7080c1618f2d03bd051e0a38a4700b234fc83d815305864eca0a9d53315c5051e69f81471a9212cc2738a4915c6340c324881c828f051c2778d2c828f34fc22a860d050a19a4409879709ce340c28390d10d163512046cd3717d602342768cd4811b07cc0a38d4b011a4dfc651414798ae051c1bb81530f721fb470a85a11a8a15e40948d3e82a70ddc72c96a31a06139c523408d87f2051c32c8981011a1e3c23b408d80ce06e436d88d3106a20dc3ef87832ce606f42c9834b084e064c140845b011a0efc29a41479a92051c1ef8d4a828f46cc6a4828b0c121a8c764877b06a2291c5b784ef1d8234b209cc00317d60a0c1488d49027234b40a383071b7e36f40a6c60d037251ea0a3c00317d60a446a481391a5a18341418a47037607246d38da929e105160e48fdc82730a0c06c40fd8d7e000c5f593b1115604a418f8187148e51fc6a28d2d19aa181ca7b40ab9b7e02aa064c4d5046d00be01780c914ce03f492c80b881fb00bc06480fd1fd900be88d802f1e9a019453381531bc903f6533814d0e0503d67248e7d0b6e3a1a058c1451eed01de0dd824480df0a446d3404d800a000c53789ff06421b84141804d145a1a940378a690c0e4432037c07714b6013451686a500de27fc1418005000629bc19086e101623c6c004866514a21774522407793fe00140018a6f126e0b1c3bd404d93fe00140018a6f126e1dec026896514b5013603789ff000a000c537889b20be0e240f681f703ea01340c6934701fa01dc534406f93fe00140018a6f126e1dec14183211446184c0378a5b028e56fc07a8677044e07a4a44939514d102d635286ea816329bc51c86b313fe0014190942b2912147ca3b8d6080df07cc0018a6f14461a8c4ff806d8dc21c82035d1bb0a8d01a605a80b11d9d019e09c900300d2000c033821300d501a63ad8067027201a4036810503da574a035c75b00ce01a403695d280cf04e4034806d00ce240c306800312160a148ee882d0eb609340f681f3020a23da033c003121605ec09c806700d601bc0be88f7020a00240fa81f703da23d40e1860711fe161c36d882d0f924c4c0d488ee838704e437086a100d201b4999417d8c2204e4001890b23ba20b43ad839a82f704e410a81ed11ca1a84035806f00d201b49eb938b0dc21b943718d8b1b36242c47788ff07da144418b413980d601bc03481db038e21cc09c88e70006242c370817d0386072447a81b302f61cfc39c87430ffa458c37581cd262636c46d08d8d11fe23bc1f385130069070e0e181db027213a4473417d83b604e447386070c22184c47f88f70752239209cc1db11c2076c0358069038e21cc079817d0e7a1edc0e193c311da138c47a87330271071e0ed81c7045223d20e3c1db0006242c0e181ff114a01b446081c72d9e1dd442a86f509ce23b20ffc4b30385076e035806903b605ec3a0878123d1076e1418217038601b40dc81b103fe076cb68802c83b7070c10b81db037206c40ff81f3050601a40368229111a000c004889f112e0c8c30680f4845313bc0e141ff916213bc43241db850601a4036824903fe06c40ed41ff8eba1dfc8f441db850601a403682490ebe1d04971875d0efe085c0e1800303b607fc183889f26de21920ffc1ff00061d743bf8759238a01b4870936f11b507fe03488b1117a00249d881ff1165076e001828300d201b4124875d0efe085c0e1918d03b60c1c44f832310c9076e32c82911b7a36fc0ed4217aa66070a109c06b00da0a0c0f98999119a4c4438d91e683ff) (ReplayFast.packedGroup 6 0xbd200cd329002f17fc00a800f21164e4c8484015802e005409d80170602005495e813f0355005e00b8019002a006c2c28d6f05464d0418184cf023e08ba00dc5850d9a0a8c9a090d901ce006c16087af257a01c40478099038a05ca00dc4ab1239005e00c86cd001e0a8c1c2801721b2006a00bc019001e007c01180172386478c33a40178032107c00a842305c2003c00f82c52caa1a641b089af0d9a55142e98637257a008400b84f900721194be192930e0100e621196b509ea048a00bc6cd2a8a13740e4801680430e5c1c884f709f600e47cd85f2803f006400780150546108c1c286cd21b2006c17096550d320b841489545115d006e4d783af058100660108019003e00842118015003600ec0e782b90079010602681b1308d00f600d801f0846003c2f191c3024a02e201dc2a305c20dfc160401b80420054151801b05e643644d7401b88460054001801b03460b748f795a68037005406d82a305760bf408f801a8043007c211801500420b84148803b0b4e22ba01dc99500430054211801f0522008417995a680430a8c01082c103ea169c01f801f0522108c00a90d90d3e039c01d95a68043007c148953320da0704082801b0b4e1b3c0cb401f803e0054a99946b0012480200fc423002a003ca99801f00120724010803d0bc64af48e18d86807b0b940fa85a7054635bc7038099099d00860e482a30582041417081992705007ea9980150546000c00f82e5007a20541c884fb01660084ade8e62807b005400f82e105ca108ca9982a3007a13742439545027a005e00b9382807b06742118003094e13e434f82b900425ad49e491a910f50086c1092ef0bde3dc200fd5330846003c99485e319fe552c23281b709f10066181820509be163a00bc19907e6170200ac01f0032005c211800f0546000c01086cd21b200f402a96cd11e60054771870f238639b433a810d047641dc1e29078802b005c211801f05460064181802100060154b6688f300820054148404180e258a4771403d807a12b490e4015802a4a4c14681c8802b0a8c7c586cd0846000c0208015094e13dc27d8391097e5032020c04905fd005600a866f0cda583494292088047082c31c4021802e007c02e80190846000c02a80230082129c00c96c700420074006801f0546010425380190606005c211800305fe1a4c36785ab03d613e41ca8043115e589489b82910d7608e2021d293115d008e00f80410032005c211802325264a6410788ae80470a8c25684a70606108c0018e6d009a041410a838b26c60da4011804305fe22bc3679285052213e4059816a80870a8c171820f023a0294ba881a08083007c00c8303002e0a8c75884f70d9e010417f9387041e025413580431dc5010616d80030846012201dce4d041d007e15c8019802e0a8c00180190d9a506c17c82092e2e00ec448801e80774364160803d1272037c01185851029007e10486cd0546483400f8815007613da00fd1091a75006600b8423001e0a8c00f82f927f64cbc17a86c3270e010401f937d0bc6026c04a80a5015209e43ab80192d1a3a3c27c801b0ada03b2020c01b0581007e13f80170546007c16085ab28d5007e8cb80170846000cb0895a6803712b427b40198216033c23740178006005cae4806b0602003cb0885e300320afc0ac95910ae60bb200cc3011cd2406c10e906c802f0c0401780170d9a0c0417a8695001e178c8e1801902b2040c01e80f9057e3ac460b8e7502e500660a485732e4e0bb49be4017a3fe0c0415182fb04ee000cb8b95c92b2201ac0ac8103007a57b407c90d90cfd003e1518003001e0d6c326801f0032006c00b830123fe0becb8b827702a2595a00bc01b0032003c00f835b0c9a0a8c001801700825c5c7038023007a48dc02ac2db009358444574041801e0d6c00182a30c9a006400d80410092070c1dc4041802e0d6c32682a3258e496c8878c09007e00f41988df90aea13e200bc35b0c9a0a8c001801700160104963900f05360bfc17c85c50606314427b404186b61934151800300820126054829b076a216a020c49306b6007c00580170c9a0a8c00183b9046e0bfcae49263036a22ba00dc019001e0d6c32682a300360104ae5804909aa578a020c35b0c9a0a8c020401b8032003c1ad864d0546006c020c11b022e302401f89208037003c1ad84cd258e403c896910f0092025c2c2981b2d690066007835b001a006400e801b0b22322c78583b9251e491404b981a803700741ad864d0546006c020804909aa1a7a024d2c7014e048a020c35b0c9a0a8c001830102364b1c807829b22b9007e1ad864d0546000c211806b03c65724625401b803a0064006835b0c9a0a8c00d812b1c320e5c3d78107060650da00dc019001a0d6c32682a3003e0ee410482fb05fe006c16f401f803a0064006835b0c9a0a8c001829b05fe47fc17c920d04120c0c1dd804d27c604141cb401b803a0064006835b0c9a0a8c1dc83b704120dc442482fb072e0c0c0268c150209003e0208021003e0a8c00d8365001e08fc1b38f61077a029c0248097086e4be412f86c309ee13e41fe8574809301041b3800f0546006c0108f61003e0d9411f83bd012e01ac21b830110c5010600180410092572403540498192010416e82db037a0a8c00182c305360ee41db85b30962130426280692bc6))) (q (ReplayFast.packedGroup 6 0x204ad34061833202ea00bc191002d0176292802c80ab003caba404980f2091c10181b91539010e0218d0b0c222f54001800f1a2e2b440f9936f0646072c3bd81790c2a089c3f480431a1607cc30896fd0b3e0ffc688404380ba010c51a8bd50506012468980091a0a06eca5f877d0f021ccc3ef80d728aa56bc0778c9110c213ca024c0430cb20a443068bd5050628d402a877f0e2a035c26380592dd23944be58c908087010c0048d1309de012403c40438086017603c805527d61df202ac0031a2e2f5449b8b58809304140f680032b1a345c5ea83d3033e3442021c04309662b42021cbd51a0a06e48f4877921da1dec141800309da345c66286e1285e1a942f58f07212e32442258d1080830024a018f0b061e0ec492f918f0a8647ea01cc00f000601045e38a8d00722f2c5e78185161d01060208bcd00860fcc5e2404380062f3c0208bcd00722a343578bcb0daa20cc38a80910b1a041414281ed060a47b430a81fb056501065cc80391796010c122845500822f1430480f100062f3c370812725ed010e01c82910072049c06c404180062e6401c8bcb05b2091422a8a8d179e1ad40208bc90e9a0ce2020c6bf11d249dc01d8ead04ae456a01dc58503c2174201cc003004700e45e68bcf00462f1c5879391001e2a3201cc03b007100f614e85308077008c5e3800f151a2924101903d060e27c40a98b9880732f140118bc700062f3c44287e70ec6003c546848b161d008e0118009178a00e41f98bcc80730b64011c24500464ec418389f1173201640e481b31c5e4a94b5986748047003c0b48bcc8043018495a85b0803f019c929401b80ce044200cc0672355005e03391b4802b24dc016400f801e005400c82b900350056a99801b001e005c00f8015004600e401083f3026d00e60078017008a006c00f801500461e34001953312762ea46408c6123d21dec3c087df0071008ebe19293004500e600d800f002e0114027946f15ba035c872813680470a8c00192ef3042503415c83e70bde584412a86f6802b54cc00d81ed001e005c0228003271600545d4827b03624a4c01c4015801e54cc00d81ed002e00540048137183a3aca00ad38b2392011402781c90f1a005476782bd1cda3cbc7d795eb00e6038c27d82651839007e0079533003607b400b8045009e000c00f800903921e34011938b184257ac01ccba919023094a51806c8047003c00b801f0012006ca998021802a0af443084fa803f54cc00d81ed001e000c09b801f00425bac63d4021a3ba027c416401f800600e200dd533001e005c0228003003e006c148802b004222bc035834f2f9657240ae821502ca032a010c2bb001e005c022800305c20b6c010816520dd008610a97cb021d006e00f82bb001e005c022800300423e2c2ec813700360854be5802305c239b40e492932f85008e15d88af04864a4c9c18e6d02664af40b88e1a8043003c00b8045000600845d4807902ca06c4147831325e204da010c00f009e000c082812d1d4a04da00fc00f002e4ca400c9259125a007c2d58f8b0b16421a00bc01712425c9c07c84b3004204142d586d9191500860078301002e007e09b81f32035006e0f9803880330a44010401783da0c0400782a30006006c00f801905d607640119533057e4ff401c803b03ee002400b84f10b0a09cca8e8f60807707b409b924f1d6500e65d48c8118f2063459a401986020a8c00182fb02860062011c291001e0c04010c02b20d9007e00d8301001e0a8c00185cb0232045c0a1816700324e140ec93872be2421c010401b8602003c15186950d9a007c9c281d9270e0bbc188937d0036029400581670cde008200fc30100060afc00f80232b4e46fcb0882f5027e4af46c34023819a018433a401f852200bcad3401b801e1b3c06b86cd0d861a4c34a830105460bac9c281d9270e0bcc177831126fa025405280a9077a006c278801f264600841c6800902950086028906d13160a2c586401fa6fa02549c3938505d6000c3ab81590cde5a340cd84ff0c69006e08183fd02b10066ad3961105ed005e08182a30eae07642c291b706b9005602281c90f1a3fb2007c0170576005c15c800f0d261b3401c400f802a006c00f801706060c040118747003215cc007802100721a6425784f7055203ac78c4039802e0c0c1808023042a01e400c804d003e1d1c2b9856d0036005400782a3000603148628e6d05c256f4090804102da1062010c015003e005c181830100461d1c00c856d001e0e140108d07253e3b8a011c019003e15cc00d8017002a119422f85b100721b34011403986060c041488449000600e40e782e1270e39b4771804d021a34cc20887690faa17ec53040398522000c32a8279115d008e00b83030032007c232801506020a442b6801b001e0e1401080231a0e163498f97071dc5008e14880030ca6082c45740218ba6173c170869914e60a1a00fc01b002a003c314401b802e0c0400a800f14ce01ac066913b069e4964049800b01c1006600b83030602005427c84fb090e380200bc019057e005c00a800f00360cf400c82ab249615c491081771de9005e00a800f00360cf400c801f002e0aac925857102ea05dc01080d11de900867dd8fb90786385a00fc015001e006c19e80190ae6005c0ac92bd0181006e001806b0032472417595c90286) (q (ReplayFast.packedGroup 6 0x2cbc55681b1064900ce0f9806c8057003c019803b005607cc09b403b80060cd41868069202e0c1c02281c90f1a3f3a019c08904da01a2015c02b173e2a2447180031756022403480070b0a00cc0288b0d00f606b406b8b9d091e46e4a27402b800600ec631808900d2013c0dc806f026e001c1488051005605346d38dbd060e0722037c1b900d21afc02786a300de014409488ab00e6023a037d0090f0607ba01dc06f012e1ad4191803b01120264028828b231a50743b5877b18ba18543b691d9044e5b3c016409980d20fd404e84e70ef601143c693ca80df025c04c804503760c8c1a2803b0ef63c4429480d7013a072402881bb26160a24037409d80d2013c00384df2e921f8204cc08902c201a204bc09700a20a2401d800300d20a4404c8307061a02aa04cc097052201441448aa9007601140dd94bf0ef60514034804f0fc21a940c38aa2812f2aa401d806901121afc0278007026e1a8c455808fa9e2011201dc08900d200ec3068051000e04a409b8603155d00ee04480690d7e0c8c35a808f0cc247d401587850075023e03480070252493a044c003010e31d45568c5b011204dc5d183230d46013c3089316811b1a8c30894488113000c0438c7518b6022406b8529155a5dd45d1408980d2137c001808718ea2ab45d1832300d2001c028804f18621a947be4087810e000c0078bab156a0a0c93e8b36810f02240288087001e2a243c58e448113021c0348007026e0224189800f0f1502260078a88810f01a41018087026e001c028861d060a0a1440987510fee087c7c181ed0aee16aa043c8851f7a1f9c3b1848b161901c6007809080d3003c0348071012101ce3038c7a80e301cc0384081860a477ca59407380d2003c08281ed00e62a24357801b00a205048738615105a5a343ad821080e701a403980510037003c1d6801a80e701cc08281ed0006003c55a86af033d01ce08281ed0d52067a038c00f02c501a6001800f19022ea4559828303964dbc30a877b0eda2cd40b196d126e2089cb468c7880c3181c52b404ba50e5194664404180721e7424f403f8dca1f82012c00302ad008601286a51f1607b40048021109601040c68b5080433e2c0fa86a5029e00fc2c282c3001200841c98245091a534c2948cca8043002401086ed05861384025833501ba22dc28f94d2809756a4a69402580120094a4586070083463c37689b129a6042c10086d30945009637084670dd5006e0038003001e2924020858703aa4bc493b945d0102114c30a8061294e01a40258c0717562a7c8c493c504062074bad882b06120af42dd8e491e760e7c3b1812b01621a342c0802501aa006a025c06900c201042c381d508a6185493b8081001e292437086a124ee0dbc97881ed0b0e0024007804b152652040b78a8f010e2a2c33295de8097003c00194a724ee4bc40f6858728ba01c48c493c50406021c405882b057a16ec8f6904b1c923cec0c9832d0ec61a342bf8581009610bc01280b705a2035400c4071866e2c62034c0610082161c0ea84530c2a01a4ac3800f0006529c0048071062a2b9a038c00910160c84230802c80d3000c030804125e207b4007800900cf529c14180692312019c41b810915dd01a69728d5a80cf54048f5918880c301042c381d508a618540078a49000e000c004807900c2019c1538b0b04060a0c7eb915f206d019e007800700060a0c566826080c34bc4003800f153a080c15c903c8083001c001800f012201e403086a50082304c54e8c0b212e1fd45df4041800e003c001809100f2292419a8acd0082019c5ca82531615010630a84690cda19bc134804080cf0a0c13040618006003c0488a49000e0024010806700c200e2033c007001e000c04880790be2598407d830f29160cd456684691ba6199c348406195964ef40e58cf68043003c00181c906120182003c0090042147c001800f011e00043cd844900ce58ac273806904fa001c26f874d048a00e4c2982630b91001e003800f011e000c01080010f360024033962b09ce5f2c4a884c90a3e126c352807129ce0aec73689d113920e3c4e540718012126c003800f011e000c01080010f36292428f962b09ce13244a897cb29ce01a415c82bb04fa01c4a1796b1270501c6352800300e239b4500838f13f101c64fd8ba502a63002003c00f011e000c01080710cda111c0034071801e023c00180210872001a033c0a50922114a003c021000e0004004846f0a865862010c00f00ce000c04484e7026a2924a0180212c1e01c4183970b03a101c6033800301124a1419d80708043019c94280030676008406e80728043019c044928500060cec0108071860e420a010d27706de019c2c381d526c2022427684e7026a500c010928500060cec00488ab0d2a135c038830c81130e8c03392850012482c047808d14924a7c0699113238644dcb468e8f011216ac34c86930dbe131c28a80eb057621ea044c08d00ce583400480890a850236046808f826a3e2c2c293b104425de2046c067250a19b4001833b2c1e4bc4af2800901ba02261c482b929cd01ceaf292f080e30fbc854830d0e9a07442b492b90a1a1484046406b981a2a641948b1a80cf019c034c6752d6619bc0078ead00d2028cad340698cde003c75686752d66002426f88a729cd019e33784b31d5a22ac18386930b52) (ReplayFast.packedGroup 6 0x6c58540af803633da056c01b171902ae00d8b428153006c5c840a780362a12052c01b16a1028e00d8b068143006c6bd409f803633ca04ec489002d026620e8016812f5cd400b4091a65a005a047c515002d02062188016809f4794b5d402797fa000c6b680271aa602045c04027809e000c04784e5004d013e001808f002e01340d8809717022e24048804f22f9025e001808f1ada354c24e9775012d0246001808f09ba009a047cd6d17022e240488d0d0d661b8449b877b050650aca44851f0c2a023c2448ce51d926064a858794811f24dc3bd876d0a2e056c0474091970235b40408d531f36056c49b877b0eda023e406809681032ff4190855f050652c41c0877b0ef234343b690ed010232c40478ec117fa0c84a58808119621de4876877b0eda0a0c1c08d0d0f2a024400b966f012f003c57a4091891e5abc98c815b0a3e5f6a047cbfd064219dc33e936722e254c4243851f093a4c6494b40818ef243b43bd876d0f062ff419086e10abe184c05a87e119ca19dc33e91712c5e147c3b7849c80e35bf49dc961a80db2c0c5c683291af5015614595292319010e033806d17a6000c00783f50c622a3c0218b11201601543b2406d80ce001c2638291096e41b2033c01b17b501563f481f3110a010c3f48fab17ae04a45ec800317ba1b8405040458c061f82008c011002d006e007801a80831a8c201401b8082011408281ed00e2161c00186a124ee006c88e836f00aa019c5dc8c110dc205ba033c29105060ae48364055808a01c4020927704564c84082800303ee07d404b86d503da20cc38a882d0eb60202020c04100da011408280710b0e000c4cd825a808301040388003075a015441b8783011e4dbc020804500e20eb40048066811f0104001804500e20eb402a88350fbe00ac004806d011e051c8478abe811f0114020800300e20eb402a88370f0600240368e390c260272036c06d008a01c4115810503ee452c020800303ea025c36a882d0f6a023c36a88370f061d340938342811f01c40828587000602640978017013e06fa020c045020a08ac0388003011e1b5441687b5012201b40fb914b007207d42c38003013206d40978041013f0dbc2d440998b0e08c4322801680db01b402240918006023c015804500721b544198715105a1e943ad809900e2028c1d680091e5a024404f903d082a594a051c10503da01c401586fb056a02045dc409f882a2a2a04ec523156d02662938044812f529c0da8ad680cf000c022810503da019a048cbbd00722fd41b9844d069901161f98044811f1aa43578a9e808b000c0228a9515ee477441b878314fa52c2046c3750055022e00780a28113185430e81a880f7113c015406f86ee00aa028c1f32c25005e028806f002e34d45f48003001e517c001808b01f901be044830700f6003c00b800300de333401c924927620c4c667406f805601bc00180fd0dc2060a037c089002e2f8403781b909de348a037c00301fa2f840078adb06461a9498593cb0ef61df43bc876d0ece43b48198b652d9e402c0378d2e811301ec007802b002e000c07e8089001e000c07e86e1011e27cc4e183230119023e03d802b011e00e41bb96a30f721fb4aad408f805601ec02c800f011e2b040d883772f09023e00180fd0646022e370808c81132b6c5f08a3f199a0c8c0d880f300b2504c1a2407b830e13b426f807309d200ac00181c90aa604e47f5940f146501ce8e49259084602b200bc073001e00ac00b80510006022403d945f17d2510c65040898522000c07e86e115be2f9c14182b70646512419a8dc080f701cc00b82910056000c07e86e1050a01ec37d8bb100fa113c0578689010f1d1c6c9407b850a000c07e8073002e0a44007802b00f6021c8c68e450efe1c5430696e9193501ee01582d908da040483c4073802e0a440158051000603f4370807317ce2fa4142860d00f600e435280e925ee2f8c22a82d917bd01ee01584ed20be47240ca89f280e7005c148800f00a2000c07e86e100f602240e0807319a636f407d830881130a440078089000603f40458adf19a2534c26f84e916b5022e141800301fa1b846e38f7c8113003c001808701f901ee00180fd001e01ec043c32323f901ee00180fd0dc2005c00786a5289252c47be8d410ef62b7c3b681cb0c2a5a3411396cf16d501ce6a3945f1ef9005e028800301fa1b8400380091a5600ac0078ae128be2fa435a81cb29a64dbc1419791037210cc29595a90ef61df43c087830ea21d9c3ef807300f6334c352856b212e115c6a183ad00f20c9c5c986250596088c1508059002d01ee04589b280e71d6c39d828319423f4c03e85eb016a56bc795817f0cfa07c407b82ce80a3003c1f98051008a2b6a028c05100db006c038405187e601c4007806d00a101be11386150bbe4764698406d800603f4354800f00da2b6c548810503da067a036c045050a04140f68587000603f435086e1052501a62df85bd0dde5db2028c00301fa2f9c141831915bd013e0798ce4808b013c02282c307e60244357800317fe01445fb9637044e1b54416876d2d9e2c5a028c04507e6000c2128bfe809f0fcc02280030d5e2ffc3708b12808b1abc16183f30daa20dc3c18283000629f41a1403b86424652015c069005613bc015806909c6035c022800f0006021c1fa8c751746)))) (q (q (ReplayFast.packedGroup 6 0x1b8435286eb0eea1f843b2801d012f003c064405d80121a94027c6e100971f843bd893723d206e40164045800602e405786a5017e0a0c008811b016e3b040598009004a250200ec2c3021e03a480593712d9e01e4bf080268023184c0088003017203f408981250012003c07080dd026e0b2405540118022184400d4011808a00240018011001e012c1d6801d00f2013c07380e9017e06b4064404f8222013c09780b1300a02da027d4b10ef6013c3e480c1018a11e4053404f8506534c93e805c803b161c00e4045802218340018045009e0402022c0a902be00a407280a9126e1dec3b6880d0089013e2c38067012e497c98f848503ce050a008c0110097181c01340118c1a161c0a3809f01da11ec2788011029616bc001812b0a5e012c30a888b109e1f2428183d1009d012e3068147013e03b42788011000604ac29785870bee0f44025860d028e027c07684f10022000c095852f0d661f3c42991710c1a014a0a5c60d028e027c07684f100220dbc8a087b322c6052c1e891510051052e306814701da0dbc04f91410f6643b4278801126361854445802880230044033814902564c6c1b786b30c2a45043d990ed0de6014e02980a88293019c98d85870bfa09d489e85ae828f0024278401d80b600720a2c6e31b2a6164013411d928204749c58db88287016ca27414180ce5b7203fc027020a01fa039c00309be003c088833509c201341848073027f016472e413d825e47a209ac11b0f21047603e8291023236544a040eb823a03aa098c61d00f104ae30680ba824f01f4055411d816a514c021411780fa02e2084c1b91b1903e607c80b30a4202d200ec067263e005c047801d2d71041e370882722c60b9c41d86b101ef0f44b6e807881df0274047402b873e00aa06ac3a10055034e1e0802a80af015c015405980b200aa068c4550055033e27e855c802f146c00b406787ce005a02dc48f002d01560018ce6803f011c00f404fabca096a024c00f0221011600780a2807b04c4001812f0056039c01e8027008a006c2a58137009214a402184e1169a00e201ec0e7001e0324001812f009e184c09b80550079013e0738003025e1b84015802300361a8c02d856100aa013c09b405b8046006c35180e7000604bc370802b009204dc226804f86ea4f4a024c0e7000604bc00780c9007b00f400b81ad01d101163038022807b000c097800f01921ad4098803d09c200e408880e922e2016c027403d8006003c0158067008a009c1f380cf1c7a069c1f380c9025e5b7408880e9009200f2022c0e7000604bc370813101a2213c4298f39007203ec00d86a30089034606a812e819f0f9c45b84f080ab039c28f81070a525cd4021402380aa045c001812f0dc2003c01580cf0372032435a80d100461a9476486eb107e213c3ba8f390086034c28f81070a16056c08896bb01d1034e00180d281a3003c001812f0262033c0dc80d101af14a4270804281a3000c00780cf025e04c40dc80fb020600ac09b844d01a2213c06ac0c90d6a034e088917081a304dc03e812f0dc204c43d287e1069a10241b7932d09c2041c093855330b23672067c003025e1b8409880c101ce1ad4191936f05061dec3be875b1d921d9c12280fb026e1f84795867d03da0b347c5813480ab000c09786e10262003c015860d019e03040738323231a01543bd80f71d9203ec12240cf8cb20a4408c802b08aa06e400186691022196409786e102623b24344803901f611b202dc02b00b60304a6980e680b7016c0649673037245fa02dc6b500b65dd44ad884f10a603bc0c081b302e21ed479c84a1019e1a3c240847f06f214c47d381fd003d033e24f84a50d0605c44ad40adad660c1c01740a1889a00aa036c00301664c5c05f4027804e02b406784eb01ae028406982890006003c148830900da033619a9068815b00ac06b80a101a60a2422a8e2c814302b406880cf01ae000c0509775021204f409540ad81ae009c0018105001213ac00d804d03622b74a7a402781aa005c0138101015a047400480cf01ae000c05081b90a1e0334068813d8006028406b97750a3e142c056815b0315035600180a109fa035408480d700060284a6980d1801e034206ac027023a0024080402781ae03543528003014204143f0877b126e02b200dc01b004d01b600d806c8113006c044402180360082024c01b0091009600d80248277006ca9e404d8036013209cc01b031104de00d81ae80a7006c02941358036091a099c01b083104c600d81988053006c014412f80360a9a03cc01b00f104b600d84d28257006c2514127803604c2092c01b1d11048e00d92dc8243006c833411f80364ef208ec01b0f29046e00d98308233006c0e04117803637c2089c01b3031044600d8acc821f006cacd410b8036573a084c01b1df5041e00d9596820b006ca654101803651ca07ec01b291503e600d945881ef006c86940ef80362412076c01b1a3903ae00d8ad481d3006c58f40e780362fca072c01b181d038e00d8c8c81c3006c55e40df8036325206ec01b1775036e00d8cc081b3006c65440d78036302a06ac01b19e1034e00d8d7681a3006c58140cf80363572066c01b1a35032600d8a9c818b006c56540c180362bb205fc01b182502ee00d8d7c8173006c66140b780362e5205ac01b1a4102ce00d8d628163) (q (ReplayFast.packedGroup 6 0x6e42af80090006004c1818307039228bc005817b00b21d347124015801e1b8401c81b90d461844985803b14e9004e007817b2106003c00493b10012004c00382910026002c79695a680270024001801309da246c02c800b001a02142b44013800629f43a6806f0026075c31840138012000c009805909ce246a009c009000629f4039874d00de00340058e5f09ce246c2b4946b039206cc0798e02801b004c00780030016003448d80591cd1004e0078003066a420a006c4ef0011002e0178009060e44ec00580650126059c04a800d011601cc952834f00c64724533800f00060cd411988a112361d3407984c2802300e403b80bc8013004c00180150012005c00880bf017202cc05082831c59004600e80110036040c00b8013002a002400180730dc2009428f80f901de027404883d1006a0dbc0aa802101b201f43d5861300463632010c021003a006c008810300e6004c00a80090006009407c815501220dbc00b809d006a1b8429480df026602840848e6080430094008801b002600540048020804b000c0248013002a0024001801100e6003c09c917110aa214c3c187df004a52c401e40258026005400483450aca039a00ec0030092003c19a801d20d2005c012828301b9009600180110026006c024800f066a372c08d8015001201cc09c861300da5124414802181ae039a00ec013001e000c19a8049002e00540049285131a3f8c0118613026d006e00980150012008200bc013002a0024008807301f613e200ac0030022004c00781190522005407d83090092033200ac01b024a0a4408c80030022003c039801501ba037c07080db29a6559c19181cb0c7e147c29780271b8202048e88088802b01f400a801b024a0a4408c8003001e039405183230c7e37046c9919d0105005600a81250522046403d80168037005409282910232000c05c80bb00f601f400bc689010e4bda00ac2910232000c00986e1022e0512009c013002a000c08d804900960054001801b0d4601b430780b88027004400b800300e6003c0248335004a0134045907f002604fa00ac00f00361844001801100e604e4014801501f21b9400b801b0d461f8407587c10a91005600d8003023600540228026802b000c00880490052005c0398015003a460410690aa805300440018073001e0094026808b2f96012419a813e804b13ac00840178052000c00d8017004a02fc01f80e4804b000c089801b0d46046414880330172009408e40338d46017200bc017006600a402780dd0646003c070404f8036023400b86e10052044c00d86a30151005e01980290226000c00d8011017e02e4012807d009e01fc02980790af24f5490285a32a560f4437287ef067e027400b404f800602e4046801a806700a40898003003600cc02780b9004a023400180bf003601fc029831300f1005e3a08e8b002d014e03e96dd2c6e0f4411387ad070d013e014804b8dc2044c00d86a3002201cc41287a90096010c06e86b321fe01f4414851f011a03bc1e8840a80971b8408980ff003500ce0148113003600cc35186e1104a1d7402580db07d60392025c6e10d463df401fc3b301b900ce00180bf017202ec14483430ef61d6c0128f2a8053000c00d8029006600fc0138105008900fe090800300361a8c01f80bf01760a24a93834301a61e0c0128352807f004403986e1007e010c7be80ec807f1acc87f8099105100ce014803f004e000c019801b008b15ec063403f800600cc00d8045007e221403c403f8036184400186a3002201ccb6e803f07a2019c07c8add220e213c341848322e202d2022c7eb000600cc00d86a31edd00fe232801100e618b4b6e858d06c6591c8e98067250a457c06785748067004403986e10dca04140a0812c8053000c0244021802201cc27c401d86c601cc04e80670dd2005603380ee8023004400a801d013e03943528283000600a43708053221900760198011003a00e400180af05160294010807523ce185433e93670ef609c4b46401d802200fc3528003017e03a40078111003a032201fc0030022046c01f40338006009c02280bf00661a94008861901d2548c04b4045802200cc01386e3007f1a94024935a8067005401380af0246008601c8011014a042c145822d00e9007635a801d0262199a00ec6b50dce209c33391c50c2a1864b6781dd004d005600a800926ce00740088003001e046c0889448802b000c00e8015020a00cc008804b0d4a4d9c010800f0189008600181cb0042047a019c011015e1a943f0877b0279005600e80330006004400a80af0d4a0a0c01f96dd2c6e019c11386e521ee07b47c58024807f000c00a801d006601e401f8135003500fe00180af0d4a0044022877b03ca00fc1b78148802b00740088015009e19dc33e9367001e008c1d680c500f20c8c403404f8dc200440859448802b1b8400e803300221a943f0877b009e5b742c68067020e0052027c0790dc2004435287e10ef60074022801b0dc21e42022c02323d1007600880390006007405f403380220114370804f00364d9c01980a701ba0dec054c1f300061e443d580f700fd029e0088045009e4d9c00d805d8dc21bac3b087e10ef624dc09393cc8067038c0198038809f0114008800900ba00e409d82450506013c0dc80c31f8e4a144c68d8c80bb0114008805d003b) (ReplayFast.packedGroup 5 0x86467f901e8037007452a8bf706460a0c9b787810fbe006c6a681bb02f6002c02c856b1ca638942248032803f00243708615007a007c191866f04fa1a8c410401f807a1bb40148009003e00b42b4829d005200b41d6807117dd007e01e8615075a0024376801f0dde01ac33684490ac64e6c3ed401f8d6a1bb419a83ad0cde19b4224832f15a65dec021851f00b600ec0479625003e267c7478240807b00a401086ed066a0eb4013800914fa00f458b80f127762fe201ec615007a353c0168245053a1a94763403d807a1b8402281bb1b5d011600e86e12592512201ec01d0cde19b413e8449008e0182004c0010dda1854004803d15e22a540148ae5003a271c53e81bb22de614a01ec0090c2a000401e8029075a1a8c37680450dde15a40248a990c0619b437084491089012601486ed075a01142b4801d12361b840204045803a1a8c337866d04fa1124022804b008e272c024800480971a8c574802d0093180c2d2404783760d248824045803a19b422486a314e22a644de8a930c065a4a01eca7f152e00744e4866f0cda09f422491e70f021f7c00d910515cd002600486ed003a002c1488335050a006448d906e8033016472d400980922a6a000c00f003a002400c862302f6002c023801d02f6185431180190012012c02285b30002292401e40458b6605ec0058045008f272c5408059008d012e00480190c3a003c024c01d139a05ec00580591506011e1908e72808b4494336403d88d21bbc4544009803218742d98615001e007471d89bd153619b452480090b66016489280f48033188c30e85b30dda0b0c00c801d02f6002c01e8203007e1bbc48d806b00b20004742403fa07e220442e87fe807b007400582c302f627f40be802b80b239ca00cc62506461ac4a69936f04060a0c3be87510ece1fdc5c982cb053e0a84023819121aa088c03481f100b2015c0158018807701cc037803880270abc0094035801e05ea019c4d10521009e0098155004e0722017c74d00de29f2004c0ad001100a616c8008800f001c0044027863e0022000c0010011009615e8012803f0ae400940198032035400f40238116004a010c009030e004a00ec009060e004a00dc0170029003600680150036015401c800f158a0c8c00b82450372007451381c900b2002c0bd8e24803b139c004401b801e002400a80070072000c009800b02f60c1c3a6801b0516138c1228011039203447f792a31fbd006e004874d0a8a001c01c8ac919ea2d3c51586b5053a5d9c0d88059303e1dec1648d850eda1f8467785df2a61005600484c7002500360048015048a0c7c006401789c6002200ac0150072))) (q (ReplayFast.packedGroup 4 0x24001917b003a00342e08ea300de0452006c0351fe5002601a8003003a003c01680111fe50006001800f00020744009802b000e000c00e800f14ca002400a801d001e272400286b52f92005c525400180060074007800d0002006c015802e8003001c001801d001e000400f806f0032001c000801f00060074007802b1f7a2742015c035001600aa00fc0350016000c00e800f14fa00ac52e4001800e00d40058003003a003c00f800114fa00ac4e3400180060074007806f0002006648d8059003100062bc80010d621bcc42788510fd21fdc1308f750b4100960008024805f29b400f89cc80430084017401180420042016c0210e99008e0108038803f00041018323206640a4428868d2e6500669db887d00a1004e005802d0522000c0078335003a006448d87ff003e00dc00788930136076442e8013003a06d4011401f801e000c00e801912360cd41488027003e04347ef81771dcd00b6148801d0032003c001891b066a002cada4019803203cc006c021001900962bc871880330094148800b050a0062012c00f00060cd400d8291003e032c7a8805f1fe5007e3ff80251ea1006e392948f1611002600e8009002e008a004c0010012007c00d801d0dda1b84011817b001601cc0e8802d145200e40208244805b01bc01f8e73214a) (q (ReplayFast.packedGroup 2 0x26f2006c0230056002e003800b00060074007891b0042016473d946b01e63822004c00b0006007400780270052002448d856900b206cc7174009800e008c00e800900de00ac4fb40098252001c00e802b13ee5fd44fd40018002004c0138003003a003c003802902520024006891b00420164018400d800e) (ReplayFast.packedGroup 1 0x86590025000600080130046000c00e800f000e0024005800d13ee27e40028a01004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39993 : (runProg 6 (evenMask 217) (s39993,get4 s39993 0) p39993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h46 h52 h64 h84 h90 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have good : Claims4 f s39993 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R (R Z7481 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R u20 Z922 20),(R Z4837 u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1931,(R Z5643 u96 96),Z1931,Z1931⟩,⟨(R u62 Z2774 62),Z6732,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4014,(R Z7738 u28 28),(R Z295 u78 78)⟩,⟨(R u20 Z1187 20),(R Z5427 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2093 57),(R Z5707 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2939 57),(R (R Z6872 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,(R Z4456 u96 96),Z481,Z481⟩,⟨(R u90 Z1423 90),Z5503,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2310,Z5794,Z2310,Z2310⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7034 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4645,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R Z5575 u93 93),Z1735,Z1735⟩,⟨(R u57 Z2522 57),(R Z5989 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z7254 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7539,(R u65 Z33 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z4856,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1977,(R Z5659 u100 100),Z1977,Z1977⟩,⟨Z2834,Z6782,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z328 71),(R Z4316 u93 93),Z7769,(R u71 Z328 71)⟩,⟨(R u57 Z1251 57),(R Z5443 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5730,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6908,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z540,(R Z4486 u100 100),Z540,Z540⟩,⟨Z1557,(R (R Z5520 u93 93) u96 96),Z1557,Z1557⟩,⟨Z2402,Z5816,Z2402,Z2402⟩,⟨Z3384,Z7069,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4700,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R (R Z5592 u96 96) u100 100),Z1770,Z1770⟩,⟨(R Z2584 u52 52),Z6233,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3668,Z7294,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z87,Z3875,Z7605,Z87⟩,⟨(R u22 Z1082 22),Z4878,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u71 Z2019 71),(R Z5675 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,Z6811,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4371 u93 93) u96 96),(R (R Z7821 u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5465,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2217 108),Z5750,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3047 121),Z6933,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z580,Z4514,Z580,Z580⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5539 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2433,Z5832,Z2433,Z2433⟩,⟨Z3456,Z7119,Z3456,Z3456⟩⟩,⟨⟨Z791,Z4802,Z791,Z791⟩,⟨Z1819,(R Z5609 u96 96),Z1819,Z1819⟩,⟨Z2651,Z6497,Z2651,Z2651⟩,⟨Z3718,Z7367,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3963,(R (R Z7671 u52 52) u116 116),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z4895,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,(R Z5691 u100 100),Z2059,Z2059⟩,⟨Z2894,(R Z6841 u28 28),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4423 u96 96) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R u108 Z2272 108),Z5773,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6976,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z615,Z4583,Z615,Z615⟩,⟨(R u65 Z1695 65),(R Z5558 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z5851,Z2463,Z2463⟩,⟨Z3534,(R (R Z7170 u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R Z4820 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,(R Z5626 u96 96),Z1900,Z1900⟩,⟨Z2729,Z6685,Z2729,Z2729⟩,⟨Z3763,(R (R Z7442 u52 52) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7494,(R u65 Z20 65)⟩,⟨Z958,(R Z4841 u100 100),Z958,Z958⟩,⟨(R Z1948 u46 46),(R Z5647 u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2783 62),(R (R Z6746 u52 52) u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4024,(R Z7745 u28 28),(R u7 Z315 7)⟩,⟨(R u22 Z1197 22),(R (R Z5431 u96 96) u100 100),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u121 Z2115 121),Z5713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z493,(R Z4464 u96 96),Z493,Z493⟩,⟨(R (R Z1445 u84 84) u96 96),Z5507,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2320 u46 46),Z5800,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,Z7046,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4655,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5580 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R (R Z6023 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R (R Z7263 u52 52) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R (R Z7559 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u22 Z1032 22),Z4863,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u7 Z1987 7),(R Z5663 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,Z6786,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z332 71),Z4330,Z7779,(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R Z5447 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),Z5736,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3019 57),(R (R Z6915 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z545,(R Z4492 u100 100),Z545,Z545⟩,⟨Z1566,(R (R Z5524 u93 93) u100 100),Z1566,Z1566⟩,⟨Z2407,Z5820,Z2407,Z2407⟩,⟨Z3413,Z7074,Z3413,Z3413⟩⟩,⟨⟨Z754,Z4706,Z754,Z754⟩,⟨Z1787,(R (R Z5596 u96 96) u100 100),Z1787,Z1787⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6307,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3675,Z7299,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,Z7615,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u22 Z1097 22) u30 30),Z4883,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2030,(R Z5679 u100 100),Z2030,Z2030⟩,⟨Z2868,(R (R Z6816 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z365 71),(R Z4394 u93 93),(R (R Z7840 u52 52) u116 116),(R u71 Z365 71)⟩,⟨Z1361,Z5470,Z1361,Z1361⟩,⟨(R u108 Z2222 108),Z5758,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3057 121),Z6938,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z585 108),Z4532,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5544 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2440,Z5836,Z2440,Z2440⟩,⟨Z3501,(R Z7130 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4808,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5613 u96 96),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2657,(R (R Z6527 u52 52) u116 116),Z2657,Z2657⟩,⟨Z3735,(R (R Z7390 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3993 u93 93),(R Z7688 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z4899,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,(R Z5695 u100 100),Z2072,Z2072⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4432 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5490,Z1379,Z1379⟩,⟨(R u108 Z2280 108),Z5779,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3181 62),(R (R Z6990 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z647 u78 78),Z4594,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5562 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5858,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3579,Z7188,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R Z4824 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1909,(R Z5630 u96 96),Z1909,Z1909⟩,⟨Z2741,Z6715,Z2741,Z2741⟩,⟨Z3776,(R Z7447 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,Z7513,(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z4845 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,(R Z5651 u96 96),Z1954,Z1954⟩,⟨(R u62 (R u22 Z2790 22) 62),(R (R Z6762 u52 52) u116 116),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4031,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5435 u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2123 121),Z5720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z515,(R Z4473 u100 100),Z515,Z515⟩,⟨Z1464,(R (R Z5512 u93 93) u96 96),Z1464,Z1464⟩,⟨Z2336,Z5807,Z2336,Z2336⟩,⟨Z3328,Z7055,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4670,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),(R Z5584 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2548 121),Z6053,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R (R Z7270 u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7578 u28 28),(R u65 Z64 65)⟩,⟨Z1062,Z4868,Z1062,Z1062⟩,⟨(R u7 Z1996 7),(R Z5667 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,(R Z6796 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z336 7),Z4343,(R (R Z7794 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u90 Z1317 90),(R Z5451 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨(R u57 Z3029 57),(R Z6922 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z551,(R Z4501 u100 100),Z551,Z551⟩,⟨Z1598,(R (R Z5528 u93 93) u100 100),Z1598,Z1598⟩,⟨Z2423,Z5824,Z2423,Z2423⟩,⟨Z3430,Z7083,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z770 14),Z4716,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1802,(R Z5600 u96 96),Z1802,Z1802⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6325,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3696,Z7332,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R (R Z7632 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u22 Z1101 22) u30 30),Z4887,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2044,(R Z5683 u100 100),Z2044,Z2044⟩,⟨Z2874,(R Z6829 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),(R Z4408 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),Z5476,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,Z5765,Z2226,Z2226⟩,⟨Z3069,Z6950,Z3069,Z3069⟩⟩,⟨⟨Z589,Z4554,Z589,Z589⟩,⟨(R u1 Z1666 1),(R Z5549 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2446,Z5840,Z2446,Z2446⟩,⟨Z3510,(R (R Z7143 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),Z4812,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5617 u96 96),Z1871,Z1871⟩,⟨(R Z2661 u116 116),Z6581,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,(R (R Z7409 u52 52) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3998 u96 96),Z7707,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5418 u93 93) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),(R Z5699 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6853,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4440 u96 96),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5784,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3232 u64 64),(R Z6998 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),Z4614,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1718,(R Z5566 u93 93),Z1718,Z1718⟩,⟨Z2489,Z5864,Z2489,Z2489⟩,⟨Z3594,Z7202,Z3594,Z3594⟩⟩,⟨⟨(R u22 (R u20 Z876 20) 22),(R Z4828 u96 96),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨Z1920,(R Z5635 u96 96),Z1920,Z1920⟩,⟨Z2758,Z6720,Z2758,Z2758⟩,⟨Z3783,Z7458,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R Z7524 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z973 20),Z4850,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1973 u118 118),(R Z5655 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2827,Z6771,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z324 71),Z4042,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5439 u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2131,Z5726,Z2131,Z2131⟩,⟨(R u121 Z2961 121),Z6896,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z525,(R Z4478 u100 100),Z525,Z525⟩,⟨(R Z1472 u30 30),(R (R Z5516 u93 93) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5811,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3339,Z7060,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z739 71),Z4691,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R (R Z5588 u96 96) u100 100),Z1763,Z1763⟩,⟨Z2560,Z6065,Z2560,Z2560⟩,⟨Z3656,(R (R Z7285 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7590 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4874,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2012 71),(R Z5671 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2858,Z6807,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z341 7),Z4354,Z7809,(R u7 Z341 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5460,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2210 u44 44),Z5745,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3033 57),Z6927,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z575,(R Z4507 u100 100),Z575,Z575⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5534 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2429,Z5828,Z2429,Z2429⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z774 14),Z4732,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1814 u100 100),(R Z5605 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2634 u52 52),Z6359,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,(R Z7354 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3931,(R Z7649 u28 28),(R u20 Z161 20)⟩,⟨(R u7 Z1137 7),Z4891,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5687 u100 100),Z2052,Z2052⟩,⟨Z2878,Z6834,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z402 1),(R Z4416 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1370,Z5481,Z1370,Z1370⟩,⟨Z2234,Z5769,Z2234,Z2234⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6962,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z593,Z4570,Z593,Z593⟩,⟨(R u1 Z1675 1),(R Z5554 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2451,Z5845,Z2451,Z2451⟩,⟨Z3527,(R (R Z7156 u52 52) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4816 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z5622 u96 96),Z1894,Z1894⟩,⟨Z2665,(R (R Z6647 u52 52) u116 116),Z2665,Z2665⟩,⟨Z3758,(R Z7424 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z247,(R Z4004 u100 100),(R (R Z7725 u52 52) u116 116),Z247⟩,⟨(R u71 Z1174 71),(R Z5423 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5703 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2935 57),Z6860,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4450 u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1390,Z5499,Z1390,Z1390⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5790,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3255,(R (R Z7014 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4631,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1727,(R Z5570 u93 93),Z1727,Z1727⟩,⟨(R u57 Z2509 57),Z5870,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7238 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4833 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1924,(R Z5639 u96 96),Z1924,Z1924⟩,⟨(R (R Z2767 u118 118) u125 125),Z6725,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3789,(R (R Z7466 u52 52) u116 116),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R (R Z7486 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R Z4838 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,(R Z5644 u96 96),Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z6733,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4015,(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R Z5428 u93 93),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨(R u57 Z2095 57),Z5710,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R (R Z6876 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4459 u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u90 Z1424 90),Z5504,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2316 u46 46),Z5795,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7036 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4646,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R Z5576 u93 93),Z1743,Z1743⟩,⟨Z2530,(R Z5991 u28 28),Z2530,Z2530⟩,⟨Z3619,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R (R Z7544 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z4857,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5660 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,(R Z6783 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R Z4318 u96 96),Z7771,(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5444 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2161 u46 46),Z5731,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6909,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z541,(R Z4487 u100 100),Z541,Z541⟩,⟨Z1560,(R (R Z5521 u93 93) u100 100),Z1560,Z1560⟩,⟨Z2403,Z5817,Z2403,Z2403⟩,⟨Z3385,Z7070,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4702,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R (R Z5593 u96 96) u100 100),Z1771,Z1771⟩,⟨Z2585,Z6265,Z2585,Z2585⟩,⟨Z3670,Z7295,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7607,Z88⟩,⟨(R u22 Z1083 22),Z4879,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u71 Z2021 71),(R Z5676 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,Z6812,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4372 u93 93) u96 96),(R (R Z7825 u52 52) u116 116),(R u71 Z362 71)⟩,⟨Z1341,Z5466,Z1341,Z1341⟩,⟨(R u108 Z2219 108),Z5752,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3048 121),Z6934,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z581 108),Z4518,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5540 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z5833,Z2435,Z2435⟩,⟨Z3458,(R (R Z7126 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z802,Z4805,Z802,Z802⟩,⟨Z1822,(R Z5610 u96 96),Z1822,Z1822⟩,⟨Z2652,Z6513,Z2652,Z2652⟩,⟨Z3719,(R (R Z7375 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3990,(R (R Z7680 u52 52) u116 116),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),Z4896,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,(R Z5692 u100 100),Z2064,Z2064⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6842 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4424 u96 96) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5487,Z1376,Z1376⟩,⟨(R u108 Z2274 108),Z5776,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6980 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u65 Z1698 65),(R Z5559 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5852,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3572,(R (R Z7172 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R Z4821 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5627 u96 96),Z1902,Z1902⟩,⟨Z2731,Z6705,Z2731,Z2731⟩,⟨Z3764,(R Z7444 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R (R Z7499 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z961,(R Z4842 u100 100),Z961,Z961⟩,⟨(R Z1949 u46 46),(R Z5648 u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2786 62),Z6749,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4026,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u20 Z1200 20),(R Z5432 u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2117 121),Z5714,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R Z4467 u96 96),Z499,Z499⟩,⟨Z1458,Z5508,Z1458,Z1458⟩,⟨Z2321,Z5802,Z2321,Z2321⟩,⟨Z3321,Z7050,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z4662,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5581 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6039,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7265,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R (R Z7564 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z1038,Z4865,Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5664 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,Z6788,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z333 71),Z4334,(R (R Z7780 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5448 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z5738,Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z6918,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,(R Z4495 u100 100),Z546,Z546⟩,⟨Z1569,(R (R Z5525 u93 93) u100 100),Z1569,Z1569⟩,⟨Z2411,Z5821,Z2411,Z2411⟩,⟨Z3424,Z7075,Z3424,Z3424⟩⟩,⟨⟨Z758,Z4707,Z758,Z758⟩,⟨Z1788,(R (R Z5597 u96 96) u100 100),Z1788,Z1788⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6309 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3677,Z7300,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R (R Z7616 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u22 Z1098 22) u30 30),Z4884,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2035,(R Z5680 u100 100),Z2035,Z2035⟩,⟨Z2869,Z6817,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z366 71),(R Z4396 u93 93),(R (R Z7846 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),Z5471,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2223 108),Z5759,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3058 121),Z6939,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z586,Z4535,Z586,Z586⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5546 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z5837,Z2441,Z2441⟩,⟨Z3503,(R Z7132 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4809,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5614 u96 96),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2658,(R Z6533 u28 28),Z2658,Z2658⟩,⟨Z3737,Z7398,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3994 u93 93),(R Z7691 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z4901,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z5696 u100 100),Z2076,Z2076⟩,⟨Z2914,Z6848,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z431 65),(R Z4434 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z5491,Z1381,Z1381⟩,⟨(R u108 Z2281 108),Z5780,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6992 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4602,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5563 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5860,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3589,(R Z7192 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z859,(R Z4825 u93 93),Z859,Z859⟩,⟨Z1911,(R Z5631 u96 96),Z1911,Z1911⟩,⟨Z2743,Z6716,Z2743,Z2743⟩,⟨Z3778,(R Z7450 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,Z7515,(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R Z4846 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,(R Z5652 u96 96),Z1957,Z1957⟩,⟨(R u62 (R u22 Z2792 22) 62),Z6764,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4034,(R Z7753 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5436 u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u121 Z2125 121),Z5721,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,(R Z4474 u100 100),Z518,Z518⟩,⟨(R Z1469 u30 30),(R (R Z5513 u93 93) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,Z5808,Z2339,Z2339⟩,⟨Z3333,Z7056,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),Z4674,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),(R Z5585 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),Z6057,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,(R (R Z7276 u52 52) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z7581,(R u65 Z65 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4869,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1997 7),(R Z5668 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,Z6799,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z337 7),Z4347,Z7800,(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5452 u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2204,Z5742,Z2204,Z2204⟩,⟨(R u57 Z3030 57),Z6923,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z557,(R Z4503 u100 100),Z557,Z557⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5529 u93 93) u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2426,Z5825,Z2426,Z2426⟩,⟨Z3434,Z7084,Z3434,Z3434⟩⟩,⟨⟨(R u14 Z771 14),Z4722,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1805,(R Z5602 u96 96),Z1805,Z1805⟩,⟨Z2613,Z6329,Z2613,Z2613⟩,⟨Z3707,(R Z7333 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,Z7634,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u22 Z1102 22) u30 30),Z4888,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2046,(R Z5684 u100 100),Z2046,Z2046⟩,⟨Z2875,Z6830,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z370 71),(R Z4410 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1366 u28 28),Z5477,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2228,Z5766,Z2228,Z2228⟩,⟨Z3071,(R (R Z6957 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z590 108),Z4562,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u1 Z1669 1),(R Z5550 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2448,Z5841,Z2448,Z2448⟩,⟨Z3512,Z7146,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4813 u93 93) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,(R Z5619 u96 96),Z1873,Z1873⟩,⟨(R Z2662 u116 116),(R (R Z6593 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,Z7412,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3999 u96 96),(R (R Z7710 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,(R Z5700 u100 100),Z2080,Z2080⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6854 u52 52) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4442 u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1387,Z5496,Z1387,Z1387⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5786,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3233 u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4615,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1723,(R Z5567 u93 93),Z1723,Z1723⟩,⟨(R u108 Z2498 108),Z5866,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3595,Z7204,Z3595,Z3595⟩⟩,⟨⟨(R u22 (R u20 Z877 20) 22),(R Z4830 u96 96),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨Z1921,(R Z5636 u96 96),Z1921,Z1921⟩,⟨Z2761,(R Z6721 u28 28),Z2761,Z2761⟩,⟨Z3784,(R (R Z7459 u52 52) u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3832,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),Z4852,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5656 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2828,(R (R Z6777 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),Z4044,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 Z325 71)⟩,⟨Z1235,(R Z5440 u96 96),Z1235,Z1235⟩,⟨Z2136,Z5727,Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R (R Z6899 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z529,(R Z4482 u100 100),Z529,Z529⟩,⟨Z1553,(R (R Z5517 u93 93) u96 96),Z1553,Z1553⟩,⟨(R (R Z2346 u110 110) u125 125),Z5812,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3341,Z7061,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z740 71),Z4695,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u100 100),(R (R Z5589 u96 96) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2566,Z6079,Z2566,Z2566⟩,⟨Z3658,(R (R Z7290 u52 52) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7591 u28 28),(R u65 Z69 65)⟩,⟨(R u22 Z1077 22),Z4875,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u71 Z2013 71),(R Z5672 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2859,(R Z6808 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z342 7),Z4356,(R (R Z7810 u52 52) u116 116),(R u7 Z342 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5461,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2212 u44 44),Z5747,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3034 57),Z6929,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4508 u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1604 u96 96),(R Z5535 u93 93),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2430,Z5829,Z2430,Z2430⟩,⟨Z3452,(R (R Z7105 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z777,(R Z4799 u93 93),Z777,Z777⟩,⟨(R Z1815 u100 100),(R Z5606 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2635 u52 52),Z6405,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R Z7355 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,Z3939,(R (R (R Z7650 u28 28) u52 52) u116 116),Z163⟩,⟨(R u7 Z1139 7),Z4892,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,(R Z5688 u100 100),Z2053,Z2053⟩,⟨Z2881,(R (R Z6837 u52 52) u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z415 65),(R Z4419 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5482,Z1372,Z1372⟩,⟨Z2241,Z5770,Z2241,Z2241⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6965,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5555 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2452,Z5846,Z2452,Z2452⟩,⟨Z3528,Z7158,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R Z4817 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z5623 u96 96),Z1897,Z1897⟩,⟨Z2719,Z6653,Z2719,Z2719⟩,⟨Z3759,(R (R Z7432 u52 52) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4006,(R (R Z7730 u52 52) u116 116),(R u14 Z262 14)⟩,⟨(R u71 Z1175 71),(R Z5424 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5704 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2936 57),(R (R Z6861 u52 52) u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z470,(R Z4451 u96 96),Z470,Z470⟩,⟨Z1391,Z5500,Z1391,Z1391⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5791,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3257,Z7019,Z3257,Z3257⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4638,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1729,(R Z5571 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z5871,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R (R Z7246 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z917,(R Z4834 u96 96),Z917,Z917⟩,⟨Z1925,(R Z5640 u96 96),Z1925,Z1925⟩,⟨(R (R Z2769 u118 118) u125 125),Z6726,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3792,Z7471,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R (R Z7488 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z930,(R Z4839 u100 100),Z930,Z930⟩,⟨(R Z1945 u46 46),(R Z5645 u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2780 62),(R Z6738 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4018,(R Z7741 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z5429 u93 93),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R u57 Z2100 57),Z5711,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2941 57),(R (R Z6881 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4461 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1430,Z5505,Z1430,Z1430⟩,⟨(R Z2318 u46 46),Z5797,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3263 u125 125),Z7037,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),Z4648,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z5578 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z5993,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7256 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,Z7547,(R u1 Z37 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4861,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5661 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2843,Z6784,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),(R Z4319 u96 96),(R (R Z7774 u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5445 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5732,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6911,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z543,(R Z4488 u100 100),Z543,Z543⟩,⟨Z1564,(R (R Z5522 u93 93) u100 100),Z1564,Z1564⟩,⟨Z2404,Z5818,Z2404,Z2404⟩,⟨Z3386,(R Z7072 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4703,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R (R Z5594 u96 96) u100 100),Z1773,Z1773⟩,⟨(R Z2586 u52 52),Z6273,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3672,(R Z7297 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R (R Z7610 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1086 22),Z4881,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u71 Z2022 71),(R Z5677 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2865,Z6813,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4374 u93 93) u100 100),(R (R Z7830 u52 52) u116 116),(R u71 Z363 71)⟩,⟨Z1355,Z5467,Z1355,Z1355⟩,⟨(R u108 Z2220 108),Z5756,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3055 121),(R Z6936 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 Z582 108),Z4526,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5541 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2437,Z5834,Z2437,Z2437⟩,⟨Z3469,(R Z7128 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4806,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1825,(R Z5611 u96 96),Z1825,Z1825⟩,⟨Z2655,Z6515,Z2655,Z2655⟩,⟨Z3722,(R (R Z7381 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3991,(R (R Z7685 u52 52) u116 116),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),Z4897,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R Z5693 u100 100),Z2070,Z2070⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6843 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4427 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5488,Z1377,Z1377⟩,⟨(R u108 Z2275 108),Z5777,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z638,Z4590,Z638,Z638⟩,⟨(R u65 Z1700 65),(R Z5560 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5855,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3574,Z7173,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R Z4822 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R Z5628 u96 96),Z1903,Z1903⟩,⟨Z2735,Z6713,Z2735,Z2735⟩,⟨Z3773,(R Z7445 u28 28),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R (R Z7510 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z4843 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1950 u46 46),(R Z5649 u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z6754 u28 28),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4027,(R Z7749 u28 28),(R u7 Z317 7)⟩,⟨Z1202,(R Z5433 u96 96),Z1202,Z1202⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4470 u100 100),Z503,Z503⟩,⟨Z1459,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1459,Z1459⟩,⟨Z2332,Z5805,Z2332,Z2332⟩,⟨Z3323,(R (R Z7051 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z5582 u93 93),Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z6041,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,Z7266,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R (R Z7566 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z1041,Z4866,Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z5665 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z6790,Z2852,Z2852⟩⟩,⟨⟨Z334,Z4340,Z7788,Z334⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5449 u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2177 108),Z5739,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3021 57),Z6919,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,(R Z4496 u100 100),Z547,Z547⟩,⟨Z1571,(R (R Z5526 u93 93) u100 100),Z1571,Z1571⟩,⟨Z2412,Z5822,Z2412,Z2412⟩,⟨Z3425,Z7077,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z761 14),Z4710,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1790,(R Z5598 u96 96),Z1790,Z1790⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6311 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3679,Z7302,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R (R Z7625 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 Z1099 22),Z4885,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2041,(R Z5681 u100 100),Z2041,Z2041⟩,⟨Z2872,Z6821,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z367 71),(R Z4399 u93 93),(R (R Z7848 u52 52) u116 116),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z5472,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2224 108),Z5762,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3059 121),Z6941,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z587 108),Z4540,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1659,(R Z5547 u93 93),Z1659,Z1659⟩,⟨Z2443,Z5838,Z2443,Z2443⟩,⟨Z3508,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R Z809 u96 96),Z4810,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5615 u96 96),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2659,(R (R (R Z6561 u28 28) u52 52) u116 116),Z2659,Z2659⟩,⟨Z3738,Z7400,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3995 u93 93),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z4902,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u100 100),(R Z5697 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6849,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z436,(R Z4435 u96 96),Z436,Z436⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R u108 Z2284 108),Z5781,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3211,(R Z6993 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4603,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1706,(R Z5564 u93 93),Z1706,Z1706⟩,⟨(R u108 Z2485 108),Z5862,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3591,Z7195,Z3591,Z3591⟩⟩,⟨⟨Z864,(R (R Z4826 u96 96) u100 100),Z864,Z864⟩,⟨Z1914,(R Z5632 u96 96),Z1914,Z1914⟩,⟨Z2744,Z6718,Z2744,Z2744⟩,⟨Z3780,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7520 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z969,(R Z4847 u100 100),Z969,Z969⟩,⟨Z1963,(R Z5653 u100 100),Z1963,Z1963⟩,⟨Z2825,Z6766,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4038,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5437 u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u121 Z2126 121),Z5723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,(R Z4475 u100 100),Z519,Z519⟩,⟨(R Z1470 u30 30),(R (R Z5514 u93 93) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5809,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3335,(R Z7058 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z733 71),Z4675,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),(R Z5586 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2551 121),Z6059,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,Z7278,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7582,(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),Z4871,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2007 71),(R Z5669 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2856,Z6801,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z339 7),Z4350,(R (R Z7801 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5453 u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2207,Z5743,Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z6924,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4504 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5530 u93 93) u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2427,Z5826,Z2427,Z2427⟩,⟨Z3437,Z7086,Z3437,Z3437⟩⟩,⟨⟨(R u14 Z772 14),Z4723,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1808,(R Z5603 u96 96),Z1808,Z1808⟩,⟨Z2630,(R (R Z6341 u52 52) u116 116),Z2630,Z2630⟩,⟨Z3708,(R (R Z7351 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z159,Z3886,(R (R Z7641 u52 52) u116 116),Z159⟩,⟨(R u7 Z1132 7),Z4889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R Z5685 u100 100),Z2047,Z2047⟩,⟨Z2876,Z6831,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z389 1),(R Z4412 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,Z5479,Z1368,Z1368⟩,⟨Z2230,Z5767,Z2230,Z2230⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6959,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4564,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u1 Z1672 1),(R Z5551 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,Z5842,Z2449,Z2449⟩,⟨Z3515,Z7147,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4814 u93 93) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,(R Z5620 u96 96),Z1879,Z1879⟩,⟨(R Z2663 u116 116),Z6633,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7413 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4000 u96 96),Z7715,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5421 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),(R Z5701 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6857,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4443 u96 96),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨(R u108 Z2291 108),Z5787,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3234 u64 64),Z7001,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4618,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1724,(R Z5568 u93 93),Z1724,Z1724⟩,⟨(R (R Z2504 u110 110) u128 128),Z5868,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3596,(R (R Z7213 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z899 90),(R Z4831 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1922,(R Z5637 u96 96),Z1922,Z1922⟩,⟨Z2764,Z6723,Z2764,Z2764⟩,⟨Z3786,Z7461,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,Z7531,(R u65 Z31 65)⟩,⟨(R u20 Z982 20),Z4853,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5657 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2830,Z6779,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z326 71),Z4046,(R Z7767 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5441 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5728,Z2145,Z2145⟩,⟨(R u121 Z2963 121),Z6901,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z535,(R Z4484 u100 100),Z535,Z535⟩,⟨Z1554,(R (R Z5518 u93 93) u96 96),Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z5814,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,Z7063,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),Z4698,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5590 u96 96) u100 100),Z1765,Z1765⟩,⟨(R Z2581 u52 52),Z6089,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3663,(R (R Z7292 u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u22 Z1079 22),Z4876,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u71 Z2016 71),(R Z5673 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2860,Z6809,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z343 7),Z4359,(R (R Z7815 u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u90 Z1328 90),Z5462,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2213 u44 44),Z5748,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3045 121),(R (R Z6930 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z578,(R Z4510 u100 100),Z578,Z578⟩,⟨(R Z1605 u93 93),(R Z5536 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2431,Z5830,Z2431,Z2431⟩,⟨Z3454,Z7107,Z3454,Z3454⟩⟩,⟨⟨Z778,(R Z4800 u96 96),Z778,Z778⟩,⟨(R Z1816 u100 100),(R Z5607 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2637 u52 52),(R Z6493 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3715,(R Z7359 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3947,Z7652,(R Z188 u84 84)⟩,⟨(R u7 Z1141 7),Z4893,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,(R Z5689 u100 100),Z2054,Z2054⟩,⟨Z2882,(R Z6839 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z418 65),(R Z4420 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5484,Z1373,Z1373⟩,⟨(R u108 Z2269 108),Z5771,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3107 108),(R (R Z6969 u52 52) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u14 Z602 14),Z4578,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1692 65),(R Z5556 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2453,Z5848,Z2453,Z2453⟩,⟨Z3531,(R (R Z7161 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z4818 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,(R Z5624 u96 96),Z1898,Z1898⟩,⟨Z2722,Z6677,Z2722,Z2722⟩,⟨Z3760,(R Z7434 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4010,(R (R Z7732 u52 52) u116 116),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1182,(R Z5425 u93 93),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5705 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2937 57),(R (R Z6867 u52 52) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4453 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨Z2295,Z5792,Z2295,Z2295⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7020 u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4643,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1731,(R Z5573 u93 93),Z1731,Z1731⟩,⟨(R u57 Z2518 57),Z5872,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7248 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u20 Z919 20),(R Z4835 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1928,(R Z5641 u96 96),Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),Z6728,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3801,(R (R Z7472 u52 52) u116 116),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z7491 u28 28),(R u65 Z19 65)⟩,⟨Z943,(R Z4840 u100 100),Z943,Z943⟩,⟨(R Z1946 u46 46),(R Z5646 u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6745,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4022,(R Z7743 u28 28),(R u7 Z306 7)⟩,⟨(R u22 Z1196 22),(R Z5430 u93 93),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u121 Z2112 121),Z5712,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2942 57),(R (R Z6883 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4463 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u90 Z1436 90),Z5506,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2319 u46 46),Z5799,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,(R Z7043 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),Z4654,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z5579 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2538 121),(R (R Z6021 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,Z7262,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,(R (R Z7550 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z1023,Z4862,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5662 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,Z6785,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R Z4322 u100 100),Z7777,(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5446 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2164 108),Z5734,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3018,Z6912,Z3018,Z3018⟩⟩,⟨⟨Z544,(R Z4490 u100 100),Z544,Z544⟩,⟨Z1565,(R (R Z5523 u93 93) u100 100),Z1565,Z1565⟩,⟨Z2405,Z5819,Z2405,Z2405⟩,⟨Z3390,Z7073,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),Z4704,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R (R Z5595 u96 96) u100 100),Z1779,Z1779⟩,⟨Z2596,Z6305,Z2596,Z2596⟩,⟨Z3674,Z7298,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,Z7613,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1088 22),Z4882,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u71 Z2023 71),(R Z5678 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2866,Z6815,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4376 u93 93) u100 100),(R (R Z7832 u52 52) u116 116),(R u71 Z364 71)⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨(R u108 Z2221 108),Z5757,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3056 121),Z6937,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z583,Z4530,Z583,Z583⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5543 u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2439,Z5835,Z2439,Z2439⟩,⟨Z3471,(R Z7129 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z806 u78 78),Z4807,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1831,(R Z5612 u96 96),Z1831,Z1831⟩,⟨Z2656,(R (R Z6525 u52 52) u116 116),Z2656,Z2656⟩,⟨Z3733,(R (R Z7386 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,Z3992,(R (R Z7687 u52 52) u116 116),Z194⟩,⟨(R u7 Z1149 7),Z4898,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5694 u100 100),Z2071,Z2071⟩,⟨(R Z2902 u64 64),(R Z6845 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4431 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,Z5489,Z1378,Z1378⟩,⟨(R u108 Z2278 108),Z5778,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6983,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4592,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1701 65),(R Z5561 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5857,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3575,(R (R Z7186 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R Z4823 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R Z5629 u96 96),Z1905,Z1905⟩,⟨Z2740,Z6714,Z2740,Z2740⟩,⟨Z3775,(R Z7446 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z7512 u28 28),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z4844 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z5650 u96 96),Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z6761,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4030,(R Z7751 u28 28),(R u71 Z318 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5434 u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2121 121),Z5719,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z6891 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4472 u100 100),Z514,Z514⟩,⟨Z1461,(R (R Z5511 u93 93) u96 96),Z1461,Z1461⟩,⟨Z2334,Z5806,Z2334,Z2334⟩,⟨Z3325,Z7054,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),Z4667,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5583 u93 93),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6043,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R (R Z7576 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z1049,Z4867,Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R Z5666 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2853,(R (R Z6791 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R (R Z7789 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),(R Z5450 u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5740,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z6920,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R Z4500 u100 100),Z548,Z548⟩,⟨Z1597,(R (R Z5527 u93 93) u100 100),Z1597,Z1597⟩,⟨Z2413,Z5823,Z2413,Z2413⟩,⟨Z3427,(R (R Z7080 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z762 14),Z4712,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1791,(R Z5599 u96 96),Z1791,Z1791⟩,⟨(R (R Z2611 u118 118) u122 122),Z6313,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3689,(R (R Z7305 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R (R Z7630 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4886,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2042,(R Z5682 u100 100),Z2042,Z2042⟩,⟨Z2873,(R (R Z6827 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z368 71),(R Z4403 u93 93),(R (R Z7852 u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z5475,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2225 108),Z5763,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z3060 121),(R (R Z6944 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 Z588 108),Z4548,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1663 1),(R Z5548 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z5839,Z2444,Z2444⟩,⟨Z3509,Z7142,Z3509,Z3509⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4811,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5616 u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2660 u116 116),(R (R (R Z6563 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,Z7402,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3996 u93 93),(R (R Z7703 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z4903,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R Z5698 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6851,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z440,(R Z4439 u96 96),Z440,Z440⟩,⟨Z1385,Z5493,Z1385,Z1385⟩,⟨(R u108 Z2287 108),Z5783,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3231,(R Z6994 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z651 u93 93),Z4610,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,(R Z5565 u93 93),Z1712,Z1712⟩,⟨(R u108 Z2487 108),Z5863,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3593,(R (R Z7200 u52 52) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u22 Z871 22),(R Z4827 u96 96),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1919,(R Z5634 u96 96),Z1919,Z1919⟩,⟨Z2757,Z6719,Z2757,Z2757⟩,⟨Z3782,Z7456,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7522 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z971 20),(R Z4848 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5654 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2826,(R Z6769 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),Z4039,(R Z7760 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5438 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),Z5725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,(R Z4476 u100 100),Z522,Z522⟩,⟨(R Z1471 u30 30),(R (R Z5515 u93 93) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5810,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3337,Z7059,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z736 71),Z4687,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),(R (R Z5587 u96 96) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2556,(R Z6061 u28 28),Z2556,Z2556⟩,⟨Z3654,(R (R Z7281 u52 52) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R (R Z7586 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4872,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),(R Z5670 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2857,(R (R Z6804 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z340 7),Z4351,(R (R Z7806 u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u90 Z1322 90),Z5457,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2209,Z5744,Z2209,Z2209⟩,⟨(R u57 Z3032 57),Z6925,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z573,(R Z4505 u100 100),Z573,Z573⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5531 u93 93) u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2428,Z5827,Z2428,Z2428⟩,⟨Z3439,(R (R Z7093 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u14 Z773 14),Z4731,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1813 u100 100),(R Z5604 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2632,(R (R Z6343 u52 52) u116 116),Z2632,Z2632⟩,⟨Z3710,(R Z7353 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3895,(R Z7646 u28 28),(R u20 Z160 20)⟩,⟨(R u7 Z1135 7),Z4890,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z5686 u100 100),Z2048,Z2048⟩,⟨Z2877,Z6832,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z398 1),(R Z4415 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5480,Z1369,Z1369⟩,⟨Z2232,Z5768,Z2232,Z2232⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6960,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4566,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1674 1),(R Z5552 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2450,Z5844,Z2450,Z2450⟩,⟨Z3519,(R (R Z7150 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z827 1),(R Z4815 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R Z5621 u96 96),Z1893,Z1893⟩,⟨(R Z2664 u116 116),(R (R Z6645 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3757,(R (R Z7421 u52 52) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4002 u100 100),(R (R Z7716 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5422 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u100 100),(R Z5702 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2933 57),Z6858,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4447 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1389,Z5498,Z1389,Z1389⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5788,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3254,(R (R Z7007 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u14 Z663 14),Z4624,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1726,(R Z5569 u93 93),Z1726,Z1726⟩,⟨Z2507,Z5869,Z2507,Z2507⟩,⟨Z3613,(R (R Z7225 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u90 Z910 90),(R Z4832 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,(R Z5638 u96 96),Z1923,Z1923⟩,⟨(R (R Z2766 u118 118) u125 125),Z6724,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3787,Z7465,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R (R Z7537 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4854,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5658 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2833,Z6780,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z327 71),Z4047,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R Z5442 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5729,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6902,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z538,(R Z4485 u100 100),Z538,Z538⟩,⟨Z1555,(R (R Z5519 u93 93) u96 96),Z1555,Z1555⟩,⟨Z2401,Z5815,Z2401,Z2401⟩,⟨Z3382,Z7068,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4699,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R (R Z5591 u96 96) u100 100),Z1768,Z1768⟩,⟨(R Z2582 u52 52),Z6213,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3665,Z7293,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R (R Z7603 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u22 Z1080 22),Z4877,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u71 Z2018 71),(R Z5674 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2862,Z6810,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z344 7),Z4364,(R (R Z7817 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5463,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2216 108),Z5749,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3046 121),Z6932,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4512 u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1614,(R Z5538 u93 93),Z1614,Z1614⟩,⟨Z2432,Z5831,Z2432,Z2432⟩,⟨Z3455,(R (R Z7116 u52 52) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z783,(R Z4801 u100 100),Z783,Z783⟩,⟨Z1817,(R Z5608 u96 96),Z1817,Z1817⟩,⟨(R Z2638 u52 52),(R Z6495 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3716,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3955,(R (R Z7665 u52 52) u116 116),(R Z189 u100 100)⟩,⟨(R u7 Z1143 7),Z4894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z5690 u100 100),Z2058,Z2058⟩,⟨Z2888,(R Z6840 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4422 u96 96) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,Z5485,Z1374,Z1374⟩,⟨(R u108 Z2271 108),Z5772,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6972 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4580,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1694 65),(R Z5557 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z5850,Z2454,Z2454⟩,⟨Z3533,(R (R Z7165 u52 52) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z847 65),(R Z4819 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z5625 u96 96),Z1899,Z1899⟩,⟨Z2723,(R (R Z6683 u52 52) u116 116),Z2723,Z2723⟩,⟨Z3762,Z7435,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z4012,(R Z7734 u28 28),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1184 22),(R Z5426 u93 93),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u57 Z2091 57),(R Z5706 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2938 57),Z6869,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4455 u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨Z2306,Z5793,Z2306,Z2306⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7025 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4644,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1734,(R Z5574 u93 93),Z1734,Z1734⟩,⟨(R u57 Z2521 57),Z5969,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3617,(R Z7249 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z921 20),(R Z4836 u96 96),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1930,(R Z5642 u96 96),Z1930,Z1930⟩,⟨(R Z2771 u125 125),(R (R Z6729 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3803,(R (R Z7477 u52 52) u116 116),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39993 ok39993)
