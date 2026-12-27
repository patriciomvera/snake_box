import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s25924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119853613269003) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 8633995066380284166208) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 8191029990041315360788) (lf 40136939708425) (lf 40136939708425)) (lf 17114783959)) (node (node (lf 79174032212100) (lf 1053962166686400536) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 1053962166686482522) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 7674728324857902694426) (lf 14966972615) (lf 14966972615)) (lf 3375389)) (node (node (lf 11879456909) (lf 8633886968994110799916) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1103496268653133856) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 8191291226307494019142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3359067)) (node (node (lf 85232590831888008332066826) (lf 954862082686779444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325175) (lf 7305631303900850290696) (lf 17114325175) (lf 17114325175)) (lf 13208400242012121219142) (lf 85768618082315))) (node (node (node (lf 1335429) (lf 85768618082328) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1053954470104891464) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 828753600833699860) (lf 129206509478091) (lf 129206509478091)) (lf 140204310257855)) (node (node (lf 95117487743109) (lf 8043555121041219354652) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 1103463281693196296) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 7674728328156437577760) (lf 6107603027) (lf 6107603027)) (lf 3162411)) (node (node (lf 5570224147) (lf 864785693300752428) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 1103492971191943216) (lf 34638307581975) (lf 34638307581975)) (lf 14832804045) (lf 3285391)) (node (node (lf 1279038238836817932) (lf 954862085102796852) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 7305766411889671651336) (lf 106115624272048) (lf 106115624272048)) (lf 630829) (lf 98965375221812))) (node (node (node (lf 1409392645) (lf 98960878764056) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8053899336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 8191237155624174780436) (lf 114912724082885) (lf 114912724082885)) (lf 3178761)) (node (node (lf 385031) (lf 7896071240443822080028) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 1103466580496564236) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 936849888703545382) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 8633995055385167888428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 1103496271069052996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967038111) (lf 3187075)) (node (node (lf 2214846487) (lf 918834384642572342) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 7453151215494289850380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1144045712696787118) (lf 105557948629003))) (node (node (node (lf 73735) (lf 112155286896664) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 112158239916108) (lf 1515697) (lf 1515697)) (node (lf 5436465223) (lf 891813891356016662) (lf 5436465223) (lf 5436465223)) (lf 3326223)) (node (node (lf 1695903) (lf 9371900838335818137628) (lf 1695903) (lf 1695903)) (node (lf 1450157) (lf 1103469879702585366) (lf 1450157) (lf 1450157)) (node (lf 16577716439) (lf 8191237171017337569328) (lf 16577716439) (lf 16577716439)) (lf 3195211)) (node (node (lf 84023517546408279848181766) (lf 94566053888044) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104465551409306) (lf 6124985639985762959368) (lf 104465551409306) (lf 104465551409306)) (lf 14832771233) (lf 116557292929048)) (node (node (lf 12819095703) (lf 8634058111277509328950) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 7305703363693911605260) (lf 47833655337027) (lf 47833655337027)) (lf 2023635) (lf 954875276826345483)))) (node (node (node (node (lf 548869) (lf 128649974808587) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 954868682172563520) (lf 3422871587) (lf 3422871587)) (node (lf 1477224663142154248) (lf 6125039689778361270292) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 25233924214)) (node (node (lf 352267) (lf 8053882904) (lf 352267) (lf 352267)) (node (lf 3288703013) (lf 1144034160576086106) (lf 3288703013) (lf 3288703013)) (node (lf 12396576851988690042896) (lf 828753601639006240) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178785)) (node (node (lf 14026940553) (lf 7896026213243641315372) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 1103489671851704356) (lf 29140480991253) (lf 29140480991253)) (lf 120410684874907) (lf 3162463)) (node (node (lf 14698127515) (lf 1053941275965325364) (lf 14698127515) (lf 14698127515)) (node (lf 140200551833759) (lf 7231871349203642138632) (lf 140200551833759) (lf 140200551833759)) (lf 131407411962059) (lf 864785690750451723))) (node (node (node (lf 1597575) (lf 810742494416699416) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 116556286296136) (lf 12148056227) (lf 12148056227)) (node (lf 129207314800843) (lf 7305703368091958116372) (lf 129207314800843) (lf 129207314800843)) (lf 140204243140798)) (node (node (lf 112711552868493) (lf 810733699665920028) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 1103473177297993736) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 828753601907441700) (lf 5839151123) (lf 5839151123)) (lf 3178801)) (node (node (lf 14161191059) (lf 954857684640268332) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 134702926594110) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825364451415) (lf 3359091)) (node (node (lf 121506840682651) (lf 8634058110177997701172) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 8191291192222633558024) (lf 4765294659) (lf 4765294659)) (lf 69826438291535) (lf 954862086377865268))) (node (node (node (lf 4630683653) (lf 1053941275965161496) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 8043735291414593568844) (lf 12416589991) (lf 12416589991)) (node (lf 121509793849485) (lf 7674755343157132083220) (lf 121509793849485) (lf 121509793849485)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 954848888547246108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1103496267310956556) (lf 16040583343) (lf 16040583343)) (node (lf 14832803989) (lf 7305793449980110340134) (lf 14832803989) (lf 14832803989)) (lf 3547567)) (node (node (lf 954848892909928580) (lf 954857685714108460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639157) (lf 1103496271203270726) (lf 12416639157) (lf 12416639157)) (lf 140202699612375) (lf 3383707)) (node (node (lf 4228112411) (lf 7822338321638029361206) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 7305586270103599759372) (lf 55530505183301) (lf 55530505183301)) (lf 15973613744) (lf 981890277923356683))) (node (node (node (lf 1122439) (lf 8053653528) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 9371999943915899535436) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8191237156723686408214) (lf 6375989323) (lf 6375989323)) (lf 3227927)) (node (node (lf 1140957193) (lf 981870488727535644) (lf 1140957193) (lf 1140957193)) (node (lf 1581233) (lf 1103490770423824406) (lf 1581233) (lf 1581233)) (node (lf 16577650839) (lf 936856486981271620) (lf 16577650839) (lf 16577650839)) (lf 3178833)) (node (node (lf 963857191810515078) (lf 819754093060210740) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11732417495893667069982) (lf 7305577260705321746440) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7181492323) (lf 6711083015)) (node (node (lf 35736342749213) (lf 1053942375477198902) (lf 35736342749213) (lf 35736342749213)) (node (lf 56630687899719) (lf 909828289194442764) (lf 56630687899719) (lf 56630687899719)) (lf 1728691) (lf 112157031759883)))) (node (node (node (node (lf 548875) (lf 8053899275) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 981890278594658368) (lf 12013838499) (lf 12013838499)) (node (lf 58829174300739) (lf 7305631310497920057364) (lf 58829174300739) (lf 58829174300739)) (lf 2007261)) (node (node (lf 1400971) (lf 1144042956669141016) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8053899364) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 7305676353091263610912) (lf 14027448525) (lf 14027448525)) (lf 3326241)) (node (node (lf 7674638256168252833928) (lf 8633895976193365557292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 99517816152213) (lf 134702523793446) (lf 99517816152213) (lf 99517816152213)) (lf 990912328639266970) (lf 3342687)) (node (node (lf 1286173) (lf 8043699249423435006004) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 828759097586614280) (lf 175926223028272) (lf 175926223028272)) (lf 130857656139946) (lf 954857684640038923))) (node (node (node (lf 1335443) (lf 963864884028997656) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 1053959967663112264) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058124478226456714) (lf 882806691967041556) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3195139)) (node (node (lf 112711552966797) (lf 810733702887145500) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1103486371437723656) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 8191246171619522560036) (lf 14430134467) (lf 14430134467)) (lf 3375413)) (node (node (lf 12013756563) (lf 1053936877918814252) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 134705074077790) (lf 105015777091735) (lf 105015777091735)) (lf 12913288357382577569822) (lf 3252619)) (node (node (lf 121506572181645) (lf 1144013269855141940) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (lf 110621361574202983892762670) (lf 98962757812235))) (node (node (node (lf 13221568645) (lf 100062269456408) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 9371900864724097204300) (lf 1368201) (lf 1368201)) (node (lf 121509793800333) (lf 7305604289999667413014) (lf 121509793800333) (lf 121509793800333)) (lf 3244301)) (node (node (lf 1433745) (lf 8043699236229295472668) (lf 1433745) (lf 1433745)) (node (lf 1369121227842879504) (lf 1103473178103300116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 47834326425623) (lf 7674737338654227218470) (lf 47834326425623) (lf 47834326425623)) (lf 3211591)) (node (node (lf 954862087519248516) (lf 9371909854331165917228) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819259563) (lf 1103503968053215306) (lf 12819259563) (lf 12819259563)) (lf 9371950412022486253726) (lf 9060286475)) (node (node (lf 6375858207) (lf 8043735279319965663286) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 7305631306099873546252) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 112159246352456))) (node (node (node (lf 1122313) (lf 1053954470104891416) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 9371927890719907987540) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 6125039693076896153626) (lf 7449862223) (lf 7449862223)) (lf 3408153)) (node (node (lf 2214731785) (lf 1053928082765594652) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1103490770692259866) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 999907981276201030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342673)) (node (node (lf 18143619768341) (lf 9371765743541136310324) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 828744803935240200) (lf 12953575599) (lf 12953575599)) (lf 128658095751330) (lf 8053260299)) (node (node (lf 10625612834976808796176) (lf 9371999931821271629878) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 5903633724897170210836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523817079) (lf 116554944118795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704900767711256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 105561170165824) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233316286277107722) (lf 6125057704176870785044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1720444884563640414)) (node (node (lf 81000833945388945089052676) (lf 774704902646890524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 128650914381926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432081) (lf 891813892027105312) (lf 14027432081) (lf 14027432081)) (lf 3227943)) (node (node (lf 3422724115) (lf 7822284272944942678060) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 1103496269324222506) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14832853149) (lf 3457383)) (node (node (lf 18143888187405) (lf 9371864822732938641460) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 891813890416492552) (lf 106115691389089) (lf 106115691389089)) (lf 876621) (lf 94564845453323))) (node (node (node (lf 872488965) (lf 94566053412888) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 119854821228616) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1071957876316946452) (lf 44535388921869) (lf 44535388921869)) (lf 3449251)) (node (node (lf 7527046286980976582794) (lf 819740900799725596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 1103496267042521096) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 855785095410728998) (lf 1744981) (lf 1744981)) (lf 3359031)) (node (node (lf 29139004497941) (lf 7896125292435443646508) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 1103492972131467326) (lf 105015642742935) (lf 105015642742935)) (lf 14967070927) (lf 3449251)) (node (node (lf 990878240020267148) (lf 9371999930721760002100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 828743704692031500) (lf 13624729795) (lf 13624729795)) (lf 17114718415) (lf 100062269456395))) (node (node (node (lf 11074183301) (lf 105559827677208) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 8634058123372137234508) (lf 12416491657) (lf 12416491657)) (node (lf 990904631520952460) (lf 7305631311597431685142) (lf 990904631520952460) (lf 990904631520952460)) (lf 3211535)) (node (node (lf 1302663) (lf 8043735265026314502172) (lf 1302663) (lf 1302663)) (node (lf 1450159) (lf 1103489670777962516) (lf 1450159) (lf 1450159)) (node (lf 12618104422856248672278) (lf 882806693846089776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3342663)) (node (node (lf 47830836387863) (lf 94564845912108) (lf 47830836387863) (lf 47830836387863)) (node (lf 12752142506) (lf 5460866824533992112136) (lf 12752142506) (lf 12752142506)) (lf 1826977) (lf 85771235328024)) (node (node (lf 14966595743) (lf 963870382661222454) (lf 14966595743) (lf 14966595743)) (node (lf 112163408068740) (lf 7453232280287582666764) (lf 112163408068740) (lf 112163408068740)) (lf 2007267) (lf 117657073008712))) (node (node (node (lf 9740205138888510980100) (lf 1053958868151468056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 116556286443604) (lf 15772000427) (lf 15772000427)) (node (lf 16040730831) (lf 7305658335394219212826) (lf 16040730831) (lf 16040730831)) (lf 3195163)) (node (node (lf 5436088337) (lf 7527082324569524437036) (lf 5436088337) (lf 5436088337)) (node (lf 1482931) (lf 134702523744288) (lf 1482931) (lf 1482931)) (node (lf 52232909840411) (lf 7674737351848366751806) (lf 52232909840411) (lf 52232909840411)) (lf 3490133)) (node (node (lf 1261025489527685140) (lf 8043645206227906461748) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200686117039) (lf 828747002958528520) (lf 140200686117039) (lf 140200686117039)) (lf 61029808365639) (lf 864776894657298443)) (node (node (lf 10805813393) (lf 1053947873035092032) (lf 10805813393) (lf 10805813393)) (node (lf 117661100425350) (lf 828744804740546580) (lf 117661100425350) (lf 117661100425350)) (lf 8523800679) (lf 117654589980683))))) (node (node (node (node (node (lf 90117) (lf 1053962166686400523) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 954868680830386240) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 7453178241490100633620) (lf 44535120453641) (lf 44535120453641)) (lf 17114783927)) (node (node (lf 1138699) (lf 119854821228568) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 119854821310554) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 7453376403172240179226) (lf 16040714439) (lf 16040714439)) (lf 3391773)) (node (node (lf 14026940557) (lf 9371756731943835041836) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1103503965234642976) (lf 12282388627) (lf 12282388627)) (lf 122610379350171) (lf 3391835)) (node (node (lf 10404368998033136959498) (lf 963869282075738164) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325167) (lf 7674566185375712411656) (lf 17114325167) (lf 17114325167)) (lf 1925227) (lf 85768752300043))) (node (node (node (lf 1597573) (lf 1053928081825431576) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 112158239719496) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 7305658332095684329492) (lf 120410282221763) (lf 120410282221763)) (lf 140203773386943)) (node (node (lf 112709673787525) (lf 774704904525938716) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 1103464381204840456) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 8191237162221244547104) (lf 5704933395) (lf 5704933395)) (lf 3195179)) (node (node (lf 10134659219) (lf 8633941012189639344172) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 1103496269726875696) (lf 65424633159703) (lf 65424633159703)) (lf 14832803997) (lf 3309935)) (node (node (lf 1279039888305586188) (lf 9371900851529957670964) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115624206496) (lf 8191237149027105013768) (lf 106115624206496) (lf 106115624206496)) (lf 1957999) (lf 918833285130780683))) (node (node (node (lf 2483134469) (lf 918833285130780696) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 139646433280072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301387) (lf 7453376399873705295892) (lf 121510062301387) (lf 121510062301387)) (lf 3211529)) (node (node (lf 385055) (lf 864776897073512476) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 134702523580428) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 999900283486847014) (lf 186922681532436) (lf 186922681532436)) (lf 3408193)) (node (node (lf 117110136283283) (lf 918828890037256236) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1103503967650562116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114587343) (lf 3219847)) (node (node (lf 4228128799) (lf 963870381587365942) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (lf 1958097) (lf 105562444988480))) (node (node (node (lf 188423) (lf 116553870278680) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 1144026463994675276) (lf 1450121) (lf 1450121)) (node (lf 6376005711) (lf 936849887629803542) (lf 6376005711) (lf 6376005711)) (lf 3195157)) (node (node (lf 1695919) (lf 8043744272225569259548) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 1103478675795738646) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038103) (lf 7674737344151785357360) (lf 14967038103) (lf 14967038103)) (lf 3244363)) (node (node (lf 84023517546408279781031942) (lf 1144008871808647212) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 6493920521460625080328) (lf 1564735) (lf 1564735)) (lf 1712289) (lf 116557561364504)) (node (node (lf 14966579351) (lf 981884782378696758) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 7674638245168773726220) (lf 56629748359235) (lf 56629748359235)) (lf 2023603) (lf 981896874993221643)))) (node (node (node (node (lf 548871) (lf 8053882891) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 963875880085143616) (lf 6644097059) (lf 6644097059)) (node (lf 1477224663142137864) (lf 6493974571253223391252) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 25233924214)) (node (node (lf 614411) (lf 139646433263640) (lf 614411) (lf 614411)) (node (lf 3288702989) (lf 1053962167626055770) (lf 3288702989) (lf 3288702989)) (node (lf 12396576851988690042896) (lf 7231871362397781671968) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211553)) (node (node (lf 11879587985) (lf 8043600165833586163756) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 1103490771363348516) (lf 169328347856932) (lf 169328347856932)) (lf 999920078253867210) (lf 3244383)) (node (node (lf 14698143899) (lf 98964100153396) (lf 14698143899) (lf 14698143899)) (node (lf 9371810785588483047582) (lf 7305658325498614562824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 131407411962027) (lf 918828887084204039))) (node (node (node (lf 1204363) (lf 94562832187416) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 1144030862041055304) (lf 12148121765) (lf 12148121765)) (node (lf 129207314768067) (lf 7453277320681902964756) (lf 129207314768067) (lf 129207314768067)) (lf 140203706269886)) (node (node (lf 95118293049477) (lf 8043591149838238384156) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 1103475376321282056) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 7305658340891777351716) (lf 14698586323) (lf 14698586323)) (lf 3211569)) (node (node (lf 10403111059) (lf 963864884029227052) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 134703329247300) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 69825364451407) (lf 3391859)) (node (node (lf 86322065875085) (lf 981883682867068980) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (lf 69826438291503) (lf 981883680853491723))) (node (node (node (lf 9463472261) (lf 98964099989528) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 954875277900152908) (lf 1450151) (lf 1450151)) (node (lf 121510062301381) (lf 8191291198819703324692) (lf 121510062301381) (lf 121510062301381)) (lf 3326217)) (node (node (lf 1187979) (lf 85768618442780) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1103503963892465676) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 7674728331454972461094) (lf 14295802005) (lf 14295802005)) (lf 3457347)) (node (node (lf 954862087519248530) (lf 8634031084182186917932) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526455) (lf 1103503967784779846) (lf 12953526455) (lf 12953526455)) (lf 140202699612319) (lf 3408255)) (node (node (lf 6375596059) (lf 918834386253217846) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 6272586616372495335436) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 105559827677195))) (node (node (node (lf 1237127) (lf 139646433034264) (lf 1237127) (lf 1237127)) (node (lf 58826892337187) (lf 981901273710936148) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 7453376400973216923670) (lf 7449731147) (lf 7449731147)) (lf 3277079)) (node (node (lf 2214731789) (lf 1053928081826021404) (lf 2214731789) (lf 2214731789)) (node (lf 1450129) (lf 1103496267982045206) (lf 1450129) (lf 1450129)) (node (lf 122609976631495) (lf 999906881764573252) (lf 122609976631495) (lf 122609976631495)) (lf 3211601)) (node (node (lf 963870385950048390) (lf 7527091336166825705524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96114251527134608588390430) (lf 7453151213295266594824) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 7181459523) (lf 9060515864)) (node (node (lf 35736342732825) (lf 100063612026934) (lf 35736342732825) (lf 35736342732825)) (node (lf 98530627489893313900199942) (lf 936849886958714892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108019663920054450) (lf 1053954470104891403)))) (node (node (node (node (lf 286739) (lf 9329115238) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 981890279936835648) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 7453205263087864905748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1999068)) (node (node (lf 1663115) (lf 6641602571436743295004) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 128650914381924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 828759099197227040) (lf 14027448525) (lf 14027448525)) (lf 3195173)) (node (node (lf 1204243) (lf 9371765739143089799212) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1103489671985922086) (lf 101716973625493) (lf 101716973625493)) (lf 1810651) (lf 3514795)) (node (node (lf 18143888236565) (lf 918833286741590068) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 7305703361494888349704) (lf 175926223028256) (lf 175926223028256)) (lf 130857655943338) (lf 981879282806915083))) (node (node (node (lf 1597587) (lf 981879282806915096) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 117655797940296) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 891813891221798932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3227907)) (node (node (lf 6346382602072256233604) (lf 9371756723147742019612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 1103489669972656136) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 828755801064947750) (lf 14430134419) (lf 14430134419)) (lf 3391797)) (node (node (lf 14161240211) (lf 94566053642284) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 134706147819630) (lf 101717107859607) (lf 101717107859607)) (lf 12913288357382309134366) (lf 3375481)) (node (node (lf 720662262378037388) (lf 1053941275965571124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 17114718443) (lf 98962892029963))) (node (node (node (lf 10000375941) (lf 1053942375476805656) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 8043744298613848326220) (lf 12416589989) (lf 12416589989)) (node (lf 990906280989769924) (lf 6125039690877872898070) (lf 990906280989769924) (lf 990906280989769924)) (lf 3260685)) (node (node (lf 1695889) (lf 918820092602056732) (lf 1695889) (lf 1695889)) (node (lf 1369129474381430800) (lf 1103478675661520916) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232641372183) (lf 7305703380186586021930) (lf 52232641372183) (lf 52232641372183)) (lf 3227975)) (node (node (lf 1237015) (lf 981879283478380588) (lf 1237015) (lf 1237015)) (node (lf 12819259547) (lf 1103512764146368586) (lf 12819259547) (lf 12819259547)) (lf 1827037) (lf 112159246352395)) (node (node (lf 10805829787) (lf 954863183272247350) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 7453205258689818394636) (lf 117111747289221) (lf 117111747289221)) (lf 679987) (lf 116557292929096))) (node (node (node (lf 40133852209157) (lf 112158239719448) (lf 40133852209157) (lf 40133852209157)) (node (lf 11745468587) (lf 1053958868151599188) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 7305631313796454940698) (lf 14027448523) (lf 14027448523)) (lf 3490073)) (node (node (lf 3288473609) (lf 9371999917527620468764) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 1103492969715548186) (lf 3557187619) (lf 3557187619)) (node (lf 1761493) (lf 1071965575314260038) (lf 1761493) (lf 1761493)) (lf 3375445)) (node (node (lf 13745439023113) (lf 864790089333997620) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 7231799291609604079624) (lf 12953575583) (lf 12953575583)) (lf 6778806309) (lf 139647037456408)) (node (node (lf 10625612834976808763408) (lf 918839882200711232) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217821735768159698950) (lf 6051207677487115059220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147495) (lf 116555078336523)))) (node (node (node (node (lf 1106053) (lf 85766739034136) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1053947873974894656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 6493992585651732906004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1720444884563640382)) (node (node (lf 81000834017446539126980612) (lf 7527046286976412385308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 139646433427558) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027432081) (lf 936849888300892192) (lf 14027432081) (lf 14027432081)) (lf 3260711)) (node (node (lf 5570207763) (lf 7896071249239915102252) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296204436) (lf 134702523875376) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1810645) (lf 3391851)) (node (node (lf 10477894764999764770828) (lf 8043735278220454035508) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691323553) (lf 936849886690279432) (lf 106115691323553) (lf 106115691323553)) (lf 876589) (lf 94566053412875))) (node (node (node (lf 1409359877) (lf 1144008871808172056) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 128649974808648) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 7674701299961603538964) (lf 42336231399437) (lf 42336231399437)) (lf 3514795)) (node (node (lf 253969) (lf 8633895967397272535068) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1103503963624030216) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647172) (lf 882806693175001126) (lf 186922681647172) (lf 186922681647172)) (lf 3522871)) (node (node (lf 46731190542357) (lf 8043699245025388494892) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 1103496270666399806) (lf 135802505322647) (lf 135802505322647)) (lf 17114587355) (lf 3473785)) (node (node (lf 990879889489035404) (lf 864791188845625398) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 7010429357724455305228) (lf 14161600707) (lf 14161600707)) (lf 17114718383) (lf 100062403674123))) (node (node (node (lf 13221666949) (lf 105559961894936) (lf 13221666949) (lf 13221666949)) (node (lf 1515685) (lf 981896877006602316) (lf 1515685) (lf 1515685)) (node (lf 990906280989720716) (lf 828753600967917590) (lf 990906280989720716) (lf 990906280989720716)) (lf 3244303)) (node (node (lf 1433735) (lf 954848889621086236) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 1103490770289606676) (lf 12953460911) (lf 12953460911)) (node (lf 14430134471) (lf 936849889374634032) (lf 14430134471) (lf 14430134471)) (lf 3457353)) (node (node (lf 47832447000599) (lf 1053936877919043628) (lf 47832447000599) (lf 47832447000599)) (node (lf 12752142490) (lf 7305541231908302716936) (lf 12752142490) (lf 12752142490)) (lf 14966988961) (lf 98965375057944)) (node (node (lf 10671579287) (lf 8634040096878999814198) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 828755799320117260) (lf 116561454579844) (lf 116561454579844)) (lf 2007251) (lf 9060515912))) (node (node (node (lf 9740205143286557491204) (lf 116556286296088) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452195) (lf 9371999948313946046548) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 7305703371390492999706) (lf 13893198023) (lf 13893198023)) (lf 3244315)) (node (node (lf 5436219409) (lf 7822230229749414133804) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1103489671583268896) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 7674737355146901635140) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539285)) (node (node (lf 1261025489527668744) (lf 864790091213045812) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 140200686117023) (lf 7305604282303086018568) (lf 140200686117023) (lf 140200686117023)) (lf 56631493189671) (lf 918820090991050763)) (node (node (lf 12953329821) (lf 105561169920064) (lf 12953329821) (lf 12953329821)) (node (lf 117661570228358) (lf 7231799298206673846292) (lf 117661570228358) (lf 117661570228358)) (lf 8523800663) (lf 117656804851798))))) (node (node (node (node (node (lf 155653) (lf 119854821228555) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 954868680964603968) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 8191048004439824875540) (lf 44535120437257) (lf 44535120437257)) (lf 16577650871)) (node (node (lf 106507) (lf 1144034160575987736) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1144034160576069722) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 7674737332057157451802) (lf 16040845519) (lf 16040845519)) (lf 3440925)) (node (node (lf 10805715081) (lf 819749695013699628) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 1103512761327796256) (lf 1466531) (lf 1466531)) (lf 121510733373595) (lf 3440987)) (node (node (lf 10671595675) (lf 981883680853655604) (lf 10671595675) (lf 10671595675)) (node (lf 17114325151) (lf 828752500516749320) (lf 17114325151) (lf 17114325151)) (lf 61030076604459) (lf 85769960259595))) (node (node (node (lf 1204359) (lf 85769960259608) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 116554944118856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206375243971) (lf 7674593213570546450452) (lf 129206375243971) (lf 129206375243971)) (lf 140204243271902)) (node (node (lf 95118293082253) (lf 8633850931400998748188) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 1103469878763061256) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 7453376406470775062560) (lf 6107619411) (lf 6107619411)) (lf 3244331)) (node (node (lf 10403094675) (lf 9371810775139363586092) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 1103503966308384816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738461) (lf 3342703)) (node (node (lf 88521223397525) (lf 8634040095779488186420) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115221553312) (lf 7674737322161552801800) (lf 106115221553312) (lf 106115221553312)) (lf 69826438324327) (lf 918833289358835764))) (node (node (node (lf 4630618117) (lf 981883680853491736) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 128650914381896) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082829) (lf 7674737328758622568468) (lf 114912724082829) (lf 114912724082829)) (lf 3227913)) (node (node (lf 647199) (lf 8633941003393546321948) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1103490769752735756) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 1071957877524906022) (lf 14295916741) (lf 14295916741)) (lf 3440961)) (node (node (lf 117110136283269) (lf 9371864818334892130348) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1103512763743715396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587295) (lf 3416479)) (node (node (lf 6375612447) (lf 100062269603894) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 8191020978444014092300) (lf 46734143692867) (lf 46734143692867)) (lf 1958065) (lf 918839882200645643))) (node (node (node (lf 319495) (lf 6711476248) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 112158239932492) (lf 1515657) (lf 1515657)) (node (lf 7449747535) (lf 7305793441184017317910) (lf 7449747535) (lf 7449747535)) (lf 3162391)) (node (node (lf 7600842271574581133446) (lf 981870487385358364) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 134702523662358) (lf 12953460909) (lf 12953460909)) (node (lf 16577650887) (lf 891820490707484740) (lf 16577650887) (lf 16577650887)) (lf 3293515)) (node (node (lf 118209782145171) (lf 1053936878858616876) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 828743704423596040) (lf 69823350956087) (lf 69823350956087)) (lf 122060556337312) (lf 117656804573208)) (node (node (lf 14966841503) (lf 1053942375477182518) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 882806691430170636) (lf 47834058006599) (lf 47834058006599)) (lf 1859795) (lf 112156897542155)))) (node (node (node (node (lf 155659) (lf 139646433263627) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 8634040102376557953088) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 828750302298767380) (lf 1663051) (lf 1663051)) (lf 25233924214)) (node (node (lf 1155211) (lf 8053899288) (lf 1155211) (lf 1155211)) (node (lf 3020201997) (lf 9371999951612480929882) (lf 3020201997) (lf 3020201997)) (node (lf 1513254010252525584) (lf 7305658338692754096160) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3244321)) (node (node (lf 14027071633) (lf 819749696892747820) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856916) (lf 1103496268921569316) (lf 169328347856916) (lf 169328347856916)) (lf 999920078253867162) (lf 3277151)) (node (node (lf 14698111123) (lf 1144013269854912564) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 7674593206973476683784) (lf 1581121) (lf 1581121)) (lf 131407411765419) (lf 918828887084204043))) (node (node (node (lf 1335435) (lf 918828887084204056) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 117654455763016) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 7674638249566820237332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3162371)) (node (node (lf 112710479093893) (lf 810733701544968220) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 1103478674856214536) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 7674728330355460833316) (lf 14295916739) (lf 14295916739)) (lf 3260721)) (node (node (lf 12013723795) (lf 981879282807144492) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 134703463465030) (lf 101717107957927) (lf 101717107957927)) (lf 69825364451359) (lf 3473779)) (node (node (lf 88521223348365) (lf 9371927873127721943092) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (lf 13503516619794991923246) (lf 981883684142137396))) (node (node (node (lf 10000343173) (lf 1144013269854748696) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 8634031101774372962380) (lf 12416508041) (lf 12416508041)) (node (lf 114912724033677) (lf 8781587009179482718228) (lf 114912724033677) (lf 114912724033677)) (lf 3178765)) (node (node (lf 1187975) (lf 1053928081825792028) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 1103464382010146836) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 8191237165519779430438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3342661)) (node (node (lf 954862087049461892) (lf 9371900847131911159852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 1103512763877933126) (lf 12953526453) (lf 12953526453)) (lf 140202699579599) (lf 9059893259)) (node (node (lf 4228112407) (lf 918834386387435574) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 7305604284502109274124) (lf 55531042086981) (lf 55531042086981)) (lf 974931) (lf 1053947873035026443))) (node (node (node (lf 1368199) (lf 954875276826345496) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 8634058127770183745620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 7674737329858134196246) (lf 6375989319) (lf 6375989319)) (lf 3293463)) (node (node (lf 3288473613) (lf 1144000075715608604) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1103503964563554326) (lf 12953460881) (lf 12953460881)) (node (lf 122609976533143) (lf 1071964475802632260) (lf 122609976533143) (lf 122609976533143)) (lf 3244369)) (node (node (lf 963870386419851398) (lf 819754094939258932) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11732696719070564040734) (lf 7674512142180183867400) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15772442819) (lf 9060532248)) (node (node (lf 87045020344130017658339344) (lf 1144014369366786102) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 7305766414088694906892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007253) (lf 112158239719435)))) (node (node (node (node (lf 548883) (lf 139646433280011) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1053947873035321408) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 7674566191972782178324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2089087)) (node (node (lf 1155085) (lf 6715389547731715719196) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1144042956669141092) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712335) (lf 7231916398394055458848) (lf 1712335) (lf 1712335)) (lf 3227941)) (node (node (lf 1543675923) (lf 864785691287486508) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1103496269055787046) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14832853205) (lf 3391845)) (node (node (lf 18143888236557) (lf 918833286875807796) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 855785093397463048) (lf 175926222913568) (lf 175926222913568)) (lf 129207784521898) (lf 94564711235595))) (node (node (node (lf 1597603) (lf 94564711235608) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 1144031961552699464) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679437) (lf 936849887495585812) (lf 1679437) (lf 1679437)) (lf 3260675)) (node (node (lf 7526974222789667537028) (lf 7084369465202851627036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1103490769484300296) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 828759099599880230) (lf 14698569923) (lf 14698569923)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 1144008871808401452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1103489673596534846) (lf 135802102669479) (lf 135802102669479)) (lf 105785658223678075989245982) (lf 3408249)) (node (node (lf 990879889489084564) (lf 98964100399156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 16040943823) (lf 1053941277911760948))) (node (node (node (lf 11074117765) (lf 100063611633688) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 963882477154910284) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 828750302432985110) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326221)) (node (node (lf 1302667) (lf 8633995046589074866204) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 134702523645972) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 882806693443436586) (lf 65426780905495) (lf 65426780905495)) (lf 3260743)) (node (node (lf 30238247673875) (lf 8634058105779951190060) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819194011) (lf 1103503968455868496) (lf 12819194011) (lf 12819194011)) (lf 14967087313) (lf 117656804573195)) (node (node (lf 10805829783) (lf 8634031089679745056822) (lf 10805829783) (lf 10805829783)) (node (lf 116561924366530) (lf 828753600296828940) (lf 116561924366530) (lf 116561924366530)) (lf 1666396739890462770) (lf 116557561364552))) (node (node (node (lf 9739988966106397196292) (lf 981901273039798296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361732267) (lf 116556286427220) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 7453205266386399789082) (lf 14027448519) (lf 14027448519)) (lf 3522841)) (node (node (lf 5435957257) (lf 7084360466799689891884) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 1103472079396962336) (lf 3557187603) (lf 3557187603)) (node (lf 1753300) (lf 936859785516154954) (lf 1753300) (lf 1753300)) (lf 3391829)) (node (node (lf 18143619768329) (lf 7822284277342989189172) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114341567) (lf 7305586267904576503816) (lf 17114341567) (lf 17114341567)) (lf 6778560549) (lf 774704900767711243)) (node (node (lf 10805829789) (lf 963875879145504832) (lf 10805829789) (lf 10805829789)) (node (lf 963883583311200390) (lf 6124994653782087483412) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147479) (lf 1053958868151468043)))) (node (node (node (node (lf 1138821) (lf 918820090991050776) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 963882476215304264) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 7674584206371291693076) (lf 113813212455107) (lf 113813212455107)) (lf 1720444884563509310)) (node (node (lf 81000834017453136398098442) (lf 7822194192156302082076) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119165653132) (lf 1144042956669255786) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712273) (lf 7305766425083811184672) (lf 1712273) (lf 1712273)) (lf 3309863)) (node (node (lf 1812127763) (lf 8043645201829859950636) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1103489672657010736) (lf 1499191) (lf 1499191)) (lf 1810637) (lf 3441003)) (node (node (lf 1279039888305635348) (lf 954862083760619572) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288670369) (lf 999900281473581064) (lf 106115288670369) (lf 106115288670369)) (lf 827469) (lf 864790088797028363))) (node (node (node (lf 2483101701) (lf 819754091852234776) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 8053882952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 7305793440084505690132) (lf 44535388872717) (lf 44535388872717)) (lf 3547567)) (node (node (lf 647185) (lf 864776895194464284) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1103512759717183496) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 891813892429758502) (lf 186922681647124) (lf 186922681647124)) (lf 3244351)) (node (node (lf 46732801155093) (lf 918828888695078956) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 1103490773510832196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967070879) (lf 3506553)) (node (node (lf 1302559) (lf 7822284278442500816950) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (lf 140203773485263) (lf 1053942377423388726))) (node (node (node (lf 13221798021) (lf 1053947873035026456) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 112157031956556) (lf 1351817) (lf 1351817)) (node (lf 1695823) (lf 7305658333195195957270) (lf 1695823) (lf 1695823)) (lf 3260687)) (node (node (lf 1695879) (lf 8634031075386093895708) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 1103492969312894996) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 7305766433879904206896) (lf 14430134423) (lf 14430134423)) (lf 3490121)) (node (node (lf 84022336846697872777953286) (lf 94566053871660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752076954) (lf 5534689829625983565832) (lf 12752076954) (lf 12752076954)) (lf 1810641) (lf 9060286488)) (node (node (lf 12819095707) (lf 981884781036519478) (lf 12819095707) (lf 12819095707)) (node (lf 116561924366468) (lf 7305676342096147333132) (lf 116561924366468) (lf 116561924366468)) (lf 2007219) (lf 9060679752))) (node (node (node (lf 9740205143287027277830) (lf 1144030862041055256) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15771984035) (lf 981902373356781654) (lf 15771984035) (lf 15771984035)) (node (lf 14966972619) (lf 891813891624452122) (lf 14966972619) (lf 14966972619)) (lf 3277083)) (node (node (lf 9731940489) (lf 7896017206044386557996) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 1103490771094913056) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 8191246189211708604484) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359063)) (node (node (lf 1269787) (lf 8633941016587685855284) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 828750301493461000) (lf 12819292335) (lf 12819292335)) (lf 61029808136231) (lf 954848892238331932)) (node (node (lf 12953329809) (lf 7822338327135587500096) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 7305586274501646270484) (lf 963883583311200390) (lf 963883583311200390)) (lf 8523800631) (lf 117655797940235))))) (node (node (node (node (node (lf 286725) (lf 6845923339) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 8634031095177303195712) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142154308) (lf 6051252713483388846100) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 139654554370230)) (node (node (lf 221195) (lf 128649974808600) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 119854821326938) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 7305649331493499338784) (lf 1712209) (lf 1712209)) (lf 3522845)) (node (node (lf 11879456905) (lf 7527091331768779194412) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 134702523777060) (lf 1466515) (lf 1466515)) (lf 122610245001371) (lf 3539291)) (node (node (lf 10537361555) (lf 98962757976116) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833775) (lf 828753600028393480) (lf 140200551833775) (lf 140200551833775)) (lf 13355938164155175485482) (lf 810742494416699403))) (node (node (node (lf 1335431) (lf 1144000075715018776) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 1053958868151468104) (lf 11611185315) (lf 11611185315)) (node (lf 129207314784459) (lf 828759098391920660) (lf 129207314784459) (lf 129207314784459)) (lf 140204243271870)) (node (node (lf 112710479126669) (lf 9371720694350722990108) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 1103472077786349576) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 7674737335355692335136) (lf 5839151171) (lf 5839151171)) (lf 3309867)) (node (node (lf 12013707411) (lf 918828887084433452) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1103512762401538096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1826911) (lf 3482023)) (node (node (lf 88521223397517) (lf 981883681524891700) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 8191246156226359771144) (lf 1597507) (lf 1597507)) (lf 61030076833839) (lf 954862082686615563))) (node (node (node (lf 2483200005) (lf 98962757812248) (lf 2483200005) (lf 2483200005)) (node (lf 1368229) (lf 139646433427528) (lf 1368229) (lf 1368229)) (node (lf 112713566560397) (lf 8191246162823429537812) (lf 112713566560397) (lf 112713566560397)) (lf 3260681)) (node (node (lf 647215) (lf 918820090991411228) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1103492968776024076) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 7305766428382346068006) (lf 14832804037) (lf 14832804037)) (lf 3522881)) (node (node (lf 810733704834072708) (lf 8043735273822407524396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 1103492972668338246) (lf 106115288719541) (lf 106115288719541)) (lf 122610245099727) (lf 3359103)) (node (node (lf 2080595991) (lf 100063611781174) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 8781316788803793485836) (lf 46734412161093) (lf 46734412161093)) (lf 1712305) (lf 954868679756480523))) (node (node (node (lf 581639) (lf 128649974579224) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 1053954471044661324) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5302214727) (lf 7674728322658879438870) (lf 5302214727) (lf 5302214727)) (lf 3211543)) (node (node (lf 1187857) (lf 981870487519576092) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1103489670912180246) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 909834889216999492) (lf 14430036119) (lf 14430036119)) (lf 3342667)) (node (node (lf 819742003734659206) (lf 9371999926323713490988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 7231790284410349322248) (lf 69823350956079) (lf 69823350956079)) (lf 6913040483) (lf 119855827861528)) (node (node (lf 1318945) (lf 1144014369366769718) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 891813890684928012) (lf 56630151028807) (lf 56630151028807)) (lf 1859763) (lf 112159514984524)))) (node (node (node (node (lf 286731) (lf 128649974824971) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 963875881427320896) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 7231844334202947633172) (lf 58829979623499) (lf 58829979623499)) (lf 3080313)) (node (node (lf 1269899) (lf 128650914381848) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1144034160576233562) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252492816) (lf 7674593220167616217120) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3277089)) (node (node (lf 14027202705) (lf 819749697026965548) (lf 14027202705) (lf 14027202705)) (node (lf 169328347742228) (lf 1103478676869480486) (lf 169328347742228) (lf 169328347742228)) (lf 999920078253801626) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 7822338320538517733428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 828755799051681800) (lf 35738356162593) (lf 35738356162593)) (lf 130857656139978) (lf 918828891312324652))) (node (node (node (lf 1597579) (lf 954857684640038936) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 117654589980744) (lf 12148056197) (lf 12148056197)) (node (lf 8634004080183119200394) (lf 855785094202769428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3187075)) (node (node (lf 112711552835717) (lf 8633886960198017777692) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 134702523547656) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 7674737337554715590692) (lf 14698602707) (lf 14698602707)) (lf 3309873)) (node (node (lf 14161207443) (lf 94564711465004) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 134704134553680) (lf 105015777091751) (lf 105015777091751)) (lf 12913148743045081579550) (lf 3506547)) (node (node (lf 121506840682637) (lf 1053941275965554740) (lf 121506840682637) (lf 121506840682637)) (node (lf 97322144410151951708749891) (lf 5903624713299868942348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 13503584176538449985582) (lf 98962757812231))) (node (node (node (lf 11074084997) (lf 100060390408216) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 954875279242330188) (lf 1515687) (lf 1515687)) (node (lf 121510062301325) (lf 6125012669280108625942) (lf 121510062301325) (lf 121510062301325)) (lf 3195149)) (node (node (lf 1302673) (lf 85769960620060) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1103469879568367636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 7453376409769309945894) (lf 1761367) (lf 1761367)) (lf 3162439)) (node (node (lf 7822230220957683957892) (lf 963864884968865836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565532897460) (lf 1103496271471706186) (lf 105565532897460) (lf 105565532897460)) (lf 140202699579551) (lf 100064618266635)) (node (node (lf 6375596055) (lf 8633995060882726027318) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 7453178237092054122508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974899) (lf 105561169854475))) (node (node (node (lf 1630343) (lf 112156897542168) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 981901275053113428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8191246163922941165590) (lf 7449731143) (lf 7449731143)) (lf 3326231)) (node (node (lf 5435957261) (lf 85769960865820) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1103475377529241626) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 936857586492899398) (lf 135804653068439) (lf 135804653068439)) (lf 3260753)) (node (node (lf 7896026205551422750854) (lf 8633895980591412068404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 8191020976244990836744) (lf 12953575607) (lf 12953575607)) (lf 15772442787) (lf 9060679704)) (node (node (lf 10625473221738958618640) (lf 1053942376416755766) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217821732469624815622) (lf 7674737324360576057356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007221) (lf 981901273039798283)))) (node (node (node (node (lf 548899) (lf 128650914381835) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1053947873035337792) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 8191075026037589147668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 69826438225983)) (node (node (lf 80999653353768227677749252) (lf 7084324429206577840156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470564) (lf 139646433427556) (lf 96768634470564) (lf 96768634470564)) (node (lf 1712333) (lf 7305703374689027883040) (lf 1712333) (lf 1712333)) (lf 3162407)) (node (node (lf 1812111379) (lf 7527136367765052981292) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1103512761730449446) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14832853197) (lf 3359079)) (node (node (lf 15944730714125) (lf 8633995059783214399540) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 882806691161735176) (lf 106115691389105) (lf 106115691389105)) (lf 876645) (lf 94567328940076))) (node (node (node (lf 7158066364012550996100) (lf 1053936877918584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 119853479051336) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 999900282278887444) (lf 44535388921925) (lf 44535388921925)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 7527091322972686172188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1103492968507588616) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 7305703377987562766374) (lf 14698569875) (lf 14698569875)) (lf 3522869)) (node (node (lf 1220629) (lf 7822338316140471222316) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1103490773108179006) (lf 105015642841239) (lf 105015642841239)) (lf 14967070935) (lf 3424633)) (node (node (lf 990879889489084556) (lf 1053941276905127988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 6493920523659648335884) (lf 15235326147) (lf 15235326147)) (lf 16040943791) (lf 1053941278180196404))) (node (node (node (lf 13221601413) (lf 105557948629016) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 981896875664425036) (lf 1450149) (lf 1450149)) (node (lf 990906280989769868) (lf 7231844335302459260950) (lf 990906280989769868) (lf 990906280989769868)) (lf 3162383)) (node (node (lf 1695883) (lf 9371864809538799108124) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 1103486372243030036) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 7674737340853250474026) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293511)) (node (node (lf 30238650343447) (lf 9371927868729675431980) (lf 30238650343447) (lf 30238650343447)) (node (lf 12013887643) (lf 1103512765488545886) (lf 12013887643) (lf 12013887643)) (lf 1827025) (lf 9060532235)) (node (node (lf 12819112095) (lf 963870382527004726) (lf 12819112095) (lf 12819112095)) (node (lf 954875284410613892) (lf 7305658327697637818380) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023669) (lf 117653516124167))) (node (node (node (lf 79791760533807327459983364) (lf 116554944118808) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 1144030862041186388) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 828753601236353050) (lf 14966989007) (lf 14966989007)) (lf 3162395)) (node (node (lf 3288604689) (lf 810742495758942252) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1103478676466827296) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 999913478834339920) (lf 1794139) (lf 1794139)) (lf 3424597)) (node (node (lf 18143619751945) (lf 7896071253637961613364) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117047) (lf 7674521149379438624776) (lf 140200686117047) (lf 140200686117047)) (lf 1603336999258325028) (lf 810733704162213916)) (node (node (lf 12953329823) (lf 105559827742784) (lf 12953329823) (lf 12953329823)) (node (lf 113263053914246) (lf 6493929535256949604372) (lf 113263053914246) (lf 113263053914246)) (lf 8121147447) (lf 116556286296075)))) (node (node (node (node (lf 1204357) (lf 981870486713761816) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 112156897542216) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 6494001592850987663380) (lf 120410416455883) (lf 120410416455883)) (lf 140204310388927)) (node (node (lf 81000834017453136196747268) (lf 7895981168451274506268) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96768634421388) (lf 1103458883646619656) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 7305793446681575456800) (lf 5839167571) (lf 5839167571)) (lf 3326247)) (node (node (lf 3422740499) (lf 864785693166534700) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 1103490772168654896) (lf 30239992635415) (lf 30239992635415)) (lf 1810589) (lf 3162479)) (node (node (lf 1279039888305635340) (lf 8634031088580233429044) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869299194036617376) (lf 1071957875511640072) (lf 869299194036617376) (lf 869299194036617376)) (lf 827437) (lf 98965106786356))) (node (node (node (lf 4630585349) (lf 864790088797028376) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 139646433263688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436448781) (lf 7674728321559367811092) (lf 5436448781) (lf 5436448781)) (lf 3383707)) (node (node (lf 385035) (lf 7527136358968959959068) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 1103463281961631756) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 909828290939273254) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309887)) (node (node (lf 46732801187861) (lf 918828888829296684) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1103492972534120516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114587351) (lf 3539321)) (node (node (lf 2214846491) (lf 8633941017687197483062) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 7305577262904345001996) (lf 15235375299) (lf 15235375299)) (lf 140203773485231) (lf 1053942377691824182))) (node (node (node (lf 1105927) (lf 105561169854488) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 1053954470105088076) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 7305703369191469744150) (lf 5436465227) (lf 5436465227)) (lf 3293455)) (node (node (lf 1433759) (lf 954848890963263516) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 1103496267847827476) (lf 11879686289) (lf 11879686289)) (node (lf 14967038151) (lf 7674728336952530599984) (lf 14967038151) (lf 14967038151)) (lf 3162443)) (node (node (lf 84023517438318590189256710) (lf 1144008871808630828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11946770586) (lf 5903624711100845686792) (lf 11946770586) (lf 11946770586)) (lf 1810593) (lf 4832034827)) (node (node (lf 14966579355) (lf 981884781170737206) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 828759097855049740) (lf 1630279) (lf 1630279)) (lf 2023651) (lf 139647037456456))) (node (node (node (lf 9731907717) (lf 119853479051288) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 1053959967663226966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 7305793443383040573466) (lf 16040714443) (lf 16040714443)) (lf 3326235)) (node (node (lf 10805715085) (lf 810742497637990444) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 1103492970118201376) (lf 1499315) (lf 1499315)) (node (lf 1558295504352788506) (lf 8191291225207982391364) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490135)) (node (node (lf 10404098780955983101962) (lf 918833285130944564) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 7231844327605877866504) (lf 12819292319) (lf 12819292319)) (lf 65427854647335) (lf 981870486713761803)) (node (node (lf 864779649745649808) (lf 918839883811356736) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 7674521155976508391444) (lf 44535120453701) (lf 44535120453701)) (lf 7986798679) (lf 119853479051275))))))
set_option maxRecDepth 524288 in
private def p25924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc68e442d812610b205bc08d016d0c662f78318885f024c217424380da090a13fc09104fd059e035816682db01ac0b6416f80d605ba05ac08d016902ce04680b28173023405c416b80d605aa0b4c06b02d113362f684cc862f17bc18b431b8bde0c6a18ac5ef062904ce0478132831f023c0c743f980de0fe21fdc06f07f5084e2f7821287eb0ee41fa4e3980a234ca682c06d1a0938de1648d829bc3378403a4d9580d6365271ac087022e064c0bf4e338ada00da6e6c0f31b99304e03581d502cd2f4e5e9819503262f025e9cbd3032e304a32bc12d06c1032606484630cae1d04718c6e909190ff603783fc8d7b19a435e4e2f8b6618aa35fc70f0d7d1b9e36086e68cef1d0433b4e2d810a03b41438043012d38ae08a817102b938a604781df1c41389e03681d50666059a712c1d501c9388e16185c0847b019411e40c981f6118c064465d8cba0322710c10f1c3f11dc0724dc59b8a026a70ec0891ba9386e36786409ae303246b886569c330b640724e178cf21b426f9c3ad1be536a66d480c89c27043c7094e158da21b863a186e09c27024415b80e48863024c2184e0d80c2032432b87410c8201e40038d869b570b9c07246d3819236ac0af465b8192195c32d87410e6219043698e0d07d510ce04984329c2301b415c80e49c1f10142444e058392021c7024e0d801201e2705c38f1179382623b85509c0f0c8434e4e05823a380e1908dd49c0300e404d4dff8c8a1a926fdc45f00c20eb46fd4dfd80c237ee20183ec9b17362c0644df989360392330c66101910db630b836c9bef032432b87410c8201e26fac06102ea057a6f9c585083537c632286ec9bdf195c0644ded85020b426c3cd8704791cae3a2872b0ba937a60308de89bd703c403ec06100f937a601e80749bcf05d407882a50d3936d60308da09b270e3c169469d80c236d4387869d0476004c0038d929b6b0184324866d1b6936a66d4823e9b3300640648d990c611a9e38786a69bcb01ac0f184e302d1378e0918dd88db31b0436c4dc59b8a032232cc6590191366e0648d9b02fd34ae064848f1a56195a6f0cdd703d93726322865084db022413648798de21b0432a4295811a040414a8dc890471cdc36247398e7204e409e88dc8e7321e409f88228df312846c0463b8c761be2381c7450e051cde39c87368cbf197c06446f58e8a1bd26efcd750615377624b85c89bb70ba41d04d8388f2039234bc0fd0d2d035606780d51b05376603581e10662059a350c7410d411a6639886989baf1a34322c7310c8937360328dcc9bab018c0648dab02c5374e1858dd19aea182a6e7c04d1a65373601d80749aef35dc3054dcb81ee36da327c7430c9d372602a80b28d471d0c3514da99b521a626ddc0651b75371e0df8195019202646e2c6570e8219326d2c0ed050e0b4234bc08d009602ca31bc04b009a06e2317c6970d3a18bc31b86410dae36926e1c65b019136966d280789b831cc43694dbf8d3a1c3c36b4dbd8d5e0b426ddc207047936e61d684d307e536de06486570c5e1aa41684db580ea00140ae4db3812e0b3c6d8c64f0e861aaa6d7c0931b5b11cc0724da79b4e0322334c7310cd136ae3348da98e62196a6d3c65d1a7a0572357c6370d5d369600483ec8ccb1d043324da380c600f407881751b4301d46c2c0c91b0a190233ec7210cf9363e6c786969b3f071c0ae4d9d8e821a5a33cc7430cf11b3e3a086ce9b3719e46ccc7430cb1365e34481ee9b17362c32f4d958246059a335c66b0e421a6a6c9c15d00ea36463328d8f8e821902331c7430cc5363617483a49a77024c69d4d8b8476362631b869c8e371d1438d4d878d3a032431b865e9b0b1d0432b4d8380a602ca688c5f11a211aee3a5861a8c7b18f435d4d81897a35fe37c860d0c7718ec39e47478be235e431fc63f0e8d35f6053845a9af717cc3044d798be218726bbc30d1aeb1cd4359c7450d6518e639b86390d8a0e4231fc63f0e6618326b9c2cb072135c631786e9091535be24f84bc9adb17fc1f484d69ad7174c1864d698be218326b3c211006d1bde37b84bc9acb17f430e46b98e921ae235ac6b5072618e436246b18e8e1d243584d6385e20c326b0c5170c25357e24d85c88def1ce437b46738c7619ca380c7490e011bf63a486fc9abb0d6c1ae830504fd356e39c86b49ab30bb416dc2db01c915c601880330ae1355e29280a703f206da6aac219058609fa6a9c2bf04fd354628b842708a5353e24f84ba9a9b007c01983d69a970d6c1af8091041e0b0413f4d4986ea0d6a275c4ed09d604d2694c3b91a51351e049847b077210ca6a2c5ef069a0c526a1c2d11a831a5c3a086a887ef01bc1fb4d3f8daa34f6390866a84270be418a40d781ae037401b42118422084c2f543f580de11ec1fa4d3b88fa10ca69cc48501c934de28e84569a6b117c2464d33820a020603480808e131d043844d3182460522697c51d08b534b63678d2b8e821ba2694c09308f610b22b0c5610c25349e2aa86129a3f024c1d98d1e9a4b11d4691c06f07620fda690c0690212020268fc44108e610b268ec47507e9346e2ed8d198a4a184a38ac7450e29345e2ed8d158a3a184a689c40f09fd3446305861b1a1f1ccc686c7490e8d342e2fa860c826704cc0c74d098bee1832683c60d0b9e0c2a682c215057e090a681c4a509f5) (q (ReplayFast.packedGroup 6 0x5ba563c4df09020fea3c1c47b0f05205660084df17f920461b782ff06b1201e29280b10375200616e83a48fe708ac18a47e98a36184a3d9c5f10df10546257850c8297054400f814a8f330b041c541a1834220423c1c3b907ed0f76058829e87ab0f5401183dc8d0b111c1d983d68a03109c74741a18a0220540d087351ad106863818ec9100e167c3cc859d0fd21c0c0d0808b010a356c40086851d9a1fcc30985ef15ba2b1c3d980b1027e1e0a6adc08701163adc6ad4ebd85f20d7a407c4ab09991a0617c83188c3b0bc41b28328834304dc04380850c3a200434081a10f06147c4078d5b9d9a1fca407c501102a17c4043808b1d7a3ada340c681010e1874400808b0e023adc3f985ed1da91fe613c835e8c3b144c30e87578bb6184a30ec513026e187428588070d0b165c2ce8ee68c3b140440a85270be23b5c3a5861d06c614e429e87570106021c0428ee50f0606843428d5b0ff20d6c28383591dd21e6413c8273101e03942cc87e9092e02a469b4ee98b3e201a773c7e9084e203a772c3630a2606241ad8ee38bba184a76bc5390a7a144c04380850d061acc0d0878303121d5c04187f906b60d7c16080e51d9e355c0db87e9014a3b5a3fcc2ef05f21fe2770c36306b51c1628b84270a151bde043808b1d6e128437b87049dbf146476e47f9861a1eca3ddc4ab0a1514063dd853f0a021fe26d5c2d71b55140628087050e6e342c4084ed78b421e623ddced70a021c1439b87bb0c493b760c4850c9db716ec2dc80e51d9e12742b24ed98b760392280c5011da91eee30187bb1a122042280c5010bae189476bc8070b66165c4074ed59d92184a769c60d1da3208c1c94ecf83f207d40724ecd8bda184a280c0870116149c29d853f10021fe425285009d9704fc0d04ec9810e022c289851b10023adc3f94ec784f21642762c27906b13b0e107827e9d830b741d04ebf8c420d6a75ec7051d771cdc3064eb988ee12740724eb7894213fa75ac0650dae37046c48eb39b86003c11e4eb1811a03fc0724eaf8a2e1442756c05701693aae2188433076634ba754c64f0da12f8e07a80e901e62f8a753c3ed1d4b386c03c4ea383b2043470f4ea180c6134c3948d3f02c50da6153838f06d13a7e153838f0cbe1afc1b44e9d8a3e06ea74dce1b00ed3a66289851d031e007c05a4e97809602d274ac12b18253a4e04785430a760394012818e8a8f151c257850a9bc30e3c0e18de09d230734190815c9d1f12bc28985370a153a360778045087a026a6c5c08700ca0ac40e48d8a9d17157c3094e338ade38ca744c5ef0c253a1e36c83ea9b3702241568d9a9d0b14742294e83889e06bc05a4e8188ea0fda73fc5431cfb16e43124e7b89ce05aa73cc2031bd2363e6c7823a9cef0bdc18a4e7588c61c4a739c06b03c20392738c6010a7e18a2737c039080a10f403b8e6d9b9202626cbc6651b2d39ae2d985929c4b01ac7124e6981be07fa733c0e9007201d2732c2af1b85398e08e817e9cc314843094e5f87160bfc1af4e5d86e6039272dc2bb03ca388272cc1e51a71395e0a48151024e0c5272ac3a907d5394e2da80e49c6f07840358e369ca305a401983fc9c9f0ed41ed46cb86760cdc2f543af875e1b2a69cc2c91a71375e6eb81ee9c9b10f404c401982be34f400c4e0f8546383c6e64e4b87620f5a724c03507b1383e70786409c8f012c07e80809c8b134c0b14e438e26365a720c031046138fe271816c9c7b0ec41fe4e0f840e383a71dc4cf07f938c610882309c57191403c4e0f8d4209c2702c7131c6138060f08d949b67188c164838a8dff36cc37545d58dfe17526fec64500f937d632280749be70ec41ed4dbd9b7a19221dbcd9100e90ed61db83b50bd537be0e587129bcf180429f86249b5303b402182871b510d0e1a181689b8f12841e384ba9b8b139c1fd4db982ea367a1a1c605067d0cf619e85e3068536ce3518270819303ec0644da9810a36ca6d1c0851b89361e0328d869b2701946d4474981d6371a317c0670c5d1d160e08da28e8703d4707474188c6123a398c2a71b251cbe0458df28e5b0ac4702472988d236e2393c1c11c551c960e08df48e4707046f3472188c237f238fc0851c0101e6030807880eb018403a407b80c201ea03bc06100ed05fe043817e8477019411d409b810a026a04fc085013d09be044826e8303021c0c04183810e060a1f7c06707dd0fb603383ec812f021404b4415811610521f5c06707d50fce03383f287e3019c1f8424180ca090211fc065047d058e031816282bf018c0af416180c605820aec06302b9104e0458412882f022c20b44198116106204cc08501310276042809c84e30224138441b8116106a341c7450d0518ce39886328d2b1cc434a47138e8237ba316c7410c591b7e3a0871e8d931d0436f46c78d921b1a35bc6c90d6d1a1e36486868ceb1b2433a46ff8e261bfa36ec7130db90ebe39383ae8e331c9c38c46db8e4e1b6a31ac7490c691c5e3a487168d831b0439247118d821c42378c6c10de11b3636086cc8e1f1c3c391470d8e421c32347c7210d1d18c63a186308d271d0c34945d58e5e1752365c72d0ba918d639485d4875f1b2c1d740198c6a0062319c633003118c631880188c5b18b400c4de181e201846f04d9f823a018c6cf4e35837e38d26aac0911aa9354e0488d529a3b) (ReplayFast.packedGroup 6 0x32ba104c4d5041230ee2a98c179d9a009400d8e8902992dbe078806b18ce32b40e08c1089a3327c2018ca0841300a400d820909a2100c10586dd99fe158c65144d180de00a400d8cfd0417132c36e420996de01bc0358025003603c41048cfd19e231bc26581c1029a05241898191182232c2104c0f116de01b40358403182e157461d84f309961d943a6876f18d233ac66683e907ca17d426886090e66082410582a5188309846704c3b98762d0c3094c3b8052006c36ec6dd07ad305e67f8c1589963e8a608cdd71bd12dbe014801b16de301626583da96df01bc0358b6f080633f463285591f692dbe5b78cff18ce15640ba8ca096df155c2b18c6902ea328a3b9c6051f05135626a806f00d22da45b78c45080a03d4034806f16d201ac5fe8c470ab230440ba806d18461dbc60284f50ec214fc3b98d690e6a1bd42614c058e9a017c27987650ed617d430487350e661c5437e85cb09ae15dc25384a9007a080c7758de898033edc7c84b6f80de13542ab8c4689ab2dbc200840300d63f3c60085570ab230540788f8900da30940358bff0eca1d343b783e909a213541f286090e66082410582b3056231347e38c3a98033f0c0358c4b180231042b1855d182e3e2c7db844118e630147d28fd18a1613147d14c7381e210d42268bc5032a31ca7e7c4f31f9e3e8c6204fcf89e6155c7d18c3e96df01a45b7806915422d8e2a9861296c301a40368b61054a09845b1420b8382361a104c20b041218d27e6c6090c6a1cca7e5c6d51b8234f46e1800d02bd1b76012801b029a05242bfc5ef1a3115ee36e873c82ab0a9402f86590cbe3df43188d890afe15ec08f8121047618d40aa87330c121dba3a4c0870e913f261588e069f8f344431187729f8b1acc1874c1d84b630727e1c029003617b41ed8ad89f832ebc0e08baa98e307046384fbf807236827dec44b0c253eee6778ef1880233a2639c0391de202625e6cbcd18e6065c5e84bcd8332064c5e64fb98c76353a7dbc02900360f627dac175193d20560bb817510293ece037806b18b205cc6084fb18be218627d7c4270b1d3eb6058845a9f57080c7be4fa98a2a184a7d3c3ad08253c660e38f189f4b03640128d19031d3e8e014801b07b53e8613085c89f3f1acc1854b9f85660a945cf85c517213e766728b989d4f005c0038ea69f3701a45cb4f9180de3e44201840518793e46037806916d20ffc5b34d9980d601a47c8415582ae05546cc4ce5880610146724f998c821b3c1f54f979d5202627cacde90c8208e43894f9198aa3e445b2806b00d23e4e0b88b709f2301ac62a806916f9315662a817502ee2fe262acc0d02e631527c7c2410cd6058a7c6c17318c53e2e0b98175182d3e260ba817717fd3e1e1ba83a29f0b14643094f8385fe0d123b6c76d0eba0fa43b24f8180da01ac17b834084e316141384f7f8c8e1b5420183eb001201da1b4c1c306d105866c881609efb0a946c3462f8c5e08f27bdc2ff06b53de60ed8f7789ce05a27bac2031ee70acc11e4f71891238ae71586ec81af035c1fb4f6f89060fda7b6c0d301a2188c2e04f6b888e3da61d9842c9ecf180c3134f65855203b46e146e5882a16b438786e49ec702cc68c80b69ec313e40c1436d83a20ad41b64f5f838e04740b14f5d80c6073c32f4f5b81fe069c0594f59877e17aa7abc2ab04813d560e681628a8f145c20f85469da33b443074f5383fa12642b24f5188fe16241df842e9e9f12647a6cecf1e913d2e0b48344915b22b47a58821027a236a7a5c139027e21da456c847115a04ec4ce4f3380d605a401580e48b9f18142f545cd8b9a173c7994f498a3e15927a3c4af0a161e0c2784f4583ae3bba7a1c2fd02860c627a0c0b105353cfe1b2839299e733b45cf840119e53cf65c38cbb080232f279dccb3197e16146624f358a3a3cd222cc093011a00bc00e84588a47148c76647e78a4a115a3bec5a10ef91e5e28987e68f1f1e5c3c74f39827a35da22cc3db08b11e5e2ce87969e6f0bc409c830c8f53023404787a89e6b024c046849708ad1f9e049808f0a76143a3d4c51f03f606da3bec59f0fcd1d8e25084bc8eb31d643be875b027e1d8a3bec13b02721ea23acc7590eee04f43be4f33897a3cc61868f2f8d6e1bea796c08d01220a6a795c2e105353c9e04680911e4d3ca604980911cd53c9e16e829a8c7b08ac14e43298bee0ca4306863d0e7d3c962d985c88ba336440ae45cb8b96174426b428d8d660a341874219842e08642f54f2381120a8c32f4f2188ce0eb41f98e1508353c7e03282030c593c7623583ad0afa0fca78dc57d07e13c6608e86d29e2f10bc219851702a13c5604584690e253c4e15881d11b853c460808291016d3c3e2c1827e9e1b075c0724f0b82163c260ec80e49e0f120c1fd4d0787261b0c36286b30e6e341a027c04f010125862cf89609dbb12bc76e4f059dde0394047835e9e0710e421b8bbc9e030d3c0eb81ff1dff17bc77ec51f0c253bee7688d089d373a6c1f5432b821a03fc5e14325864a173c1954ef9807210e404c4ef789f2104a77ac05902993bce33e86530131398e0e38e629de337d43284eef81220b040724eed822a04745d64eeb8c62190a369c0630da537fe6ff826c9dd30a14773c20704d93b9602e80369daf0b8c76ac0a905353b261518205050609ba6adc1db0256))) (q (q (ReplayFast.packedGroup 6 0xa0418f8295052232bc66b8de904060aac6ff431f80d601bc636806d19a2338c5bb8dcd1c0e190467c86a106aa3b9c66b41e9819206640c8839d02ee03c403780cd00da01ac02f801b080a2dbc18f8c6118ba2f2463280b50166111c140826118d6317c5bb808b08be373432086490e261abc0f482ce863f0644064839d080a2dbc0cc806f019a01b400d831f197a2f5c66480b5016609842238cb7199e022c22f832316d60d546558cc7054e1d12191c26104b60a5a18fc1c1019204540c8839d080a2dbc0cc817701e200ec037805f16f62f9c1308be116ee37343918e070c82190c191831f17da19941aa872517ba022470787550e26129c208856b075d131e26383d69703145c22b4b7b880e0e745bd80cd003602d406c8025031e145c037844718d2184a5bdc0cd003602d406c8025031e145c613845296ef01bc15282b1055633741aa8cd296df064c0c8817701e201bc066806d00d6017c00d8bcd18f231f46288c7f016a07042238c8304c2022c22f8c7b1b9a0a946c244bf838212fa5b6c6410cee398a5b0c64f012d101e20381c100d601bc0e28c6f15d2349a5adc44f0c25101e1ce80c902ee03c401d84071bea1a32203c39d019205dc07881ef01b20644012806f0192101c5e6818f0a2606640378ac50c25101e0c9819101b20334012801b016a1474203818f019a006c05a84450a3a2d6c2ed85570a152d6e066801b1a2a02d2203c06f15e2184a1cec06f00d203245cc8b61073a2e045ad8ba50aba101a5adc06900de01ac5ba81c1022a05c40af86690d1a2ad406c80cd01f207bc0c8819903262d6c5bd8e990c251d3e0cc874e96d7033400d829301651d5604482070c611d3e0758098873b01bc034806b16ea04541ce851f080d0e76036806f00d22e2c0358b7501b203342ac81ff174e0e741cc8563039e2e4c5d08ba5054a03ec19084631baa1d3c3b9875496d300a400d851b17512d8626784f50a36101e034806f18210826037806916fe2e0c1ff8b8082ab0d545bc40c98192055410480250036157428d851f0292101a5afc06b00d22dcc5aec3ff16ed08260aa82090c25101e0348f9116d908260348025003617bc2f6814d154105560aa82090aba01bc60b8adb0c250826104840502aa03240378c4518d2101c30947fb86421c8a25fc1750947375c03a4407804a006c264851f02910f9e3208074846f0a1c04d420982aa0324104806f167a0f9c11b8e8b193d08de0378cfb08c630f40358c650a4e079c0ba8237099e13d4264856487cf03240aa806f00d631942b18c9f02ea121c20386db0ede1cec30743e397f605d4607431384c2337a11bc765039e13cc3b787610c1e1cd437a84bf094612840af81ad8a5e1c4433741558192100420181ad02aa13d42648c1682ab100c20080c902aa06b67e18161187d055611b8403080203240358c6700da332c67484cf004a006c2798149029a06441898cad04060554650817516dd05561048403080203240358c67039e33a40368ccb08da06940d6826119022f8c66f808702aa0f8c7be4237989605862ae8612819300a400d83d9182a1fec03480c9092e2db2064cbf9041203243fd823709a6073c236806d04c205841f3844d088e30946168c4901160eb40aa43e780da017c5e18bb3176e11042b18bc1175e022c0ba8c7282c311b421a8237039e0984269806d00be02140748b5d0882158c12d83e7183e302c60d8b5f02ea37a47ca816087cf03a401c808500da017c1f3817518e601d460c8643050e193c04d43e780da017c60483e7180d2d7e02f8c0b1856306c0ba87291c3637a25aecb5f185908de21a806b17fe11342b18bab17e2071411b826117ed08de035806916ba03a401c806d17ea017c1f3825b17e5055615280f300be31cc6e180731b8205541f98013046e37525afc0e9007201b4612805f07ce30723fdc0c908062fe4034820900d62d74269843508da00a400d83db00d22d840358b5d039e037402f87fb16be03e424686e90e123c54389852f16d6021427b8f6b16b11fee0f384f30eca1fec0bd86750e7e183a064cbf9041201bc6198c15188a01bc0348b69184601ac5fe81cf08c603d402f80290036032462186610de20f64600c43509190326600806f0a4e10d428b80c9177e111c7e840c980de01ac5fe8c23039e017c04280c9185132c6101823a984701b40378c23054a30a61308c2898870374037808501162efc7b58c4298671574613c20b0c252fe6014801b17f20f6a606c6fb0d6e0c3a5fcccb1041201bc03584cb18662fe423681cf09a6309c2b18c0c984f01b4610806b17f201a45b2805f02ea1d3463985c7184d32c603780691f46132c5b28c33080630d231dc63b097531ce07982a50e261b4c320800500e931a65a48405167931361038d8698770aac6dd4ba98a3a0f5a349c6930d550f9e1528203050e368c04d83e70ca21a6411e45538bee13566e88d62841700a400d85ed07b50826104820b0aae15740348abb0c25082e10484d500d200a400d855318762ea41ff820b174530ee61d84d49897009400d85ef0bda05322e5c5cb0b01154e104806900de2e9c2a98c11956a184a104c4d504123044623c5ed0fd130462008405078601bc60885570aba2d2c3094c1180de01ac012801b1f7634046368559029a05246538313032203c40ba81c11822) (ReplayFast.packedGroup 6 0xa7a5ecc273031603925e8cbd10c252f5e6b584bc97a3175c3148e230b9125c62f885f712e12f3607a8f708dcb11ac3724bc98392366a268c47f09a12ea607a8f7e974f02147b24ba580ca3c4a5d1c1cf1d411b7604686dc846b074c11a4237808608da5d0c1cb1ec12e7e2378f1a973b03bc7264b9981de39ba5cac0f90e811cc607b87308e5f119c397472980ce1ca25b5c51916d515ae22f856a9727077c1f241e9820207a23a7c0410e9d2e462928fac971f147422c4b8583aa05a25c1c12b1ef12dee1b28d6496f307946d94b778a323b7238fc0e90e3d2dc62c58d548edf1dbc05b8021004609fc071842e96df15f43174b6b8312143a5b4c18916bf14342f4835e8edf0344069827f006a10ba3b6c485058603923b5c48109be38f23b3c5e306b11d960fd8f488ec30ddc7b3475582ea3f223a9cd9100ed1d361cc8f008173040c05c462f9d4e18ba3a2c2071ead1c9e02c814e851f0d7c1478d4a8dbf261c512813f11951b7603480fd1a711b6e10182b104751a5607e8e968c7f144c255850c894717c4251463b876234722b5c3ab086e104a268c58d1e2d0ebe10a8d52864704ac6ec43138ada10942c742358352144c0c7420b84f20a5a0f4c291035b015c059415580a2020206dc5671f9903262be8f7280bf017c0f480c901b610040b0806b04162b9a06dc0c900d601a402f8aa302c1032602f81e90646032206cc6510d2a0892064c06b16be10042018c6680bf07a40378323035a1004201815500be13442ac86dd039e036a02fc0d903d206b42008403064605540368ccb019205cc02f8235062505562b18154841314842664155819206b40b9874d03d2100401d8323022a0364036805f0aae08240e080db199a08d41d740db819206b40b981e90802045423684d3073a036c33787610e221dbc0aa852e841301b402f8ca31916073c23684d304c231cc64a41ad819201a40d681710412158c2ae8aa50c2508260648323035a05c4263806f00d608242ac856b0c33176c2eb84f08ad70c8c06481ad02e23a2c10444c7988e13d2205c1a7016906b63b781e90eda0c8c064811503d213cc3b0860f0e6a1bd420583ff08c212fc26780690ece14dc5d181cf035a0e72205c60f0e761b6c279876108160f2c3b544bf894212ea251c63f0c31104631c860e880f07bc34886f109190f96283818e878b070407b86d2875f03c419183b7073a3102191c20b06450ca6042808b17b10a561548712846b070407881151b9a0a9432086450cca367439283e907ca3aca0aac60f094218ea06cc0c9026e03646cc806903d201ac0aa8b710806158c7c64155819203640b9815500d2032409b80d91b3207a47cd83ff0ac62e6a0aac06901b203240b98aaf06450366034829500d62dc41948b9b03d20ffc5cb80d909a63e8c06dc4f30ec9036606c829500d20f1206cc29500d20ca45cd81e908c203240358b71022a01b45c380db01b2033402f8b7d0e9a070407c81550cd23a44393815f172a0c741f084d3173a08d432e868f03e607bc1c6819103260e2c7498b78846b1d34034806b16e204540368b8700be0a9411a8b910c66011c12b8b8482ab01a40358b71038201b45c3805f0d1a370c0f782b10556064c5ca8155171d0ca60348295075e0ca43378d3d0db2101c5be874d00d201ac5b881c103d201b45c3806f00be170c5cf85c719e62e4423780f70cb9101e0f48069172e0ea40358b7100da2e1c03785c319e611bc2be83f309a60f162ac8b9c8653158c0348295019201ac5b8811516fa07040af84cf06510ebe0348295155e3ef4014801b07ae13cc194c06900d60a545b881e90eca134c2ab8b9c86472da43094295864603c407980e903d2100c200832919b633645ef829519250ca62e3832301d207a4201806f1f762cbc5f586130052006c22884c68647032401d80750c8219940f48403019201ac1918329075e318c08a8559073a33da1d7c3230ac60ca661980c900d61d3432086650c8607a4201803b00da017c64d8c6319821c9c0e0811502be0f841f283290c610e760e784d302bd0ca611a8712864707a4200806d1976100c67486490d5e190436f8d9d01b601bc03480270b86171c6798cd908de15f415482d11b7616b41408f0f19a90a5610580cd00363a0c30941e9852a082c74581e8863f0e64340834e852b0e7403781e90ac631a474541e980de07a464c829504c2325a14ac0c900de01ac0f48c59022a01b46468c99026e0e747d98dcd054a190435086651d22327414a831f17a22f341aa8ee919210c7e064839d03d201bc64c8295032204dc7d9806d191a373432486af054a03cc066801b1bda02ca14ac06f00d6316408a81371f6601b46468dcd0c82190c331864f01e600ec0a084b9052a329c18f8c9f078e0f1404c8bd104b6321c78f808b0ea61114652431f80de00a400d83d7086a113404c8bd0852b01bc014801b090e10141ed84d083d303241ce803b00de01b403580f102ee101c0f48295063e030c06281c1038631746368c5f080a373463286410c86192c6ce86630de20c8c25c81410026046411d83290edd0c8e014801b18020f5a18fc39d019205dc078803b09450a560f4839d01e2032401d806f00d6098425f8c6083d3101c1ce80c902ee03c4066806f00da01ac00d81910332064c0f48cd118da2fbc64281c10166)) (q (ReplayFast.packedGroup 6 0x1d940f38a1b111e04f425e86f30df61c0436386750d6e13ec1ca839302f205ec18685290a5a14ac1b38365023e03cc6ea4a8d897610342f8872b0a3a2d7c0588c2881bb26a406e8a8a91232a344dc889115392a5e2928b5e90b70c243b28c0884d312ec1848a9519d609a45fd430988e6318a134c93d0a3a159405980e317e60c2466682cb03ce10342f88d690e6a1cfc3638395152e07ec61e8c3904d2216a54bcc0917fd0c2667881fb06122a5a678c59711d92fee6758ca4816700a404984331d56008c07f8f631eb602cc2ee835f06b607d45fd4ceb89761cac24b8c1508fe3aac0588b5e8a1314245af80b117220a744abc3b317a11cae21882e117e509a62b484a10e061c6c3958eb704d22fe2184c9570942024c206859b12c6249445385690be62f5c30681370e6a1c0c3958eb7061205f46ae81b506c6079c68349578b36255a671c2f11f9933865af85091e81335e09e8bd6991b0b847a04c63892e10c254acc63191a335c6564967952a167c4b34c8d98c606445af8c8c935f16744d74cdb8b3a29a2134c26919b53026049851d092e3024309856501c603845fe85dd073635741ac818f006209fa648c27f06b1318e631819119222d7c6664cdf81fe02ca631cc9318c532466488c6299bb04ec4264c098866008c28e8c091ea602ca66dc17d05de0d7a631c19118c62d7c652473b9e62130a2c0c3e90b011c660c583850a1a178431445818c1a1cec38c858099b30d8c6b94b699406167c48c44bb89762da4663ccc719b2167c5394cd98b36331e4a48c9d8b2e252a144cca105120e4263fcc9d0b2e31fa64eccdb11d52da65b484bb19aa2da425d8ccc993704f440d4b69998e326c28b84bb16d23144452859f11d532661108c6198c2342263fc59f11492da666c8cc7193612ec20f85970a2e31fc66d818916d214342f4835b058209fc0108027193a3d1464c81b499b7166c4514cd9897632b425d8ca4993b029c64e4cc7897632bc6638cd799263356549859f12c9025604a81a299a70ba42e44cc78976331c6664ccf892e1592666c5970b362572663c4bb196f324c657cca5195b24042cf89ae9957079c1ca4ca785d63862652c5970b3623fa651c22119430bc41854b698a322da264fc3bd1eb132760a681b8993712ec52fc93d1281256e17f836f06b525064ad859f0b3a25024adc95b0b42297a64cc13717ad24f62cc85970b3624f264bc055016932562cc85971495323663d8c6b027e2f5c6464c93827e2f5a648c13f19162f5e2e68bd68d6b0d9435a4c8d94ce2a4a63dcc7b11d5322e2cc859714c1321e08180b4990b04fc2e68c1c9907144c3094bf388e62fca63fc4b7031a143263ec5e31a9131be1c086030c51312e4c98599135d12ee6258c7f18de312c62f8c7d097532066b584c0897731bc6258c5f1902166454984bb11d5320653088d3097704fc25d4c7f98fe165c2ce8a4c98ff292c2cc8a72940316745004c7d8b2e31ec09f84bb14cf167453344bb8b9a183439a86b31ad612ea63dc59d11a931e62cc89fe98df312c6318c6b935e16744cb44bb8dea12f425d813f18d223ac1e688d498d3165c2cc88d298c716642cb899298bf1464628c1890ead312e28b850916d22d7e2848b5f08923caa3b3c7670c512d7e2848b5f0052024c24b85650c26317c2ee83591896314262fc1d303ae0d7262ec2ff06fe0d6262cc35903ba063a5afc0930a12107c28b8b5f0316316462e8c5e98c30bc46ef4c5f892e159430985dd06b2314406681fe98a336ac62882c90b91317628b841f0c260b942ee829b06b211141b885c117d9316628b841f0a12024c5fa8c0707060dd462880cd092e07fc2b24c519b563b5407246f7827e1bda625c47f1829307660e860c989335d43074c4581c20e2a621c05f0fb931061b28efa987f14847664c3d8b2e284261bc5d309fd224661b889081bb2a3444085f1027a2f5a014c02901b930a62508c28987304f437c4c37827a173437c4c338b2e2a4254bc597152d30be170829e985b17f41b2861a985700cc011814c9853183439a86f50e0612f475b813702fa06e206ec0dd0865309e24b8c14984b36ac2e44c2383b604ac0c74bd78c1a1cd435986f517ad307e6ef860e8d6b1ad46b14c17831e0d6a413c13f027a209a284cc170a1130767e28734983700dc1838c19896617aa60bc47f0926305617085c89823300473e4bd180ba0f6a284c2e10a122f441498c0897ff165c4614bf5870a301a5e8c50908662f44014829f088a02a422485650c263d145ff4bd185c22f42362c6c507292f462848bd11811127e24f8bf4981b165c5014c0b82761be2604c4971d552f461aa844508922f42603c6291803175c3094bff8bba0d6a5fec49317e711fc2e4450997e614225fdc2c11e9e3bba5eec49f17b90b8e171829e97e7145c0c48d1b0a1914262848bf297f315a42d2858697ef0b7414f4bf5827e2f725f9c5170eaf1d5c2864bdd8bea3602362cebb0d892f666178c390c2e30da284c5090a2e09dc0c684230126125c2b28bd9019a02a45ee4bd9831607fa284c5170c26175c284841f01263d4c5ec806b00de2fc627884f497df074c0724bed85ca17225f3c21d061d1e7e02f879e97c704fc5f0cc0d09851f4e02f87d29463165c5184bdf824a053a5eec03717ba043c116829e97bb116c02e82df85be) (ReplayFast.packedGroup 6 0x19a431984a71ab93c3e2138eae9e03144c29d850c9deb048c0b54dbd81e636f403c4eeb88be122a774c05d04613b9e23e842c9dbf2fcc2da858e9dbb168c5f64347868e39da76cc2e507453b5602e8d749d7f3ee46b44dad83a6023c0868dac9d7703ec2454eb38356063a6fbc0611bed36ee0c08dbb00ed387e084806903ca387a753c467075a0faa750c117037e060274fc12b17253a6e2398445017202d40118055041610ba722c1cf1c893a660818473088a02d4011842c9d2f16cc2c84e9381e601e226cc5e30bc2062475f8ede8953045425484d89d0716342174e6f827e358a731c2f11bfd397609f84c29c1f18141a48f809b7f3b1c13c863886130c247554ba988c22ea24b7c17112dd259e28c89668dbb079436e423781da08da29bc5130a6d369e0328f9493df018c6d349e983863a7a4f0c0631f95276e2be8f1d1b7e08fa4b7c1c11ab924f6202803f00ed0a360ba8ba9080634f43928015000a3a6a145c28b051a27a23dec96f0a36275442989ef0f7a383c6f689e10a3e22ec49e8c0a92df1ef47078ded13c2159429f89db13de17d44298ecd13aa30e4744896e9bdb144c6f64d4d80b635340a44e0f8b86383a726c04d01013866115829e9c1f379c2ae8e079d9a13d24dfc05b07ad1efe2a285648f7b156470381e70f7e1ef43148e7d06c6383c4df89ef127a3b4a707c1fd06f1381e2eb8e8a9bff04e46bb45b98b723b621bdc2bd1e150de61bd837901c937d60fe83a29bdb14ec2b242e3814a0b8a6efc08f01261442181c3010605376e2f085e30269374633d86691ebd37360fd8d8c9b7719e432144c18942130263ec6b318f936ce0dd81b7024a3bd26d1c05b029912c601b818718210f0625883c0999b18146664d99993a172262ac5b71b3217225bec5b70b2114de29b815096cb31545be8f9316c935d60498d749b3707941ad45cf860212bc2e74d99856e0af42c84d8586c634426c0c1db02d12e760228b9c9aff0be418b4d7d83b604ac0b34d75876600da6aec11502bd0ef61de842c92cb17a42f389649a77033c6ae4d1b8592170230ec5fd0c3934662698f1886870d0c19e4cf7807601da60cc12f0bd50c0e3028c1885fb0bec17e803686030c041814c9d81a2034c2e04c9999ee35b2181c303006d31ce0328c7298cf12942948d6c98cb149c25147e781621f9a303c6070bd5312609381290bd50cfe181833e89ff129427f4bff86e2397220ecd371d56107469d4b7380562ffa540cc6716e6100c632496783121442013c0270bda33e24b2c3c10609255621b8bcc92830ec41fc4901892a12747824573869a3632013c597004e17744a040278ae625942cb8c9d1dfe009c4b385f10b3e24044aa8c39106d009e0138c488ae7259468d8eff150232642cb8d190942167c2b989009a3334644d44c999502259477f8597133e252c64c89d49503180c1c08e71150135ce1b283909aab0f346aa4bff803a05345ff4d6b86ea39c26b2c8790919312628f8189189219d2628c98f07922602013c18918a2009c33a4c518a3e0624628835b06be355c29c853d1ddd35760698550830b0e140c2835a9aab0f2c5114d53870616ec3134d498a8618aa69cc51f1db6189224cc4990922039268dc51f0a76314268cc9e1193225524a2c59d1289344e0c4835a84d314a41344d0787a2133227ec4a104d31cd439987031a1a09a427e4d018696376a67fc229045e00da671c96519c533f62cd8a1499c725742cd8a92983f21e4244457392220bc46718573183d33ee364864c92cb167c2cb896499c717dc6714c9d8b3e327267ccd1914bd33de37e873299e73cbc2604cf18cba1c342974ceb85e204f418649678b2e259a4a0cd19128133861e58a5099ab0f2c25f4c49804200c46244be1827a2f82666c4b10bd52dde0be8b76989305346244cab949a128425e813d10e11e661af879906b528be2fc8a2e98fb04f41874c63878e35fc25f4c49836a06e407f80b696ef128468945498a922dda193c2f10bee0c9a3aec05f0eb930f6182835893db17c42fb85f313d930a60eb81b498230d6c1ae809106093026047809106b90c161828307006d2ffe047808d03712fee63e8b5e97eb0adc13f4b7186b22dc42f54b5f86ea18a254ec3b3085d2a5e2f88d76952b14a47d84a8d89060ff2545c2f10c363e7c3a54a8186b20d6c1d78185030e3d2a50dc2ff07020d6a4f4c6c3072924f62f985f713d1248e09c830e91e317c42fb89f0912331241874881988e00a242dc59d139d1cae2cf89228d6b04e40f586b48ceb0d7c1ad82c104fd18e62f383588a570bfc1be835884d335e40be8ee0805300a41348a7319d6167c4a54509859618e430544bb87160d62134c59704d10d862d182cb0b9109a625d8309005216642cd8a4b0a12252206ec2ff06c102ce1658caa8053037425d826900520c2428e80b284d309a425d872b128109a625d830901ba09a428e802901671594059851d182113ee2928d7c805312ec0148093152e33845fa8c111b5509a625d843117e60b8449e40dd84d212ec44880dd09f614ac66a452d827a12f2295c5f1195a30e4295885b128114ae18489410a3a15940f380b317e60b2c6b4873f0d8e0e5442e44fb92aa26a45408a8b044217c4440811f827a307206ec4bb152a09a444880dd094212ec184840d151a26dc47888171e92)))) (q (q (ReplayFast.packedGroup 6 0x2ee41dd824f17650eee070905502ea2eac1dd8bbf01e206f403081e117760ad40ed8bad010e1974386865f0e1e370c34c8dc103c62f1430b90591e32160c29884cf086114c67de83f288632f145d681bd01c213d431f853109f22f042198431076612b410443bb89ce38f41fe84f50776146c26650598afa37145df505781c21cb426784d307f62efa82ac46f08e211ac5df8bc51f262f02829c4d307e141460ba903fa07e2d62827c0f3176d36e66dc8baca09b09245dc504b9c7a2ef2824c0f51bed411e0f0816ea08b042c712504388be0eac20a504184962eda81fc24d17713e3e5db8261177109060e6806306423e3c6e18dd50d32004c1204f8f801a003c7c74d4181f60a8416282c117662ed480b8bb118763504168466b848219ac7af503d89be2f1281dd03503e540e615182d0983304b460c5037872e2de281ac1750507059c5d5426d85460a0c1364f33899e134c799503380620b1480e82429a57118c695503183ca188c2c68fe19fc21542817cbb9048a2ec212cc259176101a6034810701c940b62018fa98aae2f0a772c1c3054e1c4a709c2a505562edc7098bb49d2b0ed47724e2b83c605a2690c203054a118403380fb01a6121423f8bc51782022c6908baf038a1c4c3748e2b07fe05545de4e2b88c212240aa8f029a43022c2308067203e348436b8dc11b12370c11d81cf03960c745d58e9517590ce680f8067176e03ec01e80790c821b3c6ce833917660a94101901304762f1c18e848508fe2f145e08f151d4e073c0e584cf1756356c5d64339a03e2edc07d803d00f21904367845d20122f1c242847f178a2f040458ea7099e134c5d58fa91b020ce45d68bbb039238aa815c10506562d6480f803d204d3cce0b78baa9c3f11b470f8bc49a430eb42338ea707da34845e3857d04a22eca690c4cf20563ccc5d581d51a413cce2698d8b8ab22f12690c10502d236040b68f33003e2eb418e82bd05920b0c1638d21176e2eec5da8bb3178603ec1038d8aa057133c0708485178a134c5d581692053007c699502781ea01e2812cbb72047097c5dc502181f6123a80fc40307fe2d6471c8bbc85a30a0c168433386662ee280ec32f1771406e1fa8bbe989b02246265019838a155c5e25017a026403280ac0170191404e07d82b308062dba54ec4411539387e233846117822f0c0498e1ea02302240438bb506aa2eb2807c5830b5940365ac825984b22ee237fc4350dfe2eec0e481cd175a2eac0fc8e9e8dff11f405d80c30c46346c2c1858d09161bfc5da500b848a2ee2804cbb7055203ec2018b6f200f2ecc802c24f1771400e0f08e3ea003188c5e78d1a9ffb06f47fe8baf182604ac0b68bad03963ffe2718bc49ffb06fc6be8bac9ff709945dc4ff98afa0ea423783f28d5b0e3c0e186ac9fef15642784ff5814a06ea7f8c59d133121be7f888350b4221ba4a2c59f12893fce3b1893a9fe3167c2ce882c9fdf3fbc7f44fd185c23f427f7c59f11593fb627284db0bd53fae68489e6928716744a1487d904e21f27f4cfe91fd6227409e88929fd704e409d88fa9fd320bc40c813f105138ae1538df699bb03d47158cdc9fcb11c43894eeb80a6053a342c0570bda1a126f9c05b029d337621b8eea853b3f9414e4c7580ae37ca601c6d313c2005600a83ea97a70d7c0ee8358916709e414d4827904e33744594bcf8bce162c1af4a2f821239323edc59f12291eb62fd8a2e8f4b167c2ce89268eef16743ed44bd894204ec25e463d811a024431e440f8f5a1ddc3d287b7081e024c046808f17a6300c63a8199179d300e049808d011e2f4c6014fe7811a024414e4fe5803a00b417082309fc717947ef4e1b8072386c7b84fe18a26144206ec091011e0e0406e4fdf812602442ca4fdd832a07ba7edc4cf02d10a6617082989d7b02440478ebc8e531ca470bce1717413f663c18e8108ad3f5e14882bb06be07740724c11806e06346084fd5883e14e42854fd384f2082c14e810101693f4611582969b93372438f4fcf820a013a585c40316153f362f684f482bf04540e7815e9f9703d40798b2290e716744394fc785660a945934fc3854a08f27dec01704793eee12d8aae9f7311347564fb7839a35727dac0f512793ece21c8bcc96fb17645be4fb19102142a628c5ed0bde31444ce4e7d8b72379a2a6c54d1cf937ce2f68df29f5b167451148df9096088444448b191be04f44584fa982ce3e9601882429f4716745324f9f85d604427cdc5ed0bde29e409f89b49f2b029414f4f9389be0fd27c8c3750741086610c827e9c9300847244f8d81e637a2181c303006d0dee242837a96d7109c5b5454f8c02153c3144d9b83be366a1dec4af07793e2e179830c9f13018407982a30cb936a61c782a71b513e0e2f68fa89f03144c28f818e9eff09e41ae83590bce04c45c985949a870a1c0768d429efb0494094850c9ef30d2473b4f73892e3a125b7c46f16dd3dc607480789ecb11d41fd4f6386f218a206cc043050e036411b46ad83e21a3c3564f618072025a7adc11d02bd3d6623e85071ed13d5e34586791c693d3e23e8f689e9713dc0c74f4985621c4a7a2c03900ed2a762398a9c9e6305c45dc46cd8d9a19526c0c12b1b013cae026814c82d705b40b580cf1e3f007c0404f1b8022005c6c34f1988e216c216ec2dd052d3c4e7238266894f) (q (ReplayFast.packedGroup 6 0x2ecc032812b175a021c09680bf02261aac5df8bcf09d6360c5e24bcf89de2f1c235840d005600940b582b301ca039c25b8bb302562eb409780bf022638347f08bc48d5713bc5e384b7176615f470b44ef825604bc0968abf1c7613bc5e785ea89df37ec159816b025604b433f8bbb1c763a445e0802b004a03940738bad017e044c19d835f07160e346ac8bb705a61aac33c8ba1178a13bc20b4e918b1a0d7a71dcdfb056619fc68d8bba9c2f00ac012816b05660394073867f177612dc5d9812b175a02fc08984671c1a2f1470981bf175e3fec195901f0c5e2d62709c0871b260c748014e0d80ca021c6c1c1cb1b0537ee015802502d60acc07280e70cfe2eec25b8bb300ca04ac5d68087025e04b405f811300662afc30f86230bd62f140e58d2b178211a46c1c65d0cfa2e82695c5890a190ace1598eed17863fec5ac80f10e43158c5d742b38cfe2eec1598bb906623ff2159c45d096e2ecc032812b175a021c05f801f0cba197c6e1867d1b1237041598bc71b0611ec2398bbf178615f480a80d30e4234aa6c1c12b175a021c05f845d096e2ecc032865d0cfa0acc5e38dc31b82034c089801f17822e845e2848108ee2efc5e1857d1bf634ae0408b588567044c242847f05651436219842f0a2e14324f0c025005605ac0738eed01ca11e45e1467f82560d8c096835a89a304b4095803308e211942378bc517862efc2758d1c896f0ccc7d244b384a22d6420dc24b201102fe1508031017e106c12144319c8a05745e2855920a22eba20dc0bf209a2edc153843085672f14155cba117810a3e2018fbc817f0a84012802b006205ac5d982a505562edc5da80bf051e36ac13f428f97660aac5da82b117760d54019802b004a007c18280bf05662f1c018816b157e162c1478bc5082e12cc60d84ef0269105e3119031096e1542147cbb305562ed41598bc70b1a2f042c182b117760d545d680bf004a13445e180c70186044c27c8ba10cfe1b9c388841b082e14bc1d68f030183133c71e8bbe817f2ecc1598bc708fe2f042418bbf075a12145e2802505562ed41528bb705622eec06380c1017e044c019801f00560c141aa8bad09f22e8433d867f0dce106c2c1828f1762080c319803d204513461598bc702d611e470942498a4e05ac55f8323066237645d6816d022604b425984cf09ce13a45df85eb080609245e08e171d4d09266ec803302d60cc40b6832309a22edc4f08bc7056609245d949e188fe162478b44d185520a8c5e384d117691d560e88ffd06622eea3a9c6f120411d166f890208cd7071469545318566134c2be866a87770af46c141d993c20faa0decd890e8905ae29881bd07762f0c0b58bbf01c210146918bbc837b0eec5e181bd08be2f042318bc502d63e4c5df41bd8ea62d641dd8bc31dda07643aa9005176606f4067804f17623eac812475587762f0c776816b177e40145d980e10116021c05f8bc1175a0ee40ed81dd17562eec71d82408ea73f945d783bb17863bb48028bb30eaa021c001800d175a076c0ee8bab177605d43a98e908eab3f945d783bb17863bb40ec9005176606f43aa8e0d178a0ac45dd904f00fa4176325905b8de22e5282bc6f109113f961dd8bc31dda07648028bb3037a3fec0e981d716b22eb45dd808705623832776c0f51f7907660ec853196b205ac5df80e1019e0fdc11cc023010107660b58bbf037a038411c83f70f060ec45e08bbd0116076211cd00517660ac411c8bbb209e415c29841d9807e37da0b5c3bb178607645d581d5175e03e40ed8bad010e06f48028bb300ca07845dd82b103c62f140b58b59080634aa0b5d005176601941dd8bc303b22eac0ea8baf01f211840ed8bad010e06f40f08bbb0562370c34c8dc1019e3f94040831d00a205ac5de84cf0e5b0ffc72a41d987762f0c2309005176601940de81d9175e03e439684d3178a07940ef8bbb175a3bb41588321010e370c4f7869902ea2d647f2d0051766033c0278fe4a0b30994798472d87762f0c0ec8baf08c203e41468fbc83b30eec5e18461200a2ecc7fd81d303b2075c5ac8bad178a2eec07a84d30e59408e8118b589fcb1b6c5d843bb9f7a40145d98065037a0eec5dd81d703c207740f2904f175e2eac5d68eed178a03c40438fe5177e367c82c8d3d0e4a2ee426782610c762edc5de82a5007e368282cc3bb177607945e2904f03ba075c5d780f11fca2efc6cf8bad010e40145d98065037a191c6f48bb120b219726cfc47108d22f1c6cf8bc0a0b340145d982a520b13f961dd8bbb03ba2eb404381d7175e03c40f28bc503c22eac776904f200a2ecc0de846d09a60e746398d3d176e191c6f4905e87770eec7c74d9f87723dba1ddc3bb175607545d780f103b62eb404381e3178a40145d982b100ca06f42e18731178e3f9435443bb9b3e0eec73cc5c3178d367e8028bb306420ac482e8d9f175e03c43fd8e7920b5417e12b8bb0a0bb19b46c4900517660c840de8fc90db603cc82dcbb120b3095c5db50579b2201f2827c1d703c22ebc0ba8baa8eab40145d981bd03c607940ec8bab17761d545d7501d81e63ef67fd8b589e3334145da4db985520b4a6cfc1d503a62eac6cf8bac8a63075c0f081dd175e36e45d54431a03a2eea1ddd05507762ebc0ea81d303b2075c5d58bad178a2eec8028bb91766098482790568777) (ReplayFast.packedGroup 6 0x2f0403b847d0a0e10b4325843520ad0e5e4f7831d0485096612f825886db0094015816b01ce3bb4072847717850aae162824284bf401c1b68baf05562edc2758bbf08662f1c2be81c9175602fc5dc839701e2097a1cbc1cf09a603221b6c433178e0aac5db8069175a13ac5df81c91756044c0c3839705762eec190836d0d7a39121cbc2ab176e042c2758bbf08662f1c2be81c9175605ac23c8ba306422eec5dc839703fd11e62758bbf08662f1c2be81c91756073c26980bf019110ce1558bb703922eac0e784eb177e134c0348bad017e044c0b582bd13c20e646ea843306422ebc5dd839b0216061c0ff439980d22eb4019839888670aac5db82bd13c207245d581cf09d62efc26980bf02261b4c0ba8f3104bf097c5ac42ab85563ef220bc57d01910da635e8368855740740e48bab039e13ac5df84d300d22eb405f8033019215f45e382ab073302240458bb5178211fc2c6818d08650aae0e48bab017e073c5dc84eb177e134c0348bad0262044c3698dd502ea0c741908baf17760e641a7825b0631032675a8f1b07e501a615580c9178e40145d981c91756071c04384eb177e02fc0898025005605ac15e89e1082e0394034810b021e2d645d78bc302ea11845dc8d1913de2f1418e8321206e2eea20bc0c9178e07245d581c7010e13ac5df8063017e117423f848508f219845e08bc517861b6420b42ab81922f1c0e48bab038e021c2758bbf00c602fc5db901d179e198436c82ab08fe121423c8bc1178a2f0c20bc3ad09a60a3c1f542ab82fa00cc00f802500562e842758bbf03922eac55f816b02fa376c0648bc7176e19fc394900517660c845dd8417178a134c015802501ca40740e380bf010e018c5e786610e22196433c811300660aac30a853509ee13e45e0858d08650aae64e858d0555105e015802501ca00cc00f80311eda40041828c1b082e0d7a5e7c1c9175640145d9872906422eec5db867f01922f1c0be84eb177e00cc00f8025005605ac22e846d08ce03945e28bc11eda16345d0c30506bd1ca65db867f200a2ecc2758bbf03922eac012802b02d61ca45dd8ba108ba118470f80e506562d643918bae97432edc3948bbb203a03245e381c91756071c04384eb177e02fc0898025005637542698bc51cb2155c2ac8ffb02211ca633f901d200a2ecc5d084eb177e07245d58025005605ac22e846101ca2f0c084832b16b21fec5d7467fa03a03245e39005176607245d584eb177e0b245dd8321174214c6236846104b33ea45e240c9a00a2ecc0e48bab038e13ac5df80bf0afa11bc0648259176e40745e783210cfe2eea12cc0c909d62efc8028bb303922eac15b82bb176a2eec10383210a622f3c5e282539dda3ea2064c4eb177e40145d9857d03922eac0898025005605ac06480e71dda03945e1847708e62f143948bc0819313ac5df846f200a2ecc2be81c91756071c0438063017e197c3308d890db22f3c1298bb704b203245ac8017000e0fcc0ad8da084a707245d5900517662ee42758bbf08de071c05f808700c6197c6c4857d04a63dd45d84bcf89d62efc23781c91756071c05f8087200a2ecc2be8d92974713ac5df81c91756044c012802b02d6039c77680e5178611dc2398bc517462f025e4c6231a752e862758bbf03922eac04381c7022602fc6ea84d3178a018c4f4874d8ab22eba33fc2bb05822edc5da901d1899195e0e48bab004a00ac0b5865689d700cc27583f680f734f4323807a8caf396c0878bbb1c220c845d945b186aa2ed2275c4eb063a07245d580bf0226007c01880e301a61174240847b08ea090c5e28bc117862ecc0e7808b1dda0c845dd8bb90b621b4c040874d16b205d45d745b1806616c2275c1c9175602fc089803309d61174240847b08ea2f145e08bc3039e022c7768dd50b63133c1fc44ef89de01e2286ce9309df001c11d44d1a09a2eca1fec48108f62f1427c8bc085670c8411d41c9856607245e382c3059204ac32b41c9856607245db812b05760adc32b41c9839213445df41c987fa2ecc7fd8b5900c204ac5d682b3058a2eec15f8bb5203a07240688087017e044c0b5846f0cbe2f24357819109de0e341c781ff175d13be80e8db887fb40741fe8bc508e213ba12cd01d0afa3eac12c44ef839201940958bad010e02fc6e18dc10cbe36240b584d1177e15f40648d93002e0c741f984cf02d9134615980e302d612de2738e5087fb134480e81c902562eb404380bf0566038c019816b07fa2efc2be8d93063a38fa0e4c2b301c603440958bad017e00cc012802b0176072c0e48bc5177639647fd82c5178e2d645d983fd177e40b45b743fd89da0ff2159c2b3096e2efc275c03307ed12de2758bc109de2f1c015802502d60acc07280e70cfe2eec25b8bb300ca04ac5d68087025e02fc08980330afa11bc5e78baf037e197432f8e131d6a361c33e870f178a143400b858307e616c4294818289d713bc5e3802b004a05ac15980e501ce19fc5dd84b7176601940958bad010e02fc089846b09d62efc2be8bcf175e06fc32e8e130cfa2e845e24bcf81ce3fec19586aba03e2dbc5ac44eb856600cc1fe86ab0c2a13bc5e3846b005600940b582b301ca039c25b8bb300ca04ac5d68087025a02fc26784eb178a072c27c865d0e1a14d2355c4ef178e11ac015802502d60acc07280e7096e))) (q (q (ReplayFast.packedGroup 6 0x2f0c05e901d0c5e073c8168bc482af0c74012816b02ae0a0a0acc06b00d22f0c7fd8b591f1e40748028bb3054a02f42e18bc70c5e10045de823f0d3e1b040d4815913b62f048078a9c82b300940b584cf02b2094a0d4d005176601a45e180bd1ff62d647c782a5047e3674320869f0db201ac80e802502d601d4004901907e62ebc26781691756073c6c5406b804a05ac003c0071fb601aa05ec57d1cf101ae05e846d00d62f1205ec06917863e3c8028bb3054a407420b8e7880d73fec5ac902d00d22f0c7c7900517660a947fd8b59203a2dbc73c400797563e3c8028bb3054a3fec5ac901d00c201ac5e3857d08de105c0d08d871b261c4c003815b07cd01ae03485c3178501a61ef8f8f200a2ecc1528ffb16b240740b5901300d2100c2308bc7017a2ed404882c301ca01ac5d581a90ea2093603087131b8637dc32d86410d32001c03e815b047502f68028bb31ff62d647c79013178e0f7c0348025049a2eec164825903522eac739808f175a072c05e41a9804a05ac55f81c7039e07045d68bc5175e184c0d48503031d09668028bb3040e02242308ffb16b2100c7c782a5203a0184012816b0e26370c32d86410d32133c03e823b02b6094a126d0051766081c04484611ff62d642018f8f054a4074030802502d609346e1865b0d32133c11d832104a705a45d5424d88c23fec5ac84031f1e40145d982a5004a05ac0e68bab049a08ec34f8d9d0c823a4c0048169099e3a1a126c1cd17560c747fe424197721d540e78baa837b00fc0de41c98806409a0dec40519b9058e81a8bae81af0aa46e140bd9bca2f12034cbbf176601a45d880d7178e404c7de4069854a019c776845d004a05ac80b8bc708fe12145e08bc501160eb414780690cbe1c4c6e18d890c8237041f58f33063a13bc8064069804a05ac0e78bab1ff601a45ac8ea70dae1b646c4864b017a13ba06bc2a5059611fc5e08485178a0a3c0458eed08ba038c0b58d2116b200f419c8df7018f07145d740bd863a059a036c3b11edd01a6012816b1fb500be08783ba803b2ebc5ac8175017a0314063801d00da058c5d98bb7177200bc5dd9037063a1a72017c0bd018a01b4016cfc91765007600e816b00d20af4710401d804a00b400e802f01262f0423380d7177d058e0ba80bd018a00940b5806d17661c8c3fd805f063a2eec03e8b790c8e0e3405fc68f207501a65d78b59176e01a40b58eb880d30b1c1648bb30ff62eea012c4eb177e14c40348bad03922eac05f8113004a00ac0b5825f178a094c0b181bd178e0e6424280e504822f0c1958e2902122ebc5db8b5902ea0f12120c16304be2f140de8bc707320db412984eb177e07245d580bf022609045d781c1051a1b4c82c8b588483058c0de8bc70732097c5e2836d04a609345d984eb177e07245d58063017e00940158ffb06f6407c5ac8bb70cb6090436b86d91b12192c286815700f909062758bbf203e00ac01281bd178e097c5e28ffb16b207245d580bf00c6094c0b1836d0732196c0b5848501ca01a45d680331d4e0fac5e080170a0e1bfc21641bd82c6097c5e2802500d22eb40de8bb71c522f0c2758bbf049a2ecc2be836d04a607245d580bf019207045d78ffb0d5506f62758bbf049a2ecc2be825f178a058c1b6825303922eac05f8025005603240e08baf1ff63a8c5ac90131785058e129824d176613ac5df81c9175602fc12c816305722f1c2be824117760aec1608bb7176a350461d8bc30d3e1b6478e8ff91782347c5de416381c6094c1268bb304be2f142758bbf03922eac08980bb1dda40745e18bb70cae0af415b8163178e2ed4336857d03790ae6129824d176607245d580bf02260b241618bbb176a07341908e1c84b3094c1268bb304be2f140348bad03922eac05f81130a0e2f04045825905722f1c1648bbb039a380a15cc25900d22eb412f8bc50a0e2f0427b8253049a2ecc2758bbf03922eac05f857d04823c845dd858505822ed212cc0e304a6097c5e281c91756044c05d8eed203a2f0c5db8657057a0adc0b18bc7176a199c370841a84a7097c5e2825303922eac12f8bc508ee0ae41cc8259178d0ae60e48bab0572056c15f8bbb09d62efc03180bf1b861914162824d176601a45d680bf189a16c2162c3e900fa3ef215cc2bf177607245d5825f178a02fc089802500560ae45e383990aae156472c89ef175e1714798826502210afe2758bbf03922eac1268bb300c602fc19082b9178e0e646e186450d320afc1f486db09de40345d842bf817e09346c98bb2857309345d984eb177e02fc2be8d9304b313ac5df824d176615f40d0424d84be2f1412c82bf176a0b1c5e38089017e0ae45db901d03922eac03182c51776073433086e708361c4c344865f0d7e370c33480e3022605ac1cb8baf071e0dac36987251e6209345ac436b839a133c2a8861503e6056c1b5441b80d22eb42758bbf09ee141c3978bc0872f097c6c5425984be2f140e48bab017e044c018836d072e09645e3839904860c746ea81cd20662eea12cc25904a22d64275841b177d0e5e12c84eb177e0e5c2598bc6872f07245d5839702b2056c12f8bc506da13ac5df8063017e044c1cc865d1a7a10c21cbd03f03922eac12c825f178a0db405f8113006210cc1cb847783821d32219c4eb177e100c12f8bc500d22eb4019808b0006) (ReplayFast.packedGroup 6 0x960068013176640440048bab000e039c7fd8b5900c23684002803d13de2ec418e806a80273fec5ac80251762080c00380e7001a00b43208d9d047601bc3508013176e09b45da823d00122eac80883551b4e071c5d6406f804a2ec4101802d0c82367411d800d000e039c7fd8b5900c2055c8088712805b00945d88ffb16b200f40048bab000e039c069807502ea2ebc1958253039201bc5de402584b62ee200bc00700122eac0e08baf0656073c5e280e71ff62d6449e807d177a407c3b58bbe80270034808800f80122eac003810b175e07040878bc301ce034c7fd8b5900c21c4c6d08641000a00fc03e86d3177a100c060400d80122eac00380e71ff62d645dd81cd001a2edc0858baf02ea00b4820800d800e039c7fd8b5900c200245d58bbb039a00346e186990cd21c4c320801701a6003c5de802517660c847e4850d0566031c0398013039203047aa40bd899e38f2012c0171ff62d64012803d176201ae106800701a2090a012c01700122eac5dd81cd1ff62d64030800701ce00343898641001e2ef4012816b1b4240d45d78bb9048a02f45d8400f9ff62d6401f806a801b005c5dd80091756001c06680250112022c001800f176a2f040068bb1041e3b545de806b0c823674159900b176501ae00380e71ff62d64012816b04a601d41958162801b022c5e0800d002e00245d58bbb000e01ac5d780bf17660c8436d869b1b3a34f43208f552056133c80d40bf802e022478c406b9ff62d640048bab039a001c073802502d605d41c78de9017e191a00bc00917562eec0e6800701ce03347fd8b59004a0c7400b8bb300d60224045800d176a2f0410a80c9177a3b545d8815d06562ebc0ba815882bb00940448bb5042a022c5e08007019a3b545d8800d063a00245d580d31ff6121c8268111017a19043328f55099e38f45df8e451b1502f600380d3017905660ae8d911bd10326035800d00060c740048bab039a001c0738ffb16b203245db810f02162f0c5d7840502ea174403b40c980d6003418e8009175607340038ffb16b203241958baf02ea0da40ae40c99ff62d6420287451ff6094c5ac406b863a00245d581cd000e039c7fd8b5900c21c4c32080c700d6094c5de40c7800e039c7fd8b5900c22f0c195810f175e27a45db406b80122eac0e68ffb16b2018400380e70e26190406980cd0196009455f8487209a04445dc832d066a01ac5d880bda05601be6918bbe80d7083474a401780122eac5dd81cd000e039c7fd8b591f920c740048bab1776073400380e701a63fec5ac8175175e0cac0858bb7002e01ac5de8e3d177e100c1268003001e363c749406b807e094c2028df70c82003c6ce823a802f00241198772801300242688219040e005c36780070012043c5e18219099e3fec5ac8403173e17145e340178012134432080070012042c5d7810f178608642678ffb16b2139c2718bbf178a11840e2806f05622ee41248bba801308641038bb7018e2ecc1528219099e002432086cf1b3a01ac06480bd047a005c1f740c98432133c00486410d9e01ac5db80c717660a947fd80071b3a00945e1811108c20fac00b823b063a304a035c0090c822edc0638bb3054a08642678ffb16b2100c5e180bd09c601ac5e24009804a05ac0b38bb7018e2ecc10c84cf063a3ffc1528ffb16b2001c236806f038a2ebc195901f039214340048e870d3d01be00380e71ff62d6403080c9017a2f0c201806e818f00940b5833302cd01be32d8003039101ae23686cf000e039c7fd8b5900c20fc41f9840300220cac0638712800f001c5df815900d612041208bc480d7001c5df8f8f200a2ecc0ac806b175607345dd816b00de3bbc5da82a5203a06a432486af05a22ee412d8bb0843300940b58168835308640d48bc3000e2efc7fd8b5904a6412a10cc159000e2efc10c8bab039e40f210cc007040f139c5df415983522f0c0ac8007177e01bc7c7900517660a947fd8b59203a00940b58207176a08645de803f080a094c6fb86410116003c6ce8bc1047611ec18e8eef047e2eea10cc159000e2efc7c7900517660a947fd8b59203a01841d882191b86001c5df808b178211ec6914219800e2efc1fb8699000e2efc1fc8ffb16b201847c7901d02b240145d982a5000e2efc23d8bc10116196433c8481178a3c5435482d3071a038c1038bb502d6133c12c8bbb043218541c5831d06aa08ec5d6801307fa060a10ccf8f200a2ecc152901d1ff62d640308159000e2efc23d8bc1011619843608483178e36dc14080e3040e2ed455f85af0b06136c272821884b33e3c8028bb3054a40747fd8b5900c205640038bbf08f62f0404586610e2212045e28483178e185c299420783522f0c0ac8007177e3e3c8028bb3054a3fec5ac901d00c202241038f231b861a9c3228253177a0ec43c18f6f178209c45e34253807e101481341a9800e2efc7b281a9157e094c5e281c50ac22eba129c4ed0ab63f020d4cf8f200a2ecc152901d03522f040458ffb16b201840ac8007177e34947b28bbd007e139c6d08bab02ea1c8211fc321050506a6003816f8f062efa0acc007177e05646cf8bc482b341545e38007177e031626f8f0680d7001c5df802502d63dda034c4e702dd001e012816b00d203140034069804a05ac0ac831d050601ac7fd8b591f1e40145d982a500d2)) (q (ReplayFast.packedGroup 6 0x6da396ce6b0e5a3a5a3dac59714411e7e2cb8a448eef177c0b547738b3228ea1e8cde7143900b61e883d300591db602f8f0f031a1c142138355056e164c72c849b01462e0231cc2790c7201aa3aeca291aaa28f22c4c5130a7617942ef850b0b121cba016c05f07b23c3c0c6802c8eab0c1c17c81468ea3017c719474d8c8a1b8a397c53b0c491cb62b68ee68e570294459420796be175c5fd818d0316081a0a8c4f50c0205446be8f468373017c05883dd05ae0b9c292880703721afc24987e7084211f434088808e53048c0b44725983205a2391c40119951c8628a880e8e2f047438b471f88c20faa38cc4f708591c5e27b81808dff096c340405f8dfe17bc02f8d150eee1f4237fcc4700be1f743cf875d19ae1f4a05dc0bb00ed1b9e77187f8826712ac09945eb86ae17aa0b1c5a302c51b6e1c0816a8daf10e438f46cd9d0a1a5235fc08f17dd097e12f899d078e264a356c6ad09190766601801103b11af623783f08d63117c21c84890d5b21e404d4303999a0c0a355c6270aa11a865b086d08d3f1194247469d80d611fc763469b893a172233fc67f037e071c629467f98e2313a336c47f1d05197e23b8ea91d19196e048876c8caf021c6f7462f86ea0d622e8cd091a1e30b22e5cfe31bbd01d601d80f102ee01d22d8c0890546370a2d7c47b1c2a3a9a0d6c457035a114a2c2c58514c216844ae45858b3e250a2c0c6030a7618a22a6c59d14b5152e797876289e30fdc278453583460a9c298c2371b623692286c5991325140e1c984ef904635a2276c82710fa238409c89a2845b165c0144227844e08b401b40c1818221d409f884489d71bd43b144e589ca22c409d81391341139643d8825027e212a26dc597144d0ac646b8c9314a10ab615882ad1965135e096904689a3129429484d6872f06fc1cb44bf88da414a259c0891f11120e0818e9a8903119475d447b88ce3e9a23cc437208511de230872c88bb148468344338a263f52218c0e91e89106e01c8f70882f064c750440b8a2a1eea11ec1a504790ff6300854c87df040c7dc43e98a3e3b6a1f3c5f50b01036e2f980da879f152c38c43c581fe3ab21ddc0ff08150e6602c8d66872f03ac7ee437b838e3d6a1bbc2851ec10db603181cd0cbd0dae02b83b3088e0f621b4cf9d19dd0d0e1d883d8866b14541a1432b86ea3b62138c3e904e100a663589b7066a26dc014832b136625f46bd873f0d8e0cbc0f3839306c618a42eb8d148667220469b4029866600a44dc433386661edc3da832b06d2265c4c489b30be6146c289899f18c626a2199c7b70f6a0ccc19587b50f6e159424a849d06f2170c315433383fa0cca1b4c51d065e3d4c199c1f71cfa381a014c32b0c2a35a439a86830dea0ccc45789af132e00a419789a503ce13cc424899f02761d8c0ce89a902fa14da199c32b03f60cca19cc13b17b90cd619c832b110226e41958d690e6a1bd419a89970a3a125c2298d170786142c25f89a8866b0cd46a784bf134a3a3c4d4402993720cac28e8497187e267c014845307863afa1a1c8810f750ce6623899e866b0f1c4c4433398d60cbe28e8cce8657155c19585c905c232b2195c9b70a4e168c19584a313710cae29d853f135226944d984a5136e149c1958c9913110cb6054841c851f03dc147432b9ad226e429f8d0b13490c7e1ea83db00ae34da169c08500c203a47df42d18686059a163c5970e5509b6265826c858b016c602421b84fa086a15fcc8918b605d45c342ab8556099a15ec46109150ae602283cf0d9a0262012c0250bca3c3a15bce330b290a662718d80851f1ab4398401b890a0b240f2851f036e023c00d81bb024a0a641478efd0bde17b46ac8eb91e56044214cc62306c6149c02f8c430e8e1f7a00dc1e50c46147c0db848516f206240c381bb0aa20a6400d84f31c1e0532146c46105190ace0e081ee85330b240f2851f036e0a3c0dd8187011e3bf475c85ef0bda3cac7cf428f8c46079416484851cb23bbc04787a91cbd0a0e2f98dd284e317fc37e87170b9509b602d8c2b07b500860108031029109a60688e6884bf261c4bf83cd130109662348ef6849b07242308f98849306dc02981b4848b01841528da08487388c68d8358848304940c7423f80a6321a11ec12503a6063a11dc053016908ce3008626843316842ce8952842b15bc012420d808a03ac0ca8ef30301082613c8298840f3e0430941a98b3a165c52c416f845a30ba0b5c5b30c4d058e65086b1185905762db8e5282b30f4c104415783d63b42064c5f30be2032454440d784563de2066c3771ce103262f985f713be17d453e853f18dd031e0198023028d030606088d90272266a060c13b027a22aa05fc09308fa3c22039c5171d1101be252826880d709e42ca402d806e15bc13e8025884e165200ec46303a21c4a00bc2c91e19004e0928eb2801f03dc06b400d81f239d2004c0571ae9001e8038bb9000e0a941308bb6800f001c0068531177e0024009832a801300347fd8017000e04440048bc10a6205ba004c00917563fec2358469001d005e0068007021e2f0c2988bbf0027118c00b400f978e00745e2400d80262ecc006800917563fec5ac800f02ea2ee45d7832f048a0c7a00bcac71789003e01280170c821a840048bab038e2eb40068013176640440078bb706aa2ed4817820504d9) (ReplayFast.packedGroup 6 0x153c5cf88409423009c68487350dea39c42898351063204dc3b184c3078e295a286c5971a121cd437a86b3016612e41a78a11029622b46b1876315aa14346b089a69423165c05982e109721a7c10e8c6112ae14324ffc0b30bee165c30487350dea2f0452c88c310b204ec26184bd142227dc1e3807313fd296611582e114b12f062fb86090e6a1acc42c8ceb12f51a7e1a7869e8167311c6638c4701662f045e18597045617dc43b88db03d61a0409b80949787311c6064bc19dfe02ce0598c47198d02ce2fb86090e7e1b1c39a86b3188e30342cb899d1942358c10e8137115a02cc64a469f85c21a7a454ca7319d6221a411c96d19ae214226dc82309b622a25dfc02714551a7e14b829f1a0a3c4a29ec5130a790cb629d832c8bf703ec34f44d18bf613421bbc0e906ed2ed62318bb4877f17941df41f181f207c2146c0f1051928fe24b8d2e89af009c51f44a7866e135a22ec4ad08b9048609084a6977b0a946a1424581e6091246bc08d11ad0936201824c977700f46f04bb98bee398a5dbc0f71dc900360e2800c976b071429943bf877e34aa463cc09118d07c60e281f09163302445842df81520b7a4e7c8d5139e07ac79f44bb97a612ea5d9c3cb079221b25d8c83502ae228a5d7c3850706209a2d2c5a50ba1025630686c50e6a0b2c3418095053d2eb6445885106ca21625d5c2a51b792e8e0c3822682df02840b74ba183162e8428785e91b352e860c585108a9f153c2dc8232973f0e142a74b7394e6324c4754b6f98fe32dc663465b8c46196a2fac5f30be914f60fb853c92232dbc486859712212dbe2cd859f13c9276602c803680430bec01045f58bea17dc4ec4a45948a0a5a5b0c13f0e752d6e43c83a296b3040c64b4abf97a60a5c14d85dd1dfa325a54ec77714bd2a26684873f0d8e17442388c411ae607146e54a7d8bee0bc479c4a5b9ac618740b88c4094b30f7463c41bb824638aa02ac05500b206ea1c3c3870b763d9a29ec53d0ac92956092835a948b325c14d45718ae231221c4c6030712151431447dd8fba287a4fac95f0b42298a4f7c8d30b42228a4f4c9490b42292a4f0c5a31ecd277e170820a93b7168452a424986de340205bc249016e06da4ddc5e50a1526e602684cc85630ac44cc49b780a60a7a4d7c37d06fe03920a1c14502850b1e16389ae93670a9c6de817a8287050c01b49af99fa247a4d4c12306810d8661683611ae5255e24b83dd0fce255c5c849a585f235141a6822f1a9635fc4d0c1250291267e2d18d84932f149c197498983f60e8a1a2cc2306890bb61768d5e92fb30fc7d64027988e009a196c54306590cd62c4853b0669056609a8159006d07fe06980e103fd25a64b4897392e610e421b8be492e7339c21e8be892d32fac67a843b19d125961518cb28167201c05983dc92bb38e47238e9c92870774614465b8a8a13646fa85b889b7208c64d402180420c6226cc2ed09b1009e0138d6b09e913663da85b91a91081e29d8206804f009c51284d90b3e136c494405f80be196a35fc05f0d7d0c0e02f83028733017c1cc422780be089a49ec05f194d0ade02f82b6817f017c05f493380be3d320aec05f02b924be02f8dae8013017c004490180be3a52470c05f1da900be02f802e802f017c00b48d780be3f5a463c05f18210b6e02f82da917b017c7b148b180be30f21bcc05f06f122be02f8dac8b73017c2dc44b180be12c243ec05f12c9173e02f85ce90f3017c5ff487580be34e217ec05f05f9126602f849890c3017c480430180be0c02424c05f19fd0c1602f8304908b017c785484180be3bba413c05f1e091f7e02f8daa8fb7017c75847d380be3b3a1f4c05f07d11f0e02f8e588f6b017c6ac40e580be039201bc05f006d15267d68a3c8a7f335c43243d18b6609e42a443339446218466b897e804f0f444fb8027117a13643bb8973027e0ccc4fa8d6f0df61adc6b189bb0c0631bc73f853b065a1f6a199c05f0eee125c30083fd0a7e39c46f38d53065e0e142d98eb106651dde2f78d14804f1f0c01384d884af095c2e445498e5a189226cc7770f4a16cc2c482791d8e1cb42ef862487a3136442283d110d22104649881a87a3136442287b50a920f442cf87df12650f4626c83d08a93335c454833903d6260c29f8e7118de0d8c77d896889b31ed428f884516e6009c41387b50a923eb2013c05f09b234543e985dd0bae176401381851aa639fc0b58e9701ca0d546ab44d980be147c29d84d9079e34e22a4ccd70b3a25fc2a487d3093521162f78d150f6a3bfc1e888278b3a21821e8c7b50b3a1ddc51188c70b660ce41e847b5947a209c4658865067207ac516853f1ce231bc1b187b4904f28f44328eff19ae261a411c13f02762102407c3cd10c115262a484f48ee71ddc3b947dd8b4224ba3dacefb13891dde2ce87b48ee71dcc50f45898b6614ec39785891c5e178474b83551e010cb602f8f35092e15146d585c90b660cb42dc449b8b3e23da249c59f1265110e02f8f2705ca16cc40785c90c26126c249844306f21ddc2c744db8fba136a407c05f1e5216cc2eb85d905c205ac3128e971dbe17240f282c11bf11fee2f785b305c217245ad8e188fbf1f742cb8029119a324c52247dd892e16cc60a47d3892e02c43f382e117e63c9475547d186c63b023ddc05f1cfe3ae461247b78202))))) (q (q (q (ReplayFast.packedGroup 6 0x38ac19e4555827e33cc73742fb83ee0bea286c1fd02b9132607786ac895b115c2b284210a8a0392227cdc91ccd102e7e9805704110d161a2835a87a316742cf890686430c844a743498c42188c3dd414584f205141e843418b7e16f407242d781a20b5c1608a450536113c2e443218b3e276a18cc4991a6d00863bb802081af16cc794849902dd008606b802105f21fcc2c24303898e1d7211fc59914c908be23f8624828b177c74b40218dfe08bc010825b04c23a240d8829e804308bc37f814504c2096c1a480210bde0c0c300823f136e1432181c4f50dfe08fe2648e88845f051454e422b83ae18a20a2c26104b6051414f822f045606c4744422f84c2096c0a2829f06920084115823f1e4908ae130825b0692008418c85e31d1216cc2e485550c49051606b8584823f16442c9856d0859035e08f81450556035c04a87fb0041047e155814501ae0254115811f05f21a043fc81ab0411047e0a282ab01ae0254010822b045e16cc170811f0b910b567e98053041108be0a2822b0d0108a601e81c8828b1ddc52f8c47028a0c8416a840b09ea08bc11482f70bde181418183410ada059475e88488817091c16a43fd82ba16421e0c94513e90ade01b842b056d0e862cf889a86430aac2f78021012a16cc16a816104ad0b561098145988e0aac1a481450129067624b8fa0828b17bc0108d150b66162412d8de70d0204dc2fa8606828720cc3b1882e81ab07ac0ce407f81aa01fa071c59f112d008677f802104561a04170829f00a60b543bb80b5193a1a6a06acc8b14cd01fe6458a92804317bc77e82ab0f7a01fc17c824301c603843be847f090a15cc018840b004101fe03f83210f7a096c15582f90b6e12ec2c5858d04fa3af42f786811e8612b40a2814301aa132c7f683c08433086452b43218bde1ddc641807f05560be43de85b7097634142da85a30f32096c13285c30d0204dc2b8858513da0c84305880f0e690c8630587350dea0f5437c8d1109e217441fe83a10ec60c844ee480f8dea203a411c9450b3a167c3ee8d73120d203e2e8859d0b3e3fca3eec59d0b3e245a3dec07f04c217bc0b085c88c0f182c39a86f50c0e17423d2c35f17a6090237cca850df229da16ac2f9055608ac13c820b05aa12ea3cccd7d0f321e3e0f0835a8ae73b0c25d440b881615ca2b8c3f707f613cc2b84551890a15423bec0e30d3e3242349c6931b491c8e431880f10c901fe77f807e8a23062428c84b50856144234fc0e3188918f62cb8a988c0f1d8c6b7821914a517464f4859d0b3e24da278c7a50fb9131e26384f114e9153e3be878e89e30f1c1e58a60898f0f241e58a4e862f2224094c59f107103563a8860680ff035418b807f188e09742a740d585f235fc2638213045e1fcc15585ef188e05242b8831509ea04a409285371a961e6407080d509e20fdc2ef8d150c2610b42ae858f0b4625a41b489c10c7a27cc2e88a2289e31e640708d9b09e118f64a284d68ae7063c3cc44c79afa38041ad44af90e62222181cfdf06050d3621285948637165c4444317809e0204026831a85570d342b984af1dfe0d3426382ab068e181417b84f3062e091c1a042ab869a0ba41d281f703fa3af42f784c7055608ac2b084f3134a057466945bb899635322d2c03307b512be7e784ae8b3730fc1ec44ad8bd212b40a183188aff15fc5c343a195020e845ae8b748b0341246fb80e917d515fe65e8403198112be6e7831a862b016c1ed42fb83fa16e2155c31505f60aaa1fec3fd095d15c601980230291153e72b831a895f2e345c483ff17150ff61fe8405080633221fec72319a1001e01d8039000d0f7607881f2874310142008c6c85570aac1d0436986d20f747788b9a8407080c5de8fc287bb33941ff8b96862f0c5418b80591a610b7e1c08580853b0244046829d05350b1e7f387df1f2a0392126c0f500ed08ce64a8c9318d105be49e85c882430484007411f847e0a7a04ac09502de2794488809502de047c45d82330bde345442d423382de0254429802902720b1c448411f85c202540b7811f04560f7442d411f898e02540b7885300521ef434f84f311e2087408f89d482df0254488816f012a165c2cc8777139505be04a816f0c1e1cd4359869f043a165c45c896d124621420b7ceff012a131c27985971046274a059c3a90499025604a8a9d012a17dc05986090e6a1acc263802909e605bc65188a882df20dc675894a812b02cc2638233095e0b7c2f7822b188e05bc68a85f70c121cfc3638c7b07fa1674539888703d602521fec871139e29a20b7c22b1fa217bc30083fd1bce39c42dd838506a2209c340816f0a1b15c40a444af9dfe0b7e2fb80b30c121cd4359802919420b1e10e869e846717dc05986090e6a1bd442e8233118a28546238a070276130c1e589f8846702cc50a82e1142e08cc11583dd140108ce014869f05e2087414140b385be165c2bf80b305be14342cb854f0bde17dc2638601058e166c63f88351762302c1b1895304660be42578b708a9f12e45b7450d85be153c286457f858e166c4ac85a512bd153e2bf8a5e8a1b17dc30487350d660b7c05985970b363294675883485bf14342cb89ff05be16643bb854e812b342439f86c70bee025479f813b1115153e53185a514b90b7e263850d045618f47e8859701660ff47448a1105be) (q (ReplayFast.packedGroup 6 0x254090827105aa167c1bc890285ab13d46b4873d0ce61cd437a868303ee167c0908497012a10d416a85a30946149c19781e7069e0d2c0a58fe9186a050c0d1846302f600e426442d59e6a125c28e83130b9206741758263035a10843c1893d06d2150418a8fe9065e075c5ec4271892e147428084271aa2115c0d6831f00ae0bac66f869b0ada12d42b285a305aa149c30787330b3e09c20fbc02103ed0ac61ba8c091a2a175c5af865b0c4d07de2cb81f70bda398409041f783ee0ac4190860f0e6a1acc090839b07821ce46b1439b91ba1ce45eb432185b60482158c1f7005204841588f27088625c44d1860b0e6a1bd403589ad19aa263216dcf270a3a184c2ee85d9064107de0908c3f05b607dc2cf839b114907de0908f35056207dc2cf837986f2229a16dc1211e6a0ac401481f705b50e6e649894a86f3324c4a642ed8b3e244a16dc59f120507de24b82db1e4a07dc1cd84d885b70cbc24b851d0b663c943df854305da0b6a1a5c59f1fde224c2a988948563165c01082b100520de40908d690e6a1acc1a583c1992630fc4ea4379856222ec09080291ad21cd4359834b9ac630fc39c406b884e01ac31c85e50ed90c8613c8ec50d3a3b5c43c42d59f5e1c142d18c648563048479a849719a6168c1198997094504860108120846707dc28640179e4e2fb476088010b6a07f400b41218b3a08cc066821d18c22734066821d1af61cd4359830f188e0482119c59d12d617dc30587350e2a033410e89950ace15dc4bf83cb131e31443f44225899a0164720814683bb392477440db84f22912066c02101b603344c980db019a234c6238c931495033601082b10b3208cc11281dd019a0c82112c0db189629fc475849f188e29ca066c2b10b32168406680db03ba27bc47f8d690e7a19cc39a86b30d0617c443781eb0272055c362817b1f160c3c0d18367007a1a4c11240cd81b6033450a81dd123d0ac6010834b019a036c04a85a105620b5447f890d177221ba158c0cd01b60ac404a434b84661684066834b13be02521a5c0db13de174447f849f129d08ce010823285630b544f7423389e60ac406d823318950d1e17f833e8563277c2c542198b66379a06dcc470042167406d8347045a165c6498a4c81b7167406d821905620bfc1c08ec506410d1e2cb88d483bb0bfc1048fd30ff23b1410583c9003e07740c78f810d3a14e421489ba864315cc1e042fb8c060e242d98f2905f508662ce80db0be235a42cf87350d661bd417f821906410cfe7628cd90415086610c89df0ba20cae09f830f0aea320210cc9df04310c8606688bf11363b1410583630a110bee1c387bb0c49087e4ef8918824322dc09f89c881b7033404a89df0b3a04840668021012a167c1e88219128a24fc17885b30b12379c06d893b094a24e2090c0211ad21cfc36387330d7234342f886150fba208c2cf83d104320d945bd8c6111361e343c5893f05e230b430e84d51df611c4111821f0d6a036c0e081208583037c16083fc84bf0ba47c8415197661c8a066cc4702a20cac1a583470296033445683d518620c8412f40cd89ea054419583470642054406682fa86570d2c1b78ec086433fbc5eb85d085f705441a583471fe208645fb83cd05b908662cf859d11f10546174815104323c9c16e8bf706420cfc17d832a867f3c9c5f6869b092a0de4315855b1db10c8619085a313da182422e8363067d117639a86b30042344434086b10b2e311c13c89f111e639bc53d433f85d23b640fb81fd016a0cfc00f85dd182d0c8679382e917da1a6c24a856316b5086610c832106ea0ba460482fb07450c8610c83210aae334a190c3750c5505467c18513064214ec0a8421b8ade086a1dfc47f077d0d362b6834c82b311740ac453d819e2afa276c0211c61120e07c866a881f0c1c52a40c183220302106c1bf04190f2608088d6864327b430487350d66086416e8d0505d22fdc34a828100423e0c641814b07aa0c8434084ed15422b4c56c8ad1007e0f246708baa8643086464185db0a260b745fb83210b460b0c2e184a30a7a149c285856508fe1f6a190c2191906176c1748bf71e4e2fb434d8483092a144c2858ba10ab616f210cc40f0c42168c01089ed0c121cd437a86b30d5a1a042b084a3043214a427983208d5b21bc2ce83d10b3e23e45dc889a8c4300844f685130c121cd437a86b31d9a158627885d11fde1884261440f8d5a0dcc36d86ad188e27b430487350d6600841b88cd310c2103c2ee8560881f0dc40a5849d092a218443c82ef0bce1d647ef830d081d18861e085d10796188236dc6ad0db607940ee85370c7e13d236dc6ad05d2297c2a785c90d36125442080e516fa320a358c0211fe11a0644588ed13623cdc4f346218d021882356c2e90746158c2e4440b84f23dfc3b341a98b2e167465581a885ab09e47e9840b05aa007c01187210d5a179c62c87f88d5b01ac34e842c846708cc5b943cd9d820b044008ec103ee1f6c1b184951dba34421e4c3cd07922efa340cd690e6a1acc2e885a111a6264c73789ca8c43252447f88a31cde2432303c8ff0beb16844c945df8312317c7c285270bba3b843a345bf811e024c28745bd8f6a2d6a2c5c59d0ba2168447f8c93114515ce30186da8ae303bc358433f9d160e8a05bc1fb0a3e02da138c95112c609c449a433d867e) (ReplayFast.packedGroup 6 0x1c4c65c81c118b6128c21d8cbf1d3e06441bb845c8947026c142845d86aa32ca227c46f08d632f43c18cbe82cb113c65e846f021e32d41548109170e01840818bd5007202140868c8901ce033c0b2845d174e19146da8075057e12463948c2088bb043464481c5059f155c6614165821a32240b281c50382330c2718c5a82cb113c65e846f021e32d41548109170e01840818bd5007202140868c8901ce033c0658b11174e196438986450c9e1aa46da8075057e10b41678c2109ba13a40b28ca90996084448083111b45116e1ec82c5086a1d3c610444f821e32d41548109170e040c5ea8039010a043464480e70c761dac2738cc3057e11c40e28db488872e1c660857f080a10ce6918cba885b32245c382bf02ee3654610442989322e02212c1890dcd09a6010899c83ff136c43188c90272260209ac1ff04d21afc7128134847f210402f86aa830b05cc22740df885a110c50c818506c610942148a9b06ca27ac13a82ff1ef62a6406f824308fe08fc24a8c471a2e10cc3f38f730682063a214c18506c610a428e832d180d10a653284250b6611720c2c425030a16cc214418595362a440c288ef0b46311c53c845b1a2a3e8a22dc5ef1f3626d42e6832b0d75061622d82c9102609b41708a91030a128c24884971f45128e24287c30e56090a248c813126616d431e41858c4606141f4445b88b6311c53c445b9482116c47784b9004226d409f849102962b5a248c13f190634545438a6509420f1c2aa84c113d61bcc13a8f7b0e022ddc54c445d8b322a62212c2e10b92125c212444388ba0dc44098373085a110c5f684990849110e22e8021136a1244477824913d60dd454d85fd06c6168c25185b51532186c3a585990d66299461f8442894710b422e85a3004226d412489eb06ea2a6c2fe836305ca346c13c8297043a2a2a248c42d08b7148c53c8021136a22345208a9107962f8410e845a884b1094532445d885a3b0412d8a9108b7277c31e44439cde29e215bc18d056d10b64b08a90885330cc54c44258b3a2a42210c0f11c8510762838ee68817065c0208117010e019c23782a90cba196433e864f0302026427b843508590eae1d5843b04b233ec04c43f98996368a1f8c59d10850f9e2cf882887a7022473243d18dba006a1e6ce5507e233b42be8cba861b1acc37a830c86571bd4359832a83ef0f340fb8a2c861b0c342e9852c83ef28c40138a350f5a1f64519859f125609e44ef82e1043a22cc6e9859d18c20bbc50e89c31d8a2f4c054815d03ee26ba1e6c02113050f263058d690be6290a003c00700ed0f060b485cf02cd0e6e1528cb0859f03dc1438e2d03d60b3a1c2ce771b450e0e0f0872885ab02dc04a4231841e0084118422f8a32109c16a8b6b1742176c2f28d27045d0de6172829b05ba2fb42c9844516b10da607685b086c3117c21b8742857b0ffc15e40158cca1b3c269846d002a0e721a5c03f00ee3ed40788c8e8683007c2d24301818e051c18089a8839b07346fb432391be20e2190c031003e08c2189ccbd08da330a040c08102aa26e2176c49908b50b660548110830f137436540ab85fe0b844598ec50ff209e4052837f07fa15b40c38751044e02ac10442c181a6108424881ac84eb0bfc7624271893209c464e8cd284e312640728bfd0359029e24e80a7083909b62ee8efc81bf037c07085c083eb16cc792816b0c4a079424c40ad805a02b405880b7012a0b8445940ad892e00b429180b7004200b404a834f03ea3bf42ee85d918aa12ec682827d015a008c6158313084a08c42e28f7312ba099a056c4f51dfa17743cc85db0a4a300413880ad04da3f647fb42719dfa17642ed852518023cd41ed827109f61a7c16041f58432148c27a407d9be201f20dbcb8f00422e443f38421036e07d413a41b78162149440382d9036d09d63e987df04ea3d02136c52508b609b474e422f9a6e163c2ca80a700bd02de01080b6817f02fc11742d9824a368a16ac42712cd02de01680b703f60cbc24b87a905d2334c4c487c3014e006a138c271096106a66f18323036902de01682e9016e07ec7c340b7805a148c05b802d05aa35a439a85df03510b562cb8cda83531bd40d4822c816f00b405b829d05ca147c0fd89891dfa176c2eb85d91dbe0b0417180a51b650b0628f82c101ca39cc4a181e518560fdc5f840b794be00b417489451312267c77e85d91312164434d8355016d00b6010802c843709e410480af01520d34046830511622f4c5d7834103ef10842c9412184f2082c104834d011a02bc18288b10d3e0f22016c12103ee0254016821b04f2102c73583850706108406b424b8ace0f9a10dc12103ee0254016851d04f2184c5be85dd0975067613c84ba82b33cd4035402d805a04840fb80950b120b542d984970b92092c10c851d06263ca401383f904ae0674175826305b206b41b484211ed60f4c06b84ad060a132c26281d50d7e086c0ac42d5805a07dc04a821909e909c613e88b0805b00b42f885f705d900b6138802d0c16167c39a88a71206244c3598f37107500b609081f70b3e025424b8f35005a35a439f86c70e661bf468684f306420b54482432186420d8448e892118ce246a190c90b121e319c484402d895600b46a8427184e2048424b81f70c161ccc39f8d0d0d8e167c482893505ab0d8448a427183ee))) (q (q (ReplayFast.packedGroup 6 0x602146c05109c213cc7274259800608dc02e8cbd04621564644423197aa2e1c0878cc108c20ca407381e7046202f434686ed04b232ec2448397086a10e463b8f59197d09be07380cf0e9e026423d83e484b3118421e848a846f000c19480fd01fe2e1c64480bd1bd6043c660805d197a118419480e70c961bc42474229899e138c1468c5a841f0d8c1c78bb7073e1f0203cc0fd170e32f419480e7007e01dc32586f1021e3304230832900f102f66448377170d017656380039986083c65e800317aa02f4644810500220f6465f4011820a2e1c01c8011021e33042318329179a042c65a8105170e0214033810f1982118c19480e701a6033c0658b11086a10f41c28f51197632cc1d98f69054610bc2c182370d4a1a8c35386450cb23d7411481cb18b6017463b812b078108de14282a300ce09bc76482011952238420d83690396073c63b812b18b502f60428067021e330419484830022043c660846304862e1c0838cb5054e0a8c65c8cb3017a1bac370864f046e32fc1d6843904b2119211bc10f1982039c068858d070a08dc6548ec305020d5422d809c870b10d421e866d076632ea121c10f1982118c19480e704621bb421f8488846301c40f38329021e330406780cb162237043228431057e05dc2168c2102461ca4267860509ba11dc38f8cbb074e132c1cc8384802333140088cb5020e2e1c0858c8900ce0ca40878cc1019e08c45ca86ed0dd219141218709086216ac5da82bf02ee133c24842438652033c6e086450d7a12fc21884cf18b605dc2484231991202140878cc10652120a008c08500ce043c66084630652039c06980cf16220aa42fd84830dda1bac3748c890c8a193c389801d0cae041411481cf197231dc5c383d918b600e465f812b094610d421e81671b0232ec19d83bd04222382001c20f197a330c0018cbf01fa2e1c0878cc119860ca41188011197508c6231803f12a9004665f808b01fe32240808cb500ce043c6608329002232cc15184828023015c07e810f198200441148293046108a65c382291951000e00180118c961bc40084003821e3304231832901ce000c24740118652043c660846300f1000e07f8c8901fa2e1c033810f1982118c19480e70dda1ba46e08243001a000c32b8011057e31dc1f58253899e3602121c101196a034c58882a705520a8c65c8cc519661634129842f193e187c121425381fa2e1c08782531981083e0878cc11986118c2198443197e0ee41078bd501fa04045c38cb505520a8c05e8cc519661bb4336864504a7111c129420f9986043c6608463041e195437880bc841f330c2198443197e0ee4065846f170e041c0828cb519120aa41518cc5196619b42c684351a8e08dc3a78517195230847be820f13b111be0878cc108c60ca405e86ed0837191420d445b832a31da221c10f1982118c19480cf08861bb437586450dc2193c22d8cb50202042c0838bd519122e1c21c874f0862308415f84e70e51116e0878cc1054e0a8c65c8cb308de116c65d446f8ad613e4232c35518ed116e0698d2284a7094c65d44438652043c66080e7091210e45ea8101204232d2219c10f1982330c231800b17aa03f407f80bd170e0184644810f1982118c19480e70dd2000c32b82bf170631da001c0610dda1ba4322800d000601da05ec329021e330403cc0e7091d002e0878cc11986118c19480e701a602140058c5b00c6073c38986610dd21c442448435087a10e465d8cbf1a5213dc05e852e8017043c6608cc308c60ca407380d301a2032c0058c89020a41145c38cb500721d1403c43d9970e00e40878cc108c60ca47d9400b810a043c6608cc308c60ca406883d9099e10cc364800d00c200040058b87020e32d41fa8cbf087215c420a8281050e0a142c18ca91d8632ca219c329021e330407380d30dd2122421e8e3d19750f6666181c5010a043c66084630652039c219871319e21ba427b8489086a10e41ec44338652139c3eb43e59842049465f43d99a5232fa194c3d9021e330406983e500da3c1c65d84cf09ce137c221878318b6330c08380fd020a32fc4b9832900c632d45ea8c89079a19343648709001a11e45da82a30b0618547118cb287cb0f640698cc507ca10ca227c1991b2e25ba1f2c10f198211940738405170e041c07e8cb517aa10f46b283cc87b3043c660857f197a0ffc65d8107196a03f45ea8051021e33040828c8907ca0f6432a86f108c2039c24643d9821e330421a8439197e0ecc1ec43e580a20f3421c8cbf0766116a1e6c23704ba32a2092c191032a31dc09283e4821f043c2e18cc482cb3cf426580211b45043e0848b8702062f5401c810d1912039c0b283cd1986113c79e810f00ee0dde15f817709c606ec610410f889e32f423783cd1986043c65a82a902122e1c030810317aa02140868c8901ce19041bb8713037e31da227c3cd1986059465d810f196a0aa40848b8700c2040c5ea8039021a322426f844f07ea32fc235843b0e9231dc1bb8e66879b05940878cb50552168c0848b8700c2040c5ea8039010a043464480e7019e11c40e28ba71b8219141e68f3d1b6a113e084810d01a6033c25b82be879b2e1c6448431057e05dc6108729099e139c1e68cbc86ef190c327864102ca32ec0878cb5055204245c3806102062f5401c8085021a3224073844f176e) (ReplayFast.packedGroup 6 0x2431f814e80bb002400184f7009a18fc63b800b032203fc64481931842049c17c8eea809b043c66080091986118c00180cf06a632e41ab82ff03a232cc0268bd501fa040407f8b87196a3224259838f0d1e10b41ee404d8006002c0c88357196602241a98cb9055a002466181d100ba2e1c082804d191101760878cc10012330c231832900724122022c12d09ce2e12005c0451912041402e8bd50012330c03c80c300160f6465e8011802232fa03cc0e7021e330419480091986118c02e8bd5008a32240828b87021632d403c80971976000c29784cf020e316c2538cb9054e08a203cc41b0e15011602e8bd5021e33040048cc308c6000c19480e7019e071403c8cb9008a316c04b8cbb020e14bc385866912de0962083c0091986034c26784d31c7a32f204bc43d183e2e7203cc009198607140878cc103ce01745ea800301ce033c03c81ef03e20e3c65a8107170e0afc096816909ce090c65e40798012330c0878cc10652416c348405d821e33040048cc308c6000c07380cf01fa040407f8b87196a322403081c50036011465c838f054e07c434487090cae14bc1298c76808b04b419b8166803703fc64480fd01ce316c15f82b30d1a191415c400980060ca408780e7008a156464481d9001232ec04b8b87039a0d2c323868f03de002465d8329021e156404b81cd170e0d2c32586f10c8e1a3c00180451912076466080e7024a2f540808cb5003617ec0f98cc5071e2f2465c401b824a2f542ac8c8900ba31dc0c98c2100a6000c09380091976025c0e680790652043c5c3834b0c821b2400d8cc1019613dc2b58cbf07720bf40a3405d801232ec194810f0ab2025c0e68b8706961904364801b000633040678131031e2e4c02e4125801232ec194810f0ab2025c0e68b8706961904364801b1912000c66080cf032a049463b8cbf0262063c27b856a812f006c2ac8c89000603f45ea8097009b0664610804d0ea9025e0048cbb021e330407e8bd5087a041c65a8003008a156464481d906522e7432686550cee1bc42408cc5012e129c1a98bc918b61c5c63b4097821e330407e8bd5001232ec5ce86530d1e041c65a801b000601142ac8c8903b2179c2f180e7019e2c4465c839f071e23040f68725067a316c0ad88b48037002465d855919120ca40878cc10322006c08380fd196a2f5421e8b9d09f619543788481198a0f4465c839f071e27ca00dc191001232ec00180450ab232240ec8329021e039c5c381cd1bae0d2a004c003008a156464481d90652043c66080e700122e1c08380fd00a232d45ea80850ed632f40338461042e08c41208c210366010405980970c9a083c3898cb90552006c66242318ab232240048b8700a203f45ea8217020e011400183290462129c62d826f103508c665a8c8919720e7c7054217800606440ca819918ee308417c84cb17bd07660e181c11972129c62d412583320492004c55919120a1462d81c100e207340308003021e3304073876b197a11841188101196a076432285b11966085c1a8808b010e32fc63b813100110d4600180710ab232243b58cbd0462040465a8061050a316c0e0810f1982118407381cd03b219142d88cb306d20d4465c436980e21564644876b197a08c40808cb5021e330423081cd00c22edc32082b8850b000c022812d1c5507362ac80450006179c2f180cf16221c9415f405d89ee0172059c0030bce178c2f48b11050a0da202ec56b197d0116059804509be32f2022c1cd197603f45ea8045021e330421e84cf08ee1b44370864f00b902ce26781cd1976043c6608b8709be32f401f80b2839b043c66081cd08c21dac65e43698bd632ca15ccb8703b30ca46f541cd899e000c0878cc1039a137c2718cbd18b609bc0ec8b87175234f41bd835318ed07661378cbd00060ca40738107020a32d464481c103b20a8c146c351196509be001828d020a09bc644428d80062e1c0b98258846f016c26582f90299053e0c88021029d08a65c38039010a0ca40738df6839b32e406580d301a208a46448845196a0a9c11b8bd5020a2e1c01c80850652039c27181cd18b508a665c84cf00060ca407381c304522e1c0838cb5054e137c2718cbd18b60764137c17104b33084120c021024e0fe2114c10f0452330211bc10f198203f407f8b87191208a626f8229197906ee087843f198104960928c2080bb03f45ea810519121d3c61080e7019e02641378191032a13dc002c24118ed000e001805d197a08dc5ea8259037632ec0878cc1087a041c65a8329000a331424086eb0c9e0f32002c067021e3304230843d051a32e419480e7000a2f2426784891a5a11da146c1051912041c65a80850652043c66080e7054e08360e18d70800b043c660843d07521184033832909ee083463b8507197e16bc2678004841b01140878cc1087a04146448107196a0ca407381950e92083415c82a70226045c25c8cb918420f440268148837709640828c89020e32d411b8bd5010a043c660805d197a1184033800301ce034c02881bb086a10e465f83b31e9e10741eb84f718ee132c0df8c21082e102c33e8cc50cba0e144b241bb84b208dc5ea805d197a000c1948b11051a001601381051912043c66084610652039c0678d3b09ee122437586790dc2193c137847b0e9e001465f8c210a0e04940dd8c770cfe)) (q (ReplayFast.packedGroup 6 0xc610804100fa32f41fa8cbf0872117c6b2809880fb33040018c210082118403e8cbb002710f41ff801280fb01f402eccc1000630840208005170e027421f805c813b33040028b87173232ec077857f0f061dac65f8cc31df2194433489410137000c6108005099e139c0af8c5a80171e0c0058cc10087110402580428017002c03e8b868017026c65e84610015026e243800102aa15fa02dc44501662f54329868f01d6000c61081990139012e65e8b110096016c5c385571986026c5ea8efd0d29016e0258cbd08e6000c6108005000201c4078805b0c82191c367868f013a06440cc8bd5016a3a641f780b90046141c65d8f3d085e330c18983a9002a0fac62d84cf03b6356c49782790a550276002855703de0714661405b800601d4610404b83ce000c610800518ee045c0c981bf00962e1c01d80f100b61a3434586450cf201dc0c0809d1e79016e0f3804b170e03c40018c2118ee06fc0c9800503dd012e63b80030002157402d8bd5009606d405a40b38006308421a84450e9e2f5204ec4f71a3d026e021808508da019c0018c21000a00040e280eb0332390c0f782a10d1a24bc33481db18b6134c6ae405b80063084002856319123d5c1cb404d899e134c6c08c5a80733ed46f883608007000c026803919750136026804f812e3302026c003000239345c3804d08c6117c6618f93197d000e0008e4d170e32f402d8cc10afe118407a804d1976132c00184350912013c3764003809a32ec07a8003000a000475689bf17aa0ecc2188cbf0c9610e482b405b813632ec00183ef17aa132c02d85571986158c644855d000a16ec4d08149088231dc7be8cbf032a13e440f409b8ac632242ab8cc3038a00047268b8701e20c4c65e8067000a100401f80770c82191c32286cf002a1a3c72a8c5b07ba133c0918ef502d20e0c3af83891972370c1b3886a809b000c002804d1f6a37c43a140979622058203ec00102a901e666282a91969017621880e91cd9016607c800500f9014e000800f054e33143e18cb8809f2e1c0028dfc809b000421a843d04762f52024c3110e4d0116124816c8087158c6444005803600142af8c8880730ec4162401b9622184a005c4f3001610d41ea401381de0132005c039179900265c28c5a800b00040028b870012316c0b88e4d184100260028b870012002c66080118002055465d8d81099e2e0c12e8263197a391c6548cb517aa0a1c32f400b8012023c0028b87000209745178e4704c632a46108bd5196a021407581991b5238b465c864d17060a6471b8cbd19860c4c6628067038a0a52004c005170e0004004800a801b0004005cf1f1bca330c610800102aa32ec0248c7703262c440278e4719522f5407583ab197e098c65a8da91c5a32e432681e102ce05a47bb8187197a0c4c1df80670cae0aa46624009800a2e1c0008e4c800b079c0388177057e3084091800509ce05a407083fa800b001403881e7057e00243c7807103ce02f41898cbd02ee308415f812301e205a4267802107f232ec79e803f1d4a3952004c07103ce02f41898005198607140bb8c21057e048c07880610002023c0ed8d7d1b020b44267800b17aa0214004819118460d5427b89af196633c429782af0e1a33143778e3708fe33042bf8cbf08721222005c08f0356004c4d78547047500266c084dd099e35f465e812300e200e40058cbf001a0fe40048cbb1d4e10ec7cb400d899e18140478cbd1622084c1088059120213b465d8f3d05021a8472a400b9b0213746be8605011e048c5888c9f0732084c0428d81099e076c091806100020fe40048cbb1caa1b446e0864f1b862e74150892f1981001617f80048013048c1fc8cbb007201c479e840509ce0fd46608d1d1b0232fc0638c7703220eaa002c00517aa01c40f380bd02ee308415f81231dea39ec2678cbd062605940048237197500261d48e1b07d500160bb8c2100a61d5458881b10c25000e5888efc8003032c06780030bc60044644800117aa03f45c38005032200240bb842d18420bdc0298300801300045ea80fd170e002466180111912043c660832920ba37aa002c00117aa040465a80091986043c6608463065200143a98690800b00045ea801b020232d407e80091986004464481c5021e330400180e7019e07c40f7838f19720cdc21640018012330c0088c89021e3304231832901ce02140dd84890dd61ba4377864f0d1e00140f880990002010c01c800d19522e1c12a8cb5059a0272002c04518420044644800b019e06440ca8004808b043c66080091986004464484630652039c0208199012e32ec022804d983e0262022c00b021e3304069843508723da465f40118012330c06980cf01a21f6c0858bd5196a013461080110cf601140598c770396065c08b817e808b004432880cf01a2034c3ed8bd5020a2e1c01c800b021e33040738e8d0dae026c65d8cbf086a3da2008c04d1842033c06880d30fb62f540828b870012330c00183291b821914218817318b604b45c28045099e32f47538010809b002c0048cc3047a31dc0e58003019e034406987db17aa02140828b870072042c65a810f1982002466184630652160415382a3051a32e2005c4f70016013463b805d17aa06540cb8c8918420414085807900b2099a03cc00309ee002c0268c7700ba2f540cb8c21024e) (ReplayFast.packedGroup 6 0x604b800b1912001c0018c21000a000471c8d331c8e007c5ea896908aa008400988430322065c09f8c7710da074c09982350101002604b8009197a001c65f80031842001466080111d4e1b64325800d170e00ec126400d801a064400980b2802300340058c890322004c5ea81af034e15fc31b8d32801b025c660800d000e000c6108b11003200ac5ea8013032e004463b402b8d2a184c22886cc8033025c6608007197e32f42338b870afe002c6448007197e000c6108005007603d401c80771976192c3788489086a10e41e28bd480130024267800b191200340ea800300022e14015812f025a011409a4009899e002c644800d000e32fc0018c21000a064400c8b870076002403e8c770ab2158c6618cc10afe072c27c80f51b750066267800b191200340ea80011e3e05a2006ccbd0016322462d804d003200340018c2118b604540038cbf197a0eb423380670016322404580470cce1b84327847b082a13dc2c18043198613e463b804f0322069c5ea8041013203b404f8631196a0a04100826b17ea32ca027c00b1912074c814818e809712143118d1a808f001c65f8cbd18b600341d684670032000c610811500ce022c002839d06f63edc6618c77197209746548047009610543718633040a1172025c001011e1f0c00383551e75006662d8cbd000e32fc0018c21000a2e1c01d804f0032012c7534019809e000c6108b870076003462d8115000e32fc65e83ad08ce019c04580050afe170c66285571986073c1ce80190cce19bc10086e10db210541f985831e76169c36980f301d232d45ea829117e9013e62d8cbd00163224026c4d30139012e36a86d91a7a192c05d8d5c801b316c0278435000e32fc0058c89087210dc5ea8cbb00ae0f141dd819118ee003407a8e39170d003624380031842002c64480051c722e1c2bf803b16da01da005c0050002002c0e280971982016407c8bd5009a32ec02584351d5a06440f7868d001a025c02c8bd5009a32ec025843500ae0d0a025c09700b22f5402980610095014e0058097198203e40038cbf08d207140458e05012e01645ea804d1976002c66080f9000e32fc23481c5000a014c62d805b001a01e466282a9055e32d465981e90322101a006c09700b22f5465e800d1c8e15fa006c007197e0eb43228dc1012e330407c80031842001438f800d19ee2e1a03cc3b109ce2a3202dc097198203e40038cbf0dda34d2029c003184204540268cbb012e002c66080f9000e32fc2348005091a1bb4334896f073a133c4a08cbc809b025c02c8bd51982001c65f80050072012e7238b86801b002c001804d09a6003200dc5c70b8601e2005ccc3158e002c1678059016615fa00ac731176e1aa2005ccc30aae00140018c211986012c5c3803b01e201dc32586f10c8219dc322801b158e32f4660805917aa015c00a8c5b0382002c02940159986006c02c8bd500ae0234660801503ee2b1c65e8007197e119c1d68005000630840258b87007603c403b86410d9e0fb42ff864b0de21914033808b00022c440f18053037e07640e18c77197204ac6ad87c3067633141da8579006e08043168119023617542544053811a001c65f846700ce022c00087130542014c0728cb5090a33141e98cb30196122a02cc00318420664009404b8002055400dccbb000e32fc5638cbd08ce000c61080050aae330407c8437007212245c386eb0c9e1d3c0594015958e32f40038cbf0006308426784e31d4e016462d400b83be0052003c00700363e4c6614007800e2f540058c89000630840cc801300b6012a00dc00b191207140038bd500063084075800507ea133c273844f18b5001e00384490035016669f896e800f001c021cb1116c5005671a8c76800f002c64480b9198203e40038cbb000a330c0e2801503de064434a8b87080a01643a040158d1202f40218689017a030c002800719761a343228fb5170e3704661800b1912000c23b804d002a00360068c5a8187001c65d83ff008502e60058c890f06012a005c5631982030c0218005000e32ec05c8b871f6a192c378864501ea0184061800b17aa031c62d8b8500fa075400f8c77010e034c0e5809c81a711840038cbb012600046e182a101ca11fc66283d3055232cc15e8cb5019710d478840c7818600240028007197602e45c38fb50c8219941ce809c8013000c6108113022a0022061c0071976001405e86411f6a02e45c340bd899e001c65d86cf0cca11dc65e84df0136330a05cc00b0167391c5ea400b800e32ec00584cf0f0632f42b18cc101de10f423b846107fe370437684888017000c610800b18ee065c2b18012801702140018c21000a01f462d81150ab2330c0e7800b115e0a841fa8cbd0626134c36980e901da2e1c1318cb4801701f462d85591986000c6108115000e32ec0028cc10016010e1fa8cbc80170ffc230839d09a619bc36c8e54800f000c610800506d62f5400583f5197a010c660801301de06640cb8c8918ee38e45c3857f000e190403e8c5b002a02762ac8cc280fb04ac5c2404386d62f5400583f50085017658886130896146c1ea40139982000c61080410002017403e809d197a004c0aa8cba80271184009409d81de000c6108041000a137c2738cc318b6026c08a86670c9e198c5ce8099028232ec21a84b900a2392a03eccc101de)))) (q (q (ReplayFast.packedGroup 6 0x2bcc577847d0a22344c3b7803705260b8a052c7350042029410e86b30492024405b87b919421ec2052c70301220024048808701161ffc75b87f1187e148c06640a3810e022c3d38eb70f55026e0048090812702443e58093015a026a049c7cb01261de428f80830146167c3c4861304da17641708edf11663b1405289ae81471f342cb87ca8127024c010879d001a1f2437b8c3f0f8d027e39a809d8c1e0242049c0930f8902660108786812f00843d340938b3a1f2a048c09101262012048c0990f9e02443c28087010a02743838687033e07ac3b84091812e02440418087010a0224058880b0b2e205c13c820917960d345d1409d810e022c75b87f709e613fc3fe409b8b3a1f1204cc80b0132165c40b4099812e0b6c048407b83121464041808701160214044861318be17745778af3158211f403d866d0202040c2e440978f36167c4054093801a02463f6859d1015023e1f086e4811b09246e68d8d188e052c01c855f008502060c78a1a80fb0b84522407b90f20d6a02bc3db00ae0a7a03cc0651e9101de2ce8a5080eb0c2469b40738a8a08ac3df405f8b72039431382bb0b91017601f8baa80b7315c5bf8173181d01662d18c26808b007c0228857001221a2022c869008a087402c88670b3e277c4154045804e21ac02c88670042004c2cf8c611056213c022827480b3165c00f40538a96358a027c51d058101367ef83fc8093049c024403d807a36d2023c2c905ad00ee2a28348803f007c6238a250eee261c29f8a3c803f13c451e803b13ee0b9426b8d69003e148c5128efd0bba011c29389890eca0dc41b98860808f1ccc68684d71af213f41b18d13146d007e26b803b13ee011c6b487350d6628ec1558987003e27142cc8d63143e30fc36f404785ca082c02385e71d8e168c12d87d11a21011e17288b3041609e476287f906c6096c68888010b46069c1bc403b803e28f4013838d012a01044e284d70c26001c10e803b0bce0be47638163130d00ee0208efd0c26067401d8ec4808309e42ee8b7d033900ee2db82d6803f28f400f836309ae17c417f8c47144a010477f8d13130e00ec51b4041988e135c2f8860b0e6a1acc0208a370a26003474486df019a2f9c4c3404189ae0bfc2f8860b00de01040fb404585fe17c4305873f0d8e0d8c1be837f1a220e442d182cb10c21722020c8cb09ae17c42798a251816219201dcc3910c9007e26b8d110e8e168c293801f13ee311c01d8efd0bb20b8476389570ee500ee26b8d110b4617c4305873f0d8e140c1c881e705960cbc34d80db0ee5007e172836f12b620445f683a304e6043424a86be800b05ac66c81f48007144c1e7803b000637b43cb801e80071e5c29d8513008201140fc81a51e02143c2f08003017e0012022c04100420cd40a540418a7631bc01d8045008100ee01085890a76144c01d872e808b075c01082070b1202543cb853b0a260fa41a7833509ca010e56a8612808300842c4853b0a2618a401dc5e11f6100e6272802d1159006614581a28027212c423822d07ce004c426801907e1004e004883f00261d1c281852703ce0cbc1f8403790f226bc04a40318042262a015c3c717c5009617f8344803f12742dc401b8aa238242e4400d8036003428b84270b96009410a8593056e062c2db815d01460c62006c00d0036007c0158517006230fc30982e9174211642ee862f06b20dc41384031803600ac01b8095006100de16f800d003e145c24b8457006e06b200fc189003e33e201bc1011b3100c60068ce28057145c00d8e891102141c6b0801f8bba0d7a00dc01b084e145c00f8757083e024400686130bba19d41ad8d9b04f61264015862302dd00ae28b801b084e003400f86130eae107c2ee867504f602446cd84991c4605ba00fc5070c2617bc440401b8a2e184c00d84971701006e24b85db12ce17b42f78eaf031a3bac006869706aa145c04884f7086a06b422980d101ce040407f80a30b9201b400d858304fa00dc1d3801f005600c4030807515a62b7456b8adf15b6100c153808b08be0832018cab9155a2ac455b8ab50116117c03380148057190432486c90d5e106459087311671007e5678aa515fe2c0457e803b03921d3420c401b8bda09fc01a83da801b145c00d800d174201cc14e82e1003e0a7c14b80a904e6017c24c85c8803f003428b861300e60a745d0801b003e09cc1498428803f0b842ee829d05360d6405487c31bb90036170800d0846024c113829f052e02bc13b8036801b006c211841f0a0e024c28b8031003e0c1c4638d9b06be21043ef827301520a7c176801f0019006e28b85bf0036145c28585db1ac1006e03580211101006600d8603070e00643ad81f50052165c42340198032006e42580ad108d00662e282cb0ec23d9c425883f06c61042009c36306ca09d441e401199ae29da006c59b17a1002e28c84248013092405b40078a3a147c06640058fa6000e29d872f059218a2000c001170e00240038cbf0116000c6108005001632ec00684cf0086330c2348011080a33042738c5b022a073c00d85c70da603cc65a40118086330c0068003184200045c3803b0012001403d809a801b00241fd800b197600045c38009000e32fc002847500723302005c003184200045c3803b0012001402e8cc101ea002c3b58cc3076e026a005c9410011) (q (ReplayFast.packedGroup 6 0x17240548f6f004600cc267801f00c6020455c8abb156e024421b809d00e70a940398aa8813b118c04d40818bda17bc2028b55169e11a40408b15013a05cc0a68ade815301042e481530c323dbc011803300da133c5a08ab3163a2d0c23181cf01520274589824f165502a62f685ef02e6053456c409180823f2c07d8aac811316840484081849e2cba03ccb0b161901d62c683ae80e7093c557405f8bda13d42ab861880bb010458f8b3715fa36a456240558bda139c27a404f992621da022cae5155e05d457c404184c6098430885ed155e171c597801f080a100c5958b2d07aa1e0c63a8456806311ac169402795522ad42be8abc804b2cbc2018b2c803f00c4012801f008a0b52012c01f004e00c402780b7004a010405684f0809f00c400f804580ba0112018c0310492007c249801f188e013c17089571f59013e6238a29004e291c00f8031004227ec4c588cf06561b0c3a5879f05fe09e413a833f01be14ac62e83630bf2218430d803b8b46095a018c03100aa271c0138a470bfa00ec51c82f1009e28a425086350de614b40224055803e159c06f404f92fa007a01dc00d0a91009600f80059dfa00b2001c0050152000c0128387071202a473f851f00420b1c14e88750fa6039401d80551fea103c0a640039cfe147c0018079043216cc0b58f2900be189408f854506aa08fc0fc87b70d3500960128f350a9d00961c38389015239fc002887501ca02241c383890006035c0534005805e02a40128075009e183c39f86c7070e3cd4039804d000a331a039c0751e6a013c0128073015231fc1c3860f0e7e1b1c017800501c6230a039c02f009e01d405483871e6a183c39f86c7004200946498caf000a23d42cf897a809f01d401280a900f22e3c027805f8a3a16cc24b8ddd00e60bac02f4075804a01d4040802d0042181a040c0cd004a0e24001808080eb0334012800300ea0e24040c0210642020203ac0750166033410e8c61005a275c24f88b8816700942e84075843201e2012c0b301ba02cc1c380a91cfe0bec1c4800301ca01d4066824707020092059c003015201e40b58e7f1e5216cc312854500760cb439680d1108102a630084f480f30254017c0a90a3e1ea401780cf01c2151460088bc805f02a41ba81fb0a3e1ea44c480790a8600ba02bcbd100ad02a612f825b0562033203cc3a318121ed2026ca051406159c5b48a09004225d403c828305e226f430787350e2a16742bb859713fa0f0c5038d15147e09e42ec80a918ba013203cca03043a2da41408597043e281a005c00b00f1005600580148163002c210403d801600f2057c00b151102ae005836c814b002c12240a380162eda007c00b001d0076005801c813f002c6da409d801631ca04dc00b1c0902660058f5c812f002c5d2409380161982048c00b1b6d01ae5b2805280bb01ac02e8027012209241e4873d0e7e19cc36380930442088c623809713be009c49a89290be2167461c8927045e24b204bc9df122a226409c81eb02ae26cc1ca4093812200846238027131a16744bf849b092e26040db815903fe1ecc4c2409180d60084048822d0442165c4988a2705c2324c2ce88cd12ae2882048c5ed00ba001c309406b988e0174013802100d626344c0859d12fe02443d9800d13090246010813703fe06e424d406b8042167c0358d690e6a02447e2813d03fe1f54055892880d7009c515813d112101760138021043a0174048873507910176623821d004e0084035805d07921cd42cf88f718fa24a202ec2811dfa0b844ab83d504b6091c12e8aaf16362cac02e800080d7087401081ff012607fc01383c90e6a3f143d0898d13021ecc2ce898500d60cca049c21d004e00841e487351f8a126a048c22d0b2e3f1409e8c47144d022e2cb8a6c810f021c53540898ae6297a043cc9311c902166238a8f004222144d68cd714e1020e09e830c805f18ac017856480f73a04084823880a701ec029885f095e222416d812880eb1274054807480a7014c03dc31b111d014e257888900a609e4094405380a6323418b405380a630fc43d4053904a0084009813f00f6220c029876310aa1bec17f86c70d6e0c3c10e833f064501ee00684ae8017024400587350c1d00de10d812080170274623807b0106026c049800b0fc201ac3f8800b01361f84049873f0d8e1fbc04b87030d66021c0458037043a30dc185400b8136024c381868300f6021c045808501123adc00580990042028c76582790efe02c47a0826117b5002e04580870e063adc341807b010a1f8c01087a31d96002c3bd403780f6024401b83470159026603d808300d5024e04f8093013e167c3c680990116021c3818eb70f261a0c03d80851d9608bc3ba409f8e06021c04587f10fca3adc00687fe8137167404d85a10f29026e04d80210f61026e3f8808b010e1c0c75b868300f6021476587ff00161e02049c59f0f2101ee03d8093013616743f5409b8b2e01ea049c07b0b2e027c381851d010e022c00688030c263adc2f687f480f72024048807b0e3a1cdc307407b80f60684045808917f2203203dc1a1013a1cd438d8091006e0e3404a808b011220242b4838113c2161a01bc091006e35ec0d0403781261cd405280211f061a0c04d80910106021c045808501121ec43f8800d1d961e0428c81890c262b0462f807b0bba) (ReplayFast.packedGroup 6 0x30453780830ce205e40a9817b00e2052c1e58e8b00b5009e00e80210182006c0648003010a2a5c6b48c1d05de1cd439f821d0d8e009c195859f009a251c19f808a804f335c535401d803a238c47488e711ca167c2ce824b11420164468401d89e623a401088ab003a2f5c46c40258002345200ec139027a236200dc2490036007401288e913c62a0c53782f1003e0f2c5b04025803a006c0168086803b006c00e802f005a02144ee88e50be20bc46ff887e803b2a0c61f854c803700844d5802d134d00561d088d2801f003c18e802d004225ec17888c30bee37fc42c400f801e004e6238002801f0c74016800f11da342439a86b3002600844d840139e6e222a007c31d012a160c2fb8365001e182c68887471da61ccc39f8471038a1ae43638391055203dc2d686c10e1e024c04c80650649003e00784ef1ae5003e0108365063a00b42fb8d110e8e3b4c2d585a90a4e079c0e280f7065e033410e8c6113261ebc044400b804225b2000c00f0016004c12e82651f9a0944599800109ce00542be8b2c8027004c007804100be1722009c0130bda137c27a40138016004c7e6807b0c31005600580411c8e2c1c58d800104062b0a009c00f00821722007c00f04ca002a007c5c3001618440078b2d1ede2b1c0118d330ac9003e020800b003e2c6c59780fb0c2217b4033846107fe2cac1ea8e3900a20f6c21a856515f20ecc24684570dd21b740518b288017003c0058013156a007c00a8ab307fe155c55c4015801e002c2f68341002a379455140158bda0f540078013156a019c0208aad002a113434285c9157202447dd8073154e2adc22f8041155a002c2ec801b1556165481c804b0d5e02ac558401b8016121421a85dd0586366c3ed8aa50382026a00ac00f0bda0f5421a8041155a2a7c00a8abd055214c47dd8aa6802b2a7c2f683d5086a010455686110b86115c1d98bd100ae2a9c29882a505462aa403a8aaa801f003c009c00b0aae002c02080c50b91003e00f800b001e006c00f85ed07aa004a007c01f0016003c00a801b880a10042ab8b48802b007c009c00b0aae018a007c00b001e155c02085c90bda184422c801f0016156457e8013168e0ecc342831517a204445628adb00f21f0c0cc805c8027002c2ac8afd169201042e48b1f01e617b41a0861108b210d403085270bde103422f8d35063e1bb437586e9074e19a437080a30826105459b84f70b061f0c31181e50036029c0c784cf09c637cc5788ae9102a0dea007c5ed0682184422c8061003e002c0208403092e15646ee8b01001e0c7c5a78035074e119c00a8b0d002605d46f28aea802b00d458080411646002c2f78ee905b200543e18b3a80272c040208b231f9610d4030800b1f1a0054320864916761b2435787c30592105481c82d90b0609fc58c400f96020104591800b0bda0ecc342831517a22b240888adf161a1f0c0bb819917762cea005c5ed001e002c24b83d4801f002c0128563003a007c00780410bda17bc0138401092a004c57e8af700aa03cc2e18ae1160a073c154847104b62bd401e817307ee30ac5674013807e007c20085ed092e131c01884950ac617bc2e18039002605dc12d80cd03220a3c019805507ee30ac56640338c222ba40d48b368027071400f85ed098e100403085ef00662d3415484710162004c0a8804e8073170c01f801f080200c40a9817500be00ce01f803308e211a43c18b528067071405280330552093c58b4033838a03c404f4031838a03c40208b1f0b8601545938ae308e205d404f80411f8e093c5874027804e00c42348783167d00c62b18afb004e00c42e18b44806301545738175038a010458e80f3055200f412d8b08804f158c57d81c500822c740798061167a170c2368b450552024c388805f15f6071430885ed0bde13d426785330c2e2cd46f18331035200e456c401d803e003c00585ed004e2bb402a801d1695009e2b18b0302ea07040208b250b862d5c15480f3003e009c5a1803f0802027c5a5846b0f062d42013c041164a0aa42f683d5088211345a8803115950096012800f001617b400f8497092a0f5459584011b8a2cb2012c00b001e009401f8b3100822b9458d81cf0b862ccc1548471004e158c022402780822c6c079809e804b3f3430c800f008218442f68ae516362cac63a83b107aa2f445618315086a2c1c021828703090076200849707aa2d0a007c5ed09ea003c00584870bda18641ef801f092e0f5455983030c1e15ec204400f9576002c2f68aaf09ea133c2738ab508da019c0208aad0bda125c2b183d5154a2acc0e283a90b862af40078dc107e6093c013400b803a2abc00e8fcd00662a8c2738ab51572002c55983ff003d002e00e803315462ae455d8463012218442f683d50682159421a8dd9091a389c55886e915520744005401d9f9a00cc02085c90bda01847e58081012e007c2018405013a0f541a0806d086a00945a58b1f1bb2118c59b801d0919025e2738b49003e2d542368b2f00822c8c7e586110bda10045a085650682389c6ec8c13162a2cec18e80970d320e6c12d8b0c813b139c031408195d6186400f806d080a2b9a00ec6e9054e0072019c0331f99018e59e8b4108062aca019c1530c321e0c05480630066073c5aa8abb037a2d42031c04116462ab40de8b20806701040a986190f06))) (q (q (ReplayFast.packedGroup 5 0x9400e80cc80130d34113400780120074009800709e6003400d860f0e6a1bd4015859d002a174425e886e8057003400d802b086a1ddc2cf860f0e7e1b1c39a86b30d063fa4275804d105e23ec0f5830f005e0e4a015c7770b3e227440c8cd711250036003853702fa13cc006860f0e6a1a0c2ce85d10fba21bc00a813b01a9001e01f8007001a008401540078042006c2cf860f0e6a1acc0168007019a0874187859d10de04e400a40078036007c21a860f0b2e00f4003889f0072229a01ec83b007220c2003c5970c1e1cd409c8fc5007a001c01c8924807b183c39f86c70e6a1a0c01e40398e661bf468687350e062a542948039056a35e2016c59f005a183c17f890300de23f201fc03f0b3e17442ce882d11360ce449c403f886a1ddc006859f0036183c39f86c70e6a1bd435986831fd21d8c0a1804d11f62274187803d82ae07ac017c02f072900e625284d11ada023c681401983d604e400c4035804a01fa017c38f0a69001e507801d118200844bb813911220874505859f0b2e246c4ef8a0c80030004641400580020014003400b80020012003cc47000e00bc0058001000e3bf4007402f800600bc39986b90e6a1acc01a803d050200fc01c89d314b6013201fc02f0e7e1b1c39986b91a1a21443b48bad10b22dec1938d73054a02ba01ec003006a00bc39a86b30e7e1b1c01e8851175a20d41448858807b000c017873f0d8e1ccc35c87350d6600e402689d30c3a3cfc0b88d628073000c01780830e6900d600189e7111629f453b402f9ad23faa015c4ab0a2a03340ee8224804f1494018400780023bf40008027016e00bc00f8c470c26320c28e80070036087401585f1006a236c63188d2806b00043098007043a311c01380b7190a31844e9402b91da29dc0158a62804f0aac05b802711fe00041558d150be900ce1e388ad0985009e00f82ab005e02dc4d88d690e6a1bd401380251895009e0008c83003602dc16d8c471326371c4ce401d80023bf200dc0011dfa007400d8052803b0094013801d188e324c535859d149100c60008612804f0004472859d1a2a234200ec021134e00842ce80251321006e00f80010fd20074010801b0182009c4bc89ab133607ac06480030672183404287350e7a3104341867301aa05e40e3811d1ba2060a013c01d0042030400d8027078600c400180851ad21cd437a8e5d009a07ac00180851ad21cfc363839306c62ee44e887350d0603540be8f7a8063009c1e1801d0042030400d8a1314de07ac39d80831cba0bc417a86710df605e434380d5038e060c33d86691ebe133c27a4027804e2a0c000801d0036009c50981eb0042) (ReplayFast.packedGroup 4 0xbfc183804907162de412d81451102000c034887c80230d7c3d28c2304b6000a007c2e1004a004c29e4005804a001476c800b8abe00c2002c2e5000a07f41d280130029001617280190b9200141ea800f003a0aac79380070466057400b81e104ca0044005814b07c62d9a00ccf27092a127443c40058556023400a82790009005612d82dc802709e40034003800601aa008c00300a5003e0018302801b000c2c2400b80061392003c0030069001601880030a4201fa001c0310a36002c003800310ee007464988208007000c0058cd70be20074002800700420134006800b115a003c46d89d303d6183c7698d770e6a1cfc1b182f30d061acc36382751ef60c3c1ca8a7302fa166406c819a8007002c001800700210036003800d1292183c00e88db00261cd43418a030016006443b4013801a001c009824913a5004e009800d004e1742009c00b05e20034001800714ee17c446d8dff10ed003600e8007004222b45eb800a800b0924002400b8042001c0128993003e183c39a86f5003a0084003803304d1001e623800b0042004c0068597004a00542ce800714990056001802500ed004e00180250b3a007400a8013133100560068597002600a4003c00705fe09d41b1837f06fa3444430803a8027183c39a859d004a0cac66b881c801b)) (q (ReplayFast.packedGroup 2 0xd7418380030016033c004807c801736fc2da8c0902ba1f7c00588b2800716d413c8297006e08241738031000602d40118718801709e41ac830706ba18e406780a11e960c14215801a8007141400d400185c2003c796801d0062011c6238001004a002c00283d50026291414d82970d361a54050801105f2) (ReplayFast.packedGroup 0 0x940068005000e0004604801d04f209d431c8dbf1d8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25924 : (runProg 6 (evenMask 217) (s25924,get4 s25924 0) p25924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h94 h108 h112 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4631 u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z5604,Z811,Z811⟩,⟨Z1822,Z7050,Z1822,Z1822⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4879 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,(R Z5824 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z7372,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3451⟩,⟨⟨(R u71 Z363 71),Z5204,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z6330,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),Z7824,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3733⟩,⟨⟨Z621,(R Z5353 u100 100),Z621,Z621⟩,⟨(R u93 Z1592 93),Z6786,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2634 u52 52),(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4745 u76 76) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z5659 u100 100),Z882,Z882⟩,⟨Z1900,(R Z7097 u28 28),Z1900,Z1900⟩,Z3256⟩,⟨⟨Z285,Z4929,Z285,Z285⟩,⟨Z1129,Z5958,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z7463,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3517⟩,⟨⟨(R u1 Z402 1),(R Z5242 u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,Z6510,Z1358,Z1358⟩,(R u126 Z2391 126),Z3823⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5380 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6849,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4787 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R (R Z5700 u100 100) u115 115) u124 124),Z943,Z943⟩,⟨Z1951,Z7149,Z1951,Z1951⟩,Z3351⟩,⟨⟨(R u7 Z312 7),Z4982,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),Z6038,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7592 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3613⟩,⟨⟨Z462,Z5264,Z462,Z462⟩,⟨Z1391,Z6610,Z1391,Z1391⟩,(R u112 Z2434 112),Z3866⟩,⟨⟨(R u7 Z710 7),(R Z5443 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6895,Z1706,Z1706⟩,(R Z2877 u115 115),(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4838 u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5741 u114 114) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1984 7),(R Z7250 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3390⟩,⟨⟨(R u71 Z331 71),Z5020,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6174,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2221 108),Z7709,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3663⟩,⟨⟨Z518,(R (R Z5305 u115 115) u124 124),Z518,Z518⟩,⟨(R (R u93 Z1499 93) u125 125),Z6735,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u112 Z2495 112),(R Z4010 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5484,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,Z6985,Z1767,Z1767⟩,(R u121 Z2956 121),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4679 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R Z5615 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7069,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1089 54),(R Z5831 u115 115),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2052 u48 48),(R Z7413 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3469⟩,⟨⟨(R u71 Z367 71),Z5213,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1296,Z6370,Z1296,Z1296⟩,Z2339,Z3750⟩,⟨⟨(R u93 Z635 93),(R Z5359 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1598,Z6810,Z1598,Z1598⟩,Z2757,Z4203⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4768 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R (R Z5670 u100 100) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1911,Z7121,Z1911,Z1911⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z289,(R Z4940 u100 100),Z289,Z289⟩,⟨(R u7 Z1139 7),Z5978,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R Z7491 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3545⟩,⟨⟨(R u65 Z422 65),(R Z5248 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z6534 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2413,Z3833⟩,⟨⟨Z682,Z5393,Z682,Z682⟩,⟨(R u1 Z1663 1),Z6875,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2842,Z4276⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4795 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z5709,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1959,Z7158,Z1959,Z1959⟩,Z3357⟩,⟨⟨(R u7 Z317 7),(R Z4992 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z6082,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2175 108),Z7605,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3620⟩,⟨⟨(R Z488 u76 76),(R Z5271 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1422 84),Z6634,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2439,Z3881⟩,⟨⟨(R u7 Z719 7),Z5454,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z6910,Z1724,Z1724⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5749,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z7269,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3425⟩,⟨⟨(R u7 Z335 7),(R Z5034 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6206,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2225 108),(R Z7743 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3689⟩,⟨⟨(R Z541 u76 76),(R Z5315 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1574 u29 29),Z6741,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u57 Z2518 57),(R (R Z4025 u76 76) u114 114)⟩,⟨⟨Z761,(R Z5499 u115 115),Z761,Z761⟩,⟨Z1773,(R Z6995 u28 28),Z1773,Z1773⟩,(R u121 Z2963 121),(R Z4535 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4703 u115 115) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5626 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1883,Z7075,Z1883,Z1883⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4900 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1105,Z1105⟩,⟨(R u112 Z2058 112),Z7427,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3475⟩,⟨⟨Z386,Z5218,Z386,Z386⟩,⟨Z1322,(R Z6410 u28 28),Z1322,Z1322⟩,(R Z2346 u125 125),Z3757⟩,⟨⟨Z652,Z5365,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6829 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2767 u118 118) u125 125),Z4215⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4775 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),(R Z5676 u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1921,(R Z7129 u28 28),Z1921,Z1921⟩,Z3319⟩,⟨⟨Z293,(R Z4950 u124 124),Z293,Z293⟩,⟨(R u7 Z1146 7),Z5994,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z7549,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3563⟩,⟨⟨(R u65 Z430 65),(R Z5254 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z6558 u28 28),Z1373,Z1373⟩,(R Z2425 u48 48),Z3854⟩,⟨⟨Z696,(R Z5407 u114 114),Z696,Z696⟩,⟨(R u65 Z1689 65),Z6887,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2851,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4807 u76 76) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5716,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1968,Z7181,Z1968,Z1968⟩,Z3375⟩,⟨⟨(R u71 Z321 71),Z5004,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6118,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2204,Z7613,Z2204,Z2204⟩,Z3644⟩,⟨⟨(R Z492 u76 76),Z5284,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u93 Z1484 93),Z6662,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2453,(R Z3927 u100 100)⟩,⟨⟨(R u7 Z725 7),Z5465,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z6939,Z1743,Z1743⟩,(R u57 Z2945 57),(R Z4470 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4855 u76 76),Z141,Z141⟩,⟨(R Z1049 u29 29),Z5767,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),Z7294,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3433⟩,⟨⟨(R u7 Z339 7),(R Z5052 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z6266,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z7751 u28 28),Z2241,Z2241⟩,Z3696⟩,⟨⟨Z547,Z5326,Z547,Z547⟩,⟨(R u93 Z1581 93),(R Z6754 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2556 u114 114) u115 115),(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R Z782 u48 48),Z5505,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1790,Z7038,Z1790,Z1790⟩,(R u57 Z3019 57),(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4734 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5645 u115 115) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1896,Z7082,Z1896,Z1896⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z269,(R Z4925 u100 100),Z269,Z269⟩,⟨(R Z1125 u118 118),(R (R Z5864 u115 115) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u112 Z2071 112),(R Z7446 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3501⟩,⟨⟨(R u1 Z395 1),Z5237,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1339 u94 94),Z6474,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2384 126),Z3789⟩,⟨⟨Z663,Z5372,Z663,Z663⟩,⟨Z1638,(R Z6841 u28 28),Z1638,Z1638⟩,(R u62 (R u54 Z2780 54) 62),(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4782 u76 76) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R (R Z5685 u100 100) u124 124),Z935,Z935⟩,⟨Z1928,(R Z7136 u28 28),Z1928,Z1928⟩,Z3333⟩,⟨⟨Z297,(R Z4960 u114 114),Z297,Z297⟩,⟨(R u71 Z1161 71),Z6010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z7588 u28 28),Z2136,Z2136⟩,Z3572⟩,⟨⟨Z452,Z5259,Z452,Z452⟩,⟨Z1384,Z6578,Z1384,Z1384⟩,(R u112 Z2429 112),Z3861⟩,⟨⟨(R Z703 u94 94),Z5414,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),(R Z6891 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2859 120),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4832 u76 76) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z5728,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u118 118),Z7195,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3384⟩,⟨⟨(R u71 Z327 71),Z5013,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6138,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2212 u44 44),(R Z7689 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3651⟩,⟨⟨Z500,(R (R Z5298 u114 114) u115 115),Z500,Z500⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6713,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u112 (R u108 Z2487 108) 112),(R Z3976 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5476 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6965,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2951 121),(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4864 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1058 93),(R (R Z5781 u115 115) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2013 71),Z7325,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3443⟩,⟨⟨(R u7 Z343 7),Z5197,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6310 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2310,Z7777,Z2310,Z2310⟩,Z3713⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5344,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1588,(R Z6769 u28 28),Z1588,Z1588⟩,Z2625,Z4071⟩,⟨⟨(R u112 Z799 112),(R Z5594 u100 100),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z7043 u28 28),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u57 Z3029 57),(R Z4603 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5611 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z7062,Z1825,Z1825⟩,(R u121 Z3057 121)⟩,⟨⟨Z194,(R (R Z4881 u76 76) u124 124),Z194,Z194⟩,⟨Z1077,(R (R Z5826 u114 114) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z7377,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3452⟩,⟨⟨(R u71 Z364 71),Z5207,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z6338,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2325,Z3735⟩,⟨⟨(R Z625 u29 29),(R Z5354 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1594 93),Z6788,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2719,(R Z4103 u115 115)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4747 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R (R Z5661 u100 100) u124 124),Z884,Z884⟩,⟨Z1902,Z7100,Z1902,Z1902⟩,Z3257⟩,⟨⟨Z286,(R Z4931 u114 114),Z286,Z286⟩,⟨(R u7 Z1132 7),Z5962,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z7465,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3519⟩,⟨⟨(R u65 Z415 65),Z5243,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,Z6514,Z1361,Z1361⟩,(R u126 Z2393 126),Z3824⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5381,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6860,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2825,Z4271⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4788 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u115 115),(R (R Z5701 u100 100) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1952,Z7152,Z1952,Z1952⟩,Z3352⟩,⟨⟨(R u7 Z314 7),(R Z4985 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z6062 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7594 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3615⟩,⟨⟨Z476,(R Z5266 u124 124),Z476,Z476⟩,⟨Z1392,Z6618,Z1392,Z1392⟩,(R u112 Z2435 112),Z3868⟩,⟨⟨(R u7 Z713 7),(R Z5445 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,(R u120 (R u116 Z2910 116) 120),(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4839 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5742 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1986 7),(R Z7252 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3413⟩,⟨⟨(R u71 Z332 71),Z5021,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z6190,Z1222,Z1222⟩,⟨(R u108 Z2222 108),Z7713,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3665⟩,⟨⟨Z519,(R Z5306 u115 115),Z519,Z519⟩,⟨Z1553,Z6737,Z1553,Z1553⟩,(R u112 (R u108 Z2498 108) 112),(R Z4012 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5486 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,Z6987,Z1768,Z1768⟩,(R u121 Z2957 121),Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4687 u114 114) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z827 1),(R Z5619 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7071,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4893 u76 76) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1092 54),(R Z5833 u124 124),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2053 u56 56),Z7415,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3470⟩,⟨⟨(R u71 Z368 71),Z5214,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6374,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2342 u125 125),Z3753⟩,⟨⟨(R u93 Z641 93),(R (R Z5361 u100 100) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1604,Z6811,Z1604,Z1604⟩,Z2758,Z4209⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4772 u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z5671 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1914,Z7122,Z1914,Z1914⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z290,Z4944,Z290,Z290⟩,⟨(R u7 Z1141 7),Z5982,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z7494,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R Z5249 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R Z6538 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2415,Z3835⟩,⟨⟨Z683,(R Z5395 u124 124),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2843,Z4283⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4797 u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5711 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1961,Z7164,Z1961,Z1961⟩,Z3359⟩,⟨⟨(R u71 Z318 71),(R (R Z4996 u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z6090,Z1182,Z1182⟩,⟨(R u108 Z2177 108),Z7607,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3627⟩,⟨⟨(R Z489 u76 76),Z5273,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1425 84),Z6642,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2443,Z3882⟩,⟨⟨(R u7 Z720 7),(R Z5458 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z6920,Z1726,Z1726⟩,(R u57 Z2939 57),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4848 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,(R Z5762 u114 114),Z1030,Z1030⟩,⟨(R u7 Z1993 7),Z7272,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3427⟩,⟨⟨(R u7 Z336 7),(R Z5043 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6214,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2226,(R Z7745 u28 28),Z2226,Z2226⟩,Z3690⟩,⟨⟨(R Z543 u76 76),Z5316,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1578,Z6742,Z1578,Z1578⟩,(R u57 Z2524 57),(R (R Z4026 u76 76) u114 114)⟩,⟨⟨Z770,(R (R Z5501 u115 115) u124 124),Z770,Z770⟩,⟨Z1787,(R Z6996 u28 28),Z1787,Z1787⟩,(R (R u121 Z2964 121) u125 125),Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4704 u115 115) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5630 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z7076,Z1893,Z1893⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4921,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5858 u114 114) u124 124),Z1108,Z1108⟩,⟨(R u120 Z2059 120),(R Z7434 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3489⟩,⟨⟨Z387,Z5221,Z387,Z387⟩,⟨Z1328,Z6418,Z1328,Z1328⟩,(R u126 (R u112 Z2377 112) 126),Z3763⟩,⟨⟨Z653,(R Z5367 u114 114),Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6832,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2769 u118 118) u125 125),Z4223⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4776 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5678 u100 100) u124 124),Z917,Z917⟩,⟨Z1923,(R Z7130 u28 28),Z1923,Z1923⟩,Z3321⟩,⟨⟨Z294,Z4951,Z294,Z294⟩,⟨(R u7 Z1148 7),Z5998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R Z7568 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3564⟩,⟨⟨(R u65 Z431 65),(R (R Z5256 u100 100) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z6566 u28 28),Z1375,Z1375⟩,(R Z2426 u48 48),Z3858⟩,⟨⟨(R Z699 u94 94),(R Z5408 u115 115),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2853 120),(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4809 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),Z5717,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u118 118),Z7189,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R Z5006 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6126,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2207,Z7636,Z2207,Z2207⟩,Z3645⟩,⟨⟨Z493,(R Z5286 u114 114),Z493,Z493⟩,⟨(R u93 Z1485 93),Z6670,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u112 (R u108 Z2481 108) 112),Z3931⟩,⟨⟨(R u71 Z733 71),(R Z5467 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,Z6940,Z1756,Z1756⟩,(R u57 Z2947 57),(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z156,(R (R Z4857 u76 76) u124 124),Z156,Z156⟩,⟨(R u93 Z1051 93),(R Z5775 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2007 71),Z7300,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3437⟩,⟨⟨(R u7 Z340 7),Z5053,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z6270,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7753 u28 28),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3707⟩,⟨⟨Z548,(R Z5340 u100 100),Z548,Z548⟩,⟨(R u93 Z1582 93),Z6756,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u54 Z2567 54),(R Z4046 u76 76)⟩,⟨⟨(R Z783 u48 48),(R Z5587 u100 100),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1791,Z7039,Z1791,Z1791⟩,(R u57 Z3020 57),(R Z4571 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4739 u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5648 u124 124),Z859,Z859⟩,⟨Z1897,Z7084,Z1897,Z1897⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z270,Z4926,Z270,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5868 u115 115) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u120 Z2072 120),(R Z7448 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3503⟩,⟨⟨(R u1 Z396 1),Z5238,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1340 u94 94),(R Z6494 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u126 (R u112 Z2386 112) 126),Z3803⟩,⟨⟨(R Z673 u30 30),Z5374,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1640,(R Z6843 u28 28),Z1640,Z1640⟩,(R u62 (R u54 Z2781 54) 62),(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4783 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R (R Z5694 u100 100) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z7140,Z1931,Z1931⟩,Z3337⟩,⟨⟨(R u7 Z304 7),Z4962,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z6018,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7589 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3579⟩,⟨⟨Z453,Z5260,Z453,Z453⟩,⟨Z1386,Z6582,Z1386,Z1386⟩,(R u112 Z2430 112),Z3862⟩,⟨⟨(R Z704 u94 94),(R Z5431 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),Z6892,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2860 120),(R Z4351 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4833 u76 76) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5730 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1976 u118 118),(R Z7217 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R Z5015 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),Z6142,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2217 108),(R Z7692 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3656⟩,⟨⟨Z503,(R Z5299 u114 114),Z503,Z503⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6724,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u112 Z2489 112),(R Z3988 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5477,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6972 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z2952 121),(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4866 u76 76) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1060 93),Z5785,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),Z7346,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3445⟩,⟨⟨(R u7 Z344 7),Z5198,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z6318,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7798,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3715⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5346 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1589,Z6772,Z1589,Z1589⟩,Z2629,Z4079⟩,⟨⟨(R u112 Z800 112),(R (R Z5596 u100 100) u124 124),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R Z1816 u100 100) u115 115),Z7045,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R u57 Z3030 57),(R Z4614 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4643 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5612 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z7065,Z1831,Z1831⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5827 u114 114),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z7378,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3454⟩,⟨⟨(R u71 Z365 71),(R Z5210 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6346,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2330,Z3737⟩,⟨⟨(R u93 Z628 93),(R Z5355 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1595 93),(R Z6796 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2735,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4749 u76 76) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R (R Z5666 u100 100) u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1903,Z7102,Z1903,Z1903⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z287,Z4933,Z287,Z287⟩,⟨(R u7 Z1135 7),Z5970,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z7468,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3521⟩,⟨⟨(R u65 Z418 65),Z5246,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),Z6522,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u126 Z2394 126),Z3825⟩,⟨⟨Z679,Z5386,Z679,Z679⟩,⟨(R (R Z1658 u94 94) u128 128),Z6864,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2836,Z4272⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4791 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R (R Z5703 u100 100) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1954,Z7153,Z1954,Z1954⟩,Z3353⟩,⟨⟨(R u7 Z315 7),Z4987,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z6074,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),(R Z7596 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3616⟩,⟨⟨Z486,Z5267,Z486,Z486⟩,⟨Z1393,Z6626,Z1393,Z1393⟩,(R u112 Z2437 112),Z3875⟩,⟨⟨(R u7 Z714 7),(R (R Z5448 u100 100) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,Z6898,Z1714,Z1714⟩,(R u120 (R u116 Z2911 116) 120),Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5745 u115 115) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1987 7),Z7265,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3422⟩,⟨⟨(R u71 Z333 71),(R Z5030 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),(R Z6194 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2223 108),(R Z7741 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3668⟩,⟨⟨Z535,(R Z5308 u124 124),Z535,Z535⟩,⟨Z1560,(R Z6738 u28 28),Z1560,Z1560⟩,(R (R u112 Z2504 112) u128 128),(R Z4014 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5495 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R Z6993 u28 28),Z1770,Z1770⟩,(R u121 Z2961 121),(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4691 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z5621,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z7072 u28 28),Z1871,Z1871⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1095 54),Z5834,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7416,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3471⟩,⟨⟨(R u71 Z369 71),(R Z5216 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6382,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2344 u125 125),Z3754⟩,⟨⟨(R u93 Z644 93),(R Z5362 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1606,Z6813,Z1606,Z1606⟩,Z2761,Z4211⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4773 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R (R Z5674 u100 100) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,Z7123,Z1919,Z1919⟩,Z3317⟩,⟨⟨Z291,(R Z4946 u114 114),Z291,Z291⟩,⟨(R u7 Z1143 7),Z5986,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z7541,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3548⟩,⟨⟨(R u65 Z427 65),(R Z5250 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z6542 u28 28),Z1369,Z1369⟩,Z2417,Z3839⟩,⟨⟨Z689,Z5396,Z689,Z689⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2848 u56 56),Z4284⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4798 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z5713,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1963,Z7166,Z1963,Z1963⟩,Z3372⟩,⟨⟨(R u71 Z319 71),(R Z4998 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,Z6102,Z1184,Z1184⟩,⟨Z2187,Z7609,Z2187,Z2187⟩,Z3641⟩,⟨⟨(R Z490 u76 76),Z5276,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1431 84),Z6650,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2444,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5459 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z6925,Z1729,Z1729⟩,(R u57 Z2940 57),Z4455⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),Z5764,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),Z7273,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3428⟩,⟨⟨(R u7 Z337 7),(R Z5046 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),Z6222,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2233,(R Z7747 u28 28),Z2233,Z2233⟩,Z3691⟩,⟨⟨(R Z544 u76 76),(R Z5321 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1579 u29 29),Z6743,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u121 Z2550 121),(R (R Z4030 u76 76) u115 115)⟩,⟨⟨Z779,(R Z5502 u115 115),Z779,Z779⟩,⟨Z1788,Z7002,Z1788,Z1788⟩,(R u126 (R u121 Z2997 121) 126),(R Z4547 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4707 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5639 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z7077,Z1894,Z1894⟩,Z3211⟩,⟨⟨Z247,Z4922,Z247,Z247⟩,⟨Z1114,(R Z5859 u114 114),Z1114,Z1114⟩,⟨(R u120 (R u112 Z2064 112) 120),Z7436,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3491⟩,⟨⟨(R u1 Z389 1),(R Z5235 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z6430,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u126 Z2380 126),Z3776⟩,⟨⟨Z654,(R Z5368 u115 115),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2770 u118 118) u125 125),(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4778 u76 76) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z5679 u100 100),Z928,Z928⟩,⟨Z1924,(R Z7132 u28 28),Z1924,Z1924⟩,Z3323⟩,⟨⟨Z295,Z4953,Z295,Z295⟩,⟨(R u7 Z1149 7),Z6002,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z7578 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3566⟩,⟨⟨Z436,(R Z5257 u100 100),Z436,Z436⟩,⟨Z1376,Z6570,Z1376,Z1376⟩,Z2427,Z3859⟩,⟨⟨(R Z701 u94 94),(R (R Z5410 u115 115) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2854 120),Z4298⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4811 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z5719 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u118 118),(R Z7192 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3380⟩,⟨⟨(R u71 Z324 71),Z5008,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),(R Z6130 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2209,(R Z7644 u28 28),Z2209,Z2209⟩,Z3647⟩,⟨⟨Z496,Z5288,Z496,Z496⟩,⟨(R u93 Z1487 93),Z6678,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u112 Z2482 112),Z3939⟩,⟨⟨(R u71 Z736 71),Z5469,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6961 u28 28),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4860 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1053,(R (R Z5777 u114 114) u124 124),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z7301,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3439⟩,⟨⟨(R u7 Z341 7),Z5195,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),Z6294,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z7754 u28 28),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3708⟩,⟨⟨Z551,Z5342,Z551,Z551⟩,⟨(R u93 Z1583 93),Z6757,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u54 Z2579 54),Z4055⟩,⟨⟨(R u112 Z788 112),(R Z5589 u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1813 u100 100),Z7040,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3021 57),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4740 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5654 u100 100),Z864,Z864⟩,⟨Z1898,Z7090,Z1898,Z1898⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z271,Z4927,Z271,Z271⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5871 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z7454,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3505⟩,⟨⟨(R u1 Z398 1),Z5239,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z6502,Z1341,Z1341⟩,(R u126 (R u112 Z2388 112) 126),Z3805⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5376 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1649,(R Z6845 u28 28),Z1649,Z1649⟩,(R u62 (R u54 Z2789 54) 62),Z4263⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4784 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z7145,Z1937,Z1937⟩,Z3339⟩,⟨⟨(R u7 Z306 7),(R Z4979 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z6026,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7590 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3609⟩,⟨⟨Z456,(R Z5262 u114 114),Z456,Z456⟩,⟨Z1388,Z6602,Z1388,Z1388⟩,(R u112 Z2431 112),Z3863⟩,⟨⟨Z705,Z5433,Z705,Z705⟩,⟨(R u65 Z1703 65),Z6893,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2865,Z4354⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4834 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5738 u114 114) u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1977,Z7220,Z1977,Z1977⟩,Z3386⟩,⟨⟨(R u71 Z329 71),Z5017,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),Z6146,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2219 108),Z7698,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3658⟩,⟨⟨Z514,(R (R Z5301 u114 114) u124 124),Z514,Z514⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6731,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u112 (R u108 Z2491 108) 112),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5482 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6975,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2953 121),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4867 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1067 93),(R Z5791 u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2018 71),(R Z7355 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3446⟩,⟨⟨(R u71 Z361 71),Z5199,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z6322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7800,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z599,Z5348,Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z6783 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2632,Z4084⟩,⟨⟨(R u112 Z804 112),Z5598,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1817 u115 115),Z7046,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u57 Z3031 57),(R Z4615 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4675 u114 114) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5613,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7068,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R Z3069 u115 115) u124 124)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4890 u76 76) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5830 u115 115) u124 124),Z1088,Z1088⟩,⟨Z2030,Z7404,Z2030,Z2030⟩,Z3458⟩,⟨⟨(R u71 Z366 71),Z5211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6362 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2336,Z3741⟩,⟨⟨(R u93 Z631 93),(R (R Z5357 u100 100) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1597,(R Z6808 u28 28),Z1597,Z1597⟩,(R Z2745 u61 61),Z4191⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4750 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z5668 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1905,(R Z7118 u28 28),Z1905,Z1905⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z288,Z4936,Z288,Z288⟩,⟨(R u7 Z1137 7),Z5974,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z7469,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R Z5247 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z6530,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2401,Z3830⟩,⟨⟨Z680,(R Z5391 u114 114),Z680,Z680⟩,⟨Z1659,Z6866,Z1659,Z1659⟩,Z2838,Z4275⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4793 u76 76) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5707 u100 100) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1957,Z7155,Z1957,Z1957⟩,Z3355⟩,⟨⟨(R u7 Z316 7),(R Z4991 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z6078,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2173 108),Z7598,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3619⟩,⟨⟨(R Z487 u76 76),Z5269,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1421,Z6630,Z1421,Z1421⟩,Z2438,Z3880⟩,⟨⟨(R u7 Z716 7),(R (R Z5452 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z6900,Z1723,Z1723⟩,(R u120 (R u116 Z2923 116) 120),Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4845 u76 76) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5748 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1990 7),Z7267,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3424⟩,⟨⟨Z334,(R Z5031 u115 115),Z334,Z334⟩,⟨(R u120 Z1224 120),Z6202,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2224 108),(R Z7742 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3670⟩,⟨⟨(R Z540 u76 76),Z5309,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1562,Z6740,Z1562,Z1562⟩,(R u57 Z2509 57),(R Z4018 u76 76)⟩,⟨⟨Z758,(R Z5498 u114 114),Z758,Z758⟩,⟨Z1771,(R Z6994 u28 28),Z1771,Z1771⟩,(R u121 Z2962 121),(R Z4532 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4695 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5623 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z7074,Z1879,Z1879⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4899 u76 76) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5837 u124 124),Z1103,Z1103⟩,⟨(R (R Z2055 u48 48) u56 56),Z7418,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3472⟩,⟨⟨(R u71 Z370 71),(R Z5217 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6406,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2345 u125 125),Z3756⟩,⟨⟨Z647,Z5363,Z647,Z647⟩,⟨Z1614,(R Z6819 u28 28),Z1614,Z1614⟩,(R (R Z2766 u118 118) u125 125),Z4212⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4774 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R (R Z5675 u100 100) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1920,(R Z7128 u28 28),Z1920,Z1920⟩,Z3318⟩,⟨⟨Z292,Z4948,Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5990 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z7547,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3550⟩,⟨⟨(R u65 Z428 65),(R (R Z5252 u100 100) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R Z6550 u28 28),Z1372,Z1372⟩,(R Z2423 u48 48),Z3840⟩,⟨⟨Z693,(R Z5404 u114 114),Z693,Z693⟩,⟨Z1680,Z6886,Z1680,Z1680⟩,(R Z2849 u56 56),(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4801 u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5715 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1965,Z7175,Z1965,Z1965⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R (R Z5000 u100 100) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z6110,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,Z7612,Z2189,Z2189⟩,Z3642⟩,⟨⟨Z491,(R Z5279 u114 114),Z491,Z491⟩,⟨(R (R Z1443 u76 76) u124 124),Z6654,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2446,Z3915⟩,⟨⟨(R u7 Z723 7),Z5460,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z6926,Z1734,Z1734⟩,(R u57 Z2941 57),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4853 u76 76) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5766 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z7275,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3430⟩,⟨⟨(R u7 Z338 7),(R (R Z5049 u115 115) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z6246,Z1235,Z1235⟩,⟨Z2234,(R Z7749 u28 28),Z2234,Z2234⟩,Z3692⟩,⟨⟨Z545,Z5323,Z545,Z545⟩,⟨(R u93 Z1580 93),Z6745,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u121 Z2551 121),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R Z780 u48 48),(R Z5504 u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1789,Z7017,Z1789,Z1789⟩,(R u126 (R u121 Z2998 121) 126),Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4715 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5643 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z7079,Z1895,Z1895⟩,Z3231⟩,⟨⟨Z268,Z4924,Z268,Z268⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5862 u114 114) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z7437,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3498⟩,⟨⟨(R u1 Z392 1),Z5236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z6446,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u126 Z2382 126),Z3784⟩,⟨⟨Z657,Z5369,Z657,Z657⟩,⟨Z1637,(R Z6840 u28 28),Z1637,Z1637⟩,(R u62 (R u54 Z2777 54) 62),(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4780 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R (R Z5681 u100 100) u114 114),Z932,Z932⟩,⟨Z1925,(R Z7134 u28 28),Z1925,Z1925⟩,Z3326⟩,⟨⟨Z296,Z4955,Z296,Z296⟩,⟨(R u71 Z1158 71),Z6006,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z7581,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570⟩,⟨⟨Z440,Z5258,Z440,Z440⟩,⟨Z1379,Z6574,Z1379,Z1379⟩,(R u112 Z2428 112),Z3860⟩,⟨⟨(R Z702 u94 94),(R Z5413 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z6890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2855 120),Z4300⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4826 u76 76) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5726 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1974 u118 118),Z7194,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),Z5011,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),Z6134,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2210 u44 44),Z7668,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3649⟩,⟨⟨Z499,Z5291,Z499,Z499⟩,⟨(R u93 Z1490 93),Z6706,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u112 (R u108 Z2485 108) 112),(R Z3955 u115 115)⟩,⟨⟨(R u71 Z739 71),(R Z5475 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u100 100),Z6964,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2949 121),(R Z4477 u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z4862 u76 76) u114 114),Z163,Z163⟩,⟨(R u93 Z1054 93),(R Z5778 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),(R Z7322 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3441⟩,⟨⟨(R u7 Z342 7),(R Z5196 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z6306,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,(R Z7760 u28 28),Z2295,Z2295⟩,Z3710⟩,⟨⟨Z557,Z5343,Z557,Z557⟩,⟨Z1586,Z6759,Z1586,Z1586⟩,(R (R Z2584 u52 52) u58 58),Z4060⟩,⟨⟨(R u112 Z794 112),(R (R Z5592 u100 100) u114 114),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7042,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u57 Z3022 57),(R Z4583 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4743 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5657 u100 100) u114 114),Z873,Z873⟩,⟨Z1899,Z7096,Z1899,Z1899⟩,Z3255⟩,⟨⟨Z272,Z4928,Z272,Z272⟩,⟨(R (R Z1128 u94 94) u118 118),Z5954,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z7461,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3506⟩,⟨⟨(R u1 Z401 1),(R Z5241 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1355,Z6506,Z1355,Z1355⟩,(R u126 (R u112 Z2390 112) 126),Z3818⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5378,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1653 u94 94),(R Z6847 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4786 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R (R Z5697 u100 100) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u54 Z1940 54),Z7147,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3341⟩,⟨⟨(R u7 Z309 7),Z4980,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z6030,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7591 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3611⟩,⟨⟨Z459,(R Z5263 u115 115),Z459,Z459⟩,⟨Z1389,Z6606,Z1389,Z1389⟩,(R u112 Z2433 112),Z3864⟩,⟨⟨(R u7 Z707 7),Z5439,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6894,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2866,Z4356⟩⟩,⟨⟨⟨Z88,(R (R Z4836 u76 76) u124 124),Z88,Z88⟩,⟨(R u84 Z1013 84),(R Z5739 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),Z7241,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R Z5019 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1220 84),Z6150,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2220 108),Z7707,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3661⟩,⟨⟨Z515,(R Z5302 u114 114),Z515,Z515⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6733,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u112 (R u108 Z2493 108) 112),(R (R Z4003 u76 76) u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5483 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z6982 u28 28),Z1765,Z1765⟩,(R u121 Z2955 121),(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4877 u76 76) u114 114),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1072,(R Z5803 u114 114),Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z7370,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3449⟩,⟨⟨(R u71 Z362 71),(R Z5202 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6326,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3722⟩,⟨⟨(R Z620 u29 29),(R Z5352 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),Z6785,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2633,Z4091⟩,⟨⟨(R Z805 u76 76),(R Z5602 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,Z7048,Z1819,Z1819⟩,(R u57 Z3032 57),(R Z4627 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25924 ok25924)
