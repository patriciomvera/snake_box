import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s12131 : Store4 := (node (node (node (node (node (lf 155653) (lf 16107839688) (lf 1080963973643681799) (lf 13422559304)) (node (lf 12617678988) (lf 195719848542276) (lf 1053968763756265496) (lf 1130496974085505032)) (node (lf 6936768500368374268044) (lf 1728691) (lf 8855337974269622157364) (lf 138004682096702)) (node (lf 35738356244535) (lf 3326247) (lf 1035930175722389562) (lf 35738356244535))) (node (node (lf 2483200005) (lf 1761367) (lf 11543085080) (lf 136347495694420)) (node (lf 55528894341157) (lf 1876169) (lf 8633895976193365557292) (lf 137999849668630)) (node (lf 62126769446957) (lf 2039929) (lf 900819985864589366) (lf 936823494652968968)) (node (lf 15235375299) (lf 3375425) (lf 125356808634426) (lf 15235375299))) (node (node (lf 9887652990688889487364) (lf 66526426865737) (lf 1035930175722176536) (lf 1117010363385905238)) (node (lf 10847144907794593103878) (lf 1974509) (lf 8633977040986658373676) (lf 16844898330)) (node (lf 169328347856932) (lf 3260675) (lf 1035927976699134006) (lf 972868784883220518)) (node (lf 1646665) (lf 3359063) (lf 126450682986560) (lf 1646665))) (node (node (lf 10182981059645083369476) (lf 794709) (lf 13422362648) (lf 15435874400)) (node (lf 828759099600830600) (lf 17248952559) (lf 125355869110316) (lf 1130514568553513002)) (node (lf 135252212596902) (lf 3293455) (lf 8855464076158700388406) (lf 1071975465952673854)) (node (lf 15906513037) (lf 3359091) (lf 1053967664244621376) (lf 15906513037)))) (node (node (node (lf 286739) (lf 5839151171) (lf 1080989262411497483) (lf 1026938369496236116)) (node (lf 3422855203) (lf 61029808136231) (lf 15704342552) (lf 137997836861448)) (node (lf 8707709974640019669132) (lf 2023543) (lf 8412679166894570913844) (lf 16845094982)) (node (lf 175926223028272) (lf 3391789) (lf 8412679170193105797178) (lf 175926223028272))) (node (node (lf 13221666949) (lf 135254427492562) (lf 963869282075574296) (lf 1080989262411497556)) (node (lf 10773348923200854310916) (lf 1117024664420122824) (lf 837764094328520748) (lf 138001863180310)) (node (lf 11216124835161333678096) (lf 25233924184) (lf 1026920777310011446) (lf 972878684514615316)) (node (lf 55530236715075) (lf 3522881) (lf 128655343566906) (lf 55530236715075))) (node (node (lf 1140957193) (lf 66526426767385) (lf 109955995140120) (lf 8634112172065223917654)) (node (lf 11879637157) (lf 1941677) (lf 1035922479140995116) (lf 138004682096666)) (node (lf 9002857885867424759956) (lf 3482023) (lf 8412679167994082541622) (lf 972874282441359408)) (node (lf 44535120437257) (lf 3457381) (lf 688192) (lf 44535120437257))) (node (node (lf 47830433718291) (lf 6913040483) (lf 131948912214040) (lf 1117024657037197408)) (node (lf 90068884532267569981440010) (lf 17248952529) (lf 136350985551916) (lf 138001058758704)) (node (lf 136351858475188) (lf 3293463) (lf 128655075131446) (lf 136351858475188)) (node (lf 129755929673868) (lf 3408249) (lf 15704342592) (lf 129755929673868)))) (node (node (node (lf 1597573) (lf 14698602707) (lf 837764092583575576) (lf 1117010363385823316)) (node (lf 11476967587) (lf 16040911015) (lf 8855247897879028072492) (lf 1130496974353940492)) (node (lf 4228259887) (lf 7986798679) (lf 126455917625396) (lf 138002668699728)) (node (lf 1597507) (lf 3391797) (lf 117660227125306) (lf 1597507))) (node (node (lf 581639) (lf 66526426882133) (lf 963870381587218456) (lf 15435874388)) (node (lf 11611185285) (lf 1630363545428901930) (lf 8855274919476792344620) (lf 16845094934)) (node (lf 3959857203) (lf 2056429) (lf 12214337590) (lf 972874282441244694)) (node (lf 11953868501719538221060) (lf 3211591) (lf 963880277192015936) (lf 11953868501719538221060))) (node (node (lf 1812111379) (lf 16644776136) (lf 126450682822680) (lf 136353804124246)) (node (lf 12416508041) (lf 61030076833839) (lf 8412679162496524402732) (lf 1130496976098770982)) (node (lf 30239992635415) (lf 3211529) (lf 117659958689846) (lf 107756837699646)) (node (lf 12175328519692063694858) (lf 3391851) (lf 1080981565829988416) (lf 12175328519692063694858))) (node (node (lf 13745439023113) (lf 7181459523) (lf 14362001432) (lf 128658162139236)) (node (lf 1053944578930204834) (lf 679987) (lf 8855256909476329340980) (lf 138002266783818)) (node (lf 137451571470514) (lf 3195173) (lf 1035930175722225722) (lf 137451571470514)) (node (lf 5302214727) (lf 3506553) (lf 109957605916744) (lf 5302214727)))) (node (node (node (lf 872488965) (lf 5704933445) (lf 1026915279751708696) (lf 125351037239380)) (node (lf 1351717) (lf 2040039) (lf 819749695819005996) (lf 137998641578004)) (node (lf 4228243495) (lf 16577781975) (lf 8412553067204515938358) (lf 792708305369038856)) (node (lf 6644392003) (lf 3391803) (lf 1026922976333529146) (lf 6644392003))) (node (node (lf 106507) (lf 66526426882073) (lf 12214255640) (lf 16107044948)) (node (lf 1368103) (lf 9224435015574619766954) (lf 1053936877918748716) (lf 138000520839194)) (node (lf 12550840499) (lf 17249009904) (lf 963870381587464246) (lf 972867685371592740)) (node (lf 56630687948871) (lf 3342667) (lf 13422362688) (lf 56630687948871))) (node (node (lf 29138736029715) (lf 16779010258) (lf 963880277192015896) (lf 8634112174264247173210)) (node (lf 1351817) (lf 1974385) (lf 981879283209945132) (lf 137999850127398)) (node (lf 11437512780695877238806) (lf 3162383) (lf 1080963973644025910) (lf 118753161953342)) (node (lf 128657491845314) (lf 3375473) (lf 131948912312384) (lf 128657491845314))) (node (node (lf 1261056275853246472) (lf 15504007363) (lf 1035953265466703896) (lf 136354877866086)) (node (lf 26941055131661) (lf 2023603) (lf 8855274923874838855732) (lf 16844898366)) (node (lf 1548475) (lf 3211559) (lf 8855337977568157040698) (lf 1548475)) (node (lf 7449862223) (lf 3416479) (lf 8486466154184659615816) (lf 7449862223))))) (node (node (node (node (lf 286725) (lf 1728595) (lf 1080963973643681803) (lf 8855491107652069310536)) (node (lf 1335331) (lf 195719848542244) (lf 1080990361923141656) (lf 137997836599304)) (node (lf 8707709976289488486564) (lf 9224480056518695862450) (lf 963869282075836468) (lf 1130534361507938372)) (node (lf 1432179870104240174) (lf 3195179) (lf 1053944574500307002) (lf 1432179870104240174))) (node (node (lf 4630814725) (lf 52232641372183) (lf 819754091852234776) (lf 786516)) (node (lf 55528357404677) (lf 2040049) (lf 8855256905078282829868) (lf 138000118136854)) (node (lf 62126769446929) (lf 206716307161176) (lf 100061195796534) (lf 972852292208803848)) (node (lf 1017928978064244931) (lf 3408193) (lf 8634112156672061128762) (lf 1017928978064244931))) (node (node (lf 1417357) (lf 66526426865689) (lf 1053944574500093976) (lf 8486529212276024311894)) (node (lf 10847144912192639614982) (lf 16175177901) (lf 963864884029325356) (lf 138002265882650)) (node (lf 169328347856916) (lf 3293443) (lf 1053942375477051446) (lf 1071947978161766438)) (node (lf 44535120453701) (lf 3277151) (lf 128649974677568) (lf 44535120453701))) (node (node (lf 12147925139) (lf 53332690034775) (lf 125351037141016) (lf 1080992560946430048)) (node (lf 1400875) (lf 16175194289) (lf 126455380754476) (lf 1130517867088445482)) (node (lf 12416639157) (lf 3277077) (lf 125356540198966) (lf 12416639157)) (node (lf 15906414733) (lf 3391859) (lf 15301640256) (lf 15906414733)))) (node (node (node (lf 548899) (lf 5839151123) (lf 15435874315) (lf 1035945568885194836)) (node (lf 2886000675) (lf 13208400242012121219142) (lf 6715425585324827770924) (lf 137998104707084)) (node (lf 8707709976289488437388) (lf 8121147495) (lf 8855401024664405458996) (lf 138004682096710)) (node (lf 21475369022) (lf 3178801) (lf 8486466146488078221370) (lf 21475369022))) (node (node (lf 73735) (lf 16510542034) (lf 1035926877187244056) (lf 15301640276)) (node (lf 11611185315) (lf 61030076604459) (lf 7896044227642150830124) (lf 16844898326)) (node (lf 16174686381) (lf 2056427) (lf 1035927976698970166) (lf 765702099425329174)) (node (lf 55531042021443) (lf 3547567) (lf 131953878499386) (lf 55531042021443))) (node (node (lf 3288473609) (lf 136354006221000) (lf 5637668888) (lf 126458199326806)) (node (lf 12416508069) (lf 1957999) (lf 1080958476085788716) (lf 1130496975964553252)) (node (lf 9002857884217955877012) (lf 3514795) (lf 8486466144289054965814) (lf 1071953475719905328)) (node (lf 972891882211803272) (lf 3539301) (lf 1026938369496236096) (lf 972891882211803272))) (node (node (lf 47832447000599) (lf 7181475939) (lf 688152) (lf 16107044960)) (node (lf 102266125508770) (lf 974947) (lf 819754093865517108) (lf 138000520953904)) (node (lf 34638576050203) (lf 3490073) (lf 131953610063926) (lf 34638576050203)) (node (lf 129756332327052) (lf 3424633) (lf 16107044928) (lf 129756332327052)))) (node (node (node (lf 1597587) (lf 14430134467) (lf 900814488306286616) (lf 1026940568519524436)) (node (lf 11476983971) (lf 1108016365720846502) (lf 98967589650476) (lf 137998105034764)) (node (lf 7449485359) (lf 7986798647) (lf 128654940913716) (lf 138004682096734)) (node (lf 4765294659) (lf 3522869) (lf 981886979791339578) (lf 4765294659))) (node (node (lf 9739988966106397196292) (lf 53332287348809) (lf 1026920777309929496) (lf 1080992560946430036)) (node (lf 15369347237) (lf 1630361895557480490) (lf 102266124582956) (lf 138004682096662)) (node (lf 3959873587) (lf 2056381) (lf 900819986669961270) (lf 118759604551702)) (node (lf 13490495683) (lf 3227975) (lf 1035937872303685696) (lf 13490495683))) (node (node (lf 1812127763) (lf 6107521051) (lf 128649974513688) (lf 1026940568519573594)) (node (lf 1515687) (lf 131957436268774) (lf 8634040091381441675308) (lf 137999849865254)) (node (lf 34638307581975) (lf 3227913) (lf 981884780768084022) (lf 936856480001851454)) (node (lf 14698504387) (lf 3441003) (lf 14630469696) (lf 14698504387))) (node (node (lf 1261056275853262868) (lf 15772459235) (lf 125351037239320) (lf 131956697071716)) (node (lf 128655344099490) (lf 1666396739890462770) (lf 837768492375031860) (lf 16845832286)) (node (lf 1126003273486450858) (lf 3227941) (lf 1053944574500143162) (lf 1126003273486450858)) (node (lf 6375989323) (lf 3539321) (lf 1117002666804412488) (lf 6375989323)))) (node (node (node (lf 1409359877) (lf 5704933397) (lf 1035922479140667416) (lf 126450683084884)) (node (lf 29140078338083) (lf 1892553) (lf 7896026213243641315372) (lf 1130496974890811412)) (node (lf 7449468967) (lf 16577781943) (lf 8633913996089433210934) (lf 972878683709308936)) (node (lf 13624713411) (lf 3473723) (lf 1080966172667281466) (lf 13624713411))) (node (node (lf 221195) (lf 53332287332425) (lf 102260219002904) (lf 16643981396)) (node (lf 56628540137507) (lf 15906726117) (lf 11543248940) (lf 16845832218)) (node (lf 12148170915) (lf 3162371) (lf 981884780365381686) (lf 1071946878650138660)) (node (lf 98530627489893313900199942) (lf 3342673) (lf 117653516222528) (lf 98530627489893313900199942))) (node (node (lf 46730922074131) (lf 16779010250) (lf 109957605818392) (lf 128657491050586)) (node (lf 1515697) (lf 202317723713616) (lf 1080958476085887020) (lf 138001058709546)) (node (lf 1107986675685277862) (lf 3211535) (lf 12214599734) (lf 972888576092618814)) (node (lf 14027415693) (lf 3457393) (lf 136347495694400) (lf 14027415693))) (node (node (lf 1270046982567772170) (lf 15504007331) (lf 1053967664244621336) (lf 136355146301546)) (node (lf 26941055082509) (lf 2056403) (lf 102266661453876) (lf 138002265882686)) (node (lf 12685058221) (lf 3227943) (lf 963872580610719802) (lf 12685058221)) (node (lf 1712209) (lf 3383707) (lf 8634040106774604464200) (lf 1712209))))) (node (node (node (node (lf 548869) (lf 5839167571) (lf 117653516058631) (lf 136352864600136)) (node (lf 2617548835) (lf 9003074083391570215076) (lf 15435874328) (lf 1130514566271811592)) (node (lf 8707655931444491223180) (lf 2007269) (lf 1035926877187506228) (lf 138002265882694)) (node (lf 1432179320012849198) (lf 3244331) (lf 1080966172667183162) (lf 1432179320012849198))) (node (node (lf 9463472261) (lf 103367511432038939215151174) (lf 98960341893144) (lf 1035953265466703956)) (node (lf 10773132750418740527108) (lf 1974473) (lf 100067101294636) (lf 138000520839190)) (node (lf 11215908654132681342992) (lf 25233924214) (lf 963870381587300406) (lf 1071931485487349768)) (node (lf 1613893) (lf 3440961) (lf 126456320278586) (lf 1613893))) (node (node (lf 385041) (lf 66526963769417) (lf 1080966172666970136) (lf 8634103164865969160278)) (node (lf 15503646887) (lf 1941733) (lf 981879282807242796) (lf 138002668584986)) (node (lf 169328347742228) (lf 3318163) (lf 1080963973643927606) (lf 972870983906476074)) (node (lf 40136939708425) (lf 3318163) (lf 131948912214080) (lf 40136939708425))) (node (node (lf 12147925125) (lf 1576312652513886286) (lf 126450682986520) (lf 1117021358502264928)) (node (lf 58827831877675) (lf 132507191877809) (lf 128654404042796) (lf 138000118562858)) (node (lf 136901614297269) (lf 3162391) (lf 8855473083357955145782) (lf 136901614297269)) (node (lf 129756332376260) (lf 3252619) (lf 1053968763756265536) (lf 129756332376260)))) (node (node (node (lf 77978150488493595035746308) (lf 6107586627) (lf 810742494416699416) (lf 1053959967663112276)) (node (lf 3422871587) (lf 13208400242012121219110) (lf 7379508371979579588652) (lf 137998104739852)) (node (lf 3288719403) (lf 8121147479) (lf 12080382004) (lf 138002266046538)) (node (lf 175926223028272) (lf 3211569) (lf 8634040099078023069754) (lf 175926223028272))) (node (node (lf 188423) (lf 53332287348821) (lf 1080962874132037656) (lf 1053968763756265556)) (node (lf 12148056227) (lf 1630363545429098570) (lf 8486340038001930223660) (lf 138002265882646)) (node (lf 1466419) (lf 2056411) (lf 1053942375476887606) (lf 972867685371379734)) (node (lf 55531042054213) (lf 3178821) (lf 136351925076026) (lf 55531042054213))) (node (node (lf 5435957257) (lf 16644776150) (lf 117653516058648) (lf 128657222615126)) (node (lf 1368229) (lf 62129856929895) (lf 1116987273641623596) (lf 137999715909668)) (node (lf 9002857885867424645268) (lf 3383707) (lf 8634040096878999814198) (lf 118759604551742)) (node (lf 1663051) (lf 3457383) (lf 1035945568885194816) (lf 1663051))) (node (node (lf 10256632912558071889926) (lf 6778806339) (lf 117654187327512) (lf 16643981408)) (node (lf 128654404575394) (lf 974899) (lf 7896026217641687826484) (lf 138000521216048)) (node (lf 1414164371814629418) (lf 3195163) (lf 136351656640566) (lf 1414164371814629418)) (node (lf 5436465223) (lf 3449251) (lf 16643981376) (lf 5436465223)))) (node (node (node (lf 1597603) (lf 14698569923) (lf 94563637493784) (lf 1053962166686400596)) (node (lf 12013887651) (lf 1892581) (lf 6863008545114027376684) (lf 137998105100300)) (node (lf 3154468903) (lf 7986667575) (lf 131953475846196) (lf 972852292208476168)) (node (lf 5033746499) (lf 3359031) (lf 8412697184591615311930) (lf 5033746499))) (node (node (lf 9740205138888510980100) (lf 66526963769431) (lf 1053942375476805656) (lf 15704342612)) (node (lf 12148056197) (lf 9224444023324234498250) (lf 94563637657644) (lf 137999849668634)) (node (lf 3959840787) (lf 1941693) (lf 8486403093894271664182) (lf 6272640672762163413028)) (node (lf 1026930679425286276) (lf 3293511) (lf 1053952271081603136) (lf 1026930679425286276))) (node (node (lf 115460667506835) (lf 52232909840411) (lf 131948912050200) (lf 1053962166686449754)) (node (lf 1368201) (lf 16108085482) (lf 8855401020266358947884) (lf 137999849930790)) (node (lf 65424633159703) (lf 3293449) (lf 119858981978166) (lf 972885277557686334)) (node (lf 15772246211) (lf 3457387) (lf 125351037239360) (lf 15772246211))) (node (node (lf 10330573011789929414664) (lf 15369789635) (lf 126450683084824) (lf 128658296356966)) (node (lf 1417261) (lf 2056439) (lf 7896044232040197341236) (lf 138004682702958)) (node (lf 12685107381) (lf 3309861) (lf 12482773050) (lf 12685107381)) (node (lf 6375989319) (lf 3187075) (lf 13422461000) (lf 6375989319)))) (node (node (node (lf 2483101701) (lf 5704818709) (lf 1053936877918584856) (lf 128649974775892)) (node (lf 55528357404707) (lf 1974501) (lf 8412535047308448284716) (lf 137998642167828)) (node (lf 1450033) (lf 16577650871) (lf 8855274924974350483510) (lf 882780298319216648)) (node (lf 14161584323) (lf 3277119) (lf 12483035194) (lf 14161584323))) (node (node (lf 352267) (lf 66526963769429) (lf 102261024309272) (lf 8634058128869695373398)) (node (lf 56628540203047) (lf 1941739) (lf 900814489111822380) (lf 16844832794)) (node (lf 12148170899) (lf 3187075) (lf 100062001266742) (lf 792724798043455526)) (node (lf 98531217785703672605851654) (lf 3391829) (lf 119852807913536) (lf 98531217785703672605851654))) (node (node (lf 46730922074117) (lf 794715) (lf 1035937872303685656) (lf 136354072559706)) (node (lf 1450121) (lf 202317723713584) (lf 1116987273641721900) (lf 138000118300714)) (node (lf 135252279746738) (lf 3244303) (lf 8486529194683838267446) (lf 972891874627551294)) (node (lf 15906513093) (lf 3482023) (lf 786496) (lf 15906513093))) (node (node (lf 10404369013426299748362) (lf 15772442819) (lf 1080989262411497496) (lf 136355548954736)) (node (lf 1351106279510458380) (lf 2056371) (lf 963869282075672628) (lf 138002668585022)) (node (lf 1548469) (lf 3260711) (lf 981886979388637242) (lf 1548469)) (node (lf 62128917192777) (lf 100061195714567) (lf 9150548940839411433544) (lf 62128917192777))))) (node (node (node (node (lf 286731) (lf 6107603027) (lf 117653516058635) (lf 117654187327572)) (node (lf 2885984291) (lf 1892455) (lf 1080992560946429976) (lf 1130522262853320712)) (node (lf 8707709976289488486540) (lf 2007221) (lf 12080283700) (lf 138002668585030)) (node (lf 175926223028272) (lf 3309867) (lf 12482936890) (lf 175926223028272))) (node (node (lf 13221601413) (lf 103367511405016791359471638) (lf 98961684070424) (lf 1053967664244621396)) (node (lf 10773348927599370608674) (lf 2040009) (lf 7379535393577343860780) (lf 16844832790)) (node (lf 11216124826914795126800) (lf 206716307161176) (lf 100062001102902) (lf 972854491232059404)) (node (lf 46734143692867) (lf 3473729) (lf 8855491099955487916090) (lf 46734143692867))) (node (node (lf 9961593105863934033926) (lf 66526963769369) (lf 12482723864) (lf 8855464093750886432854)) (node (lf 126456052375714) (lf 15906676909) (lf 94564443127852) (lf 16845094938)) (node (lf 9002857885867424759972) (lf 3326211) (lf 12214501430) (lf 96761721372720)) (node (lf 44535120453641) (lf 3391845) (lf 136347495596096) (lf 44535120453641))) (node (node (lf 98966046916740) (lf 1859683) (lf 128649974677528) (lf 15704342624)) (node (lf 90067113590792198824411146) (lf 16175177937) (lf 131952938975276) (lf 1130534359763107882)) (node (lf 16711622837) (lf 3227927) (lf 126456051843126) (lf 16711622837)) (node (lf 129756332376204) (lf 3375481) (lf 15435874368) (lf 129756332376204)))) (node (node (node (lf 1335429) (lf 6107586579) (lf 819749693805658136) (lf 1080981565829988436)) (node (lf 3422904355) (lf 13208400238163494748198) (lf 7896017206044386557996) (lf 1130493675819008012)) (node (lf 3288719399) (lf 8121147447) (lf 125356405981236) (lf 1130534361910591562)) (node (lf 21475369008) (lf 3244337) (lf 8855401027962940342330) (lf 21475369008))) (node (node (lf 319495) (lf 48934106603593) (lf 100061195714584) (lf 1080990361923141716)) (node (lf 12148121765) (lf 1630363545429098538) (lf 8633913990591875072044) (lf 138002668584982)) (node (lf 3691421747) (lf 2056379) (lf 1080963973643763766) (lf 972868784883023894)) (node (lf 55531042021381) (lf 3162439) (lf 109956800512064) (lf 55531042021381))) (node (node (lf 5436219409) (lf 136354006221000) (lf 125351036977176) (lf 131955757547606)) (node (lf 1450151) (lf 61030076833871) (lf 11543412780) (lf 1130534359360454692)) (node (lf 1499191) (lf 3178761) (lf 8855401025763917086774) (lf 130854232637502)) (node (lf 12175256455500754599946) (lf 3359083) (lf 1053959967663112256) (lf 12175256455500754599946))) (node (node (lf 10256777044238822162438) (lf 7181492323) (lf 1035945568885194776) (lf 126459138850916)) (node (lf 128655344107691) (lf 811059) (lf 8412535051706494795828) (lf 16845832254)) (node (lf 1414162721943142426) (lf 3178789) (lf 102260219052090) (lf 1414162721943142426)) (node (lf 6376005711) (lf 3473785) (lf 963880277192114248) (lf 6376005711)))) (node (node (node (lf 106663500726404) (lf 14698569875) (lf 94564442800152) (lf 14630469716)) (node (lf 15235113123) (lf 1974503) (lf 7379517379178834346028) (lf 137998105296908)) (node (lf 4228243499) (lf 16712130743) (lf 7896044233139708969014) (lf 7969732104954111623176)) (node (lf 5570650179) (lf 3359035) (lf 119859250413626) (lf 5570650179))) (node (node (lf 13422895236) (lf 66526426882121) (lf 1080963973643681816) (lf 1117024657037197396)) (node (lf 15369412773) (lf 9224444023324234498218) (lf 1035922479140831276) (lf 138000118136858)) (node (lf 12282405043) (lf 1153058959936815292) (lf 8855337975369133785142) (lf 972878685588357156)) (node (lf 56630687899719) (lf 3195211) (lf 1080973869248479296) (lf 56630687899719))) (node (node (lf 1220629) (lf 137453652033738) (lf 524312) (lf 14630518874)) (node (lf 1515685) (lf 16040935654) (lf 117659287601196) (lf 1130514568285077542)) (node (lf 11437512784544503578646) (lf 3244301) (lf 1026920777310273590) (lf 114354578571326)) (node (lf 15772377291) (lf 3285391) (lf 126450683084864) (lf 15772377291))) (node (node (lf 1261056275853262856) (lf 15369789603) (lf 131948912312344) (lf 131956831289446)) (node (lf 26941055131685) (lf 2023651) (lf 8486340042399976734772) (lf 138001863180350)) (node (lf 12685107373) (lf 3162407) (lf 8486403096093294919738) (lf 12685107373)) (node (lf 7449731143) (lf 3219847) (lf 963880277863219272) (lf 7449731143)))) (node (node (node (lf 4630585349) (lf 12544182333624451366932) (lf 1116987273641295896) (lf 131948912312404)) (node (lf 29140078338053) (lf 2040037) (lf 8486322023603420708908) (lf 16844537878)) (node (lf 62126769446959) (lf 1117028512710705334) (lf 102266795671606) (lf 74771488817160)) (node (lf 15235326147) (lf 3350935) (lf 8486529196882861523002) (lf 15235326147))) (node (node (lf 614411) (lf 53332287332377) (lf 1026922976333217816) (lf 119861129461846)) (node (lf 10846928735012479320070) (lf 15906726061) (lf 7896107278036934131756) (lf 138001863180314)) (node (lf 1482805) (lf 3195139) (lf 1026920777310175286) (lf 972878685722574886)) (node (lf 98531217821735768159698950) (lf 3490133) (lf 125351037141056) (lf 98531217821735768159698950))) (node (node (lf 46732801155093) (lf 745557) (lf 1053952271081603096) (lf 15301640288)) (node (lf 1515657) (lf 202317723467824) (lf 11543511084) (lf 138000118366250)) (node (lf 1107986675685277862) (lf 3260687) (lf 8634103147273783115830) (lf 118753564753982)) (node (lf 14027366541) (lf 3539313) (lf 1035953265466703936) (lf 14027366541))) (node (node (lf 1220749) (lf 1876069) (lf 15301640216) (lf 137997836304392)) (node (lf 97318390292621) (lf 1859795) (lf 8486403092794760036404) (lf 16845094974)) (node (lf 1548461) (lf 3309863) (lf 102261024522298) (lf 1548461)) (node (lf 12396644407632502259728) (lf 100061195714571) (lf 1117002666804510792) (lf 12396644407632502259728))))))
set_option maxRecDepth 524288 in
private def p12131 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24c028806f00f60004049878b00a200ac023835f07ae0e74036818300661a8c0b5869e80670004049878b00a200ac023835f07ae0e74036818306b20fd41c5834f00de01f436d86cb01960074092803301f201c403f869a80fb0004049878b02d60574072811280df0004049878b00561b9c38983db008e0d641fa838b06ca03dc092406d8002024c028878b00560cb4195808b00da1b2435f86b30e26014c1ed804706b60d741fb83e506da0ecc03e82550e1e076438581910336088c0dd81c50e0501b6015800101260144045878b065a0cac063806d055601ec023835d07ca0ecc03786c70d86076434f86c10322066c11183c1037501ee0fc809080df05ac00080930f1600ac023835b06ba0d7c1fb83e507ae0db41d9839d030a053c037805300f501be00082910d5901b63c582f5065e0bec35b806d008e1a8c372835d00a60f941b386df044608ac03781810b21031e3c5815d0ee2053c063806d0d461b94029868f04461b7a063c16b0ee502460fb87088117024c3c5801f8d7a1c0436e86ff003e1a9c023805306b60fdc1db81d1003e011c1ae83e50766031c0a786f904461a3a041c1db0df5014608b81110db900ee0048000803f07d437c4001800200ac34f86a10d6200ec0418793003e1a8c02886b302360244045804b009203fc352409185121aaa028c0010d3e1ac4195832f003e1a8c35080ef0f26020c01d802b05ae0b5414380510116043c09586a481171e0c060401f80021ac43c986a101061a7c01d802b0656045400f86b305ae0b5414380c106fe0f141b0804700a3012c02686a505ca1aba00fc0010d42045435887930d3e0cb4195801f0d5a0954155865a803f020c34f803b00560cb419581d90d5606440cd82890d52007c0e281bd07620ecc1fb83e5067e0d74006804700a2012434c807f0d15020e195832f0106022c07986a280030bf417a86b5000202440b081530a61024635e86b50d9e1bfc000802b066204a438081550f22012c048415586560b8a094c6ef0d7a00ec36781f90252036c3c84129823600ac025804706b20d741fa83e507160dec09480c1059a0dda048c10f06560b5c16a828705b203043bb81288003000435e80010dfe1ad4195832f066205540878115023602443c841558d9e00ec015832b02aa1bf402681ef008e0d741f2837b032e03020aac33102aa0544367805300560664060837f078a0ed40df86fb03e6061a0dfc32d0656076437c8191044607d40df41998656065e14382d70e020a2437c4187807600ac1b08343008e012c0ef8187001a0e8c0cb819906670fe41f182f286631b3c029802b066202fc1bf83c506d201bc11186f886630cac197810f022a046c37580918dba1c04077812b05a9000635a833305fa0bd4198832b065e04640a981610da21b1c36986ed00960004038869d0a3e05ac37280f301de01fc048810a8da7036c37946d182a61e5417a82fb0ab6098c11585508d6b0cb417e82f506560cbc17d86b502c21b4c36c86f50dee095436b81d90daa08ac00a822301e61b440b585908def0cb419787950302165a2e9c32d0ba51bd636986b5065e1bd4368816b0ae91bd636c86b5065a0cac19780f3002a076436b82550ba5077e00c801f03be1a4a367c32b065e020c045878083bf077c37b4117822e043437546cb81261b6c06586ca818f0cb419586fb03b21be400a819104461e2406343658d9e032c37a429180560cb419581d90d5600540c8819b018e1aa414381c503790026195829105ad00060158001078a0dfc05f800900060d92000c02b06aa0da40004795865a155207fc0ff0d151e4e0fa86aa8f231bac0a986a48f0b00340238785067d1afe364816b0dcd03fe195832f01fe03ba171c2e305a90fb61d2818e81cf00f4073439987f20e621d2c3eb07490f060e286be870f0e1c00683c506850efe17282d486970d2c1df439787820e5a1f5c3ed07d50ef61fc83bc826304c40a1478f81be1a0a3c0c0f30db91dc63b9832b0ee20cac2b4434d83120d341cb415d82ba1dca3bcc7790281057635e832b02ba1dc60c085e882bb0bf417a832b0ad2057406981608e0f1adc15586c2868b1dc433f40f981f20d14348469587ca0dea07cc0fb01f21b2a1a9c3e506a51a3e01680470f0201ba020c03901f601021bbc32b0bd10d1607b868e867b1c1c0ed8694800b0ddc1bf833d068a0d3c1da800500690746155825503a101b60fc86e4800300cc000806c8f1b0fdc1c6478186ce0f941ae4005800a06f2089c1130f0200b401886aa8f1700ec01e86b681270cbc195809301e51e2614381be8f0f0fd41bb43af87ea0eba3c2c3f706b50d96036803306ca0fd41a743d187f20f423c1c37f008e0d141b04781824a011c1c583f506b10f6e0fa870a86930d241ed434b86960fc23bfc30b06450cee19d83968efb04c43bdc32702861de61f4839187f20e421d0c17d066d089618881b704490d361a683a087830d341d0818a872b0fec1ca43ad825e050a0abc06b02ad0dae1a5836a86770fec1f3420f87f60f02103c123031d06c6103820f036200341d683f506751dde1bb83f5071505ce197817702e51dd60ba8139028d1dce195832f0b511dc634282550d111dbe0bf83368edb0c94141876b87d20f1e1fc83c68ed30c3c193476782420b7a3b2c133030205b23b1c093018d) (ReplayFast.packedGroup 6 0x5e4064865704be188a1a7c34f0cd5050e097805f02850dde130850686eb052c15c437184ba0984262417986e203260bc80c9018d0dce13083728077048401d437384ba184a117c30d045d0d6e1ad861c8427084c0d1437184ba098430b42dd82420b72064c30101910d3e1668660832f065c192434384be09842a94275861609bc13a877e85cf08f41208600855b0d0c1a742458c4609142fa4237855a087a119c63b04c219b2117c26f059a0d02116c22f045a0b9c119422f846e0dc411742378c0e188411b85f086e308c412085f6845f17fc117864086db04bc07d42338c2208cc2f94369861e0c2c2b3436784de0b34157436582f2032211ac247046a091422c436386c608e412485f686c7116c11b846c86c30c3c186852486bf04840c4435d8cce098431a435986b20d6e130825d0c290d661a2861c807b0bb401e43578ed60c8a1a8c53b04ba14f20f4c1e904550d3e30b825d0c450d2e309825d0c310d1e02f8144868b097c130865484ef04bc13b434384be098432b4341836e08dc19383ef02520a2a19fc26906161db2189c12f062603e20a0c3e907220504177876c867b0c6c0af433784c2176a182c3050ed10cd61858324866304bc0a04315823a040a182c12f0ef104c60988143025e146217ec32907d20e440988143025e146a0a2c145064d0bee009801100cd063e08e818e85eb0fb41914115822a0f6207dc26f061603ea179c77906510b9e11a82450bdd05160a283e885c7097c32942d9859a18c216bc1b705150a161428768845b08ec11e822d0bf9096e197825a84b3091c12c4289861a0b5a0f9c01d03e506fe15d81be80070a240014005827205d406440038006001216bc231040a089a13dc311061a19e212bc27b002d020e15e827d03aa020a07fc0ff06f1053e185826904ae0c9207dc2750649010607d8085021e01041ab814d0d2a07cc05f813f029e05a20e7c179039d0ae6090818e856f0fbc19442b5810a02fa158c0e50ec90ab61a58328852303fc1c6428587d20e441d64277864609d607c83e6828b0e440a241eb8592010c0f54045832a0572005c2690501000e0058003008909961c88142800b0014029417782ee032201bc0850236014a012c025006d096e0bc83368343084c0d0830284b3062c194425787d20f1c1404255835a08ae135828084470b3413782ac820f05fc1648043020d00f601e83ca841b06543c241f98486017c3bd41538e56054c39a4157862a055a0a3c147073507d61358282812f0c1c1d04095812a025c18141f3810a02920f7c63b04be19720f4c76b0649065e0cb82ae83bf0b741a483ee8067062c3b4400d806600320edc0e906a10146086812500a2039a0ecc2c50115074609b817d00fd0526134828281fb02bc03d403d8292050201cc039007a03f20e7c13901a106fe1398082837b075c04841bb84ee09d400b41b1807e00f4158418b874a062a07ec12101f9066601f803d02d5065e1f583d282d709ac159404582d6011401a4193859207a20c8c17d00f5063609b807a81830af40604187832605820c1c1830369041617482e7066d040608283350201061615e83368307067c0ce830282e308340d840058062001201ac02b006902fe01780be82d700c40de4161806206ea061c02f0185057601f81ce82ab0fe41c4414d87ca0dca0a5c3ab075105261d58392828f0f741ea412987ba0f3208bc3dd079103e61fd80f8822b0fec1e74113873e0eea088c3c506e903a61fb80e881ff0fdc1b840f987c20bca006c347001903be1a0800c81d30cfc00640d1860e052a065c32b056d03261978170818f0cb412c40c186560ae2049c32d04b50246196825681170c14142408386560ad203fc307029101f6183814c80f70c1c0a34071860e1dd2000c0010d0d01be0bd82c9020501463c6838280670e7c1dc401f800200cc00f867f01a21aea00fc0330002014401980d50066024c00f40518d060344377403380661aec00080df0cfd00ce01986ef00021e3a019c00100a20004019868901be1bca036c3d707860992019c2fd05ea00ca00fc0010d020d1400f403384aa05840194053805e0302028c68501be1bc2023c3d706c501161d7834e807706341d483ab07be1d9a019c6f70ba5007e196832f00a100261d883f7076d000619580090096012402680010d721a3436281db077e00ca000c03b065a0cbc2cb801f000205ac37c40018002007c036403b803e0024024804d067a1c1400f82550e11007e004804d00920004049832d065e00ec00f8045008e01460b58596808f0bec17a822b065a0cac37f86a70e021bf4349822303b6014431e404585f60bd4115832d0d461b94111863e803f0bec17a822b00120134024804b0002024c03d806f00fa05ac00f804704aa0114376401f803e1a5c0ed8710803f0cbc00f4047808e1c32022c00101260024024804d00f601f40b5806f00a600ec022878b032a095438982ab00e20324366407d8dfe1bf43498255010501be037868b03b61aba03dc6e50d221b8c12a81db0dc101c6015801d010e0e1c074406f8d620954356406d81261b7a028c2ab0df5002600080cf0011011e17d82f504560cb419785970b22095411186ac80670004049815d0e0e1b22004c0090002034c374401f84461642004c00100120004049878b0056014400f806d0002)) (q (ReplayFast.packedGroup 6 0xfcc0a583e707d2055401b803908fe01660108395025e00bc13840398072102201bc2b90c8d001e20c84d100420f9c1ca812f005e0fa41e8805900d604640ac8007036200dc07f80a882f304241c5819282df107406484a109a60f7c257413b835209b414040f381920bf42894045808a02bc07980fd842a01c2079c045015e085403ec0af01fa04ec0798108808b0a5414b804480670f14019404580fa01120aec26b03d2045e10c80f8808b01140648247022d056e011811882af032408bc3b104c217142a2863309960c542c24045808a01f609b831b02c603140ad4045808a0a6c1298235019201f205ac3c30c5501f611e807d0a8e15a421c81ad022d01f6187832307d20fcc03e814b09ca05bc2f4407d87320f1c12a8284808b032414d832104a208ec18c825302ae0844122832d02fa0c1c1818279030603440228382805302d4014807c82af0c9c0ab8179061e0c8c1f483f3078e0e641e8814b04ba0d6412a815d057215ba12ec1950676166412e8594832f065c1ba416f82420e8c0c4415d82660ac4072816f02ba16f2199c4b50952130c1ef8414864f05e4193834501ca0cd2193c35b01ca15f412e857e82af0d0c1a840e180d603840ab41178456045c1f7854704860ca2182c55704c214fa138c05902330e54035815702b2021408c805306f203a4138820901f10a1631a85870b920ac4267423188ca04bc205830f04620c14142832700420fa41f38395005e182c02c806b02ae0564042811900a60de4074827104120cca1e5c51309fa13d424782b109d90c2e18583e286c70ac42ce423d86c6158a09ec3cb047901fe09e80b5015a01fa122c301045104f60be819100fa019409e407f82fa091409e807e87c70c34187854a8763032433185d90ab2136c18a859a86e30f143a643638bc619c427085a1062b039419d413189de10cc29f805f02610b263b482c9060907e6187812f03f105e61b88178848f0c5430f824708d108e612281d0846308c4305823908c908c6121823108dd08f6239823d08c5079e33082610c6107962eb82610b81009e0f2802703cd0cd612f82610b250bd62e482610bb90abe2e282610bb1094e1b185f481e3090c1574095812a03c20b5c3df0eca12fc07285fa82bb094c0b5400d801a057216fc2df03d50bb619882db8132063a164c3f30132052c0c7411581ca0b341b3811505b9063e0c781ec821305fc084410781c60474083418b8302062a084c2c9008604220b0c0ad070609f40b0424580ca091216bc26f05ad01ce11c807283b306940ec42af80be1df2132c2cd05b9047e08f81de842f035c0e7421581b607b20f8c18107621d920efc30b03bd04ae09581ec83bf0b340ef41ed82fe010c164810a80f30bd40258078832f0c340f64161865a0c0c00bc217042a005a07bc32507d20f440ef80f7055d014618582cd066a015419f81df07de01441a4804f05b501561858196808b085c02a4009808a00240b041d182c60742058c2ed04c902ae05580b1002d07b61878550808b07c4022418783da061a13dc32104f50f86186834085bf04740fd82de87bf06041d0407380d601ca1d0c13302ad077e0ef8324871301a43c242bd84720e220c6c6790cfa0b3433d416582ca063212dc2bd04b50bfe0998332837b0e8417f81bc87bb161c130859c87b718dc130866887b319ac1308638841b00a417d81b4830701940318256804f009c0c1403f807e08320b6c0e506cd051e157814702d90f5e00a80ea87ab01940e74073865201cc1b583f0876f05ec05781f687670ecc1db43d3859a0b6a1e7c26b04ed0e860eb80c086ab0b241d0417782220d52076c0f302ee03b20c3c1c3030d0b961728200879b013401a43cb8486091c30c42c3858604ac1dc43c98bce16940c08566878b158c2f181810b410e7e25d84a5030212ca139c439073e115a11fc273047d0f0e130865e8783151c2c381810b910efe09082ba86771da419d8764841b07c410643bb86ae08aa1dcc17b015e040a0c5c30f03150ede30d824708c90ece11e824308e90c5611e824308ed065e13782cd032d02860c087650312038c18a403d814200f2049c1d701250ebe25b85e501ca15c21a6c25504820d5a0fbc1630319000e0fb800285771d940c0834c81c30bc41134051810e03dc02840cb8576032a017c02d005e0562012c02501c1050602f8264807b0504175803c82830504192427384e6105c11e8414847f133426e823f083d09ce1238243098d06562ea82610b7d05860f8819502c1032e13980ca817b02f414641db83b600d20c9c043032501260ba83ae8083012402040fd82f603f21d2c2c90edd062e0c5832487370e942f6427b84f60e6a1d8c0f703110ebe09c807e8757066c00b43a9887a08f421d42e785ce13a21d2c5ad030215b219bc3370b8d0e8e0c085a886c709843004235846a0d8a173c67b01ca16b2122c063002d04f609d813d002d08ee11d82e704890e8602181e68477181431d823b0cd90e7e0c08446873b085c063439b8616192a1c9c52d08a601ac2e7438d838a01d21c5c0e3039a0aca1c4c06b0e6501ee1c1807a86eb0c8c1ba83f285af0b3416b438784c2133a01ec03d0505095e13c8256856f0adc1414383815a02d400b42b7822e0ada13bc30f04ed0dfe191876b03e90dee160825a82f3136412f84c68193) (ReplayFast.packedGroup 6 0x47c09a802b00b1017602382a5008a0c2c19183e907a2006c05782a102120124071856106ce157202cc3f302960fc41b58207005a01d2028c009008e011400d854106160c8c1f78349054a151413281070931011e00d832907d2011c21884ed0a72017c058877b0efa04b41b28516808f0c3400d804708460144150843280a30ca41f483d1009200f420740478542011c18682a500120ca41f9814b0036014402c85610572127202cc0c900b2122c0cb84f080b303c401e849480a30ca41f483d104c2155c024c37f04d603fc1dd4047861a006c2758021054214fa010c32907d20f441bf826b077600f404c81a502f2126200dc01b08e200243b483ef0692006c0108045054a00bc150876907de0d2402386470c86041c11e40478ed20fbc1a483e907a20e641f3830f06fe09ac1dd8099034a05e4064824502ba04cc2c58265095500e60528111076900be307860b04ca01540ef802f0985008600d876907d20e441878021028600e4150850880730f441cc837f04d60eec04c81a502f203241e5402180361da41f483d10722140c198802105421822010c099061e09ac1dd803d034a05e4261401b80121da41f783490042011400d82a500620814150876907d20c3c01c847904d60bfc064844080731da41f7834907d20c3c13780fb05fe04b401c847d087e099402a841901c605ca01cc26f0ed20fbc1a483e907a20c3c1bf83bb034a00e4064844504ca1042018c46508d2099402a81df082a00be071811d00dd006e152802f0042070415080090ed20f9c1ca8045003600c4081807300ae085c024401b8012006c3398031861e0eec10e8072805f0024010804503820a94150876907de0d241f3839507be011c0178030808f05ec0ba84a90b0a09942c040318ed20f9c1ca83df061e011c2c08625027200c2023c30f003603ec314812d00630dfc04c80d100ae01ca017c13f0ed20f9c1ca830f05e2082c0178031081618941bf815b077500c600d8629061e01ac3b483e7072a0bc40ac80bb005e082410583e907a20dfc1dd8199004601cc077804700c100860048021040a0a94018829b054200fc3b483ef069201641e981fb00a1016621583cf08f101463b483ef06920fa41e8826f04ca088c13b81cd06aa103201fc48306da10b2018c2a50042002414d876907d20e440a183e7072a0f7c0e080310036032427b4031819213e2010c29b00121da41f7812907d20f441c8830f03820a94018846508d2109c13780bd059a088c0ef8331075a09dc146828b02460214010820b007d00c63b4830f0c72006c20580590a09006e035876907ce0e541ef83f106d60fbc1a48129061e09bc05e826500aa0b341e9828d0176039c1c2807300ee0d4c00d83cc80130d8419183e9078e002401885230a42095429482950a4214941b0832307de04a429581f5053a14ba018c32106c20c8c1f48009049e0f1c018804502d20a541298051057a16ec12a85ca80a3112c12a844e80630c841b0832307d2002412783ef069204a41e380310b6216ec2e6825504de172c053813f016e0a742e883d3059a01441458737038e037c38b403186c20c8c00483e7041e0fbc094803108961144224805b840a013e13780fb036e0a3c0a8828880630d8419183e707d2002402783070642093c1f8836b041e0e541f78129077a01ac15e80db01a6035c06f8001011e0aa413f80f7040a0a24018810d081616cc0be81ed0226015c02d805d039e03442b883af060204b417c83a1023202540a94113871a087a086c13f06c20c8c1f78349025206dc2db80510e5903de2e085c503ea16ba047c29d00d60c8c1f3820f07d20f1c2e48289011e16cc12a85de811f06dc2dc404f8642093c0b482bd0896114421282050501002614d80090a4a148c10281c106c20c8c1f78349025214ac13781b901f60a942978055059a077c1e9810d011e0a3402780bf0702044c13081fe80130a6c00440a7889a07e427e406f815e01ba028c26f017a015416681df07a6021c07b804f024a0a440534009854a07041b0832307de04a41f483d1054207941378195080e172c20285d106fe0eec0288055059a088c011808705fe0a2c0b88008832b0a84190824d06c20c8c1f7834907d20f1c11582bd01be0abc1e981fb032a072a115c26f08961154227820504e106560d2822b0329060e0c18322850f13441588588850309bc189427185fe01420dcc26f059e06e414540bd84de0b4405e426d817214da0b5c3e7072a0fa41cc831502d6104a12ec4a704ca15e2123c48d04ca1402122c4d50562163a080c3490252142c1328100847b13441328646846b03240ed410b881613fc22e80590bf1041e02a810703bd01661f4839107ce0cc402c83ac820711e432183df0b3d0096081810b0ec600920edc64909020f7c2d1411b885a07d42144101891e07d424840b984de015416681df01c60a3408e810101720092020c5610aba157c0fa8548805b00b41c4402b8056076a00cc019008100fe018803e8007046c00141f586220b5a0d4c045052a07d4097832907d208d40d482c90b7e05042274235825e0ca41f482c90423170c0a0845283eb0ca41f483d1078e144c0aa850e83630ca41f38395007a05bc25c41a98652060e1f483d1078e0556135822b03ea03fe0d28039813205e201bc55f007a1282003c287000e))) (q (q (ReplayFast.packedGroup 6 0xfa418783bb00360324135821905fe13ea015c0c904d60034187832307760fa410c82ff0ae9009601285e3019200ca012c00d061e0c8c1f483c704aa0a94129400980120094022802b0ce6041c337402b80920096004876907d20e4400680238a1e050c23f402180460b3402a83d30516021c01c818680371da41f3830f025e0572006c00d0ed20fa41cc802a801b18ac004c30f0305001e00480070ad10026003864d001a002400d80450616001c19183e7041e18d4010848906160c8c1f3820f072a0c8403582890542093c15e829d01b600940db8234804b130430181210e61008602283930bca0a240db82a10b69006e00480450616001c19183f302960f9c1ca83e9001a00840128031005e006c185832307d20fcc0a5803107ce083c1ca806b0512032412981b703b500c61cc864909a6191413482b703e203242c6402f800e0024022830b06460fa41f3839500420814017848108f609a417f80c9088500be0038009008a0c2c19183e7072a00340108025054a0c2c19183e7072a0f7c1f9814b02de032415c85a6804b0c8c1f485e50b9e1784134820505fe03242b9402188ce170c30683df0192160a00dc45f090211ec0d6814e801b001c326800709120024035800d015e07b406d8732801b0c841264009800e144c0048543086a153402f830d0ef61df409683650a3500260038513001200341908169061e04bc19183e907e60e44108814b00360a740108143090e0ae420e40218642093c23382bd0c19006e150800d800e144c00480370a260c3c19183e9072206c4313814308f5002600385130012150c21a805f01e50026003832907e6052c1f48513025e084416d82f2800f0024006800700360114185832307de0d240128031053a0084017830b06460fbc1a480590ace081419183e7041e0fbc094826f03720f840db80fb044a0b44147808d017e09841be825f00d900c60128047003500b607183b8804b006c022830b06460fbc09483e9078e001c00680250092094c0168255060900b6185832307ce083c1f7812907d20f1c21783fd07fe14e429f854109320dfc135813b07c206dc051809d05a20a3c05f837901d2082c0348226804b0c2c1298041069a008200dc00706420034004816906520fbc1a4801b052a0a741858021004a0164017803109e210dc016834680630ca41f7812903ea159a016c20506520fc41b583e7041e0fbc09483e9077a13c421b84030aca128c02f826f03720f840db809b013e01e410f82d10512069c016402f8a6a125c1328536804b0a54185829d04fe0ca41f7812901660b1c012854f0172152a012c32907de04a4185802f0642093c39b80f5006205fc012403181ba033c38d873f003a0214054836f0f0e030c15a826f05a20f82017c26d0a69008629985390a8208bc2a2401b800e006c010832907d20e441e3800d04a609540648130804313ac29f803d0931006e19483e907a20f1c190800d049e05a400382530036095427784330a92017c0a0830d028a1ca41778099041a05e200dc53909d614fc1868020800f0034004876907de006c0178007008a00c405b804b00a2013c327864b0692099426b404f8ed20f9c10783ef02520fa41de804f00ae014c2d240578ed20f9c1ca831507be106a029c20507aa073c02b8063043e06ec0ec404f840a0c3c0274051860e1da41f78349064205ac028832f02720f540e7805700c606ec162808b063e06941818203046d014612e85768097001c0188047808e02dc10a4047816e01c403e4031800e01140178321001a0aa2003c321001a093c0048007052a00bc00d8031008e012c19081690a221da41f7812902360af4080404b8ed20fa41c8812f075a050c10d82750909011e3b483ef06920fa41c8830f021609bc123827704360eb2018c009000e1da41f9814b0166063a003c321001a0024017801b0ed20fa41c8830f0552094c1a680310a1e0cc400383ac806300bc006832103520aa2017c29d006200bc022801b00121da41f3820f072a0fbc09483e907320c3c006825301920d34081805b050d00c6024802f80360c3c190800d049e05a414e80c904a60d341b8401b80121da41f9814b07de0d241878321001a093c00d804500a200bc018806b057a035c06f80db01a60aa402580470c5e0ae42644047808e18e2025c13f01ea0b1c1dc80e30e5a1cc43978715010a043c0f9804b06de05343c3838f00a6015409340518036014402280090ed20f9c107839507d20e64187800d04a6032419982b10b0215ec21d81b707820382028c01b009302bc095401b8ed20fa41cc801b0055011e1378265059a12f41a084c280570324142401b801a0c840b4802b008e1da41f78129061e006c14a80b3017208c428240478642093c23482bd0c1d006e190800d02d21da41f483d1078e055400d402b801a002414e832102d2006c3b483e7072a0fa41e88399061e01240648333056200f4279401b8642093c23182bd0c11003615280510012011c022801b00ba0a84185832307de0d2402c800d005501662a7854b04ca126a015c561093a09942ae400d86160c8c12f83ef069204a41f483d107ce07041bf826b077606640d581af01920574044821d005600340cb8564801b06e413284010a3a039409a800d056500ae19183f302960fbc094840f0946127c24a82070372) (ReplayFast.packedGroup 6 0xe00183b70001000e00180b70011000e00282970002001c18e8005058204dc0018321060e07440be8063032201ec152800d012e0ba4005400d81b200ba005c1a1004d001e0028321000e0a941164007800e000400181370322026405a827b0019001e002800b00060c1c1bd807f05c2020a002c001026e000c0038005027a000400281370006064404c80388017000c02a4009800204dc0018190800b000409b8003000a001e062833c800b000409b8365000204dc00181910132001c02a80050041001e000813700060644003800900161dfc337400b87d20f4433786730b4213840b686708013000409b8003032202b40e8806500c6002c17b8008801704dc1838160800f02640058007001b0c8c1bf83e9078e052433a400b815a02640e8806500c604dc183800b06120582005c32307d20f1c1418267001300fc11c4005800a001e17582b6800b0c8c1bf83e9078e052432c825f0c59000e0b1800180020a7400681670192000c003839b0002002400280e305860b9a004c00d02ce000c0038336800b16b42b683970ec9000e00681670002000c152823a800700041528001052e0cac0be80c9001a059c1298001060e004412880df020a0102000c00d02ce000c00380050736000400d818d0b5a19ec00c856d0cf204cc13782c7028e036c0164003801a059c001867d000600542d585eb031615aa001c0150002003405b80df01a6036c0b38009073617b400181ed09d1000e090803b03121cf438c8747074e01340e3834900060b72004c01500020a5400680b701b60bd40f68369064a0fcc0a583ef0692002409082dd03120b2c1e080cb037e097c07181d70b2e0aec2aa400988420e7c12c84de800300340b38009000e19f400681670012001c064839b003606341698001038204fc00c80f5015e1cec2f680db01a6037c3a587430e4a048c00e80230069002600681670466004c15f817b015e005400d8369064a0fa41f783e707e60f1c1cc834902960094014802b003e02842b18009034a002a015c5e30b9200ac1348117001500a62d585eb014215aa00fc5a1003e053a012c5e70b4a02842b3401f834a0022009c00d02ce005400985ad09d219f42f6856d024207bc15d80e30379004e00a801b06d20c941f483e707e60f1c1cc814b003e00a40098024805300dc27385ab0bd607c42b540258732009419f8269029e00a410c80f90056062409084a505fe12ca015c575026614c2014c587099e151c0f885c8804b178c1af84e0803f179c271867707920d7a00ac00d02ce0c1c00a401b8536000200cc00709d216b433e85ed0ada0b9c1df40158672096a000c00d01be00340b380db01ae034c064823b04a2000419c830704a605f404b8045000e0e6c3a087490e721c8c00c872703c2078c015401187820f140d683c9073609cc1e2800b06d209241ab400d82fa032403f8011001a0a8c04180070465004600680830022004c3a7804b04c20d3c1ae4013878209840274011801a020c003829907360a6c1298339060e00440cd819d003e025c1d281dd07ae0f6c009822d0496011c3ae81fd0cc9004e14d82990035004614d829904f2004400a80130426068c00b803280270a6c14c80110026074c1008033004a0354018400d80a2007c00682c105c2025a006c05100a6003414c82d2801b0a7c02b8029001a0a9c0da400d802a004c0cf81b3009202bc00682e503d9015e0c9805580fe09f401fc3d7007d014e1838339008a0b52028c051054601fc0ea800703a607ba028c07f03aa0b52027c59d0bba06042ad404b8c720b6431a4033849608b4019875e809303ac06040478eb61d141558760808b0cac0c240418eba1c8c0e38758805700ac391403f83aa030201cc33f076500de33b81490ce500ce336865d04c61942017c251005d006e18c801a80630c6412b8292805f08ec000402b8eba07243aa4025805600940e281c90ead00ae3a9871d038e1d42012c71f03861c82011c17703e500861a5837305c5001e0108489000e090c31a80218046008421c4023800e090c2a380218042008c0038025061e0c941f48399064208fc06482b10751009622b8021800e090c010818b0192161a011c007004a008c23582a104821182011c025004611fa012c0070492090c01282a10be9009600382430c56008e187832507d20f4413581e901fe1db2010c0070486172200dc251045100360f583ab06a9002616f81ec800f001c0648009001a09842ad400d885e14f41e082588013149c1308522800f0d74003830f00120c8c1f483ef07320d2417a800d008a006c011802104c203241b184de8047001c00482f5001a01140ab801b816e05f4187832307e6052c1f48399058e028400d80fd020e169200dc0050b55003617a8009000e003414a830f06460fbc1a483e90722006c01080230a2209942494023825e0eb40a1821b01f61212010c4cf04ca18c200dc515075a18e40a1821b007d0036190816905ea0c3c004832307e6052c1f7812907d20e4400380b3052a0a84176830f0a2a02e42884009853a001e004800d061e001c19183e90732178c00d84e1056200142d0401b861e0c8c1f483910045001e0048025001a0c3c003822104d60324015876900360dfc1dd83e907de04a41a4802f008a086417f80210b5609942d24021895a0084258402f8ed2)) (q (ReplayFast.packedGroup 2 0x614c8001052a000a003c2a3053a0004001c005046602d401e8002800b00141568093008600040bf808105f60e7406380ab00ce0c04084800f01d900161c384de80070ddc28640018006059c0be8001026e0c5c0028164800705f4001800102c607440fb8065015a01fc0f7801703a60242002c0cd02bd) (ReplayFast.packedGroup 0 0x1c1ec82ad0126001406482f506ba0f74000811503cd))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12131 : (runProg 5 (evenMask 217) (s12131,get4 s12131 0) p12131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h79 h80 h84 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u76 := (R u80 (R u79 (R u78 Z785 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z787 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z788 78) 79) 80)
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
  have good : Claims4 f s12131 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z2081 u72 72) u103 103) u112 112),Z4357,(R (R (R Z5692 u63 63) u112 112) u127 127)⟩,⟨(R (R u78 (R Z703 u77 77) 78) u110 110),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4894 u76 76),Z5984⟩,⟨Z1123,(R u121 Z2963 121),Z5360,(R Z6600 u95 95)⟩,⟨Z1554,Z3506,(R Z5546 u106 106),Z1554⟩⟩,⟨⟨(R u1 Z43 1),Z2189,(R (R (R Z4783 u63 63) u76 76) u127 127),(R (R Z5772 u106 106) u112 112)⟩,⟨Z882,(R u116 (R u84 Z2708 84) 116),Z5218,(R Z6184 u75 75)⟩,⟨Z1197,Z3071,(R Z5431 u96 96),(R Z6851 u95 95)⟩,⟨(R u65 Z1704 65),Z3614,(R (R Z5576 u63 63) u127 127),(R u65 Z1704 65)⟩⟩,⟨⟨(R Z270 u38 38),Z2256,(R Z4821 u76 76),(R Z5800 u112 112)⟩,⟨(R Z940 u20 20),(R u126 (R u102 Z2812 102) 126),Z5254,(R (R Z6268 u77 77) u99 99)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3323,(R Z5468 u106 106),(R Z7601 u95 95)⟩,⟨Z1818,Z3716,(R (R Z5612 u96 96) u106 106),Z1818⟩⟩,⟨⟨(R Z465 u14 14),(R u62 (R u46 Z2360 46) 62),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R (R Z5846 u63 63) u112 112) u127 127)⟩,⟨(R u84 Z1017 84),(R u116 Z2909 116),(R (R Z5302 u63 63) u127 127),Z6472⟩,⟨(R (R Z1393 u75 75) u95 95),Z3388,Z5496,(R Z7793 u95 95)⟩,⟨(R u102 Z1966 102),Z3833,(R Z5639 u96 96),(R u102 Z1966 102)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u57 Z2097 57),Z4683,(R Z5755 u106 106)⟩,⟨(R u1 Z819 1),Z2632,(R (R (R Z4900 u63 63) u76 76) u127 127),(R Z6020 u111 111)⟩,⟨Z1127,Z3018,Z5384,(R (R Z6644 u99 99) u111 111)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3528,Z5553,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2239 u75 75) u99 99),(R Z4790 u76 76),(R Z5776 u106 106)⟩,⟨(R Z887 u20 20),(R u116 Z2713 116),(R Z5225 u106 106),(R Z6204 u75 75)⟩,⟨(R Z1207 u20 20),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5437 u96 96),(R Z7133 u28 28)⟩,⟨Z1715,Z3619,(R (R Z5583 u63 63) u127 127),Z1715⟩⟩,⟨⟨(R u7 Z335 7),Z2262,(R (R Z4826 u76 76) u96 96),Z5807⟩,⟨(R u84 Z997 84),(R u126 (R u102 Z2818 102) 126),(R Z5272 u106 106),(R Z6292 u77 77)⟩,⟨Z1337,Z3335,Z5475,(R Z7701 u95 95)⟩,⟨Z1831,Z3780,(R (R (R (R Z5616 u63 63) u96 96) u106 106) u127 127),Z1831⟩⟩,⟨⟨Z497,(R u57 Z2509 57),(R (R Z4865 u76 76) u106 106),(R Z5850 u112 112)⟩,⟨Z1049,(R u116 Z2921 116),(R (R Z5312 u63 63) u127 127),(R Z6496 u28 28)⟩,⟨(R (R Z1443 u76 76) u96 96),Z3428,(R (R Z5505 u63 63) u127 127),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R u102 Z1975 102) u110 110),Z3859,(R (R (R Z5649 u63 63) u96 96) u127 127),(R (R u102 Z1975 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z2121 121),(R Z4770 u76 76),(R Z5759 u106 106)⟩,⟨(R u65 Z843 65),(R u116 Z2646 116),Z5205,Z6056⟩,⟨(R u7 Z1137 7),(R u57 Z3032 57),(R (R Z5411 u63 63) u127 127),(R Z6680 u111 111)⟩,⟨Z1659,Z3564,(R (R Z5558 u63 63) u127 127),Z1659⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2245,(R Z4804 u76 76),(R (R (R Z5782 u63 63) u106 106) u127 127)⟩,⟨(R u84 Z902 84),(R (R Z2743 u54 54) u61 61),Z5232,(R (R Z6224 u75 75) u111 111)⟩,⟨(R u57 Z1242 57),(R u126 Z3197 126),(R (R (R Z5442 u63 63) u96 96) u127 127),(R Z7244 u75 75)⟩,⟨(R Z1734 u38 38),Z3644,(R Z5589 u96 96),(R Z1734 u38 38)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z4833 u76 76) u96 96),(R (R Z5816 u63 63) u127 127)⟩,⟨(R u84 Z1004 84),Z2838,Z5279,Z6404⟩,⟨Z1355,Z3352,(R (R Z5480 u63 63) u127 127),(R (R Z7769 u95 95) u99 99)⟩,⟨(R Z1895 u38 38),Z3803,(R Z5622 u96 96),(R Z1895 u38 38)⟩⟩,⟨⟨Z548,(R u57 Z2524 57),(R (R (R Z4875 u63 63) u76 76) u127 127),(R (R Z5859 u63 63) u127 127)⟩,⟨(R Z1074 u69 69),(R u57 Z2947 57),Z5324,(R Z6548 u28 28)⟩,⟨(R (R Z1496 u77 77) u95 95),Z3489,(R Z5516 u96 96),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u7 Z1990 7),Z3863,(R (R Z5665 u106 106) u112 112),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u46 Z2141 46),(R Z4778 u76 76),(R (R Z5768 u106 106) u112 112)⟩,⟨Z864,(R u116 (R u84 Z2701 84) 116),(R Z5212 u106 106),(R Z6104 u75 75)⟩,⟨(R u7 Z1146 7),(R u121 Z3058 121),Z5425,(R Z6830 u95 95)⟩,⟨(R u1 Z1678 1),Z3591,(R Z5566 u112 112),(R u1 Z1678 1)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2252,(R (R (R Z4812 u63 63) u76 76) u127 127),(R (R (R Z5787 u63 63) u106 106) u127 127)⟩,⟨Z917,Z2770,(R Z5243 u96 96),(R Z6252 u77 77)⟩,⟨(R u121 Z1268 121),(R (R (R Z3315 u96 96) u112 112) u127 127),(R Z5464 u106 106),(R Z7535 u95 95)⟩,⟨Z1782,Z3670,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1782⟩⟩,⟨⟨Z443,(R (R (R Z2344 u77 77) u110 110) u111 111),(R Z4840 u76 76),Z5828⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2878,(R Z5285 u112 112),(R Z6440 u111 111)⟩,⟨(R Z1365 u28 28),Z3382,(R Z5491 u112 112),(R (R Z7778 u95 95) u99 99)⟩,⟨(R (R Z1923 u69 69) u103 103),Z3826,(R (R Z5635 u96 96) u112 112),(R (R Z1923 u69 69) u103 103)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R u121 Z2547 121),(R Z4889 u76 76),(R (R Z5868 u63 63) u127 127)⟩,⟨Z1079,(R u121 Z2957 121),Z5337,(R (R Z6576 u95 95) u99 99)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z3500,Z5529,(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u7 Z1997 7),Z3875,Z5675,(R u7 Z1997 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2083,Z4359,Z5702⟩,⟨Z811,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4895 u76 76),(R Z5996 u95 95)⟩,⟨Z1124,(R u121 Z2964 121),(R Z5373 u106 106),Z6628⟩,⟨(R (R Z1577 u15 15) u63 63),Z3519,(R Z5547 u106 106),(R (R Z1577 u15 15) u63 63)⟩⟩,⟨⟨(R u1 Z45 1),Z2207,(R Z4784 u76 76),(R (R (R (R Z5773 u63 63) u106 106) u112 112) u127 127)⟩,⟨Z883,(R u116 (R u84 Z2710 84) 116),Z5219,(R Z6188 u75 75)⟩,⟨Z1202,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5433 u96 96) u106 106),(R Z6852 u95 95)⟩,⟨(R Z1706 u99 99),Z3615,Z5577,(R Z1706 u99 99)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z2258,(R Z4822 u76 76),Z5802⟩,⟨(R Z941 u20 20),(R u126 Z2813 126),(R Z5268 u106 106),(R Z6272 u77 77)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3325,(R Z5469 u106 106),(R Z7604 u95 95)⟩,⟨Z1819,Z3754,(R (R Z5613 u96 96) u106 106),Z1819⟩⟩,⟨⟨(R u78 Z472 78),Z2402,(R (R Z4862 u76 76) u106 106),(R Z5847 u112 112)⟩,⟨Z1023,(R u116 Z2911 116),(R (R Z5306 u63 63) u127 127),Z6476⟩,⟨(R u84 Z1422 84),Z3417,(R (R Z5498 u63 63) u127 127),(R u84 Z1422 84)⟩,⟨(R u102 Z1969 102),Z3835,(R (R (R Z5642 u63 63) u96 96) u127 127),(R u102 Z1969 102)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u57 Z2099 57),(R (R Z4707 u63 63) u127 127),(R Z5756 u106 106)⟩,⟨(R u1 Z823 1),(R Z2634 u52 52),Z5193,(R Z6036 u75 75)⟩,⟨Z1128,(R u57 Z3020 57),Z5387,(R Z6652 u99 99)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3545,Z5554,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z2241 u75 75) u99 99) u111 111),(R Z4794 u76 76),(R (R (R Z5778 u63 63) u106 106) u127 127)⟩,⟨(R u84 Z891 84),Z2735,Z5226,(R (R Z6208 u75 75) u99 99)⟩,⟨(R u84 Z1221 84),(R u126 (R u121 Z3155 121) 126),(R Z5438 u96 96),(R Z7203 u75 75)⟩,⟨Z1720,Z3620,(R (R Z5585 u63 63) u127 127),Z1720⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2289 u106 106) u112 112),(R (R (R Z4828 u76 76) u96 96) u106 106),(R (R Z5810 u63 63) u127 127)⟩,⟨(R u84 Z998 84),Z2825,(R Z5274 u106 106),Z6356⟩,⟨Z1339,Z3337,Z5476,(R Z7704 u95 95)⟩,⟨(R Z1866 u99 99),Z3783,(R Z5619 u96 96),(R Z1866 u99 99)⟩⟩,⟨⟨Z503,(R u57 Z2512 57),(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),(R (R (R Z5851 u63 63) u112 112) u127 127)⟩,⟨(R (R Z1070 u69 69) u87 87),(R u57 Z2939 57),(R Z5317 u106 106),(R Z6500 u95 95)⟩,⟨Z1461,Z3437,(R (R Z5507 u63 63) u127 127),Z1461⟩,⟨(R (R u102 Z1976 102) u110 110),Z3860,(R (R (R Z5651 u63 63) u96 96) u127 127),(R (R u102 Z1976 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2123 121),(R Z4772 u76 76),(R Z5762 u106 106)⟩,⟨(R u65 Z849 65),(R Z2665 u99 99),(R (R Z5207 u63 63) u127 127),(R Z6068 u95 95)⟩,⟨(R u7 Z1139 7),(R u57 Z3033 57),(R (R Z5414 u63 63) u127 127),(R Z6708 u111 111)⟩,⟨(R u1 Z1663 1),Z3570,(R Z5559 u112 112),(R u1 Z1663 1)⟩⟩,⟨⟨(R Z162 u20 20),Z2247,(R Z4807 u76 76),(R Z5783 u106 106)⟩,⟨(R u84 Z903 84),(R (R Z2744 u54 54) u61 61),(R (R Z5234 u63 63) u127 127),(R Z6232 u75 75)⟩,⟨(R u57 Z1248 57),(R u126 Z3199 126),(R Z5444 u106 106),(R (R Z7253 u28 28) u75 75)⟩,⟨(R u102 Z1739 102),Z3645,(R Z5593 u96 96),(R u102 Z1739 102)⟩⟩,⟨⟨(R u1 Z398 1),(R u46 Z2304 46),(R (R Z4834 u76 76) u96 96),(R Z5817 u112 112)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z2872 u103 103) u127 127),Z5281,(R Z6416 u95 95)⟩,⟨Z1358,Z3353,(R Z5481 u112 112),(R Z7771 u95 95)⟩,⟨(R u102 Z1902 102),Z3805,(R (R (R Z5631 u63 63) u96 96) u127 127),(R u102 Z1902 102)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R u121 Z2538 121),(R (R Z4883 u76 76) u112 112),(R (R Z5861 u63 63) u127 127)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5330 u106 106),(R (R Z6560 u28 28) u111 111)⟩,⟨(R Z1498 u77 77),Z3491,(R Z5517 u96 96),(R Z1498 u77 77)⟩,⟨(R u7 Z1992 7),Z3864,(R Z5670 u106 106),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u46 Z2143 46),(R Z4779 u76 76),(R (R Z5769 u106 106) u112 112)⟩,⟨Z869,(R u116 (R u84 Z2702 84) 116),Z5213,Z6124⟩,⟨(R u7 Z1148 7),(R u121 Z3059 121),Z5427,(R Z6844 u28 28)⟩,⟨(R u65 Z1692 65),Z3594,(R Z5569 u112 112),(R u65 Z1692 65)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2253,(R (R Z4816 u76 76) u106 106),(R (R (R Z5788 u63 63) u106 106) u127 127)⟩,⟨Z932,(R u126 Z2803 126),(R (R (R Z5246 u63 63) u96 96) u127 127),(R (R Z6256 u28 28) u77 77)⟩,⟨(R u121 Z1270 121),Z3317,(R Z5465 u106 106),(R Z7538 u95 95)⟩,⟨Z1787,Z3696,(R (R Z5608 u96 96) u106 106),Z1787⟩⟩,⟨⟨Z444,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R Z4842 u76 76) u112 112),(R (R Z5834 u63 63) u127 127)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5295 u112 112),(R Z6456 u28 28)⟩,⟨(R Z1389 u95 95),Z3384,(R (R (R Z5493 u63 63) u112 112) u127 127),(R Z7783 u95 95)⟩,⟨(R u102 Z1954 102),Z3829,(R (R Z5636 u96 96) u112 112),(R u102 Z1954 102)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R u121 Z2548 121),(R Z4890 u76 76),(R (R Z5871 u63 63) u127 127)⟩,⟨Z1088,(R u121 Z2959 121),(R (R Z5339 u63 63) u127 127),(R Z6580 u95 95)⟩,⟨(R u126 Z1544 126),Z3501,(R Z5542 u106 106),(R u126 Z1544 126)⟩,⟨Z2030,Z3881,Z5676,Z2030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2086 57),(R Z4433 u96 96),(R (R Z5707 u63 63) u127 127)⟩,⟨(R u1 Z814 1),Z2611,(R (R (R Z4897 u63 63) u76 76) u127 127),Z6008⟩,⟨Z1125,(R u126 (R u121 Z2996 121) 126),(R Z5377 u106 106),(R Z6632 u99 99)⟩,⟨(R (R Z1579 u15 15) u63 63),Z3521,(R Z5548 u106 106),(R (R Z1579 u15 15) u63 63)⟩⟩,⟨⟨(R u65 Z62 65),Z2210,(R (R Z4786 u76 76) u96 96),(R Z5774 u106 106)⟩,⟨(R Z885 u20 20),(R u116 (R u84 Z2711 84) 116),(R (R Z5221 u63 63) u127 127),(R Z6192 u75 75)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5434 u96 96),(R Z6855 u95 95)⟩,⟨Z1712,Z3616,(R (R Z5580 u63 63) u127 127),Z1712⟩⟩,⟨⟨(R u7 Z305 7),Z2259,(R Z4823 u76 76),Z5803⟩,⟨(R u84 Z952 84),(R u126 (R u102 Z2815 102) 126),(R Z5269 u106 106),(R Z6276 u77 77)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3326,(R Z5470 u106 106),(R Z7656 u95 95)⟩,⟨Z1822,Z3756,(R (R Z5614 u96 96) u106 106),Z1822⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z2425 u15 15) u63 63),(R (R Z4863 u76 76) u106 106),(R Z5848 u112 112)⟩,⟨Z1032,Z2914,(R (R Z5309 u63 63) u127 127),(R Z6484 u111 111)⟩,⟨Z1424,Z3422,Z5500,Z1424⟩,⟨(R (R u102 Z1971 102) u110 110),Z3854,(R Z5643 u96 96),(R (R u102 Z1971 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u57 Z2100 57),(R Z4768 u76 76),(R Z5757 u106 106)⟩,⟨(R u1 Z825 1),(R Z2635 u52 52),Z5196,(R Z6040 u77 77)⟩,⟨(R u7 Z1132 7),(R u57 Z3021 57),(R (R (R Z5402 u63 63) u112 112) u127 127),(R Z6664 u111 111)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z3546,Z5555,(R (R (R Z1630 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2243,(R Z4796 u76 76),(R Z5779 u106 106)⟩,⟨(R u84 Z892 84),(R (R Z2740 u54 54) u61 61),Z5230,(R Z6212 u75 75)⟩,⟨Z1235,(R u126 (R u121 Z3156 121) 126),(R Z5439 u96 96),(R Z7211 u75 75)⟩,⟨Z1726,Z3632,(R (R Z5586 u63 63) u127 127),Z1726⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z4829 u76 76) u96 96),(R (R Z5813 u63 63) u127 127)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2826,(R Z5275 u106 106),(R Z6392 u111 111)⟩,⟨Z1340,Z3341,Z5477,(R (R Z7737 u28 28) u95 95)⟩,⟨Z1871,Z3789,(R Z5620 u96 96),Z1871⟩⟩,⟨⟨(R Z514 u15 15),(R u57 Z2515 57),(R (R Z4869 u76 76) u112 112),(R (R (R Z5852 u63 63) u112 112) u127 127)⟩,⟨(R (R Z1072 u69 69) u87 87),(R u57 Z2941 57),Z5318,(R Z6524 u111 111)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3443,(R (R Z5508 u63 63) u127 127),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u7 Z1984 7),Z3861,(R (R (R Z5652 u63 63) u96 96) u127 127),(R u7 Z1984 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2126 121),(R (R Z4774 u76 76) u106 106),(R Z5764 u106 106)⟩,⟨(R u65 Z854 65),(R u116 (R u84 Z2696 84) 116),Z5208,(R Z6076 u99 99)⟩,⟨(R u7 Z1141 7),(R u57 Z3034 57),(R (R Z5416 u63 63) u127 127),(R Z6760 u75 75)⟩,⟨(R u1 Z1672 1),Z3572,Z5560,(R u1 Z1672 1)⟩⟩,⟨⟨(R Z164 u20 20),Z2248,(R Z4809 u76 76),(R (R (R Z5785 u63 63) u106 106) u127 127)⟩,⟨(R u84 Z904 84),Z2766,(R (R Z5237 u96 96) u106 106),(R Z6244 u77 77)⟩,⟨(R u57 Z1254 57),(R u126 Z3208 126),Z5449,Z7489⟩,⟨(R Z1762 u106 106),Z3649,(R Z5594 u96 96),(R Z1762 u106 106)⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z2310,(R (R Z4835 u76 76) u96 96),(R Z5819 u112 112)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z2875 u87 87) u103 103) u127 127),Z5282,(R Z6424 u99 99)⟩,⟨Z1361,Z3357,(R (R Z5487 u63 63) u127 127),(R Z7772 u95 95)⟩,⟨(R u102 Z1903 102),Z3806,(R (R Z5632 u96 96) u112 112),(R u102 Z1903 102)⟩⟩,⟨⟨(R Z570 u28 28),(R u121 Z2541 121),(R (R Z4884 u76 76) u112 112),(R (R Z5865 u63 63) u127 127)⟩,⟨Z1076,(R u121 Z2954 121),Z5331,(R Z6568 u28 28)⟩,⟨(R u126 Z1533 126),Z3495,(R (R (R Z5520 u63 63) u96 96) u127 127),(R u126 Z1533 126)⟩,⟨(R u7 Z1995 7),Z3866,(R (R (R Z5671 u63 63) u106 106) u127 127),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u46 Z2154 46),(R Z4780 u76 76),(R (R Z5770 u106 106) u112 112)⟩,⟨Z871,(R u116 (R u84 Z2705 84) 116),Z5216,(R Z6160 u111 111)⟩,⟨Z1182,(R u121 Z3060 121),Z5428,(R Z6848 u95 95)⟩,⟨(R u65 Z1694 65),Z3610,(R (R (R Z5571 u63 63) u112 112) u127 127),(R u65 Z1694 65)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2254,(R (R Z4819 u76 76) u112 112),Z5792⟩,⟨Z935,(R u126 (R u102 Z2806 102) 126),(R Z5248 u106 106),(R (R Z6260 u77 77) u95 95)⟩,⟨(R u121 Z1271 121),Z3318,(R (R Z5466 u106 106) u112 112),(R Z7579 u95 95)⟩,⟨Z1788,Z3708,(R (R Z5609 u96 96) u106 106),Z1788⟩⟩,⟨⟨Z455,(R u62 (R u46 Z2351 46) 62),(R Z4844 u76 76),(R (R Z5837 u63 63) u127 127)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5296 u112 112),(R Z6460 u95 95)⟩,⟨(R (R Z1390 u75 75) u95 95),Z3385,Z5494,(R Z7787 u95 95)⟩,⟨(R u102 Z1962 102),Z3830,(R (R (R (R Z5637 u63 63) u96 96) u112 112) u127 127),(R u102 Z1962 102)⟩⟩,⟨⟨(R Z625 u15 15),(R u121 Z2550 121),(R Z4891 u76 76),(R (R Z5872 u63 63) u127 127)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z2960 121),(R Z5343 u96 96),(R Z6584 u95 95)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z3503,(R Z5543 u106 106),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2047,(R Z4329 u106 106),Z5678,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2089 57),(R Z4435 u96 96),(R (R Z5754 u106 106) u112 112)⟩,⟨(R u1 Z817 1),Z2613,(R Z4898 u76 76),Z6016⟩,⟨Z1126,(R u126 (R u121 Z2998 121) 126),(R (R (R Z5381 u63 63) u106 106) u127 127),(R Z6636 u99 99)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z3524,(R (R (R Z5550 u63 63) u106 106) u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩⟩,⟨⟨(R u65 Z68 65),Z2213,(R (R Z4789 u76 76) u106 106),(R Z5775 u106 106)⟩,⟨(R Z886 u20 20),(R u116 (R u84 Z2712 84) 116),Z5223,(R (R Z6200 u75 75) u95 95)⟩,⟨(R Z1205 u20 20),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5436 u96 96) u112 112),(R Z7005 u95 95)⟩,⟨Z1714,Z3617,Z5581,Z1714⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z2261,(R (R (R Z4825 u63 63) u76 76) u127 127),Z5804⟩,⟨(R (R Z969 u67 67) u87 87),(R u126 Z2816 126),(R (R Z5270 u106 106) u112 112),(R (R Z6284 u77 77) u111 111)⟩,⟨Z1336,Z3327,(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R Z7698 u95 95) u99 99)⟩,⟨Z1825,Z3776,(R (R Z5615 u96 96) u106 106),Z1825⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z2507,(R (R Z4864 u76 76) u106 106),(R (R (R Z5849 u63 63) u112 112) u127 127)⟩,⟨Z1044,(R u116 Z2916 116),(R (R Z5311 u63 63) u127 127),Z6492⟩,⟨(R u84 Z1435 84),Z3425,(R (R Z5502 u63 63) u127 127),(R u84 Z1435 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z3858,(R (R (R Z5646 u63 63) u96 96) u127 127),(R (R u102 Z1974 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z2102 57),(R Z4769 u76 76),(R Z5758 u106 106)⟩,⟨(R u1 Z828 1),(R Z2637 u52 52),Z5199,Z6048⟩,⟨(R u7 Z1135 7),(R u57 Z3022 57),(R (R Z5407 u63 63) u127 127),Z6672⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3547,Z5556,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2244,(R (R Z4803 u76 76) u106 106),(R Z5780 u106 106)⟩,⟨(R u84 Z901 84),(R (R Z2741 u54 54) u61 61),Z5231,(R Z6216 u75 75)⟩,⟨(R u57 Z1239 57),(R u126 (R u121 Z3157 121) 126),(R Z5440 u96 96),(R Z7223 u75 75)⟩,⟨Z1732,Z3642,(R (R Z5588 u96 96) u106 106),Z1732⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2292 u76 76) u106 106),(R (R Z4832 u76 76) u96 96),(R (R Z5815 u63 63) u127 127)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2837,(R (R (R Z5276 u63 63) u106 106) u127 127),Z6400⟩,⟨Z1341,Z3351,Z5478,(R (R Z7740 u28 28) u95 95)⟩,⟨(R Z1893 u38 38),Z3801,(R Z5621 u96 96),(R Z1893 u38 38)⟩⟩,⟨⟨(R Z519 u15 15),(R u57 Z2518 57),(R Z4871 u76 76),(R (R Z5856 u63 63) u127 127)⟩,⟨(R (R Z1073 u69 69) u87 87),(R u57 Z2946 57),Z5321,(R (R Z6536 u28 28) u95 95)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3488,(R (R Z5511 u96 96) u106 106),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u7 Z1986 7),Z3862,(R Z5663 u106 106),(R u7 Z1986 7)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u121 Z2128 121),(R (R Z4777 u76 76) u112 112),(R (R (R Z5767 u63 63) u106 106) u127 127)⟩,⟨(R u65 Z856 65),(R u116 (R u84 Z2699 84) 116),Z5210,(R Z6092 u111 111)⟩,⟨(R u7 Z1143 7),(R u121 Z3048 121),Z5422,Z6802⟩,⟨(R u1 Z1677 1),Z3589,(R (R Z5565 u63 63) u127 127),(R u1 Z1677 1)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z2250,(R Z4810 u76 76),(R Z5786 u106 106)⟩,⟨(R u84 Z905 84),Z2767,(R Z5242 u96 96),(R Z6248 u77 77)⟩,⟨(R u121 Z1265 121),(R u126 (R Z3210 u110 110) 126),Z5451,(R Z7527 u28 28)⟩,⟨Z1773,Z3663,(R Z5595 u96 96),Z1773⟩⟩,⟨⟨Z440,(R (R Z2342 u110 110) u111 111),(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127),(R (R (R Z5822 u63 63) u112 112) u127 127)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z5284 u63 63) u127 127),Z6428⟩,⟨(R Z1364 u28 28),Z3375,(R Z5488 u112 112),(R (R Z7777 u95 95) u99 99)⟩,⟨(R u102 Z1905 102),Z3823,(R (R Z5633 u96 96) u112 112),(R u102 Z1905 102)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R u121 Z2542 121),(R (R Z4886 u76 76) u112 112),(R (R Z5867 u63 63) u127 127)⟩,⟨Z1077,(R u121 Z2955 121),Z5335,(R Z6572 u95 95)⟩,⟨(R u126 Z1535 126),Z3498,Z5527,(R u126 Z1535 126)⟩,⟨(R u7 Z1996 7),Z3868,(R Z5673 u112 112),(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2160 u58 58),(R Z4782 u76 76),(R (R Z5771 u106 106) u112 112)⟩,⟨Z881,(R u116 (R u84 Z2707 84) 116),Z5217,(R (R Z6172 u75 75) u77 77)⟩,⟨Z1191,(R Z3069 u127 127),(R (R Z5430 u63 63) u127 127),(R (R Z6849 u95 95) u99 99)⟩,⟨(R u65 Z1695 65),Z3613,Z5572,(R u65 Z1695 65)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2255,(R Z4820 u76 76),(R (R Z5795 u63 63) u127 127)⟩,⟨(R Z938 u20 20),(R u126 Z2807 126),Z5249,(R Z6264 u77 77)⟩,⟨Z1288,Z3319,(R Z5467 u106 106),(R Z7593 u28 28)⟩,⟨Z1791,Z3713,(R (R Z5611 u96 96) u106 106),Z1791⟩⟩,⟨⟨Z456,(R u62 (R u46 Z2354 46) 62),(R Z4845 u76 76),(R (R (R Z5842 u63 63) u112 112) u127 127)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z5297 u63 63) u112 112) u127 127),(R Z6468 u99 99)⟩,⟨(R Z1391 u75 75),Z3386,Z5495,(R (R Z7791 u95 95) u111 111)⟩,⟨(R u102 Z1963 102),Z3832,(R Z5638 u96 96),(R u102 Z1963 102)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z2560,(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z5968 u77 77)⟩,⟨Z1105,(R u121 Z2961 121),Z5358,(R (R Z6592 u95 95) u111 111)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z3505,(R (R Z5544 u106 106) u112 112),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2052 u38 38),(R Z4331 u106 106),(R Z5691 u112 112),(R Z2052 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12131 ok12131)
