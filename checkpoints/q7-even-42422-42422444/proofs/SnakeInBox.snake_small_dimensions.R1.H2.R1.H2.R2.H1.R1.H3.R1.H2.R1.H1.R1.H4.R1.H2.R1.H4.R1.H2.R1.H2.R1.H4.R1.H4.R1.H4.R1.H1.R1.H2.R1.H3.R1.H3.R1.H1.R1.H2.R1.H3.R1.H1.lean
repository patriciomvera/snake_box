import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27536 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080949679992307736) (lf 286725) (lf 286725)) (node (lf 3288670217) (lf 7527091336166825705524) (lf 3288670217) (lf 3288670217)) (node (lf 8781650092566125297862) (lf 855760901994168332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1657386792662138928)) (node (node (lf 1433745) (lf 1026937269984591896) (lf 1433745) (lf 1433745)) (node (lf 7583703085) (lf 9371909859828724056118) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 7010510430214329516058) (lf 1777753) (lf 1777753)) (lf 1720444884563640414)) (node (node (lf 1677910037) (lf 8412553052910864777244) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 8855473095452583051340) (lf 8523341879) (lf 8523341879)) (node (lf 123710025113761) (lf 8191291208715307974694) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 123156108116112) (lf 9150503887250951602216) (lf 123156108116112) (lf 123156108116112)) (node (lf 15503843527) (lf 9150666049822886068324) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 8781650087062056714310) (lf 66527500754985) (lf 66527500754985)) (lf 3473791))) (node (node (node (lf 873787397950718084) (lf 1144006672784883736) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 8265096207105371308084) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079633) (lf 693636812966674454) (lf 16175079633) (lf 16175079633)) (lf 811091)) (node (node (lf 5436219409) (lf 1080987063388209176) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 7822338323837052616762) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 7231916398394055458848) (lf 15101272277) (lf 15101272277)) (lf 17249067233)) (node (node (lf 10537361555) (lf 8855392004271011168284) (lf 10537361555) (lf 10537361555)) (node (lf 4228259873) (lf 9150593983432754987092) (lf 4228259873) (lf 4228259873)) (node (lf 15772459235) (lf 7969849220534656024624) (lf 15772459235) (lf 15772459235)) (lf 3490133)) (node (node (lf 88253503491431971867082756) (lf 9150611973642008690728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362498449544) (lf 5903624711100845686792) (lf 114362498449544) (lf 114362498449544)) (lf 1071986469458493610) (lf 819740903148535836))) (node (node (node (lf 319495) (lf 1026919677798285336) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 9371954894725486215220) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 7305703369191469744150) (lf 1744981) (lf 1744981)) (lf 8121147479)) (node (node (lf 10403111059) (lf 6715371533333206204444) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 8412724206189379584058) (lf 135801968320663) (lf 135801968320663)) (node (lf 794653) (lf 7674728328156437577760) (lf 794653) (lf 794653)) (lf 3293455)) (node (node (lf 87971467575444) (lf 8855473069064303984668) (lf 87971467575444) (lf 87971467575444)) (node (lf 8338874188302428700867) (lf 9372062998708729348180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681061) (lf 972874283515314224) (lf 130307497681061) (lf 130307497681061)) (lf 3457383)) (node (node (lf 125905692565637) (lf 8633895976193365557292) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 7453232278088559411208) (lf 1679437) (lf 1679437)) (lf 69826572574827) (lf 1144013270459334708))) (node (node (node (lf 42334217805837) (lf 1144014369366392856) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 8265060179407863906358) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 891795196571336726) (lf 52232641372183) (lf 52232641372183)) (lf 16577650871)) (node (node (lf 954862087049461892) (lf 8412526031313100505116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 335897) (lf 9371900864724097204300) (lf 335897) (lf 335897)) (node (lf 14967038159) (lf 792723701350400036) (lf 14967038159) (lf 14967038159)) (lf 3391789)) (node (node (lf 12819095707) (lf 8486313014205142695976) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 8855473106447699329120) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 972881980096708670) (lf 127008828350631) (lf 127008828350631)) (lf 3424627)) (node (node (lf 127005338443943) (lf 8265096202707324796972) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465223) (lf 7969660049559096819724) (lf 5436465223) (lf 5436465223)) (lf 140203773485263) (lf 1117019160485757030)))) (node (node (node (node (lf 548875) (lf 810740295393411096) (lf 548875) (lf 548875)) (node (lf 92919941079177) (lf 8486322028001467220020) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396716473473078771728) (lf 891789699013197836) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 141303419363537)) (node (node (lf 1695879) (lf 1117009263874179096) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 8855446061760190873654) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 7969849208440028119066) (lf 66526963769431) (lf 66526963769431)) (lf 14093884494345342271550)) (node (node (lf 5972893719) (lf 7822338307344378200092) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866551) (lf 9372062994310682837068) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441441) (lf 1071947978162110502) (lf 141302345441441) (lf 141302345441441)) (lf 3227975)) (node (node (lf 11476967587) (lf 8634031081983163662376) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 9150639029324633423974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1071975465952804952) (lf 66528037642281) (lf 66528037642281)) (lf 98965106622488))) (node (node (node (lf 10000343173) (lf 963864884028997656) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 8855392017465150701620) (lf 129205167038635) (lf 129205167038635)) (node (lf 8855446076609906966672) (lf 7010483406417541988374) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2007251)) (node (node (lf 14026940557) (lf 1053967664244621336) (lf 14026940557) (lf 14026940557)) (node (lf 16376045732) (lf 9150503897146556252218) (lf 16376045732) (lf 16376045732)) (node (lf 1117015867454570708) (lf 7969786161343779700768) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1157564758855909600)) (node (node (lf 12550627475) (lf 8412724189696705167388) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 8855464092651374805076) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7305793455477668479024) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 125905424130211) (lf 9150666016837537234984) (lf 125905424130211) (lf 125905424130211)) (node (lf 1663051) (lf 7969669054559328321544) (lf 1663051) (lf 1663051)) (lf 15906726117) (lf 963862688294420520))) (node (node (node (lf 1368199) (lf 1116991671687872536) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 9150639001836842729524) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 8781442895090918227990) (lf 119311307530389) (lf 119311307530389)) (lf 8523800631)) (node (node (lf 1220629) (lf 8412471988117571960860) (lf 1220629) (lf 1220629)) (node (lf 135252212498582) (lf 9371972912422530613306) (lf 135252212498582) (lf 135252212498582)) (node (lf 1826911) (lf 8781541979780278698016) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 1302559) (lf 9371999917527620468764) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 8634112172065223917654) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099004218327990436) (lf 7969885257028256448574) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441003)) (node (node (lf 8412490009117514285188) (lf 8412553061706957799468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5167996997) (lf 765686710423339016) (lf 5167996997) (lf 5167996997)) (lf 132507192090855) (lf 1035927978913873974))) (node (node (node (lf 112710479126669) (lf 1026922976333217816) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 9150503894947532996662) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 972859989864153110) (lf 122610110881991) (lf 122610110881991)) (lf 1693419988264484952)) (node (node (lf 84022336846697872777953286) (lf 6863008536317934354460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511308763640348606488) (lf 8412724216084984234060) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 17114587295) (lf 7010555472807673069606) (lf 17114587295) (lf 17114587295)) (lf 3211569)) (node (node (lf 14966841503) (lf 7822239234749645635624) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 9150639026026098540640) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 7674737355146901635140) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 6715398561535624495238) (lf 9150539918246993887276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6375989319) (lf 7674521151578461880332) (lf 6375989319) (lf 6375989319)) (lf 9372026984762366017742) (lf 1144050653854679160)))) (node (node (node (node (lf 1335429) (lf 954855485616750616) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 9150422829054728552500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16174948559) (lf 8781623033578455236620) (lf 16174948559) (lf 16174948559)) (lf 1153054011731837136)) (node (node (lf 927837191354318982) (lf 1035945568885194776) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030833297) (lf 8855464076158700388406) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332377) (lf 972862188887408666) (lf 53332287332377) (lf 53332287332377)) (lf 140204310257855)) (node (node (lf 2214797321) (lf 8633995046589074866204) (lf 2214797321) (lf 2214797321)) (node (lf 140200551833759) (lf 8634040113371674230868) (lf 140200551833759) (lf 140200551833759)) (node (lf 1153045214564909216) (lf 8781442906086034505770) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195211)) (node (node (lf 15235113123) (lf 8412724196293774934056) (lf 15235113123) (lf 15235113123)) (node (lf 14564335815) (lf 9150666053121420951658) (lf 14564335815) (lf 14564335815)) (lf 1630363545429098570) (lf 123154362794008))) (node (node (node (lf 11074117765) (lf 1116987273641295896) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438178) (lf 8486466143189543338036) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1745107) (lf 8191075027137100775446) (lf 1745107) (lf 1745107)) (lf 135256306630866)) (node (node (lf 11879587985) (lf 1080990361923141656) (lf 11879587985) (lf 11879587985)) (node (lf 4228309043) (lf 8412670162993851039802) (lf 4228309043) (lf 4228309043)) (node (lf 14161633435) (lf 7231979448788838760480) (lf 14161633435) (lf 14161633435)) (lf 3482023)) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8855473099850629562452) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7969885249331675054128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845)) (node (node (lf 99517413531813) (lf 7896017206044386557996) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206509478091) (lf 7010483398720960593928) (lf 129206509478091) (lf 129206509478091)) (lf 16175177933) (lf 918828891043889196))) (node (node (node (lf 11342520453) (lf 954863182198259736) (lf 11342520453) (lf 11342520453)) (node (lf 1062944631225090188) (lf 7822257256844736544822) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109332) (lf 8191210135125922136086) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16712130791)) (node (node (lf 117110136283283) (lf 7527046286976412385308) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623157) (lf 9150666026733141884986) (lf 8120623157) (lf 8120623157)) (node (lf 15101321423) (lf 936836690403262496) (lf 15101321423) (lf 15101321423)) (lf 3195173)) (node (node (lf 2080595991) (lf 7822194198753371848744) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 9371999949413457674326) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 7969903271426765963326) (lf 61029942616135) (lf 61029942616135)) (lf 3309935)) (node (node (lf 1368103) (lf 7896125292435443646508) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 8781505937789120135176) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735783) (lf 1035944471588290644))) (node (node (node (lf 112711552835717) (lf 1008918473160097816) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 8412670160794827784246) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 7010483408616565243930) (lf 135804250415255) (lf 135804250415255)) (lf 136905708437720)) (node (node (lf 100615985488019) (lf 8412535038512355262492) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814563866) (lf 9150593979034708475980) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 7969849215037097885734) (lf 1843297) (lf 1843297)) (lf 3227961)) (node (node (lf 6509830173) (lf 9150404808059149271080) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 9372063005305799114848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108012517094375590) (lf 8781623064364780814404) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321)) (node (node (lf 8486322024707295297670) (lf 9150593961442522431532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 6493974566855176880140) (lf 14966989007) (lf 14966989007)) (lf 9372026984762097385646) (lf 819740897712504856)))) (node (node (node (node (lf 1597575) (lf 1035920280117379096) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8633995059783214399540) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 8781505944386189901844) (lf 14027432081) (lf 14027432081)) (lf 1153054011731607728)) (node (node (lf 5435957261) (lf 1144031961552699416) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 9371981917422762115126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 8191102054232423186464) (lf 14564384981) (lf 14564384981)) (lf 1153061708849987774)) (node (node (lf 10404098780955983101962) (lf 8265096193911231774748) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1144019321196232862) (lf 8412724220483030745172) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6913040483) (lf 8781541985277836836906) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 55528357437477) (lf 9150593959243499175976) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027366537) (lf 7231754255613330292744) (lf 14027366537) (lf 14027366537)) (lf 131407411962059) (lf 131950455947288))) (node (node (node (lf 13221798021) (lf 918833285130780696) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 8486511179185817124916) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 8191102048734865047574) (lf 14430134467) (lf 14430134467)) (lf 2007221)) (node (node (lf 1812127763) (lf 1144042956669141016) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 9371900854828492554298) (lf 3691307031) (lf 3691307031)) (node (lf 14094516378) (lf 8191210140623480274976) (lf 14094516378) (lf 14094516378)) (lf 3326221)) (node (node (lf 88521223397517) (lf 8855464061865049227292) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 9150639019429028773972) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339044) (lf 909823888732012592) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539301)) (node (node (lf 125906229469349) (lf 7527091331768779194412) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893198019) (lf 720650714149552136) (lf 13893198019) (lf 13893198019)) (lf 15906480301) (lf 1008905281637974068))) (node (node (node (lf 221195) (lf 1035927976698888216) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 8486340043499488362550) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 7674728322658879438870) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 117110136283269) (lf 6715425576528734748700) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623145) (lf 8486457149184428113996) (lf 8120623145) (lf 8120623145)) (node (lf 140202833862871) (lf 8781623044573571514400) (lf 140202833862871) (lf 140202833862871)) (lf 3309863)) (node (node (lf 10805829783) (lf 7527082322370501181480) (lf 10805829783) (lf 10805829783)) (node (lf 15369609413) (lf 8855464099248444571744) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 8191291221909447508030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441009)) (node (node (lf 88859811120685952419553286) (lf 8855355984270085161004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062963875027697804) (lf 7674755336560062316552) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 140203907735727) (lf 1117010364392734806))) (node (node (node (lf 918828891648401540) (lf 1117004865827602456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 9150539923744552026166) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 7674566195271317061658) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007277)) (node (node (lf 963857191810515078) (lf 9150404801462079504412) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550750362) (lf 8855464088253328293964) (lf 12550750362) (lf 12550750362)) (node (lf 12986944728738332016672) (lf 882796793409601574) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473723)) (node (node (lf 123705863938193) (lf 9371783751342576058408) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893165251) (lf 9371981942711529554020) (lf 13893165251) (lf 13893165251)) (node (lf 66527500755045) (lf 936857581124190278) (lf 66527500755045) (lf 66527500755045)) (lf 3359103)) (node (node (lf 57727649128487) (lf 8634112148975479734316) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 7305703363693911605260) (lf 16040714443) (lf 16040714443)) (lf 62129856913457) (lf 1008892084880637976))))) (node (node (node (node (node (lf 548869) (lf 1116978477548142616) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 7822239241346715402292) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 8781505939988143390732) (lf 1712209) (lf 1712209)) (lf 1657386792661942320)) (node (node (lf 1695889) (lf 1035944469373550616) (lf 1695889) (lf 1695889)) (node (lf 7583703081) (lf 8412724203990356328502) (lf 7583703081) (lf 7583703081)) (node (lf 53332287348821) (lf 747682207518474266) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884563640382)) (node (node (lf 2214797335) (lf 8486340029205837201436) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 9150621000632472748108) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490593) (lf 972868785957175334) (lf 141302345490593) (lf 141302345490593)) (lf 3227973)) (node (node (lf 2617548835) (lf 8265096200508301541416) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 9372026978707803340900) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 1071965570348154950) (lf 66528037642341) (lf 66528037642341)) (lf 3506559))) (node (node (node (lf 872488965) (lf 810742494416699416) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 8412670159695316156468) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206673) (lf 8781343815899115896854) (lf 15101206673) (lf 15101206673)) (lf 1666396739890462770)) (node (node (lf 9731940489) (lf 1117015860944044056) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 8265060181606887161914) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 7305703374689027883040) (lf 136904298930389) (lf 136904298930389)) (lf 17249018097)) (node (node (lf 12550643867) (lf 9150539909450900865052) (lf 12550643867) (lf 12550643867)) (node (lf 401441) (lf 9371954912317672259668) (lf 401441) (lf 401441)) (node (lf 15369789635) (lf 8191210149419573297200) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 88255274414894044227608610) (lf 9371972902526925963304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118760544960648) (lf 7969660047360073564168) (lf 118760544960648) (lf 118760544960648)) (lf 1062978719843958954) (lf 954848891969896476))) (node (node (node (lf 581639) (lf 1035926877187244056) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9150611980239078457396) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933445) (lf 7674638250666331865110) (lf 5704933445) (lf 5704933445)) (lf 8121147447)) (node (node (lf 14161207443) (lf 7527028272577902870556) (lf 14161207443) (lf 14161207443)) (node (lf 104465886920854) (lf 8855446063959214129210) (lf 104465886920854) (lf 104465886920854)) (node (lf 696397) (lf 7674737335355692335136) (lf 696397) (lf 696397)) (lf 3326223)) (node (node (lf 87971467575436) (lf 9150620974244193681436) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 8486511197877514797142) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 1071953475720249392) (lf 125909316706469) (lf 125909316706469)) (lf 3309929)) (node (node (lf 125906229436549) (lf 9371765739143089799212) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 8191102041038283653128) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574823) (lf 954863185621057590))) (node (node (node (lf 81000833945388945089052676) (lf 954865381221548056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 8412634131997808754742) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 7674755344256643710998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9372063017957162926262)) (node (node (lf 954862087519248516) (lf 8486313007608072929308) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 991273) (lf 8412679180088710447180) (lf 991273) (lf 991273)) (node (lf 17114587351) (lf 972867686445547556) (lf 17114587351) (lf 17114587351)) (lf 3457325)) (node (node (lf 14966579355) (lf 8855247895680004816936) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 9150621011627589025888) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 8781623061066245931070) (lf 135805726941383) (lf 135805726941383)) (lf 3473779)) (node (node (lf 127005875314855) (lf 8412670155297269645356) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449747535) (lf 6493929530858903093260) (lf 7449747535) (lf 7449747535)) (lf 140203773485231) (lf 1144040758250029158)))) (node (node (node (node (lf 548883) (lf 819747494782369816) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 9150404814656219037748) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448525) (lf 7969930265536739541004) (lf 14027448525) (lf 14027448525)) (lf 132507191877809)) (node (node (lf 1433759) (lf 1144030862041055256) (lf 1433759) (lf 1433759)) (node (lf 132503030849705) (lf 9150593966940080570422) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348761) (lf 8781505947684724785178) (lf 53332287348761) (lf 53332287348761)) (lf 141304358887647)) (node (node (lf 18143619751945) (lf 8265060165114212745244) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551866543) (lf 8265105231896812109908) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345375905) (lf 7010555475006696325162) (lf 141302345375905) (lf 141302345375905)) (lf 3260743)) (node (node (lf 15235063971) (lf 8855392010868080934952) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 9150666050922397696102) (lf 14027382981) (lf 14027382981)) (node (lf 13282196226605860044840) (lf 1071978764487688286) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 100064618266648))) (node (node (node (lf 11074084997) (lf 1008900880973791256) (lf 11074084997) (lf 11074084997)) (node (lf 129205167055019) (lf 9150539922645040398388) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 7305631311597431685142) (lf 1728595) (lf 1728595)) (lf 2023651)) (node (node (lf 10805715081) (lf 1080989262411497496) (lf 10805715081) (lf 10805715081)) (node (lf 16376045716) (lf 9371864826031473524794) (lf 16376045716) (lf 16376045716)) (node (lf 14967005387) (lf 8191147090228696973344) (lf 14967005387) (lf 14967005387)) (lf 3187075)) (node (node (lf 837756402579759250) (lf 8486511165991677591580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5033730115) (lf 9150611997831264501844) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 7674728336952530599984) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 99517413499043) (lf 9372062974519473537064) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175202411205714526218) (lf 8191029983444245594120) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 15906726093) (lf 1008898684568207400))) (node (node (node (lf 1630343) (lf 1144013269854748696) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 9150666023434607001652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 7305766419586253045782) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679)) (node (node (lf 46732801155093) (lf 9150341751067296202780) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220062870) (lf 9150620990736868098106) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701911) (lf 7674755349754201849888) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 2214846491) (lf 9150666010240467468316) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 9150621006130030886998) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 8191246185913173721150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 8412526037914533249156) (lf 9150422824656682041388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 792708308187611144) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735787) (lf 1116992772206690358))) (node (node (node (lf 112711552868493) (lf 1116994970222805016) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 9371864823832450269238) (lf 16040468655) (lf 16040468655)) (node (lf 135804653084887) (lf 8781623039076013375510) (lf 135804653084887) (lf 135804653084887)) (lf 141303956299993)) (node (node (lf 84023517438318590189256710) (lf 7527091322972686172188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 8486511192379956658252) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579599) (lf 792724800862027814) (lf 140202699579599) (lf 140202699579599)) (lf 3309873)) (node (node (lf 8191210140627843104918) (lf 8264961092519480180776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 9371999954911015813216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846534) (lf 891820485338775620) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424633)) (node (node (lf 8486285992611741450374) (lf 9371900847131911159852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 675616916899020812) (lf 7449731143) (lf 7449731143)) (lf 9372026984762366017710) (lf 756690501989793816)))) (node (node (node (node (lf 1597573) (lf 963862685005709336) (lf 1597573) (lf 1597573)) (node (lf 92919873962120) (lf 7822338320538517733428) (lf 92919873962120) (lf 92919873962120)) (node (lf 132506252353743) (lf 5903633724897170210836) (lf 132506252353743) (lf 132506252353743)) (lf 1153054011731837104)) (node (node (lf 1187857) (lf 1053959967663112216) (lf 1187857) (lf 1187857)) (node (lf 132503030800529) (lf 9150611981338590085174) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526426865689) (lf 6494001599448057430048) (lf 66526426865689) (lf 66526426865689)) (lf 140203773386943)) (node (node (lf 5972959257) (lf 8855355975473992138780) (lf 5972959257) (lf 5972959257)) (node (lf 860289795624386718) (lf 8855401042256591503444) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564843680) (lf 7969849217236121141290) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244363)) (node (node (lf 1017906985415508131) (lf 8486511172588747358248) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14027382921) (lf 9372063010803357253738) (lf 14027382921) (lf 14027382921)) (lf 1630363545429098538) (lf 125353386082328))) (node (node (node (lf 13221601413) (lf 1144008871808172056) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064430763) (lf 9150548929844295155764) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14295916739) (lf 720658410730946582) (lf 14295916739) (lf 14295916739)) (lf 2040053)) (node (node (lf 14027071633) (lf 1117019159478976536) (lf 14027071633) (lf 14027071633)) (node (lf 3691405335) (lf 8486457139288823463994) (lf 3691405335) (lf 3691405335)) (node (lf 14899888330) (lf 7305766425083811184672) (lf 14899888330) (lf 14899888330)) (lf 3178761)) (node (node (lf 15944730714125) (lf 9371954881531346681884) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 891809490222497840) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 95119098552453) (lf 8264952087519248678956) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980291) (lf 7305631303900850290696) (lf 13758980291) (lf 13758980291)) (lf 16175177901) (lf 819754097288069172))) (node (node (node (lf 11342585993) (lf 963870381587218456) (lf 11342585993) (lf 11342585993)) (node (lf 1062946280693858444) (lf 7896044233139708969014) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 855766399552307222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130775)) (node (node (lf 99516339626117) (lf 7822194192156302082076) (lf 99516339626117) (lf 99516339626117)) (node (lf 450601) (lf 9372062984415078187066) (lf 450601) (lf 450601)) (node (lf 17114603743) (lf 8781587015776552484896) (lf 17114603743) (lf 17114603743)) (lf 3162407)) (node (node (lf 6375596059) (lf 8264916056523206393896) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 9150666042126304673878) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 909831585313407038) (lf 61029942616103) (lf 61029942616103)) (lf 3342703)) (node (node (lf 56628540153895) (lf 8265060173910305767468) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 7453367386077380771848) (lf 112713566560397) (lf 112713566560397)) (lf 132507192058063) (lf 1117009264881107028))) (node (node (node (lf 112711552966797) (lf 1026932871938015256) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8486457137089800208438) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 7231844337501482516506) (lf 118211661586583) (lf 118211661586583)) (lf 140754200461528)) (node (node (lf 118209782145171) (lf 8486322014807327686684) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 9371954907919625748556) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 8191210143922015158310) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 6509830169) (lf 9371765736944066543656) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 8634112179761805312100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1108016365720617126) (lf 7674755370644922777670) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3187075)) (node (node (lf 1384489) (lf 9371954890327439704108) (lf 1384489) (lf 1384489)) (node (lf 16040730831) (lf 7674566187574735667212) (lf 16040730831) (lf 16040730831)) (lf 9372022478413690945710) (lf 918820090991050776)))) (node (node (node (node (lf 1335443) (lf 1053934678895296536) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 8855355988668131672116) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353741) (lf 6493947550754970746902) (lf 132506252353741) (lf 132506252353741)) (lf 1153054011597390000)) (node (node (lf 5435957257) (lf 1026943867054456856) (lf 5435957257) (lf 5435957257)) (node (lf 1080961229026295952) (lf 9150639002936354357302) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762043093) (lf 6494019613846566944800) (lf 136903762043093) (lf 136903762043093)) (lf 1153061708313116862)) (node (node (lf 102815008792731) (lf 8412670146501176623132) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019320927797406) (lf 8486511196778003169364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181475939) (lf 972870984980430890) (lf 7181475939) (lf 7181475939)) (lf 3293521)) (node (node (lf 55528894308389) (lf 9371954888128416448552) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564237449) (lf 7453115184498247565320) (lf 14564237449) (lf 14564237449)) (lf 131407411962027) (lf 136348502523928))) (node (node (node (lf 7231862348606289805445) (lf 954862082686615576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 8634085131775761973300) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 765694407004733462) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 10134659219) (lf 1117024657037197336) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8486466146488078221370) (lf 34638307581975) (lf 34638307581975)) (node (lf 122059885199514) (lf 855771897110446112) (lf 122059885199514) (lf 122059885199514)) (lf 3162383)) (node (node (lf 86322065875085) (lf 9150611967044938924060) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 9371999948313946046548) (lf 15235342531) (lf 15235342531)) (node (lf 13134550210374361710628) (lf 8781560002974881234992) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359079)) (node (node (lf 125905424130181) (lf 7822239236948668891180) (lf 125905424130181) (lf 125905424130181)) (node (lf 15772278987) (lf 6272640657369000624136) (lf 15772278987) (lf 15772278987)) (lf 8855504637150434525356) (lf 1026919680147488820))) (node (node (node (lf 352267) (lf 1053942375476805656) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 9150422830154240180278) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 882787997316579350) (lf 52232775721031) (lf 52232775721031)) (lf 17114783927)) (node (node (lf 810733704834072708) (lf 7527082315773431414812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 434217) (lf 8634031101774372962380) (lf 434217) (lf 434217)) (node (lf 123710025162911) (lf 999887085186564128) (lf 123710025162911) (lf 123710025162911)) (lf 3326247)) (node (node (lf 12819112095) (lf 7822230227550390878248) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 9150612004428334268512) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118798886) (lf 936853183077679166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457393)) (node (node (lf 100616656707747) (lf 9150503889449974857772) (lf 100616656707747) (lf 100616656707747)) (node (lf 1062962225558880396) (lf 909801898499457032) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203773485287) (lf 1035951068658057312))) (node (node (node (lf 81605370723245044590002182) (lf 1144026463994478616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703017) (lf 9371900852629469298742) (lf 3288703017) (lf 3288703017)) (node (lf 9076770979996205891734) (lf 7969714100451206758426) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17181868268)) (node (node (lf 963870385950048390) (lf 9371765730346996776988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 9150611993433217990732) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 8191246172719034187814) (lf 123710025179345) (lf 123710025179345)) (lf 3522875)) (node (node (lf 88521290514576) (lf 7822338313941447966760) (lf 88521290514576) (lf 88521290514576)) (node (lf 14430036163) (lf 8855491123045232099428) (lf 14430036163) (lf 14430036163)) (node (lf 57731273498665) (lf 8781587036667273412678) (lf 57731273498665) (lf 57731273498665)) (lf 3383707)) (node (node (lf 2751782921) (lf 9150620983040286703660) (lf 2751782921) (lf 2751782921)) (node (lf 14966972615) (lf 7674638245168773726220) (lf 14966972615) (lf 14966972615)) (lf 62129856716849) (lf 1026906483658555416))))) (node (node (node (node (node (lf 155659) (lf 1144000075715018776) (lf 155659) (lf 155659)) (node (lf 7046766601) (lf 8264961099116549947444) (lf 7046766601) (lf 7046766601)) (node (lf 12396644407632502292496) (lf 7453376395475658784780) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1657386792259289136)) (node (node (lf 1302663) (lf 1053958868151468056) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 8486511180285328752694) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 765696606027989018) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884563509310)) (node (node (lf 48930482233367) (lf 9150422815860589019164) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911309487) (lf 9150639015030982262860) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345441489) (lf 999890383721447462) (lf 141302345441489) (lf 141302345441489)) (lf 3162439)) (node (node (lf 2886000675) (lf 8412670153098246389800) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 9372063007504822370404) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 972891875701358672) (lf 62129454227497) (lf 62129454227497)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 918828887084204056) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 8486457135990288580660) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174948497) (lf 6125039690877872898070) (lf 16174948497) (lf 16174948497)) (lf 2023669)) (node (node (lf 10805715085) (lf 1144037459110920216) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 8412634134196832010298) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 7453277327278972731424) (lf 16711885013) (lf 16711885013)) (lf 17249018081)) (node (node (lf 10671579283) (lf 9371900838335818137628) (lf 10671579283) (lf 10671579283)) (node (lf 175926021586976) (lf 8486529211176512684116) (lf 175926021586976) (lf 175926021586976)) (node (lf 15369789603) (lf 855780693203468336) (lf 15369789603) (lf 15369789603)) (lf 3490135)) (node (node (lf 95119098552483) (lf 8855473075661373751336) (lf 95119098552483) (lf 95119098552483)) (node (lf 118761216065672) (lf 5903633718300100444168) (lf 118761216065672) (lf 118761216065672)) (lf 1071985919098699946) (lf 1116978478555529244))) (node (node (node (lf 1122439) (lf 1053941275965161496) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 8855473082258443518004) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 7969786155846221561878) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8523800679)) (node (node (lf 14161240211) (lf 7822176177757792567324) (lf 14161240211) (lf 14161240211)) (node (lf 135252682399910) (lf 8486529196882861523002) (lf 135252682399910) (lf 135252682399910)) (node (lf 696349) (lf 7969885240535582031904) (lf 696349) (lf 696349)) (lf 3211543)) (node (node (lf 86321998758028) (lf 9371981903129110954012) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 9150593984532266614870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 7969876249829001691198) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359083)) (node (node (lf 6641602578041397330052) (lf 7822257251347178405932) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436448843) (lf 747672311913824264) (lf 5436448843) (lf 5436448843)) (lf 69826438324327) (lf 963870384875814966))) (node (node (node (lf 81000834017446539126980612) (lf 963872580610506776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 8486421108292781178934) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 936831192845123606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929)) (node (node (lf 1237015) (lf 8633886960198017777692) (lf 1237015) (lf 1237015)) (node (lf 991257) (lf 8486466156383682871372) (lf 991257) (lf 991257)) (node (lf 14967038111) (lf 7010528451209908797478) (lf 14967038111) (lf 14967038111)) (lf 3522861)) (node (node (lf 12819095703) (lf 9150395800859894513704) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 9371981940512506298464) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 8781650082664010203198) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 127005875298467) (lf 8486457131592242069548) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 7231799293808627335180) (lf 5302214727) (lf 5302214727)) (lf 140203773452495) (lf 1117021359509012586)))) (node (node (node (node (lf 548899) (lf 837761893560287256) (lf 548899) (lf 548899)) (node (lf 97318121808009) (lf 7822257255745224917044) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085573325) (lf 936825695286984716) (lf 123709085573325) (lf 123709085573325)) (lf 132507057660081)) (node (node (lf 1695903) (lf 1008923970718318616) (lf 1695903) (lf 1695903)) (node (lf 97318390276241) (lf 9371954895824997842998) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426882073) (lf 891797395594592282) (lf 66526426882073) (lf 66526426882073)) (lf 141304358887615)) (node (node (lf 2214797333) (lf 8412634117704157593628) (lf 2214797333) (lf 2214797333)) (node (lf 140200551866527) (lf 8412679184486756958292) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564909264) (lf 7305703380186586021930) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293511)) (node (node (lf 11476983971) (lf 9150539916047970631720) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 9372026979807314968678) (lf 14564253893) (lf 14564253893)) (lf 1925227) (lf 116557292929048))) (node (node (node (lf 13221568645) (lf 1026915279751708696) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 9371900851529957670964) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 7674566193072293806102) (lf 5839167571) (lf 5839167571)) (lf 2023635)) (node (node (lf 11879456905) (lf 1117018059967332376) (lf 11879456905) (lf 11879456905)) (node (lf 134152566636692) (lf 7896161328929044070458) (lf 134152566636692) (lf 134152566636692)) (node (lf 14967005339) (lf 792721502327144480) (lf 14967005339) (lf 14967005339)) (lf 3318163)) (node (node (lf 1286173) (lf 8634085118581622439964) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 9371972926716181774420) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7453376415266868084784) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 125905692565667) (lf 7527082324569524437036) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 675614717875765256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726061) (lf 1116985075625295912))) (node (node (node (lf 9740061023700435124228) (lf 837769590141796376) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 9372062981116543303732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 7674701301061115166742) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 99516339626131) (lf 6715389547731715719196) (lf 99516339626131) (lf 99516339626131)) (node (lf 450613) (lf 9371981919621785370682) (lf 450613) (lf 450613)) (node (lf 12913153249393488019486) (lf 8781559994178788212768) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195163)) (node (node (lf 2214846487) (lf 9372062967922403770396) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 9371981935014948159574) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820014244) (lf 891817186803892286) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539307)) (node (node (lf 8412526040113556504708) (lf 9371783753541599313964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 7969849198544423469064) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090831) (lf 1144014369970962486))) (node (node (node (lf 95118293049477) (lf 1144016568389681176) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 7896161326730020814902) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881943) (lf 1071939182069088278) (lf 122610110881943) (lf 122610110881943)) (lf 1153058410315284696)) (node (node (lf 84023517546404981246148614) (lf 7822239228152575868956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 8634085144969901506636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699579551) (lf 7231979452087373643814) (lf 140202699579551) (lf 140202699579551)) (lf 3326257)) (node (node (lf 1318945) (lf 8412535045109425029160) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 8781560013969997512772) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 8486322021408760414342) (lf 9150548925446248644652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027448523) (lf 7305604284502109274124) (lf 14027448523) (lf 14027448523)) (lf 8855513644349823500462) (lf 774704900767711256)))) (node (node (node (node (lf 1204359) (lf 1008898681950502936) (lf 1204359) (lf 1204359)) (node (lf 96768366002312) (lf 8265060178308352278580) (lf 96768366002312) (lf 96768366002312)) (node (lf 15101206733) (lf 7969687075554907602964) (lf 15101206733) (lf 15101206733)) (lf 1085498367919390896)) (node (node (lf 2214731789) (lf 1080981565829988376) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 9371972910223507357750) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769369) (lf 7010510433512864399392) (lf 66526963769369) (lf 66526963769369)) (lf 1153061708850118878)) (node (node (lf 5972893705) (lf 9150503880653881835548) (lf 5972893705) (lf 5972893705)) (node (lf 1144019321196298414) (lf 9150548947436481200212) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1153045214162190496) (lf 855777394668585002) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3342667)) (node (node (lf 1351717) (lf 8634085125178692206632) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 9372063014101892137072) (lf 14564253833) (lf 14564253833)) (lf 1630361895557480490) (lf 126452897726488))) (node (node (node (lf 11074183301) (lf 819754091852234776) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204834) (lf 9371909858729212428340) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916691) (lf 8781370837496880168982) (lf 14295916691) (lf 14295916691)) (lf 2007269)) (node (node (lf 14027202705) (lf 1144040757645852696) (lf 14027202705) (lf 14027202705)) (node (lf 4228309031) (lf 8855392020763685584954) (lf 4228309031) (lf 4228309031)) (node (lf 14899888282) (lf 7674701306558673305632) (lf 14899888282) (lf 14899888282)) (lf 3178765)) (node (node (lf 18143888187405) (lf 8486529180390187106332) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 9371981933915436531796) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 8781541988576371720240) (lf 55531981545509) (lf 55531981545509)) (lf 3457381)) (node (node (lf 125905692598437) (lf 9150395803058917769260) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206375243971) (lf 7969714090555602108424) (lf 129206375243971) (lf 129206375243971)) (lf 15906676941) (lf 954862086109429812))) (node (node (node (lf 756683911430455428) (lf 1008906378532012056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 8264979114614571089974) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 8781505945485701529622) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712130743)) (node (node (lf 117108525670533) (lf 9150359765465805717532) (lf 117108525670533) (lf 117108525670533)) (node (lf 450585) (lf 8265096220299510841420) (lf 450585) (lf 450585)) (node (lf 15101321375) (lf 8191327234213792120864) (lf 15101321375) (lf 15101321375)) (lf 3211559)) (node (node (lf 6375858207) (lf 9150359772062875484200) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 8486529217773582450784) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 8781560010671462629438) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 88858040197222780681601030) (lf 8412634126500250615852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697860) (lf 7674728314962298044424) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507192058031) (lf 1008923973335646294))) (node (node (node (lf 774704907479523460) (lf 1035940071326973976) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 8634031089679745056822) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 7305631313796454940698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105589)) (node (node (lf 118209782210711) (lf 8633895967397272535068) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752216234) (lf 8486529206778466173004) (lf 12752216234) (lf 12752216234)) (node (lf 53332690018337) (lf 855775195645329446) (lf 53332690018337) (lf 53332690018337)) (lf 3391803)) (node (node (lf 87046200935750735069642768) (lf 7822257249148155150376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736550504854511622) (lf 8855473108646722584676) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870067985174806694) (lf 8781560015069509140550) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 26940786663461) (lf 9150611975841031946284) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 7969714092754625363980) (lf 13893198023) (lf 13893198023)) (lf 1974385) (lf 954848888546885656)))) (node (node (node (node (lf 1597587) (lf 1080956277062172696) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9150503893848021368884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 7674539171474529533974) (lf 123709085556881) (lf 123709085556881)) (lf 974947)) (node (node (lf 3288604689) (lf 1035951066443415576) (lf 3288604689) (lf 3288604689)) (node (lf 1080961228892078224) (lf 9371999931821271629878) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272279) (lf 7010528447911373914144) (lf 15101272279) (lf 15101272279)) (lf 17249067257)) (node (node (lf 10671595675) (lf 8486457122796149047324) (lf 10671595675) (lf 10671595675)) (node (lf 516145) (lf 8634085149367948017748) (lf 516145) (lf 516145)) (node (lf 7181492323) (lf 8781623050071129653290) (lf 7181492323) (lf 7181492323)) (lf 3342673)) (node (node (lf 55528894341157) (lf 8486529186987256873000) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335753) (lf 7674476113383164837896) (lf 14564335753) (lf 14564335753)) (lf 1071986469458690250) (lf 139647037456408))) (node (node (node (lf 73735) (lf 963869282075574296) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 8855446060660679245876) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728707) (lf 7010555464011580047382) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 10403094675) (lf 1144046255204073496) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 9150548933142830039098) (lf 105015642742935) (lf 105015642742935)) (node (lf 794709) (lf 8781505950983259668512) (lf 794709) (lf 794709)) (lf 3244303)) (node (node (lf 88521223348365) (lf 9371972895929856196636) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 9150666041026793046100) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 936845486496284720) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231)) (node (node (lf 99517413499013) (lf 8264961094718503436332) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246211) (lf 6494001586253917896712) (lf 15772246211) (lf 15772246211)) (lf 1957999) (lf 1053941277911760948))) (node (node (node (lf 614411) (lf 1080963973643681816) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 9371783759039157452854) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 7674737329858134196246) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 954848892909928580) (lf 7822230220953321111580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 434201) (lf 8855392030659290234956) (lf 434201) (lf 434201)) (node (lf 140202833862863) (lf 1071944679627227168) (lf 140202833862863) (lf 140202833862863)) (lf 3195179)) (node (node (lf 14966595743) (lf 8264952085320225423400) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 9371972933313251541088) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526599) (lf 8781587032269226901566) (lf 131407143526599) (lf 131407143526599)) (lf 3482023)) (node (node (lf 127004935774371) (lf 9371864818334892130348) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062963875027648652) (lf 972852293282758664) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 131407411994831) (lf 1117015861950873696))) (node (node (node (lf 1187975) (lf 963886874261880856) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 8486466144289054965814) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 720660609754202138) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087)) (node (node (lf 963870386419851398) (lf 7822257242551085383708) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228341815) (lf 9371972922318135263308) (lf 4228341815) (lf 4228341815)) (node (lf 141302345490649) (lf 891803992664358950) (lf 141302345490649) (lf 141302345490649)) (lf 3350935)) (node (node (lf 123156108132508) (lf 8265060171711282511912) (lf 123156108132508) (lf 123156108132508)) (node (lf 15503777987) (lf 9150639028225121796196) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 972886378143219782) (lf 66528037642343) (lf 66528037642343)) (lf 3408255)) (node (node (lf 7046766631) (lf 9150666019036560490540) (lf 7046766631) (lf 7046766631)) (node (lf 16040714439) (lf 7969786150348663422988) (lf 16040714439) (lf 16040714439)) (lf 62129454063665) (lf 1035913683047514136))))) (node (node (node (node (node (lf 286731) (lf 774711497837576216) (lf 286731) (lf 286731)) (node (lf 97318121824421) (lf 8412535051706494795828) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716465226540220432) (lf 7674737324360576057356) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192107217)) (node (node (lf 1433735) (lf 1080980466318344216) (lf 1433735) (lf 1433735)) (node (lf 97318524526761) (lf 8634085132875273601078) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106603545) (lf 7674638252865355120666) (lf 48934106603545) (lf 48934106603545)) (lf 1720444884026638398)) (node (node (lf 1677910025) (lf 9371783744745506291740) (lf 1677910025) (lf 1677910025)) (node (lf 105015911309471) (lf 9150666036628746534988) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622460577) (lf 8781650069469870669862) (lf 123709622460577) (lf 123709622460577)) (lf 3211591)) (node (node (lf 11208532131) (lf 8486457129393218813992) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 8855491124144743727206) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 999913473465630800) (lf 66527500738601) (lf 66527500738601)) (lf 92368036757528))) (node (node (node (lf 9463472261) (lf 954857684640038936) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 8634031088580233429044) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353681) (lf 6493974572352735019030) (lf 132506252353681) (lf 132506252353681)) (lf 2007267)) (node (node (lf 11879456909) (lf 1035953265466703896) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 8486421110491804434490) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950553) (lf 7674638256163890004000) (lf 16711950553) (lf 16711950553)) (lf 17248952545)) (node (node (lf 12550660251) (lf 8486466129995403804700) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 8634103163766457532500) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 8781505959779352690736) (lf 15772475619) (lf 15772475619)) (lf 3211615)) (node (node (lf 99517145063587) (lf 9150620980841263448104) (lf 99517145063587) (lf 99517145063587)) (node (lf 118761216049288) (lf 7010438362724686807048) (lf 118761216049288) (lf 118761216049288)) (lf 16175177963) (lf 819747500218302504))) (node (node (node (lf 1237127) (lf 1080962874132037656) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 9150620987438333214772) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530437) (lf 792716004769005590) (lf 119311307530437) (lf 119311307530437)) (lf 8523800663)) (node (node (lf 945840594210685075) (lf 8264898035527627112476) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135252682399894) (lf 9150611983537613340730) (lf 135252682399894) (lf 135252682399894)) (node (lf 630813) (lf 891800694129475616) (lf 630813) (lf 630813)) (lf 3227927)) (node (node (lf 87971467526284) (lf 9150638988642703196188) (lf 87971467526284) (lf 87971467526284)) (node (lf 55531042021381) (lf 8634103164865969160278) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260004) (lf 8781532989073698357310) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391851)) (node (node (lf 8412526040113757855906) (lf 8264979109117012951084) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388921869) (lf 8781397851398063046664) (lf 44535388921869) (lf 44535388921869)) (lf 110621361578709332299202606) (lf 1008906381149601846))) (node (node (node (lf 112709673787525) (lf 1008908577555300376) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702695) (lf 8855355989767643299894) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 8781587010278994346006) (lf 119311441748119) (lf 119311441748119)) (lf 8121032793)) (node (node (lf 47832447000599) (lf 9150395794262824747036) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120508441) (lf 9150548943038434689100) (lf 8120508441) (lf 8120508441)) (node (lf 17114587343) (lf 765703203097755686) (lf 17114587343) (lf 17114587343)) (lf 3178801)) (node (node (lf 14966579351) (lf 6863008542915004121128) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 8855491120846208843872) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1071961172301643838) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 127005875364007) (lf 8855392013067104190508) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 7453160222693544607756) (lf 7449731147) (lf 7449731147)) (lf 140203773452463) (lf 1117024658043895920)))) (node (node (node (node (lf 1204357) (lf 918826688060915736) (lf 1204357) (lf 1204357)) (node (lf 96768366002340) (lf 8264979113515059462196) (lf 96768366002340) (lf 96768366002340)) (node (lf 15101206735) (lf 972854492306014220) (lf 15101206735) (lf 15101206735)) (lf 141303419117745)) (node (node (lf 1695919) (lf 1026938369496236056) (lf 1695919) (lf 1695919)) (node (lf 132503030833321) (lf 8486529194683838267446) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769429) (lf 936833391868379162) (lf 66526963769429) (lf 66526963769429)) (lf 140204310388959)) (node (node (lf 1677893641) (lf 8486421093999130017820) (lf 1677893641) (lf 1677893641)) (node (lf 140200551833775) (lf 8486466160781729382484) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976446263456) (lf 792726999885283370) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342663)) (node (node (lf 15235080355) (lf 9371900844932887904296) (lf 15235080355) (lf 15235080355)) (node (lf 13356277897) (lf 9372063008604333998182) (lf 13356277897) (lf 13356277897)) (lf 61030076604459) (lf 117656804573208))) (node (node (node (lf 10000375941) (lf 1080958476085461016) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654370) (lf 8265105214304626065460) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14430150867) (lf 7969714098252183502870) (lf 14430150867) (lf 14430150867)) (lf 1859795)) (node (node (lf 14026940553) (lf 1053968763756265496) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 8265096210403906191418) (lf 1499191) (lf 1499191)) (node (lf 14966939803) (lf 8781442900588476366880) (lf 14966939803) (lf 14966939803)) (lf 3350935)) (node (node (lf 18143888236565) (lf 8855446047466539712540) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8634112170965712289876) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 7674737344151785357360) (lf 15772442787) (lf 15772442787)) (lf 3375461)) (node (node (lf 125906229436579) (lf 7822230229749414133804) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893214411) (lf 6125039683181291503624) (lf 13893214411) (lf 13893214411)) (lf 16175177957) (lf 1144006673389568040))) (node (node (node (lf 9731907717) (lf 918834384642424856) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907596) (lf 7527109351664846848054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070630109380) (lf 7969849206241004863510) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17114800375)) (node (node (lf 117108525670547) (lf 6862963500321660567580) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421721) (lf 9371999934020294885434) (lf 3691421721) (lf 3691421721)) (node (lf 15101321431) (lf 7969930276531855818784) (lf 15101321431) (lf 15101321431)) (lf 3244321)) (node (node (lf 4228128799) (lf 7527046293573482151976) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 9150639020528540401750) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 8781541996272953114686) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 7822338316140471222316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5167947789) (lf 855758702970912776) (lf 5167947789) (lf 5167947789)) (lf 132507192090799) (lf 1008922873824018516))) (node (node (node (lf 112710479093893) (lf 954875276826345496) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 8265096208204882935862) (lf 12819226795) (lf 12819226795)) (node (lf 119311441649815) (lf 6493974574551758274586) (lf 119311441649815) (lf 119311441649815)) (lf 140754200477940)) (node (node (lf 84023517546408279781031942) (lf 8264961085922410414108) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 8855446073854818779212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9371954918370892693662) (lf 7305766428382346068006) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424565)) (node (node (lf 2214830105) (lf 8855256902879259574312) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 9372026976508780085344) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1071983720075411622) (lf 8781587035567761784900) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473785)) (node (node (lf 8486322024707362447494) (lf 8412724198492798189612) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027448519) (lf 7969687071156861091852) (lf 14027448519) (lf 14027448519)) (lf 9372026984762365821102) (lf 810733698323546136)))) (node (node (node (node (lf 1335431) (lf 1026913080728420376) (lf 1335431) (lf 1335431)) (node (lf 96768365985928) (lf 8486421107193269551156) (lf 96768365985928) (lf 96768365985928)) (node (lf 16174948557) (lf 7969714097152671875092) (lf 16174948557) (lf 16174948557)) (lf 9445818464107209818288)) (node (node (lf 3288473613) (lf 1117010363385823256) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328744) (lf 8634112154473037873206) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709622509781) (lf 7969741125347505913888) (lf 123709622509781) (lf 123709622509781)) (lf 1153061708850118846)) (node (node (lf 1269787) (lf 9371864809538799108124) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298398) (lf 9371909876321398472788) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859683) (lf 8781505956480817807402) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 29140078370853) (lf 8855446054063609479208) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564335813) (lf 1103486372377247766) (lf 14564335813) (lf 14564335813)) (lf 131407546245323) (lf 128651921014808))) (node (node (node (lf 13221666949) (lf 837768490630152216) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422562) (lf 8412724202890844700724) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761491) (lf 7969741119849947774998) (lf 1761491) (lf 1761491)) (lf 2007253)) (node (node (lf 1204243) (lf 1117021358502264856) (lf 1204243) (lf 1204243)) (node (lf 4228309015) (lf 9150539925943575281722) (lf 4228309015) (lf 4228309015)) (node (lf 14899822746) (lf 7969849211738563002400) (lf 14899822746) (lf 14899822746)) (lf 3195149)) (node (node (lf 88521223397525) (lf 8634103132980131954716) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 8855491114249139077204) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 7674755358550294872112) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506533)) (node (node (lf 99517145063557) (lf 6863008545114027376684) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 8191075019440519381000) (lf 15772262603) (lf 15772262603)) (lf 15906676909) (lf 963869285364187188))) (node (node (node (lf 106507) (lf 1026920777309929496) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 8412553067204515938358) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070629994644) (lf 7453367393773962166294) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17114783975)) (node (node (lf 117110136348821) (lf 9371720694350722990108) (lf 117110136348821) (lf 117110136348821)) (node (lf 991287) (lf 8412670172889455689804) (lf 991287) (lf 991287)) (node (lf 123710025162959) (lf 972865487422292000) (lf 123710025162959) (lf 123710025162959)) (lf 3227943)) (node (node (lf 10805829787) (lf 6715425583125804515368) (lf 10805829787) (lf 10805829787)) (node (lf 14295867589) (lf 8634103170363527299168) (lf 14295867589) (lf 14295867589)) (node (lf 61029808136231) (lf 7969930293024530235454) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 88859811084653856798556166) (lf 8486421102795223040044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936861435992506508) (lf 8781541966586139164680) (lf 936861435992506508) (lf 936861435992506508)) (lf 140203907735759) (lf 1035945571099918422))) (node (node (node (lf 918820095555379332) (lf 1080976068271767576) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040583343) (lf 8855392018564662329398) (lf 16040583343) (lf 16040583343)) (node (lf 8191327264458147414166) (lf 7453205266386399789082) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105581)) (node (node (lf 819742003734659206) (lf 8855256896282189807644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752216218) (lf 8634103159368411021388) (lf 12752216218) (lf 12752216218)) (node (lf 53332287299617) (lf 8781505954281794551846) (lf 53332287299617) (lf 53332287299617)) (lf 3440955)) (node (node (lf 123705863954589) (lf 8264979106917989695528) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 8191291226307494019142) (lf 62129454243941) (lf 62129454243941)) (lf 3416479)) (node (node (lf 3288670247) (lf 9371972904725949218860) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 720652913172807692) (lf 14966972619) (lf 14966972619)) (lf 62129856913489) (lf 963856087935844376)))) (node (node (node (node (lf 1597603) (lf 1116985074618007576) (lf 1597603) (lf 1597603)) (node (lf 96218878664867) (lf 7896161325630509187124) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178579089) (lf 7969687076654419230742) (lf 132505178579089) (lf 132505178579089)) (lf 974899)) (node (node (lf 5436088337) (lf 1053965465221333016) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 9372062982216054931510) (lf 3691421747) (lf 3691421747)) (node (lf 16711885015) (lf 7010555469509138186272) (lf 16711885015) (lf 16711885015)) (lf 17249067249)) (node (node (lf 102814874558611) (lf 8634031075386093895708) (lf 102814874558611) (lf 102814874558611)) (node (lf 516129) (lf 8855446078252865290324) (lf 516129) (lf 516129)) (node (lf 15504023779) (lf 7305766433879904206896) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 55528357404677) (lf 8855464068462118993960) (lf 55528357404677) (lf 55528357404677)) (node (lf 118761216065732) (lf 5534689829625983565832) (lf 118761216065732) (lf 118761216065732)) (lf 1071986469458690218) (lf 810733703893778460))) (node (node (node (lf 188423) (lf 1008905279020367896) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 9150593965840568942644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728659) (lf 7231916392896497319958) (lf 1728659) (lf 1728659)) (lf 8121147495)) (node (node (lf 14161191059) (lf 1144050653250650136) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 9371909862027747311674) (lf 135802505322647) (lf 135802505322647)) (node (lf 794701) (lf 7305793446681575456800) (lf 794701) (lf 794701)) (lf 3260687)) (node (node (lf 720662262378037388) (lf 8634112140179386712092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 9372026969911710318676) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 8781587024572645507120) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424615)) (node (node (lf 125906229502117) (lf 8412535047308448284716) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576194228418) (lf 7305658325498614562824) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129856929895) (lf 1116991672695062580))) (node (node (node (lf 1155085) (lf 1116992771199516696) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 7822338321638029361206) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 7969885235038023893014) (lf 48934106488855) (lf 48934106488855)) (lf 16577781943)) (node (node (lf 954862087519248530) (lf 8264952078723155656732) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 991285) (lf 9150539935839179931724) (lf 991285) (lf 991285)) (node (lf 140202833862815) (lf 7010555471708161441828) (lf 140202833862815) (lf 140202833862815)) (lf 3375405)) (node (node (lf 10671579287) (lf 8412526037910170271784) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 8634112177562782056544) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 8191327250706466537534) (lf 131407143526567) (lf 131407143526567)) (lf 3391859)) (node (node (lf 100617059377319) (lf 7896161321232462676012) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465227) (lf 1071931485487693832) (lf 5436465227) (lf 5436465227)) (lf 131407411994799) (lf 1117018060974129252))) (node (node (node (lf 1302673) (lf 1008922871206674456) (lf 1302673) (lf 1302673)) (node (lf 3288702993) (lf 9150548930943806783542) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 8781370839695903424538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826438225983)) (node (node (lf 7896026205551422750854) (lf 8264979100320919928860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341883) (lf 8634112166567665778764) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179297) (lf 909818391173873702) (lf 123710025179297) (lf 123710025179297)) (lf 3522881)) (node (node (lf 123156108132496) (lf 8855355982071061905448) (lf 123156108132496) (lf 123156108132496)) (node (lf 14430101703) (lf 9371999957110039068772) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243881) (lf 999907975907491910) (lf 62129454243881) (lf 62129454243881)) (lf 3441023)) (node (node (lf 57727112241161) (lf 9372062976718496792620) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040845519) (lf 7969849200743446724620) (lf 16040845519) (lf 16040845519)) (lf 1657386792662138960) (lf 1053928081825431576))))))
set_option maxRecDepth 524288 in
private def p27536 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188e35886229d0b075c00683709cf70ffc73d42bf857e18c26dcc2771b713a0e29085a29d03169c2d14e7b8d2639ea73fcdbd039139f6319867a9cf709dc2f84e79819a069c0104e719ce20c4a73bc32f071139d66de81cc9ce70c5418986591ce309dc34a4e2b87de0e223bdc5ad04991b7620b861a843b095c36e821c8eef09dc34683188eeb16ac33d476d8d2609dc18d476580360aac0e647638b5a093a3b0c6a10cb2136434a475d8d4636ca3a9c0ab0052385a3a8c50102fd1cfe07c86c18cc20b1235ac1d91c560dc2355c0570d6919ce02086c0875b010c355404d8c6619ca01ec03d0099075602081d480cb015c032421d80b6087208cc05902310dce021837286e3010c1b8405d80ba0eb21b7c04306dd0dde021837686eb010c1ba41d78082075a0ecc04103b103be01f80ee81d700fc07540ed807e03b2074c03f01d10eae02e83aa80c7015c031466d8c6619b202ac04700a91cce3b687608e5b1db439f47018eda1cca370c7770dc11bc63b286f08dff1c0437f46fb8e021bea372c7010dc91c8639687208e971d743a547418eba1d0239ac75d0e691d163bd87448e771dec39d46fd8dfa1d4a38ec6fd0e391ca639487508e871ca43a146d18eea1b42311c7630c45382e0208e0a9c3302e401f8e189cdf028c0138e169b8b18cc6e24db78c6636da2a3c6350a8d07a602481e883e301240f841ed809207b20f5c04903d507be02481ee88a318dc22840f7808e03da07ec04701f903fe02380fe81f7011c07d40f9808e03e22a2c6350a89153631a854c8a9318d42a4454b8c6a152a22bc63708ad114e31b8452889f18dc22744558c6e1152156c639055919be319866e9cdb19446f442a98c720aa26c7c0491b1d39ae350867a9c2705640238e129cd314b401046e38eba1b8a733c04702b203da336c49f0ca619b21c4c04b071139962778e63886e12e238ac6fd0e292c1e0158b069cc3105c1ea4e5f803a0daa72ec66714b5396e0c381c89cb30e0c23d4e57878e2bea72ac0b507e2024235ac6b500c923a618088e89ca7108428a4e51815a0242727c5fb080d3936210861a8e0b02a40a346b38e0a1aca725c0a900e9382e12e8e0a8e231c1c3ba87109c9309940484e218522024203dc07b1c4203aa714c41b0c351dce058851488331064048471787be00f471446bb80f61aec3b98717080d391e20f80909c8b09c411b4033806601d2360c6c103ad1d7e3bb875f0c45259e17f89669c8709ac2f947038eca1c0a387c6fd0e1d1ad635a807a9b6301ec2048db10d75390613586109c7f00d40c381c49c7b01fc14a478380921e0a71dc25304a2099411b4e398efa1bd63bb86f49c6f1c7437e86b88d87029c12486c29c6b063413682369c0b01fc04280548f07099c702476b8eda1daa392c7250e5a1e0a719c2a105dd38c60ef82c4950f29d425e8a869c5f191c26586849c5b0a8c18182ee8ef31dec3bc8df49c3f0fcc04846af81461aba704c07f1c111b5e3b286d68de700fc03d8e2101dd1ba63bd86f28dcf02cc283817e8dbb1b7437482848d6f1dd435b46d98dce0a12369cd970e5d1b0e01880748d6b1aec3b986b48d5f009c03a46ad8e1e01ec35786c28d571b4c36c86ab0d5a1acc3868e1e8d7b1af403d4e1f9c3e0132384c7650e1138ae36c87290e1938a619683709c4f09bc11b46e98eea1ba2712c15b0631015601480548d7f1afc03d46c78eca1b1a711c81d0b822082710c6c70eca1af235fc6bf0d9203a2375c6ad0dd5387e00183709c3b058418c4e1b84de0c6270cc15101d1385e02280548d9b1dd43664e0180fe3802382c7730e09385613483189c2702ec07b4e118d5a1b62707c273059138363be87478eee1d1a360c6d900f61ab436041cf84de08ca0e3c1c70022073a705c18503a91b9e03d86e70ee61aea704c02f00e9381e02482731c0b061c0f44e03809209cc0c381ea8eb71e0430086b18d621d6a700c081063137fe31e86831bfb3664334431788060f5218ac31701160c526fdc69f0ba21a5a6f8c6371be137e60c786309bef18dc33d4df58c7a1a126f9c637086237c61ab844e855718e41554def82d20c6404784ee8ce318cc24f86709bdb127c6f5c6551bcd37a631986a30cd9379e31986709bcb36f40104de3806207226f0c6490d091d863b086229bbf18cc328866e9bbb02c414a4ddb8c6619b2391c77b0e4537666eb86308ddf1db43774dd7803600742984dd580d205e40a14dd3832209c41184dd18c9a122c07384649b9f09bc1174dcd84da08c26e5c5ab076e0f526e4c6810bfe371e3bc877b0ea9371634e866e9b870bdc17c81891b8309bc1184b07808a02b4106805495f72bec58385770b062c0a583cb070af22c0257dcafb15f215f457a474f8e161b263a786c89b7f02240104dbd831618c26ddc6110c3609ac6dcc3ff012136de32886709b6b0ccc19a8630830302ec06e417d830201fc0be4673894e19ca6d9c6330ce536c63b9871688fb09ac2f8447788fa18b423b450b8a1619ea6d7c639037215326d6c1c3035e00826d5c6290cf536a613882329b4f06341174da58ed21cc63bb87309b4718a46d0c5b90cf5367e316815f02c20b1a6cec62901a60aaa6cdc40f084602426ccc7671b2f1dec3bc4d95886610d40104d93850218126c8c2a305fa0bb26c7c18d04da07c26c6c2810479) (q (ReplayFast.packedGroup 6 0x21402580470fae1a742778653086e11ea3ebc089010a376c79b87a78c9e13ba3c6c1091749155e0818b9e89f32e940808ba0821f044408781071825074e3eb86a30f1a129404287af0112127c2778bc30902012c02480451ba23aec27c8d010aae182c10a8c390f4e074c3958c989873021403e817e89f3021404484ef008e011427c47d78f1a02143d78089093e13bc2528481008e011467d8dd11d7613e63e487db0fa21f5c7d6842d02da13e25e1c049008e01145e18107187133ee0448087009601242a785f10aae341467d85511a0d155e2ab8d7f0aa636022abc5550aae362a680c04b0092361c6bb85551a011f8e18087e29d770224043804b0092194433785710ae61a8c75d478d9ba21e2c3c887af0f3a022404380850092011c18d830118a213bc24d84bd0f19374602480470caa0b22395c1730f8d13e627c872b1ba13fae0b987d499b7012c02485d10ae53266024804519322edc0ff8cda9bf71e340b987ce8f5f193c6e247ab8092011c16447a98a3e15c2395c7230e551e9e3d487ab0112021c0428049008e19bc32a864f0f4e1ebc18d84ef060237ea339c2590ce53fa631781928e270bdc11b4703889e03821a4c3ab06921c0c3894ea58d3e3a927f3c80305be1fba7f2c5dd0a4e15aa7f1c65b0d2d3f860a880b901dd04e6052813900e93f7e21c8fdd867e18c230cc07d066200dc01046158c2a19dc30c4fdb8276038a761c3af1d85259617082dd12c93de624e850d1ef2366a7ecc2e510b93f5e1fc8599067e0efa770c4d90d42125c286842f1dc211d27eac3a90b213f4e02380909fa321642bc88569f9f17447e6c6570d293f2e31f86689f9310bc7e3c6610c6138ae1d18e2b074d3f162528df09f87146c29b4fc182b63dca7dfc5911c1a1a027dec63d0cd13eee0a18141005e01e27dcc3b707b53ede28f85449f6b198423a4f418b82146c7a085909f6716fc28e85909f6316e4039824e9f5f0d3c1b080209cbf003c72f4dfb899631423acc7010eb11c7e38f872308c933ce32b8dfa97cb33cc5f483c317c933ce1e383cb18b1314662882b919e53eb60738c3102222eaa7d5c4a71bb53ea66cb86829f4f0c0c7ad4fa58b5e19ea7d1c5bd0d05396632e8e589f43125c78c4f9f8a3614e27cec43109713e6e3a586f89913322465b813117fd3e662e58616826704cc5fa4f9784da06340f54f9584ce061c10381ea9f2706443184f918c62064417c4f8f816a10a20aac26102aa1af27c6c6450d053e2e0588f8982b602427c3c0b11f0b05740484f8384ca090c5e5c189045d2f1600e8f691b2a03720fbc1f7179607ec6754201815600ac70b41f7840607dc1008bc48ef31de43b34f8186f600827bcc0471ef13dfe21b8f009d9f125c2178ece9efb146c29e4f7b8c021ac43b74f79809611da7bbc3fd0d293dd601a80e080bb163c02e4f7384de02427b8c5ab0b3d01ee01f807a9edf00e40104f6d8d421a527b5c4d906293da62948f678cbe18c27b2c08301021a4c2f74f6380d6093a7b0c3eb0aa20dc207fc15f018203fa7afc5931ebb0bec10c82f4853b029c03c4297853a020414b4f5b8436170468b4c3780e6051a23ec3ff08f90ade15b8c369eb3146429c4f578ab61cec39746238c4618026f0c3011bc13d5632a8f538d4619ba7a8c4370969038e05e812a81bf038c00780de9e9f17043414f4d86ae115a73ec6a51cf93d2e31785449e9309bc18d4f4789a20efa7a2c431089d3d0e2d3867a9e8314dc79fc7010e913cf6351867a9e7716bc30d4f39815201e279bc6531bb53cd621884509e670edc75b4f3188623cbe1ab84549e5b048c17c4f2b89421142794c3431b953c9e21884549e4b01cc09181449e47198423f4f218cc20b1a229c35d085e114a78fc35d08ad3c76058850d02ba36ea78dc6a70cf5394e3538e529e3310bc2284f178e8a1b7a78ac6a71d253c4e0918f11876e12e2787c4a1089d3c361b1854a9e1708a417c4f098a421672783c2fb1e0b048c17b42f185fe0bc2781c3b709653c0609184b49dff14940104efd81aa115277dc5250a46008277cc43109653bde77986949deb106c3084e2185123882779c6250cf53bc677585129ddf17642eb80911dd6109c2894eed8bb20242775c17902ee0242774c2770bd93b9e0dc82a89dcb0d742274ee389421432770c38b089d3b7e11482f49dbb06241184edb81ae0ab276cc76b0e913b5e34882f69dab0fc4769c42701213b4628d85949d9f035c2284ecd87f217b2003c0410e1a1c2470886bd000e075a383c00f03891ace35b8706807b0dc4359803c9d97149c2ce4ec9812e0f2c01280649d8f025c1e580250d553b161f985ec9d871384760c43709653afe0af80c102553af62dc83da9d77149c2f74eb98c6236f4010852303993ade21b84cf09653ad605e8157026e04aa759c099004a0f340324e838b523a0a758c12b018a12ca757c15902fd39a62978e689d5b15742b186309d57196c34a4ea986760ce43184ea785520382752c5d70d293a8e315866e9d430fec1c44e9f808e05940484e9d8cb21a8426c86989d37059c07b4e998b56168a74bc5210a893a562d385cb0b41183e13582948c1b183c306867a9d2716c433d4e9182d20c4a747c2f906313a3615581ca9cab09a40b48e549b7305a46dc4e8b893210bc6f84e8986520dba743c5cd0121) (ReplayFast.packedGroup 6 0x420675d88dc94130b345454a07940e28242bc8fcaa0ff0fb4286507d83c615c283dc93120f30b7c46f50779b4a3ef283ac33f0a6141ce16b8a00a0e30b7c48a506f85c62562836c43f025212d2835c3090cb61a62834c33707ea0efa833c39f005a0e92832c123096a0be4314843f067a089433d83bf0d4e020c0468dbf00da05fc0a1506387f217ca7b1c3f904ee3d8a830c2cd14f1417e16f87d28c2f106c353867b0c4a0bd430b80470092021c3e046179c423d8c13b86169ec738847b18090a0bb1964318505b819e008276ccfb31db240e26c0c02101b6360277ec1710ffd0d961b28efca0b31d243808fc29d6b3ad42884f2fa0ae02f4797505786ae036c22a5055803a004c070505385c6256a828c0130395413e16e88bea09b0d640eb504b85ba22da824c4390041411e32483010d054116515904385ae280a820c1e304c5211617288408e6f0b9442247218e421cda81fc33f066215127d6c2651f593fd60c88ff4a07b197c162503b87f2184281cc57d1f9540de32e856aa06b18bc3158474a0670d647db5031836a151a817c2d7140940b62c18600a0570fe42f75029836a1532813c747204b1d5c2ff50238c8a170c34041f59b8a18040fa855a8d57010c355501da03a2cda810c0b50535407e328856aa03b170c597501b8b8217145b050198b82171459850178042405621d8630a027193c75250119d4a1a7c779500f81760b22806c43b01e63c8a53ac2cd14e9402e1869004a013401c7e082f68d77028435d4f3d8c663cf2803c6a70a25401634f8ef30d31400e328856ca003005c04382369fff01cc1108123044a3c947bf8143096a02fc6e9862d1b4601f417b869f1f82056c02487c09ffb16fc59a4a359f7a19a43208a349ff736ac25a4ff9882a3fde253850c9feb06242a34ff39b2e12c27f6c5c11bfd2e5e01c83dc8f830b2418d47bd8f0238ba3dbc74b0f021a0a3d9c3670382152a159c41706b20e82148c22502520aca03ec07d00d60a4401047338e661d22258c5c31f19055e0ab8090856312c41d783b304320ea409482f3044a19ec312869905620ace7708021083a01ac28983dd01623fb2158c6350c4a18cc023804900961eec3de87bf0f6a1f04165847f0a3618f43d987b70b2a10b43a4873305660ac45cb4ff185be2c827f7c36707b90a4620f829107ba3fb601c82529fd70b7c59c4fcf84e218527e4c2d711b13eb613886129f17193c34c4f57891221f279bc92305a223b2784c35b07b93b86110812701213aee16f8922906b212416b88349d5709c42f74e79836e39e23b2c0bb0ec914162bb850486ef0fa41bb45598c8a15620aac04102a9259617289649c9b18dc7e44dfd84d23e2a6fdc6a71c991b762d886dc87570f7c1d54dd382b203e26e6c6591dc137162bb8f58809b1a940264da78b523c226c5c69f1f9d166e2cd8dd29b0f09b46d34cfb99f635dc03c4d81866211526bfc3bf003e0cf478082349aef00440098d078462023c1df4d058cee1a5434d862d05e612d2680c123096d33ee04080830462007c1df4cdb87fe3266138809098a3067411f4c3982461f8a618c4af0b49304e24c844e97df12847a24bd98af606647ac4bc38036003c0e54bb7830e07b25d9c5210b52151a3c1c2070f050dce1948372975f138c7a84bab8d421a62099c2e505be20da097c12f026631ea5d1c10f175204045d1464b8c9619043238b8e974b029c12482989743197c28f856a84870be41218dc296072ccc1a28b02973f1d643004b9d831207223f1c43109691f6e0b180e28faf18c46da87d58a5600823e8c63d1bfa1a021d5c32b07860eaa3e4c18d1b991e9e18c8eab06251db62d5852d076a1672395c2950b660a6a339c6a70c9917ae0c381f08bd317a404785ea8a0b14647ac85c31ead122e243848b091a2c821bbc0590086116c0a986ad1d1104d6282867a825f04d40978bee801b15143178454800f15540fc8259013a001c1bb8009001a19ca38fc21b1b2115662e185588c9b16cc33d40eb97b20f2c5ce40058e161c2436486bd000a03aa2b9c51f0a8d15be317862b08f50eb631c867a8577146429b42638ae618ac2b741ff8c7a1a020ecc3b70b39075e2dc807307b9074e32b8cda82170bfc6fa409b865a0eaa044c19d0a7d00f62d885a7077d00063eb849f0fb60aec08382bb010a01f43ed817f0fae12040e98403009601140ec8001021612941d08dfb06863fac326842d0e3e1112000c09b011202140258049008e30c46198c2b184a13bc0ff83e10aaa0eb4000826303ad00060068001007907660e982bb0136021403e87db02fe02240258049008e1cac6188c331856309427781ff07c215541d681d904c7098c1308c350d2630a215dc0850112011c02282bb0fc62eaa15dc08500fa1f6c0bf87d7009601240228b9f055e039c3ea8feb094a1f245dc8baf17661e9c2aa82bb0fa21db45d84b9f810a01f40bf8089008a2e7c3f18bb6973f1f6c395cdd10e551f8e3d38dc509dd1f6e3d78dd1010a021c18d87d701120124023849f09de1e743c5830118a11ace2d7854480c71acc03147d18fa212f43ed47d783a6100c025804507491db63b685728f4f022404286530f4d1f26042807d008a05cc0bf8bb683a7074c6f381d30fae193c32a8651010e021402480471b661a8c18d8cfb0f921f8c62847d78112))) (q (q (ReplayFast.packedGroup 6 0x1f0c723879e8f47049c18684b50c5a1a623cfc51b033a164479f8f1687a70e3414882210c2e17642de8d8b20da0ebc03e83a9135e289c512851d0b221d2438083d30f76288a1e9c69f20d6280c6c58a250f6a2f644ad82d714563e2c1868091083e0f4a1c6c22120da01f43dd838c8c5312f4477438d84420a4434f8fdd20d601f4262838d11ea23921c6c6170b7a1a7c7ee906b075e0ea41c686290a3616443a487010d3e12f43cf82cd11991e7e0ce8f17059a106c4774629859a23c21c6c3a911c2146c2c887490ed61e7c6c5869f097a237c20d90070a1a12041c688e71f1637f430d46178d3e3bda1e9c2930c350e3616b8a0685230884836807d0c523eb43de83d311ba3aec3d183af07661a8c30b829107a23a8c2a242919dfe1a8c148861b1c821b0c2f983dd0a3e19441b38021030e0e342b847bd9f5a18a4110807d07521ef420d86a71fba234c48f88dd0f9e246a3decfad0c520ea47f887bd0d463f74166866f0caa23b23dec3a90c523eb47f88feb075218a47d68ff105be248c5a08b2b1642048c7bf8f2d0a362c5410c87bd0b293fc651388dd145a288c51081231efe3cb450f82191da21ef617b874b05f61ef27d6c22120da01f43dd8fac9dff15342a383671dfd3eb63148221075e01f47f886a71ff23eb27fdc2dd11013f0616e888a9f5b1a9c20d900707523eb47f58fc105be2cac3e7c19d0a361f3a7d6ca27144628ac28d82d71f5a280a7f8cf3d0c523ae42608ff09f830b7c4f44eb989822882736c4c11645390e35187d28c5301f4110862920da1eea720ce410c35185e3518e6d1bb618ac2a283d10522152e721861a87a741b41d781231e5a12d43178dc305ee152c13783d306ce08c40a18617002e3f023ddc3590f7615345b4c1231b851ffe32f82c88f770d6420b83dd0d5e0acc02587ba8fdb10dc7da47bb8c6a0d641ee85450a9a18bc31580311d7118a6262822100fa18a43dd86a71fba0ea45b487ed11ca0b743ff47ed8d4e106c28d8ffb0fda06743e7c7cf1e2d3ffe045817a8fdb0b743f64ffb8d4e3fe44734b6991c20b743fd47bb8c521eec79e84bd16d11eee31484c5044241b41d7807d07521eec7fd81231efe3cb479e82191da20bdc3a582fb04de1e041188011002e185c7b983071ffe12f45044fff947e28cc7178a4c9ff73fd47fd84bd12620b3439988ee9ff71a8c7fbc4bd12613fd625e88de8f773cf425e8b5a8f730a4c048462985be13143dc88e5024612d4314867b0d4e12f451d47b9898a08841d7807d07521ee43dd86a71f923f760918ffa8f7712f481747b98f76146c3dc841b0d4e401c7d6c16d0c22186c2de826b0be609e405885910cbe0a543a681e30dfe0c9417d82c49e2f146c7be834307ba184430d805f0b7a09e42c88f1704811f3e39787450f9e16423dcd06d097a237c3dc81231e5a0bdc1378231002203823dcc8df0f72048c796814105ee05140528fc09ec7029c30a47bba0da23843dd81231e5a0bdc137830704620244008861780d2185a770c27105e937a620d850c9a0f0a4c145809095ab1f2416247d3882e1842110c07d04421a7c83587d315aa341c47682cd11b9341e1108ad51a0e1a7c83584c71b470b3452f4d77898e2b5a683cad5098e284a56ac07d044213146838ad491eb0b3447a4d078d3e41ac3e984c3059a23aa67dc4c312192b563e984c311b51f4e79690111afd1f3e2de8610894f129c6f4422184423cb43e787d311ba0b7c79e89228fa708843e784c714260b7c79e8ade8f9f3cb426184c511b63cb426284c305be3cf448a47c1922e0ac448747b3867a3f723d0c4211fed1cce32a866e856314742e2859085231a8c308423f88421842110c07d07520864148822105621ccc3d087a5047e247a3d2c29119f61f243d2423f91a6242448d819d1da21d243a687010dca3df41e7823e8e6704b42638ad52106273c5098ad71da206743a686e5047a09e46fd42b180fa0ac426184bd098a1ccc48a8af102461a9c7fd473380fa33ec6bb82910986131416f87328f4b35fc0918f7f0286023c04684b505ee18b46e987c08e671ccc46d47a180fa0a446bb8cfb11ba1cce091861781c20512158c6a305620efc00f8fad04610ac635183ed20750a4600d801d1a0d08866bb903f077e3fd46df407d9e7a418403e869f20d64014805867b0c52189425a869505e6048c7b1822120be1ed2110c4c50f4a0b5c3d0407da0c20ebc79e807d05f2049c091861704420a44260908085233fc45104221897a131479e861720f501f683083af076641b479e8221044a3ffc03e82910562130449187a301223b8417b830705ae23b2158c29120c241b41d9822500fa0ebc1588f3d0fa62c84770841b20110ac6148906120da0ecc112807d056208941108219075e0ecc83683a916461f3c5108b1d0c7a02440108ee105ee12d4183842b0c5e29bc3d9829f1632146c3998ed0852341841d983af097a13146d1906d044a01f47ff8f3d12621e9420d86a7052240226d1c4c5097a41841d983af1ffe41e4158c6a71b4612d416f82b09217242c56a8909097e246256ac4c1098e2b52485c4c3097a13144854077806201da830d0651e7a41848389087924642162638adea1072b6c263891ea0e341c416f88dca0e3131c16f8a12a0c33cf426184c520e2236a821d04320c228aa821c2df2085) (ReplayFast.packedGroup 6 0x378e0c48de2a21b0394164510b80f2050a884c2dd1145441e32e86310fab14a43ea4e618b620d5c73051058a5607742b851039b020082841c35108a940f632380e71bc2119639284648d231a44841903d085e198431b9104a07b420c3488c39024642248814a0ba07a282a882c1231f211a4684181230d21440e2728f488d230bdc31b84311872435c3488f909e33126478c5101834e06dc01050ff8cbe078c294837d0ae143f66e18137055543ee16b8968a1f30c6c13b827304c51f4e2d887d2a1ef16c41ee509d88723da2706c5c1213a38342c950f585be28da879c2e51135436686c8d8c9413282451f50f18d3e17446c586131caa1842877c4eb0d29416682c90da8db302842fd825b0db143b614984250c2943ae3348da51f3d43a624984851119439e16b82d51111439634f8e929f530b9442847559f521d52852c58505062e7e5cf8f9e89eb006c27a501ba03642945b750e3a1b6383434350e1832a0ab27fdc0351cb53f061c1904094473fec5114f5d9f8228b2192c281064a3d748668d8ca1bf170486d47b78f6e436a86ec2dd059a0b6c40550db8a36164a86cd0d51f3d3e467c88a74a1af048c78084b91fe241e2841c1231b860aa484150d58dca1ce2869d0c7073d43460cc8808a19f1d643025083a10629d220cc40b0831430686083d69f3b048c7ce50cd832a0aa2865ca711102039c58650c98c362c1c1d050c79d520e22856c011003642b2862c141028600bc07050c3810613ba860c13b055542fe21c8daca17b195c34b50bb8872417218bc3a9062d42e60dc8548a16f10e431850b587520d0c1ea50b39b860aa2858c0d3215f070c15650ad81c20292855c4cb204542a62e090469e930be47a482f6a14f0a0430050838022006c8414b2386c21522579cb2309862bca577c4c315dd42962df8b648ce3194c33850a38d4619b2850c35907a9284e25e84bf1425427e51084c3142942762e086490d01426e25f8ade95e3130c578509987ee0efa84bc5d70822184284ac3830749424e28f8548a11f197c84750918b5e15ca847c3830ae102960a08145014a01e2846c6350a3e3d9a845c1bb0a9942262718f7ea10b0b5c17189569fdf16d40378feea1070384822508185b6207a41ad03d106941ee1f883af07a941e61fb84eea0e718f4321863f153141c628e85bf0b25282e42482d5141541ae2b8856b03c217ba832c0d705553d2e22786771e95418e1be8262a0c30b9441f4a2fa0c220fc2468a2ea0c31254244883ca0bf10a41d05045a0760bdc0ad81409ab316242c08a4489eb047c53a44f389e6356427b8cb889e713d42798cb4a07f0c2432d8ad4a07b0b7c16682dd10bd40ee0a08145014a05fa81cc5b50a8940ce1388696a02719dc34b4c13885e304a7afc51d0b8a3d7c7c650118cbe078c28f856ca01719dc33750098caa12946f3500585be28227fcc35d11bd3fc60b482f69fd716d48194fdd8b6a0d8c2a24fc59b7a07127d6c2750bdd3e2e16682dd10a93aee16e889c923f247c25e8eba923f247c58e4f3f86120bda79bc30905e93cbe3298de69e2f18bc2b64ef787ba1abc1d0491f8982247a75dc4c512593a8e28c8dc50e5e1cd46cb873b0ede408c2ac845b2071244626084bf1221391e07b847e9c872bb4263892c80fb16bc2a6401980fa006435184a51b6537f62188fc49b8306740cd89529b47099c3094ad595aa0bd26c0c65f1aff14ac3184d0585ca210a53ac2f91b820bda503cda50cd124662de82630416185248ac5250352151a484c4bf1255237e2d78fb6909714940d68546803301f421884b5024e41b461c884b11be006446d484b85be212a47ac65d0c61212e03e8431096a049c8368c3911be006442548e583ba14ac0c948df8b620d5c797841708aa00bc1ee401991be0efc00f80190026360246fc08307da05ec80348db91b6245425f893091b7131c2608af091a7234c25f84c11219234e57484c7125123464688af3098e24ca468c4bf0982245a425c84b142a131c46f484b897e130446d47cf886200e401a84548f8716c472147c18b8a0ac47068f8c8f7b18cc32a86308f6b0ac470682a68f3f16c479e46ef82da0c921e9c2e510950a9e2e286450d010a460f1903c81973904831407d80fa19dc33c85b30b62032c148906b054e1e7c1e98f3711b90f4e82282df21090a46377807d0b6616c41e980cb0f6a0b7c49185b1121212fc14889188f7716f430a47b58f6a1bbc03e80cb098e16c456f85b10cee1ccc6d147b585be1bba3d2c4210c291bbe03e85b30b620f4c0658a13098e2372065c07d0b6616c4065879f0cee19e415384c50dde16c416f87a1898624523cfcf2d1afe0fe468246ef8cee19e42d882a720d61bbc2618a1c8ddf130c83942a78c9e404c34a83bf1fae0cf431840cb80fa16c42d983d30196131426189108197130c3d0879f00fa16cc2d883d3098a16c433b83a901960a9c16f8ddf12290a9e2d785b1121a067428d8677121e1f043a486ef0e020a9c29c829f0af223ac39989148197032c3f947a180fa16cc2d883d3098616c42d984c511a11e7e03e85b30b620f4c26185b1098a236a30bc4cb0d010f4e3d28f2c871b195416242918cee1e82110c4c3142d01f603e822120da1eec11082910d3e0f4c1c6906b00fa29d434f87a30c2e17642de906b075e0b341d489bb14e2)) (q (ReplayFast.packedGroup 6 0x253c8fa89d91ea6449c4ed51f58cbe1ec42c4858513b627540d7866f0cee3edc84682ab017e3eba8f9c529070a15c27b4d17908fd3d1e31f85c50d0120a631784b509720cfc84c472781ae3cd2366c6cd1056123c41346cd892a124c4f0460390523d1a266c6391ed1046626681190d9a1c9a1e2c77d0f021d1c3588fb3078a180a816c5c31b8a1d6481651f18a4e15b2751c57d1d4547be6ca844ea3db0bec0e882c4a3d70ef4259502789621b4c6e24591a04e16428f4c03922ed3b062718ec0a3cf011c17b80c1004147962d885b9052d393e0508e4e8ddb028414284070e3a1bb28f1c209030e07a2744c3e91d1147861368090a3bf0f94196836e846708cc11781910b3940c62d6852120614776290859e9daf18b40918ed71e01476e3ce84cb0f1d1f361ae86b28f8b1f1426587cc8fbb19843d547c78c560b223c8c7c70fba0b943c847c78f22374416a87c6a3b31a7c7f1477f8cbe0b2a396c65f0f5507d628c877d0efe1e04398872d0d6207d28ebc35d1f6d47562b3914c8a0b1914282509b8b4e426a8e9c0731d7947462db9028a39f1a8c36e4f0d8b6a3c327dcc5ab1f71212e2db884a9ba702ec6e94bc5803e2f1235fc03f0d7d001601f8004a39b00ac6f251cb9e361a428e0c6a12381472632b85e70d2d471e2a289151f5d216e172885a9ddb175c77651c583620aa28e1c26b1f0d470626985128a97152c30847798ef23ef28dfc081010617ba8dec08b011a17ba8ddc0f30add46e632f81e3236f03cc16451b584120b228d9c3870ba640da8d8c28b0baa18528d7c20d0c2946b62d78367211540be14585cf0c29028e051807886ab148c1aa85449a47348c6908323196d4016802902e941720d450551ab86320b128d4c2c3040e151c8d3c62b058d46960ed8192a25b18f489651a38aca18c2426c2ff109946860b48318a33f197c2b85163a2c600828cec0bf02893dd60a38143017a3dd28cdc03701c146668b38020a32f0ffc2f951198042047c17b50b788720d024b2c661216d192e3259118851309441298289046d20264b282df101146560ad8f4885e3086c178423d843608f28c9c4cf1ea1426e2e4859ea02b197480a4af195e2426c5904af1897a2bc28c8c5af0a8d451e8a8861495e7451c579518f897a263a4dbc30105fe26da8c6ce63096e462e1f884eea31313247a85187819a04840a2512f824244ba8c2c2650465460e21b8fc6a2fb023c8be518184ca08ba8bfc21b05d9057e0af80f89c7b022c71e460fa2a2183a8bec083052945ee0c48234a2f3057c06080f68e0f006c3835177866200828bac2c9058a45ce0b280f8a17f18d47e38635228a42fa896c64b225945c6315856f055611d40b380cd01ed456613981eaa0f341e425c4ad3a2b227fa54fcad305fa2a7a8b7c5210b5e369c2d1818922a945b61d983d4a2d70b8c17288208e7f1cfc1615167887e04848b39169a13212e28b3c4b3096a0efc0908dbea2cb047425a5163819e411608f9044a2af455c6d65161858a3a7c16449798e8a164a4b9c97305fa25e24b3c30112cd414e16f9052a2bf0bfc55b515d8592456e0618630a2b32e4c10d8ad2a2af033415551558b46173c11751538a8e148c29282ad010f033401040858092021c042447188e2119c31851518102020c2f9514f8be618528a6c27503d5452e34086870c8a0bfc5655149899212ca8a3c4bd097e2b828a2c6612029450e6ca8021019e11428a0c07307b1293652683d385be0f4a529c2ff0602294a840c48f14a141ce83986689a470c7418f8ca899730bfc176486d85fa21b2655ccab063a0c8c65c4cab9a460c7c655504f8cc618c24b2d04f12ca4202404c96505c620224b8c97105a60b5440f497190be0b844b850e7a1ce29e289fc2e505ae0b8c405513d85ca218252dc30105fe296a86ec11d09712ef607a8f2283ef07dc102820303fa2ef24abd0dd12ae0b54404513b817e18c288bc63d222d44e6041808d02fd44de0ae84eea26b05fc09f513382ce0b0a898c2ff09610216023808506320b0a897c43f0969446631f8b4ca10b0b7c84250fda1fa0aa2588c43d077d0fee1fd83a491272c44242849311253dce246888696a72cf445d848716a5277e0378f729053277c24284931051277e4ef848d104d2c46588848d11093dce1ad83d69e8f27a44f68487106130e623d8e9b08e920d633282e5106913d609184b8802f13d400b86910862048c53a801f1e8d005e27a8691024630e417b8a7505f2375488c84d1002e3dca896c6451695413e4b288489e8f30e47a384b89da727ec0ce8a46949b413c526441388263b4a895c51b0b2144a616f89aca24f0b94412512585ae26e23dccd8b19e61ee41858ed48f73362c2e88cf309ba185418587b8a247197c2b65121a2020aa288fc4391fbe0d027bdc5c11ef63ef288ec49d1ca5446e2dd867a9eff133c7bf50258e624092856c2dd145540ce34886a109b2443c8198f7889eb13d485650b38c5a0b22584c4c3161142b60918a75216642b288cc11b1fe13a9e86a824089eb13d434881231b860bdc53a82f9002209bc88881771d4e050288bc6470c9229fa88ac6511f55444e32a8fab8d4a3eaa888c691024629d46ea801701220ebc2688d00a21f0c3408d82f69ddf1a847778694a0670c2c17a82710d351076185903305e9103620e840d0121) (ReplayFast.packedGroup 6 0x3a042f9869f2422159c13a83fd0712007c0f885f30cb613a434c521390f20b7c41c52118ace09d41fe92110cee169c5a585f2a423159c13a83fd24261a7c90852138ace09d41fe8b4b242317cc2d1818f03e23d8607a8f2086530ca47b051d587fa4752907c6350c72061c0e551d5a3aa159c00f838896072c0c5bb520d89ba3a928f8c03906d5101e1e1840680f717248f8400b80f60014005836ea40f0be40b082f4957f481c55f520b85fe0c0452a5209897a1304462520782e605bc4634abf902a05c43f544f994f60bf455c410f957e0bf4540410d821e043427c5205898a131c56c51fb8a3e174432b91fb0ad523d621788f4933b0e2c2a2426186b20982097c12f1339480e2508e52a4030d746094f1f89423c7a8ffc665101147f607c82c68fa71a7c3e951fb8d3e237c2d7838b0c2108fe353823ea387169c2f94979847a086c4bc86dea1b3078c10a5001894237c25ebc55517ad2eee5dd858f178d05d60988174990b195c2938c849dff16d477f4e498b663cf26bfc6571afd23fe12882532002392247ed0d911fe12f447e50d98982131455750d5803a10f42abc4b90aae12ca7fbca071f85248e7fb8922a19f130425e891a9e830f741ec834307523d021bbc3770041426e1d784d1096541f60d8824c9fe30aa4155803519c93c7612090d50a793a6e44484bd11453a2624e84cf0a19399e25e883e9cbb0b9416f88408c4b189c312838320f919d633a86790c3538464ae8a37033226ca6e0cdc113de065c4c84e0b9dda1d826e4c4eb1d490fc604686750cf20fc46dd4d25963612544414d1f891e124c44e4d01891e124c4504cfd84ea085267ccb290af22cc267ac28b03be0852676c6750cf233b2677cc710c2133b62108dfb1e3a394a447c493111d33ae212861a8da73d3c3698f9e99d316b4293859e99cb08a411681c899ab0a341294cb784364362658c31101f132ae89d8020993b18dc16282c902ca457472680f899370c241484c978862114464ac4b90fb71f6c2594c9381a20aaa642c5db0ad5320e1b1844e990345140104c7187fe470a5f0d0cf0a7d2d3e1db8d00969719642768698957b058c7f849ed89420daa381c3e107c634d2232c64708ca1a12051c42d0c8e38bc265848308c9009e01380a28db73e8424b86b5806e113a1f4c30305460bb21bbc12905ed0c7e1ff91f884ff149c84d42618b6a153212fc0bd017e12d212ec5770b8619146e4415588360f520a4c5c91d9503de40182d70fe1027681388be80ab2d2c4598487166501061d98340800f02bc02a80bb0412001c0b3873f1d35001e057802b07260e7402a8209160e0e645f0800700820c8c18f8d24800f02ec00380fb1bd6027469186670226225c1918cab063e116c68f409d8176001c07d8deb055e07cc023809d04ba0624010832721fe03dc64b8cc519aa32dc2aa83e904c21ad207bccab01ee199c22d8b4b0aaa055204ec0bb01f637ac0af804701ee32ac691866708b6027207bcca3063a32ca04ec89705ba28cc88081b105ee27b41628abd0c5a18ac10d8341077a2d3a003c0bb008e116433886c122f203dc04581491956305438180070082027412ecc9b063a327204ec1f3141606c417b809d02ab324c18e8c94813b097404e8c711962327c65b8cb30cce0ddc2aa827f13f5027615a8e0b0db61c3c04e8c751d1231ca04ec2b505d639746914041995a0c7465d40078e061b04338845903e6001c5059101064e01046418cf919ce33f46758cf51a06097c04e83768083305c020831f1a9901061f4836f0e1a1c2470880411a2a343c04e81548083010412e8e0b0d7a0ad404e8d24982f016c02c8c84800f1b0400347038312008421c870303620bdc1174c158cba44148f98020800f11645059101034e06c417b8439045e11d432e8c15063e305c6a48d2107d2001a60bc667022622cc19185551a3d305618f8cef19da33a46408ce519e2027412b837697c302ec73386c11ba526960f1820e933f14340598510933b2f8460a8131182d15fe4ce857f134226a42bb89a6933b47ec4d2899f0afa26724d2c5790b0626928fdc5810b0e16245ba4fc580563f122bfd1fb170215fc5bb51fb8af616145c551f984ee17ba5d4c1030222044c5d451e39f2608ba8eec16105e63ac2894cf931b9d0cb619683e506e10bbe15182ee8aaf058c095416d82ce03f2086c10d02da043c2ab4eaf87320e6c28a41c58056072c0e285b70a8909b60558eae831b063413681e8a24b02ec70280f6a0ff478c015903d8102385a4eed03b02b205020afc0c102bd2766055817e93af0fd419b8388939f16a48ee49ad89a612d24a7c0bb01f52096268907f09651ec616b82df14010b3e16789db0f6244a2203c3df080d0b3e3d889ad129e19bc32a89b9059e20924a7c6a513a61a8c4ec84bd139e12946db8de713ae18b42bb844f06ba27523d8c94f224a276c77389d50f621a8c35289d913a615dc4eb8db7094a274625e89ce8f6344944ed87af13ba1ec44dc866f1b66194c24089d1009a12944e98825139e132c216903ca24b1ec489251f7a3620c4a8fac4c908423b8e3538ee2a24f0e3c108494f929e1ec416989b88f63449c4ed86551ea6276415487b1129e47d42bf89d68f63449c4ed865505520aac01a8f5313b21ec477389d50aee275c87f81e322021d9416451f58cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x36a50cc1611ce124b650c892d02de227a0b8cb6d02e2252a948cfd70965257e1728846908321044af82dd102d210617082db108129662368ebf1ea1295e52b8a58a50339745214e3385fe38ca521c8ad05ba290a7bbc4eb1eed2a06321863d150105d60a58174a4ef02cc94041f98c8a49da005c1f90015001604f80048c2f191c30b48f58c6e23d286ac3b321a91d460ae87509c9f0f8c72750f1803643c2947c4a11be5074e0e98cf281370f9404d50af81b242ba944c5b90759471e34f91c6a49b19749264de3848a378a919c0b524650c7e349831e82ab16c40aa51f384d238928f0c65d23e5473602491e088a71264229512d8cfa44b2325c6650c952f4e3508bd29d2f16a474b4dc98cb237220a4c5a702911b6e21786daa2cf01148e6514b83fe452a8aac5a722a90a262d98288807b00f479e46d987c61b62878c00f22cd074e0e990f08ecb003c3b24fc78c723f1a325c63d0c95428689f8970a12f1a7c84b47a389d21e8a64cc59d0b460ff464c4de5806a37920bac09502e9037e06d80df006e3d120f6c1ed03d60abc12a86be9dfb035406787d49bd316d420a90a094931a9c6f44a3b9b163a446794a1982e63bf239bca190e6e2922513c2790806181250cd289147612fc25e8a2714311b060e886c0a0b716d41b183550d6618bc292845506ca416a513cdfd144d33ae2d78cea9f4b18d47d24ea583123912273c4e71d494a362128e77874e39dc1d2528b8a3e1ea42b5827525094a2639b804d149107d62e181f520454a1e0ef81e30bd94a161ff85eea50706d41304475870619742178474a5030fcc436527f8c6e3c6a93ec4310f9e39fa5c5d27d171617145c8527d8b82170c5c44b93971e2e542df8b92a4f716d41d9835307b549e632e847aa0ff082483f52778a3a17142ad5275876e19dc2d185a10c5e1a2c259527389ca4592658c65b058a32c416452718a4e14ac11b526f884212a2936c3590d652c5e1db8c95087e037401b802f1f71226658b8493113140962e090251f8549ae2d1859d04e217c2934c7550bfd33be677861aa4cf02c40bf5265824629d26fcc2c7059209cc6fc431b82c20c6a7f9cff30e5d1a1e2e18686a4c70a8c3af526189c610dc7814fa38a2e18747d1859e9f032c843178f109d030bfc717475b9cd23a02343c75b0d0d108e211851482db11b40b64b0b961614c46eb801101b52f561db8c9497a7195c26e85e50d291c5e90a8fb501e63e0202ec3e700b902665ea83c717a5018e5f28c568047026401180630e2d497e008801b01b93a461398e909fff02047ff4d37879a0f2c69b510381a603343ea50718cae1a62738ce710d3105060a1802f0281412601a803102893e6e10d90709cc702fc8244ccb8b263e6c17644cd899a440a3edc7db1cc52fce66583cb17e5497621f843d1b59496e3538f42a00b18e43184a09a00a282292cc4d522c907662d581d8a4af007c117823504e21db274ac3b71d2949562978b208d5b0ca41f586aca4a7006c00781c89d4f3a9c29c524b81a6492a928c0d30559471e2e5869681830304163508ba38e245477d8faf21153a1e2e78e869647147c591524f85523c840de80f30041493629483850ad5492e0de82ac9ef33a7418884d90d423de2692c49d08ed2d162768bbc9617007400980da8917122c5a28493092a2c2a68fcd1f1a493e161fb8f84a1d308241004b45891643a45a25249882a0f72874c48b09222c527abcf571146222424188969eaf3d5c874887e9eaf123c7ab52478c5a0b1a922c08b03d52ea602492268f1b2ea43c6524386863fda175c11705d612e41d487c0a48318b4772523f86860ea48e9523d832a3df291dc16909dd48e600780cd014948de06c87cf05592c861db8e989247248c26284c11641392e33b83d51c960f6a8a0c5b9228148d631582c492f316fc28e89789f1316dc0da857290db09dc7c4484d909a0c04436523384d6182c14c405d86560172918c5b907b948be2f485f107f2168a916c513095148ae2d58ecaa453119c1d24df99bf207aa913c1871edd3a1613882628daf1c3c1b9400b84b20f842aa92130e321c2436b8e84800b0f840a6810508be0014004800a800b04140a6845f00090dbe05a836ea44b02b470b5223887e18c2910c43f018d1d3e077874f23bd468e2af91a29c3f39441d0436f84d6387a002c00506dd101e7c9823687130ff41c440a1814217f420346bb8bf61aea728c0451ca13dbe6da8f6ea43f059c07c521d830e08240f55219830e3a32909c0a10bfa1022255c4ab0c611dde3bb8db90a194846149861b214702bc10b4c2f8cb61a7c18486970b962b522f5c56704ea0ff42f58c2f0712275c00f833b03e23a0418885f2a10301441d3507d85520aac7b0c03501b930be2f5816902c23d425dac2e5114d287690982dd05ca2872566c493092a2c6254cc5b3051e41f254acacd05fa2a6252cca9505fa2b2252bc30105fe295a4e6c30105fe29624dbc9b713860bf44e64a9fa10213e4436849109262dc2436c86d109907be90c81ee909b2134430478d8f1a2ed40838c2e8f1b04543c645eb84ea159c90889d721463d842f582a894b7296c54f521b85ae2a52840ca5b05fe482c1809080a43317ac10b521781ea48563308478a147159c90889d721463d845054b4b8d3e2d2a908c56704ea0ff490883890676) (ReplayFast.packedGroup 6 0x24021c02b0412385c040921d008a010c04ac51f0faa02f490c40438056082470b907f0102487432f8003241e061c0e28631055610f46554009a0fe00ac1048e170102487432f8e6f21d2000c9078187008a00242af81c523463654155913b02860372004c057001241fc01582091c2e020490e865f0006061c5d08e5b039608e415580430a5215aa02cc3cd18c5010e83f802b0412385c040921d0cbe02bc04980831cde2c1c874920f030e32ac2938c5b18ca311c5f58c33184231b46308059004a052c1f1825b0d55002683f802b0412385c040921d0cbe02bc04980831cde2c1c8748003030e011402b8ba10ad6002472d81cb2432149c29487d504720164066804280b30f045f283bf18ae0f345f34057a0fe00ac1048e170102487432f8003241e061c2b0837d038a32ac1554043a0fe00ac1048e170102487432f80af0126020c7378b0721d2000c5d0856b1cb6149c29480092462054430a83bf008613c455f805710e605bc48640578b0a161c0b8400997d2015c00440438c2a05440f684050e321c2402185fd10ee05bc4894043989231041948c3e801330b46338c4318ba307462c825b0086052c35640058b724922001c2090056483c0c3804507320e3c1cd800521d22c1c83f8e171cde020490e865f244e000c00480bb227602f428f855f1cb6072c30a8239019a03446db8e5f078205d40a88095183e31ac62f8c4500b2052c12d80430d7505467f38c27185630d41f0825b04061bb204ac32318922f8c60d85f70262199c4a540098056082470b80810011000e01582091c2e020490e8005071e0e6c00180950a3e486204ac02b0412385c040921d008a41fc32f920f2446489a001c0e520fe00ac1048e170102487432f854f055e39bc58390e90732483c0c38045244e02dc89d80bd017e147c2af856f1cb6072c11c82a501a2469c72f85b9049e49c479f8003012a0b041f18703020b0c8c664409587c20fac69f832319a5000e1e081050006117c1ba870b0d9204240764003807e000c5fa8c7b19b232a4667805702a2080c36c4003829a040c07486c50d961adc387871d06e2000c04a8c0b1822393c5fe41058782024c04184b5247613c416084050e321b1c37881051a620c8c6624105820a328c08482030cce0ba2082c14d020a03a2160ccc3064634ba12ac921098e2b720f6c3e107c60f7c6ba41e989de12ea0c6c2e30fd505d662183231859027e4d4828112a9016e1f185fb0811001683f8209030e00ac002903d03d500160f380050412002601581871d1a0d3c47d400587360e3c1cc86f300b607a4072818d020600146c28d7908be02f464780bf0412061c0158e171cde0204606921d026249e484687f7019a072a002c18d017a02dc37981e9029a016c157839b071e082407486c70d9e00146be8c8d09ee05d47378c08800b02dc0a682af01d21b2c387809f017e02f4104802b241e061c1f081ed0a9e0dd41b8845f001200148d18d89160e096c6a041ed9f2e305c0f6418d80b6063412a4005829a0f8400286bf0172324212ac02b0412385a0c6c2090056483c0c38045010206347b741e980b609540f48b07188d095619186f283d30824015920f008a02ec1609226831b197c90e414f8176381407c405b8de608241cd838f0732061c0c6878303d2381c892825504ea0c846368c6518c2314c9598c4718760f8c04f85fb0086053c02d8db086432fdc69983211a992fde5fb83211a7a00146a04bf79ab600146b046f3871e08243a98cc7073233441f0839b19ae00ac9078187008a2c1c83f8e171cde32b4157808101262fdc90e80570cbe3dbc05b80bb017a02fc6198c7d2346117c0a88cdd04b61bca961c65f1742147c7548caaa58314540ae850ca57f148493bd24724d53ece210839e8a231a845d5851124ee14321e4c7310e8e3f0c1e48fb2a57b0b7c4af52bb91760b745254c79829a31e2611cc7f186a052c6114c7f82a2053463f476384521d8a95cc1b105594ade80d8b669ee712147b948fb809200840f581e9087e4232474c8e911f6241a95ac0191df14ace63484f718c932ae022802919554ac609284e51ea100b6016836aa10f10dc23c47a1a10e13143d049fb93ea27f44ff902713f529b629683bd0b49217e53692b110be121442952b1890e124c53f4a6d90a229b42468a78a55f10c421f80dc8d770f8c35d4b85971e2e542bb8b84a3bf134425b4b938cb60b2235ec34b22d9095e02d82570d791c465c58b928137026c38891de814f1a9c20d861b07b2029c01952ad886610d48808eda80670f6401983d4a34b089c29791a4a557196c2698baaa4570edc9155293886a4a4a786cc830c5e3c32954c2d312b94a9e1ac8e96a54b176c7655217804214bc7264a1182b639c226dc4db242d04ce0998a10a48f177c7654273a48e09cc85948e991f623a27b5cf6b1ce54a8e0d281b30041383e3308e0f1e414a86217844ea53f0b9441d4a1194220b744355109a21228fa04ac09500c90bbe17e82ee9cdb39b449248fb85fe0bf447d529d85fe23f294dcd971f193f9e7f38ca70bf2334a7f3c5fd0bee32ba6eccdd902552dbe59f84bd16dd12465b684911679239e7f3929b05ca239a94dc2dd1fcd4a6694c881d05ba258a94cc2db05c2211a837c2df20dd4a5e17f8778a52b10dc2718baf0cb23afc23c529380e2)) (q (ReplayFast.packedGroup 6 0x1ade21b8e9d24b23daa356c6391e851aae75884b68b4316ac9524025804a3e7a20fc5b900e60942012c0250e710bce000865b1fc6395434a406780023c440948f03076e169c179875b0b4236e420f806707b119f61ff8e648ccf16ac1db8b210b42149c73d45f99e062d3c31785f7876e2c848ee84b68b8f00040b891eb00411666269862f0c5612cc2cc84048adf122c31844f785be1cda25dc2dd0e6d122e0008e68881300042698511080b134c7b643eba4960dca1f2c00122410f8e00081a7220214b40ba43ab8bb63f321bac5ad0cf50cf6112807306ea0ccc19e8ebc86eb000488c802105e646721b9c0011e5a3c041128170865b149c2ed859f0cee3f32160c351089d021e00080d3010d0a1605882650535096e0f2912284af02ec07c4247a2b603e204cc0991731080e5d68111186507b60838103177107a60df82a8838b281c29f413181ae1152082c6a71f4902162df90a6809701e409f404983722eca023c0730b72094a022c6a121790006000804b0092011c022813105860bec0e282e505c20b743d687bf0fba0aa431c872d020a1f640ca81b90fc21fa404287df0a32409c3f3821503d214f41a1860d074107a63978d970e8a38bc7af879124b61f920e2c0470092000409882c305f61e6c17182df0f0e1e243ee82a90c721cb4082878f032a06e43ca879d010a1e4c2bc8ea31eb21e643978d970e8a38bc7af879124b61e5a0a6c6a701dd04c609882d705ca1e2a098c7cb05aa1e6a000cdd10f5e0134338879100021f1416a91da820b196c3d540ef8b660eb2076c5bf0bfd03a60ec862f1e0502de28c85770a6d02860b8822d05f1025667381fb1791024e2ce85a304e2478a006c5b506c60032031c35d094a3d2c6ed405d8c5a1294772405b9ace354c2c78d1480af14940c3854680870c445a54015803a00541558e79055100fe6e08e10804b1b9411e40098b6a15ca001c02b0412385c05780090006015c1cf4009841207143a9800901ca000c015920f030e01141ce8b0720fe385c040921d0cbe0b1c2028e5b004a18547aa85b31bf6157c8d18329089212a2012c02b0412061c9078003038a1d4c83f8e17010248740318395160e197c00480e5058e101472d82390a9e024c04182af1cde0e74022803f09e20014021809500ba16f42b585290faa440c1df80b70142016c012814d01da1b2c08180e881db0f8c387871d081217dc699832d1a7100966528bf1004a328202dc25b0bf6016c38c871b0d8e1bac142832304060b8470c8c7c814302841918cc105822fcc668820312fd02866538c871a562fec0818d3702621fca04ac65f008a149c0ba405d801203940e281870412000c0158e170102487483f865f007e010c9078753072a2c1c16384051cb639bc00284f101060abc1ce804500ba157c0ba405d8a9e03942b58c230a521f541df80b700ba02540828d34812b0f94196870b0e121b2438c80e90206334c657921319b9017669d8323199900fe0158209030e483c00181c50ea641fc70b8081243a018c1ca8b070cbe002407282c7080a396c2a78083055e3814737839d008a0174127803f014238d404a830905e647e42b5862f0a521f5405b80ed07ba0efa076cc7f03d21164077874f0d961b5c6b640a199ca321470d40958cbe38d418491f90ad634d46648d832206091a01fc1c5160e00ac1048187241e000c3a9907f1c2e020490e8063072a197c00480e5058e101472d8e6f00ba093c11c854f01060abc702839d008a16f42b5862f0a4e14a43ea8095220649c41ee83bf016e0c2401f845903d100fe01f82570e161c2436487191fc203bc076814d18fa31bc63980a118ed00fe1b9803f03da1ae43658eb31fc22fb201fc03f1a5e301c6b98cc304b60f9c0a68ec686e734a465f8d6b048f080c55f41ed8e3a1c541d58c051a5a0f34727405d805608240c3920f000607143a9907f1c2e020490e8063072a2c1c32f800901ca0b1c2028e5b0472153c0498083055e39bc1ce80450cee091c2dc85ad0cde010c17c81431c022f1433e8cab00420efc2af80b701a212a422c81ed00ba03b436286cb0d6e1c3c12b8d2f180e35cc7648d6884af0fac1ba40ed9fc231e4077405d87c601741ba870b0e1a1b243948fe101de095c0a68c6e80bb01743658fe101da040c63a405d8e2a1bf412b8bf91a1a34a469683cd00b9095e1f1825b0bf6171a0f6c03f18fe03bc36586c70e1e0dcc0f683751a6a095c68c43739af60dcc6b744058cbe0e740228fb70a3e4b0c46f85a9211a19dc1948f65089219bc91642c18bf217ec66841c5830e08241608bb722b2002407281c487bf09ec14189fc80cb19045404025804a0f7c1e384051c6e019222fc5b31bf511762508456871f365422a432992ca3202190c48b1ead0ba6174846108ba3522174cd4b08be357a160c0030412061c16041c58006469c15581c485830aac03141cb8d4247220bac63102e310fc21e802082a3054454982e312d9054616b82d31341052e0a582d305c623e20a5c8c105ae232a004c00920fe00ac1048e1701024874001920f030e011403182ab0176053c84e8020801341fc01582091c2e020490e865f015e39bc583800300123d541638db70f5e19bc1ca8e010cee3edc1ee8e5b0ec6093c8df82f3105215aa031c02b0396147c0e2405997ca018c02c8be68013) (ReplayFast.packedGroup 6 0x16cc71e8bfd18d7316416447bf82be0b223b9c4ad14e911962108383093a0e941cf87bf20ce11940168e5f18351c2e353870b01221dcc30a4c6981b231a2632c0690121317e36382f698870c1c38a86909877021c0a34bfd814647fa4cfc62f0ac211fa4aac6a70b623bd235ac0870555114635a84508fdf1a9c4cf44658d4e16c420d8a4912aa2ff20ffc62f08e6467a051c0e50146078c7e08c1f0baa07fc272809111f631920ffcfc10baa308c31781e3183e0e0c8068bbd0f8a024447d8051084a084401c83a081470394051865f03c6108461d91b1183e0b7c0ff8481185a037c1e9c3d31076123450f43d3890a124c41e41ff85be028c61d865f03fe037c94f82e5098a1fba0ffc0e503fe30ec16f80a308be078c60f842123621a9c32f807b0fe61c3c264920307a60b9441e8c4308ca10b441d44658cbe1192621c017106d119617f910d08c9117e147845e91332264242848d111530b63878e52983f174c1c0826292db43b404840a385be028c61d906081470b7c05182e512da30ec26087ee92db078c621883b0cbe307c4b68c9c8f9f10c43e740a381ca028c0ffc5d119e60c3c87681fe814730ec0f182df05ca0f4c41e80a3107d2d162628ff49193169c1fa41ff985a362c67981690121039607288c90b0615e40ff45e7984618bc0f183831f82189463791bb185a179c5a287e90122014483383a3016a31aa392c4d10121122689790c483ff0b9445840e59192161c2c180e51192160c16f8c3b12bd0396172881c814710b426584890cbe07fc91a82c905f6039405141ff8c7a197c8cf856d06da16f4231872503fd31460f18c33042523264648c4696ab3a741878f78919331444648c5f0b1212746388b548a2313642884c718706127474e84d9206a11dc15e919e96ab2d54637c3830cc2078c87f8c231f82441429391bb206a0084942805104d60e8c635c03904211fb626787ec98bf317c6234c6981a2008262fcc5f18a1319e17287fa98cb014c86c4c63891a12144404c5f8b12317c5aa4c6198b60b2262fcc5d1cb9037e31b84a11be63cd406f80bd2276149c4144c5d83c6197c164829118b7059462cc0f918af02ec15545118d421442628c57d176931261848f0491932324623c2e51155311609092209887197c15580150552078c38182c5059247848b94c1f8c6e10c46c0845506be0d5c1a680211ece149c87845e58bce179404848c9919216245aac2e5102d23264648e5d0afa0aac154870321fe2ed23e7c6370f9e39d256bc4bf097a2b5a464c8c916b216244c8857d16aa30ec87a48c99192307a5f2c65b06122f92464c5890afa1304464893518760b7c4704c418faa05d261fc4730c6130ee15481b7238a18e432f81e305921d941f287d51d52467a61ac0f30ec530ce61681e30cbe014c16282c9061e3a7a616c3810bca4102613d15d22e9308e0f1908e98430aa45d483a0983f130449c4c1da19e13144944c1b88721fa260bcdc3182b0aac608c0bd01b930361da8e4a98170bec7d143eb82463c141f581691e9130262d88e28980f125c9504c05899e421a5fec6a7083614525fdc3a91d6d2fe61de859c97ef01cc0a14bf58b620eb25f9c21b0f6d2fc610d90de97db1aa41d645dfa326133c75f90868bbb17742ef809087eb17747f283f51d951b8e7c982348797146c37b86f90e021b8c3a5853d18a20f2c2ca4beb8fc20ab25f4c21b21b51446288869497cf1a842188f35135a134c75a4be587c62b525cdc6570faa18c23d3c51702e91a6e143828d012113ae34d815b0f4d0f0e041808d02f503ae275809081330164083809901d60f0c1e68b9a97bb2f740838c688e0b17843824be3876e3e72513ca2703ad072e18781ca978b100c1ec45a1876e16824eec15f13b92ee68bc89dc976f076c0104b99841e394410947058fe61c3c3828090969701d41eb4789a4be0ab2050cd8b09be1e22000c00101410e3e000838e9623000466d41578002055a0bac00102e905c600081708a230004288432980020ca2583c001242d2afe0008de4950300049564a0780024a8a4bfc001193125b60008efc92ab0004677490d8002416a47dc0011a0d1d6e000875a9183000492e487780023e12436c001249d1fde0008e628fe7000477847d580021f523f4c001220d1f9e00091028e2f000438b44cd800213323f2c0011d0d1f860008f6e8fbf00048f4436f80020dba3eec00110d91dde000877686ef00041bb47d980023bea3ebc001202d0fc600083f08f9700048f747c5800230523dfc00119d91ee60008e0a8f5b000477647ab800231c23cec00121151e6e00091988f33000488c47978002454a3cac00122c51e4e00091768f2300048ab478f800242fa3c5c00122851e2600087b88f0f0004777440d80021032209c0010825106600084188ec70004880474f80023bfa396c0010fad1ca60008fae8e3b00045e2471b80023e1a38ac0011c411c3e0008eea8e17000476a4703800239e237ec0011b711bce0008dba8de300046d6409180020242376c0011b35008600080208dd700046ca46d98c723c5236bc67324b6005a367c3091d391b2e29690ba8d930c2479f86c782be0b1a362c22924e91afe2698f028d7736843ba801684df134c4d68b11096d08ce2d885cb076e3a540ec82330c5609bc8e346b98002196c5d583111ddd))) (q (q (ReplayFast.packedGroup 6 0x21d43fe88a700320394586c6a70842480c25092c1078623ec57bc421240637ec30a8fff238521d643a8b0d15ee3202610c5cd0fca13543f94af785ca30824eacaf513aa2bdc2e2851d1ebe164c10d8aa49843130c4394b0d81ca1ff443a86d91cb9223e35383ac9103318c4478b0c8ff70b943fd47aba23a1eac28647fb8ff613144404875803215e46518c2105ca130c43a4c9999322c3c24688829947039400c87fd0d4e16c41d68c90994310843538e889933124c2428890921f130c4874c918af231c2065c6a712aa16c420d80cb014d323e00183a295b312f425f8ad8991b275c77b4c878b7a3f52642c5a7183931de6eb9144983b196c34f85cb238e119430847fd8ffa30748794c6789821fea60ecc1d0ffa1304633884585be41944224c1d8ffa31dc8794b19983a2c62019c627006531de3fe8c7699030b944404c7f9136123c4404c7785ca12f44404c4381e641f23c5c34d0f151c86390853c8ffb15e400c87fd05ca22723fecc43003215e43fe8c7185be34123fed06509821ff2630c2e51169310e2bc8019097a308617288828ffb0b943fe497f93ae25fa60fc4bd144928c616f8a3097fb130448e48a78032229c00c85790b0e0b9440c48a785ca229a494c01f00260722453c8170b02229a1fbc7e307ee1dca464c4bd130d1f4e2618b188f9310dc939477388623252395c6eb0c611c5625e84c312f9189e03f90c28abf169c2e4861088db18bc795446586220c3c051440181a21f541f840198032197c1f88bfd003214ac294829487e318dc2188630852b31a41554289918e161c49442438c6e1bac7b3402986be0e9c014845683cf000c1d040a388221094048404f8802185200cc0a30cbe039433284650032013c04780830822174c1c08c1f07e2232430a856b0e5618bc2948c7103a612a423691ff1e42468415482ab048602f455f404f88ca199414484a9052a07940f380a30cbe03942af8c71101218e4027455f88ca0a2414a81e70032197c07284250ee602440b382c68513028c1448c2123fd0a263e482950032028c32f80e50c5e189c294855f0c2a2ff4144816905520aac38a9253157d0a263e4801905123c823e4c29503ce006432f80e5084a024407a8169058d0a5600c84650cbe039403d82950f9248ec2e887d30f7f15b43df88288f9333cc89984ee8ee748ec0b4855d861e024214ac0e50cbe0e0c131919f0baa1394048842505920a261c180f308da419c3ea401988ca028c32f80e50cca006425482890822174c1c08c1f18e215aa144c4650cca006425480e50146197c6308bfd0c7215740f381e518e2013e3b9804f23aa419c0ba404f8c72197c072856b0c2a0df4027827f1f060ab489d8cab004200dc1d3404f81ca197c05186150ad60df402786390512008489d82aa809f18e414a804f0042072489d82ac8ee731c40f286390cbe1dcc8ea83a5073e000c6da8cab05591dce638865f0c2a1dcc7f8827e8ee718e43b98c4318f91dce17b82f50f92049c38a428980220a222aec0e508ca199400c8bfd18ee12a463086390aba197c613404f8c720044007804f0ee60e9a2aec5d51b1618bc2ae90670faa12d4094815f1c3a1dfa63bc0e50cbe01ec5fe8c61014600642328665095215b430a8c77059214ac63f8e3d01e20a243ea4c7f81f21c5405d9253055931de32f856d0a5618bc30a807b0c7231d418383051ca21c541d38f9102521f543b9c7e10ee531c62b0855f074a419c912861498c3197c072842517fa18e463085a70a4e09fc2e4807b239a096c52c81751b0e06f4156860d18e131865fe80e5084a105c2328665003212a4051865f18c232140f381e50122321c8ea8c81200a31fc63b802098ff004c63f4c878cbe15ac83486390c62367c25b4c7f866631fa642cc6101ca109432f856d0baa4582630cbfd01ca109420b84650cca006425480a30cbe14ac2948c610ac23204155808720f9318663092349903003c72f8c7f9c2e0e8a63dc08720750a260de82ad005e0a22638c02f04a50af618282bc94b3049c18382f6857b0c1c048401981ca362c23280a30cbe0e0c8068019057a023c04684112366174c60f88c922720c6430a852b0a5240d44cf87d522fa21b452c806d1eea0a22326ce6f07410af615e80e517fa19342af8c218c72460a326c6390cbe0e0c0f281e7201a493481b80210c5e2ef40488425009e3082200c67523450af607280a300320e0c6c5865f04c6467c2ea862f177a46aa00cc3830cbe193420891b30ba6307c46484010c2a14ac294899f003245f415e886c8c9b0e0c80691ff0c72427463881e5004219348d18c779b3a41f2638c383201a098c8cf85d50c5e1f545de8091084a013c1d08c6f80721dce01b82ac8c9b079c1c1865f206e18bc293899f177a0af404884250c2a1c5456a44658cbe0394353846518de17442ea8bfd0c7231ec63b81e50abe19348d084d518e1193631c85c90c9a1dcc8d14c7798f6039463785d50ba2197c63b91a1058931ee0728c6f17fa31ec2af86a70ba6175421087f30c72197c63ec2ab227641f238ec0130e3931ee0728c6f17fa1a9c2e985d508421fcc63cc65f0556403c83e4c7781ca11945fe865f18ea0c1c6354c758596057c17b4c6f81ca028c11f85b317fa31bc1558c739ff60aa2638c247058d31be072823f0842197c05184650c2a) (ReplayFast.packedGroup 6 0x22c633085b50f3a03cc60247ed9d6e41a43f6477f85be257c2be8d048b13228425e88868a8315f4234cad915d6130c58d440f881e2c7c25f8adc881f12f4577438b9a022c7c24a88868487147c611414f837606a4010412f8ae624540dd802081530064054812f081e090c78f835d09423c3c4cb9241086638ac001814f0591090e097801908d20064063812f081e147c1c590af0b12090a1c5c019018e04bc054840f0a8216dc78f835d212638fc1c54541a3ae0062234c5a923ad103e900801885cf15043c7412f818e04bc17380c7133a04be3bf80a9018e006432f840f0b524234097838b03ca230428f8635164605d2207c0190efe15cc0e181af08d104be32f8383025e2e843d4840f1f591dfe17180c7049e258a2c4c1e50717147c32f86350f5215b41c0838a849f00647f5824e8b0325ec26388c4884b130c46140a9818e0064054842506ba25043bf42e78b12160417388b08eff031c054877f0152031c4b1c2df12c325842be8962932f1524317844e928314944cb897f20ca29142c485811282131c5804a45818e02a44cec2e51191265e22980d10f7114962a482ad0a461494634499385861cfc0af8dd300fe3eea4bfd039001a12be315862f0c6a37e405d80f90116059425748c9903215f440e47d7874e11bc1d0454d8e521532212c0c7015210923e6c4a91ced109621285890b022cc425e8b608eff16242c082df14891096159857d07df23244c942b3932e12f44c5425b8102023c21440a9818e006432f851f05660d7474b854904b6006406380a90566147c1ae8e97025e197c31a83a107020fbc1c5856c87df0acc00c835d0a3e15240f28243038647fa159c019018e02a4097851f0cbe18d41598c268717197c8de91f9048e1dfa159c1e500320acc1b084688567006406380a9025e147c32f86651d2e152425483a704b700ac70b8003237e15b20f3d1f9058904be28f865f07061ea40f2812f0e523294945900c825f079c2a440db8dd64232054c0190566147c06386651fd6036c2d48429237e02cc05780a91742096c1c1837d07220e2c2a491ff0de2070c61d8243025d0ace1f783f31741036e28f865f0c6a15144ce836101b5093e82984c320dd041616f929e818f006408280c6827f127484a40c7803216bc12789150f3a003c09f835d0dd6031c0678454818f04fc00c824f0b5e0d746d78665018e09b633288e70413131c50e413f803216bc127879d003a199406382b3027e40c4878413f8566006412787cd0b5e1e740078665018e1f5c254820902be02ec07884251946009c136813e884b109479c9134841319943eb84a90f9a093c00c85af122a1e7400e82b3001e321c2908bb304121e641838305014625fc029820d19231f9430a4209976616bc3ce801d095232448b789d7188a2ecc8b78521064212a42d789150f3a02fc653902f074a08bc02982090b3e0b0c2e687e524764592653c5af084a0e6467a912f234221dc8d48d22994739dc04191391945321e00c85af049e1e7400e8665018e43c415947d78566006412785af0f3a007400789150cca031c33087d7190d329631a85212289328e03c81468faf18d434885210fad321e2d7879d01e63c840078e0f1c4a321c700910a992316bc2a2807d1c5618ac8da4c879e42383c70e47fd85fe283a3e6c0190b5e093c3ce800f122a11a631a865f0a3e05d2127c019049e11a43e6835d23fe01f40e187fc92ff39dc1d2808312fd11a600c824f0cca031c2344c859f2e45342cf4c57810639da422c23104ca3f3a3fec5af108a1ff25d1c7290fb21512234c46915b212f425f858112f511a6234871509861604575490d81e61ff2361c6351bf11ae60798df88a8f07ac8a68da2895f14940f5923488d32c6c2c089828567006433280c71215093e32f80190c6a147c2d78fb706c242448ff81af02e904be190817d0a3e197c31a908d2276030c0628ba3025e063206dc7a903ca05d2063c5af06b23fac9368261082e18ac063879d07aa036c1d3839f041246dc4eb40db86b216bc20b8feb04c23a5c06391ad205249b406d82b307aa24343ce862f0c6a12a41278369201a12bc35c436988d244ba06dc5af07b9031e93685250a4618bc1ac8e97082e09847f585af01b61bc40e181bf07ba39bc15983a7121a021c1278121018d0ace03a86c3228d036e936862b0c5e0d6420b82611fd618d46fc80db049e0e9c73792311f89093e12784a881b716bc006890d01b5093e93685230c5618bc31a80f308de459c15940db8176036c01a836880ef01dc12743698a9a151c1b487d8914f18d43ec87e10d65211662b87d88ffb18ac34947b98de2148c3c7474f8a9a0d4c3a746b98cc20b1c7078f9123411a4e16482c700ae4562072d07b09dd00660728019114e1ff435388450cb6321490687b90842318c47d86150f5a014c73b8c91190e1ae43498ca51cb9321e25084210cea196c6438e5c99231ff400c884501ca196c90687b90842229c3538c6311f6185465186b90d263244652c01523f9328e2bc87fd00322114072865b241a1ee421088a70d4e318c47d86150f5a014c73b84a10cea32146388c87a0fa0aac640cdd72275318e32d831109be1a6243ac9550b62321c05347b9908a1ff407280430f72136424e87ee908b21d4640884518c5320643a80190af2318c8328c7098c7)) (q (ReplayFast.packedGroup 6 0x52e4718a61098629ba097c67f02a21c2c01484170c7a003433282d7025e2a1c0a584a90f5a0d2c1be839e8f5b0aa40d386b482971eb42de86830efa1cc43a3814a8e1700a400686910e151dfe0ee8fe88cff0034332877e8c2f2bcc30b867f1bc2482c471c4bf097a297a3bfd043097a28222c3c7c9086e44bc7234151801a19940a882d70b0e1dfc46ec4bd12d50b66131906905b12366006913e8f5b19741c191050f59185e52986172415230e16b913c8f5b493435a470b85ca21322b1c2630c2a078405142d9896618b478b414b8cba0e0c882814b06860d2c7be808721c1052e20b85b107aa0e841d48919225500be1a5837d074100a601786390296230c16c84210d4e3b8c25092031e6a46c401492c102f60f0c38580530ac50b6601788c305b2003416b87ad0982131c53048c9919224942618916919313142638ae0918f00343d848c3801a230617282d710a213143f8472d801a0a2616b81bb837629bc26088ec829700bc0a58ff905b20a2490188c10e590a2646985870512130425f88c28513234c2c38289098e25f216cc6390b62105c1ab83dd0d5e0e842188f2701b201d47568f62829700340a58feb05b1052e00686650296131416b877e884b131467d42d98b020b64212431b8552231418d8dc2918b0aa476e82f48e5b18e421084a124063cd430a80290ea6158e06883a5074e158c225872c91833ffc6ee48a785520aac9298f608f630b5c2c0402f801a00bc16f87b1098e3f223d6c8eb097e23ba2b3c3a10ace0842050ccf31b1605a421080a123ed18460518614805f003433285b103a600bc821800d098a3f2400682d1098a1842017c4170b620d5c7458df307ba128435783a107023c9c2188e09005e415c277825e8b03160452f84c711d9160626284c311d510962c084c508491ea68678b1886ab0d5490489828eff0034538858712d11d3e49a84c715e9190e2638908849b19043218a7c80ef01dc12645478c56151a35bc5b91bed1a4e16b8fd88c53003441a461b82c613ba308c2df11b1119616b812e870f18d42da8e6a801306e40044369898a130c4894355898a12f446342e785ea370c0b090f883cf131425e89328377131431441a98d4e30220b3c6a121121ada097c2e510ad036e3ea856c80fb003484240198ba60e1c131400d8032003409781e700fa0d740b3852505ce06a40dd80db0efd0b9e00c81e706ba059c292800d025e01f4849877e82cf0064006812f03ce01f40b383688487061c0f541678cca006409781e702ce0b9c404416786ba424c2a4862f095e115203ec35d0cb616bc8fd869f0152090c03e83550712432423280a3058e059c34c42e7835e070c06d41e783ce006477382e68baf134c20281711d9a12ca2a3c62f09a64a4420242e785ce1dfc00c800d03ce16bc34f82430bae151c18887ad11f633aa2a3c54705ce003434f865b0d32006405482c7058a059c7ca80a31e75151e2a382e70efd176604182988a8f079c00680190b5e1a7c12185d70a8e0c443d688fb21463cea2a3c00d003216bc8c881e70d3e196c34c82432422469c0b387ac8a8309ac10a446f86a640e2173c2e7001a079c00c865b03c6147c31a915d21fe053a173c00d18a2079e17381e706d30b9417188c885e7196c1848f371f2e31d20f3c01903ce423446082a8849f44ec06e41e785ce093c0f34031806200d40a341e785be079a173c12f001a196c00c86350b5e47ec34f80a90486175c8ff90c705e606bc0e18547114e0b9c18884650c3639441d0854322b90b9e8fd865b0c6a16bc12185d7218e02a434f86990d260b9c0b38fd30146387c67542f3855247fa173c6350cb6150c31885af23f61a4c0618ba90589090e34f861105e6184a097c0192402006431a812f0a8206a41218543228a1ca2121c00d05ce090c00c812f05be15040dc8b55035206ec2ec846f0b6a40e43ce862f09c6485479183690d872d1475c88dc8bb318d407980210fb225922a0c00d05ce090c00c8b5504c211ba173c019025e003434f80431b9202a447d8ceb0121090e00c8243025f0b7c00c8541025e079c2ec87b90f1e0b9c48645d98a8204bc16f82a903cf35644b0412f8a82003432d80190b5e1a7c0218dc90152028c048861b015a079c00c800d0b5e02a42a0869f0086028c30d8dc9012202b432d812e8a83003432d80190c6a199428f8383228a1ea40f2872921261e3c404446f8a82103a1b0c25b073d079e1b086930c6a03cc3ec905d08e648a2097c6b3074e0e84317846f0d85031e2da874e81530c3c2ec91d8801b006406380a9025e0b7c1ae8e970a4a079c462857d108628e425f84c1142e0034471484386ba210a462c019015204bc1ae8525018e4af2292c1b90a49211e57284bf17de2d0a421c4a11e1e265c2198221886a053a006c5b5001a033c3ce412f85ca0b7c054801910862ecc0dc88470afa08840978a248443210c4af88470afa00644218e9701522ecc0dc82df0441211e00c88431d2e02a45d981b9018e0b7c514835912c5210e462801901520b7c423857d108508861ac8220908f006406380a905be3b9c42349638986286a4afc019015204be2d485211d2e18d432f81e30f520cbc8ae812e83cf404432f81e30f520ff40f3494193ae0f52462c0a9018e006432f81e320221ea41fe91f9052202a2421cee71085) (ReplayFast.packedGroup 6 0x1234242849310c91236431848d15591b5e1a5924880d716e40358cd484a30d043168570846f094c11b825087ef107c0238237850e08da071c773077e023407183f68c2f0a1c10745359c8a098a14ecdb5048300dc1b540ab8cae1caa016d1c51dce29dc0164065886a10cc4e0404194363c3a016c0410c72185c055802d0db201920aad0cb0986298c57180e710e5019636b87b0805b02ac02086170d4e00a401680a10dde106c4aa8c0923621bcc2de85d304f201943e884c90fe62302032c02900ca1bcc33487690e8e486c0aa8a5d153a2fa44e141558052106c379921b00ca19a43b487470dea1b844bd897d053a0d0c22190f702aa017c1d48241225614d49318ace8ddf108403286a700521bcc33487710dfe230c4718dff0b7a1de430a84c904f21bbc28946f38cca25a2016c6a707061274210839f074a00b402985b114924b0437940ab8082185c3538639127212842109203258205ec05590ed08623ab41d247e98c7210bc7d086db01a21fa24bdc02900ca486c7fb82d51171209635388248c2f2a2430b86911181185e5448041005219941448aa5064212a451d8065062a19a46b087671b2e25ec30b4a3b8ba2195c51d856d0c5e2982552c65d086e2982544d065142d01060208a778cbe078c16282c902ca29da020c0410d2525864b08a888e571f543954a958a5242ea53ec4370fd129de1548a7198b2197c0f182c90c7203cc84e876294df2dac25e8b3a94d72cb425e8b5c94c318e431885290fce0ab45dc8c450ec5291653884bd1505284663489c18ec60ab20eec65f03c60b2487f80f307c901060ee8c5d008126de24085150641077602090ff03ba308c29586b503c6197c62182c88b0f0fcc1d040419422005c52281dd0052199402082d710be161c4db89c11fda270a2c3c02910b6199442f82811ef644f214ec2d5106501065228a110706197414e804089c30bfc7f640418cca1aa432e8383220a18e43e485870cf613842dd906b00821f9c63d82ad02421d8a522ca11148a195c31c8691221e1a84735841d222216ea52fc3330741291632b8a1103ba18e45228e6b0b7610544e64a4585ae25ec0a5432582de0c92487c657070610dc487430d861a2af48384a1183ba2302466c9bb098a23324e6c6a109a647045088baa92d30b5c42f491185ae123a0eed06503ba43fc15582e7855203443b141dd83ba18e415482ab034e06dc06886eb18d21f541be86310cae0c6c17381e11d0911d64888e4283bb11d40ee8f0f08ba18b431784350866036401087631399077650d852b034e07744b4819294370d7c1a68c690dd63caa23aca170cbe078c23a82c50592126462d4a1785ae0b943f884c110a927360ee81931b5215b223ac65f03c60b14164816518b23f0418f847488af113c22b843318d125a66d49185224e098a112c1dd044923760f091bd250a391a314c8dd12d100a6014862888cb0b9442c4029801a44fc773800d0052160c232499d98ce226a4c1cafd098e24f24bdc7ad008314a41be834b087a010238ac715130612fc4bd4997983e28e24becb3b15721c7c4f5496397a609ba4b0c4bd14ed15e65c18579171924e6250872682af051489c815692570d2c3d6429d899e161a124c2490539243605a83a0918f1274288402980520034349482589423d146f98431104a325c1a683be912b126423a485183862c8a112c225032504fe7b98b1309262252016ce5f027e127432e8383121a00b224ac6570811123e463848f092a2142487c4e31ed23d42396c72d097a1314495472d97fa2c6a1b4c72d240a243a12ac36904a923c653184c711e124be57c84c712712486497892109822c7a497c4bd098a24ba4afce9d1dd21d824a2c5c116f124d61ce82148bdf0fcc2f7464d9d160d5c73083dd13ae1932499c35707b905ae18a817d02d524961af803508ad247615481ab0d69246e2bc87ee92330a3c0d88a991c6a083a48bc3830f8924361998c3891b30e4c0018262805300a446c91c50c51049e0938abd096d23ce09384b8805f105c01747ef939a2a5223cc65908f107be0f7821488f3024474f84ed08f100a6014869f1f4a23ca3cbcab109862a92212c4251219093621084d91b921d8424e8e9d0fde1f74287407d8c7e0932014c8f3005216bc03e90b10f2e06bc5d1801d0f21231e42a849314dd1ace39486b280fb23cc01485af118e01f4489c79d003a43c2463c8f300520034130926d0a461e4441a48b581ae3c623e9cd1f0af20b42292cad70fa62ba2065cb35092622d2014c5250052032c586920307863ffc6ee8af6819700a429280cb118d24366bb891a8e5b481448e452591b21cb4479835d0a4a18a2479c02911bf003416b82e51fa11bc68a890ec8ac716c420b8e8b06ae323473044e7928a131459a434f94e6131447942d1959a31fa108c161025f038c1554029805204bc8328628825f0034097821101422362108c12f1b16074c2d8865709ce00340a580290d2233cc0b485d111b223ec51d86150ac60df41c990f104221d8c168412f825e18d42d78f1b025e424446f834f00523fac006814b21e21bc4168c2d11213284c84f48ed89f2130c53582fd15551c2e16b8860825f04bc31486d90e15238e16b82ff149e130c528470b801a0b9416b884f0986214233fcafd09862cb2097c00d118604bc006815185ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef41a04a918556112406884a5055206dc0dc81b1034e18e46348a910d5219ec2ab85ba91db0aac6088f488b1f3544689858f1ac5160647683010b01045608a8c4f020e2f3208ac109022a2e9a570c35107c92b7601488da95b732cc0818c4a95b331340818cb482232b640888103174d2b666148107176103de64480f685af22b416b8856959f0d446068df6959b169c8aa859c8aaf00742ab4aad811601fc14c4aab85ca23e616a88f88bf7327c65e85fb19692a9664f85fd19692a86629810319752a7644484c310f12a661de8772952f19642f090ee91eb23d45954a91a1aa00822bec5c316bd15e62bc857d0b062de2547c5dd04c525ee117897a8aaf0ef42ab4a83967a13144a5409983da026457d4a81884a09541b4902711910e0604886ed07020e92030c0611e39299e1a58419073e275c1bc8c6507ad29961da8e988b4b14b42d249458b7e2512531c39b042929868d185dd141f014c10a49c1a0f212d246ec62d06fa15a41a0839f00a6283a3e2c37d1b6a323c2b8465d8fee1f1432e89c111ba49322b4c2150ad20e8a46cc0530bba2362248c491117525364a684c5168129765848b40949f250c2628b3294930d1459e4a3b8f5243ac48f49bf8cee1abc1ce839b07b9219643289be944f0d2c20c83a0915f43ac7ac88ae913b226c2bb889c914312f44504a1b86fa0cec8274a0f876a10a2506ca0d16b127be5418ac116ae27bc7d38b5c941b12f459445618c72093c0c0856093a719743ea85749387384c15549c18a4e26fe80a8c1b004126f67a1914e93771a4411682f49373147c25749b38b6a0eb24cfcbdd022a04245d642b783da267c15b49af8c5a0d0215bc2b7177e15445e3499f83da04440838c2b0aaa30924becb9d0aa525ee917859e84e309c411745538916167a15bc55317ad081601a8dbd0c622afc29181c88407080c15c82b5189d080e15b8cf083db07b410141fd803a004c06e41fb8cbe31aa04ac09512f607f44be4095840a07ec04a8d090b1e33fa4becbbb178125ee5ed8bc90b1e2f7a4b4c5c124d124e60cc802491ef086c4f448f5898a24ea0c0c2a9055600d40c0447b8706197423d82a9055610ec7b045618ac20b22073c8af152e039c5a44483964e120c5a348f191ea120c4788b4891eb2cbc8138b3a91e3409c5a848ef96ce12f459b48e3893a1fb2466c65b0811231e6f987ec82571f4432d88c309a6101435583f9077e09bc00e812a91870c2495548b58cb61012203c7310e8e3f0c85a912a80fb10c403e833109710f9e3ea8f668693011c20f8265080d0cae76890db06560f9c1a442a785620a9c1d4914890eb3b045d7885b876604840104835808e3ec40eb9141031244bc3ef4801863a18023f8c9bb097a26f2249c493098612f457647a38d42195c5e9841d0f4602423c9c4c313a51dae4d784bd13651d2625f8aa0891f283425e8a0e81ff020c946407d886245a43f1402981fe0b5c17280290ed6215a014c2e505ae01f43a4848f0cca217c014887310c220d4850802d10b2171415481951f3e1cbc6cb87451f1a3d7c426476b8cca20d477390a08e930b5c172807d09021d243f884c71be6213a3a4c07d09021c9c41a46d58982131443f46d1882e413203ec07d227d13b628f88f488cb30dc142c047050a107a1a7c887098a20020eac0d5019e1f620d0c62d1755059e0eb8793228101f616b807d10b5029e513804680fb0b5c03e802902ce068405386d1106a00b40ea876f24021ac4466834f1f52021426288f6814f01f40b38465034213b405382d724021602053c5af122a1a9c20d91ad014e06a44aa846f1c820a4c1fc802125620242276c2d708ca059c03e8029106a00b40ea87690e6213b436c85808da30b5c41a802d08ca059c03e802903aa1da439888c109db301c1a18fc31d1623c2232c167142d07567e5846482cf20d477382d70da2068403e883509da00b401481d502ce41ca0eac0290ed21dbc39886b103aa43347cf46d189da1a9c7d282d700fa20d4276814d0da23b3c01680291f52130c36a87490ed63f2c83981a314c91b5631c8f151372298c527821b17f63b42368c07d1efe13b616b84ed1f520b9425e885489db20d445a807c89272b6c25f8b1c868f375c82e4259990203720d1c69f17e9056634f80ee81d713b4075407d80fa03fe16b885a80fb056407f8029106a00b403e86690ede1ac416b81a10346060c0ea90cd21d5075654889bf010a2a3a0d1c02900fa19a43b786b10986299c4dc808514c906868e2883482b303fc0148835005a01f4334876905ae124c0ac81a10b021d1c262834f097a147443a88ee83430b5c41a80ff05ca1eb425e88550986108442785b10d79060e0dc826082b301f415281f30cca08e40d8845f051e2a642548d8f19c6340c6a0818304b2075436a86d1034606841a38ff681ff0b5c2498fa881fb16bc6d7404b81fa03fc4a7807f02b2012a249c49300fa00a4334876905ae20d4773885b106a419439882e510ae3f0c1a18bef142d04c6540813090e7196446348658c56267a288c6590a2107d632281f48fb719647bb475181661d423e8c6a118c511be291846e899b10cc84143c58b7e0f120a9c639099904660a981188f2318bc8b8472b8c6e49f20fac58503e9008e1e380228de710dc3ed405599320152377c7910551124e0168834891b) (ReplayFast.packedGroup 6 0x1c9c0f882f50822014407e82a9034e06e41b585cf0c1903f6208802f06c20bd40f887270552069c00180fd06421e4485b87ac81fb03f439387ad062a09442e7802914b635246a28d6119e2155458145cf8a5a2b32128c52904a117261a087ac88230d8417a86390c0e0e9217ac02f06c21c9c0f885d900a2009c208834307320aa40ca81b900060dac2e7804b862a012c17a8d511aae358472b8bfe85eb0bd42e4404b805e1c9c18a91e10096080c0a5429984d60a62208c411073d1766017863907460e9423e84f30aca36d43d645cf92222bc22e4ca5714b614fc6d2907288230fcc2fc4361805e1eb48e281f1005e4194254843906c20e6c1a0852d0c190d860179065095210e40f883610b92007c2088335159a1832208c341074214b4208923319fa17ca2e4c36103e200bc0a48597805215068328af086c307c401783610bd214b483284a9216e0e6c23ec47d04ea150223ec5f10bb207ba23dc3ff08fa17c413a8a6286c3004c00e802f0c72419460d84a883e3471401787ad066241941fc8fd70c720aa43d9847b03e2165c3ae8db706c217c22cbc663073e183491985c911b907c600f8331075212a4328866b0bbe07c41808af308d21f04249430195e60c040a5410f94a6043a0f8c5970b9e43240f89233126911ee31c8fd7005e1eb4832847b077a18360148af088f70cc423d46078c0e182433d45f98852014c1d1458394ae160c52d45df877a17a22c0c41506960e7a2bccb3f1ffa2cea115c22b14c913e631c83e289e7098c919821488f7194c88f40b5816a0a6223bc281205911ae19b837924d5115e67c8b3c85af13e417f830114a109c62d58e9904e21672033c557142100be017806705520aac0db80dd11da2af483641258b060b5a033c067009a4714092427f8a120eb20b5c49d0bbd049613f802f02d6019c092863924b600a213fc02f08ae019c092863924b504960178125118205ae44484c51005027645d88b3013a22b2092c2a9036e069c18a802f024a05ac13f845780522aac26290e684ff06e41458067005e09fc08a86af11821e8420a85ab076e0f6213fc1b90516019c017863908ae1e843ba89bf04fd115e01788c0856f0b5442f428b8eca03ea005cd611a4233c46ab800b1a9109fe46c8509022905ae52d80290b020aac0b88bd4824b00bc15481b9032a0c54033849d030211ec09281091e662a02084c0290bd21c446b1810918a904be2bc8b84824b230452d40f7916e21ac45d88311eb622fa033c02f055206c40db8067055623b46088abd1b8609fc17b406785560aa407b81b100ce19c40db81a7005e0374608812f046a04943cf890a824b02fc426870b062a248448f89c1237a049440284c1114904967ad812481ef0aa40db81b1005e05ac60b816b01ee019c154802f05560c5433881b702fa03740fe894f182202fc22b828b022208348e7890a851719c40be87ef096a3a8414591cf22d10a2e10682070516465c15b4457837219c44a7831502fa115c55087a9124215dc396445783760bf447e416b855206dc017816b11da2af4155906d01b909fe2fc890a82d70aac097c02f108903de0338671055206dc0d8802f0ca236dc6ef80f7055630446e181b1036e18e4608824f129e0c540be8829137e0444474929d0d2503de31c8527049e0aaa033c2a9036e06c40178a9901ee0aac06e8c11017e370c17b80671215049641384bd105503de54c82a9037200bc0db817d062a09fc22b884d1436060423584c901ee014c1068125025e348c190891108ee228c1c984f2825f0e746484125862a05f40b587d3152103de01782a9036206e454c831504fe115c426846b099206dc0be860d024a04bc3f2832101fe01d407b47e5825e3d42235c46b1222248a092c60d005e0aa40d881b708ae060454c8a1b0b4e213413f8315034e05f4045807f011a08bc0f780750fa639dc190860b01ee04942a947d385563044574460d805e0aa40dc81b708ae0604426827f090212a40b5812f231211ae23584e590061304451446b91be18320b5c46b182a05aa235c4e50951115e13f82a9062a06e4017817d08ae23641068181154211ac69187d3124511ae18a8a9902fa00bc15481b904fe115c0d381b711b208340c0805309520e7430a82ab01ba1fdc05e8aed0fca375c802846b09692bb62548ae989ca05aa46cc181022109fe54c82a90362069c0178a1b04fe08bc6c38f83011640bc46c821495bb12f45454a99805e286c35486390eea242a548c3211a45286e0148922923712f43fa4845962e242a385c867097a218a349c4c509f1160e2c186928c1b1de4385445785ca296a017c2a9034e06dc01780418dd60102017c2a9005e115a17aca571236296a017ca91055206dc0d881a70c72129424c860d05561bac068802f073a083430a8a1b0636211413b82f49437122c2e4904e805f0aac15481a718d22a440d8802f094a285c46d460d85560aa40d884a51522069c226860d0d5e0e7487b8c6915322b72306c499089a112415480d1094a2a440d881a718d21834017c02f0ac518360db81b10c72286c1d0860d042a361c56e8f430b4e18242a94a9195222b961548457834e0aac634834d08ad2a46155844d089212943548499055206e40d881a70c722a4433d8c6915ca1dd418d808b011e13bc1d98ef895cb16ec50d852d15c7)) (q (ReplayFast.packedGroup 6 0x17a462a8109020e040c1ce839b197a359c6ae8d47027a2bec1e68c02817300a40268a5b062a1c442f4894f18aa13c4096823501ee04240838103073a0e5465e8d5d1a9e04dc27f83e11916359405c84610231044e0f080290096013452d8315001617a4388801f093a47146b1823501ee042408989c31979041e62a810717a10786025804d005e0aac00581e1019a198c15481b709f1078601782ab019a0aa40db81a70096049626785c680f3092403c8027067104561ca83930a29002e017800b0f5a471408a831b03c2418c04791f91dc10456017800b0223026c3d64023869616ac1da841507a9002e01787ad06fa012c88a802f004600a452d82a9238a45ec29482ab01ae09d4773828b062a0444005826301ee000c08a400b857216f48df91bd0016078400183808017296c18a85710c760b3c09282b709e2002c62782030a020ba453f4125856e0492088d1c5005e0aa401182b904ea012c88a82ab1dce0a2c0148a5b22f614a419383150a9e13c431c81f30222000c1ce857104c618b431d85bd059e0ad409b84ff09690b3e45b886b115a22fc5f98830856b2b6415a8aa0822308540f082cf01ee04440bb8509144e446a167d1a30bde297a15cc20704c646fc14c402386fa14a401782a9009618e40118003041a15c4131862d24b2298215acadb07c20dc438687090e861c642c59213154a040c61e40238552471431c80230572361c29487c50746159415a42b989e60e92011c02f238a012c011817702f2141c54785dd0742361c15ac3310b49008e025911504ea00bc15580d71dce4714154828b036e069c31c80231b0e29b40b891a2804714a418a854f025a085413184f31f0609ac1d08a65174a008a092c3151a45008e19882b5109a008c0928a9c80472f3c6a98d4d1ab6008c60042b5862a07b42c1811084eb00bc31c82a90556069c0db80cd0f5a0e1432e40fd85aa2a6a025c02f00961eb48e286910137048c21e83bd0971016e0818c6c809700bc3d680fd0096016c48c804b005e03f402d906521da004c00e801f062a08d404d82750f861d747a9867100f2194407d82a9059e359c68b8c0318aa0ad415c8331072e35541e38d5c859f2bcc23485c509250ad618a8d671a8e345c6018c55056a130c15cc2cf0476349c106820717a233dc08382b9109d0ad60a583cf05aa21ba13ac02f01fa012c02d802920ca09d41a58af084eb00bc07e804b00b600a48328af10b62105c8b6425b94d2276c38f8b04813700bc07e804b00b600a48328a5b0f860c0202dc5a70a5a2fe2025c04b069603f4025802f00b609d412d876d00520c541bd8671013509d601780fd00961db40148a5b0ce2096e1d9843d097212cc08e918b2181094608784bd256e406c2be8a6e81371db43888d4f078211641d9809b1aa907be59c88f7156d043e2bc90192039039e59b8b310f822cfa064c1b107ed016e02580fd005e14a41a5837d067e407c128404ba38a007c025832f067642e41bd802f01fa07c41bc805b20ca0c5411a83ed019200bc0739065055206540f740e7805e419418040c986fa012a05acb25165a170c594405b8026007400f859d0b4a16b4117808b09de171a025d1c5005e03f4025825b056a165c338801d003e1ca4199834320ca0cdc18a8235066a0aa4155819501f6032408780e7016a0e641068275141a27bc241805b128a35742fe8d2684eb09d43978d970e8a2bcc23482a7092509d629e8f7d0a3223bc4788b5e816b02d41d240e79ac2358c627858f1a921544073410f85ae043c426848704e90cd600e801f04b61ca402585bb005e165c31c8db50cd619ea15ac04b04b60cd40179065005203f480f8af084b700bc19b82a9238a03f419f804b20ca06e40ca801f046a0c5415a83ed03df2bcc207902708d102d612d80b503dd0ad652b87ef15e6103c0a582b50a090cfe29489af0ad50ce604081ee866f03f419f8331066e407c19c805308524714208442986620e7c1dc842888230cdc773804b0b7618e433d866b0f650fb65068ad713dd0ce61d083ed1f1e096c0f74337805e4194025860c84a30cc4832833f04c640dc2b582a90952000c10385688097004c00e801f01fa14b41de859d0b4a19dc2d6822f0116023c2e384ef0cda004c07e801d0a5a0ef42ce85ad0b4a361c00f822f011e022c017808100f2171c27789d3087a0d041a1825b2302369c18a906514c6083c10a819513b2012c54f89110922027408985fa81fb00bc3d680fd067200bc0f8837b082107c619b87ac81fb00bc07e81f104a216c41d6860912560f52128c02f0f5a00bc07e81f104a215542f486511bbe19dc1a585e907aa1eb41f9852920d5155649591d308fb1eb4222c52d085b495c532425183e203f431c86a90eea17a4128802f125603f2128c02f0f5a007c009852902e20d020f8c02f01fa0ecc3d640fd83e203f41288f530c5a194c208c4b309720ffc30d427594ae0b5c3f7810f085a1464390844484a303f477381f1005e41941288c6f06d6007c1998335055206c413a85e908fa0e6c6d98677082109d60d886391bbe19442b8867704ea024c94284b284a30aa415581a7036e033412885c90c5a19bc33b91c506c30d842b885e9082349ac047897a86c3361c13a80030b4617bc1d042518faa094217ac081010617c2128c48b0bd103f68e2802f06c2) (ReplayFast.packedGroup 6 0x6544f684990c96071446942e786860aea123c0b5051218e412382ab02d60b9a123c2890cb602d48328639048e0aa40d383c687c314641e643c788620fc41e3907519290f1e1f88f271bae1f82123c289078e06dc05a86391926091a1e6c5390e6a1dbc12a8668878f0a2405a8639055a036406882478cb6122c085c631193a076c37540b585120aa405a865f03c61ffc162816514e102d605a82a9034e042c35a809b24c905ae32d903f1e7e0c2436586c682170a2400680b505560aa40b581a701a6091c08583c71f7a3f2c5bc43c78ed21dbc3b387470d62365c1ca83c716e62b142708b74878f0e645bd82a782e20a9a1ccd1310b86429c4e4439596f22e0c56489f71f362dfa1b4c9d50cfd042e05a816b05120aa40d382ab01a6033400684f90c561ad42e3842d099219fc0858d991f79042e33f810b0f2d091e0ca800d048e0c6c1a7c63f0c7a318218dc6690ed21cc417288ae848f069c0ca82ab01a6033431c82470c760f8a123c2ab01a6033400686390cd21da43b387310e4614e429f8f590a2e18841a191830d6a171c0b883bd09920d041b68463169a4a5c55d416b8512196c05a82a9034e0aac06980cd0c7205ac18b8255048d0c5e8c190751d81095631f864105ca2242123c65b032a003433487690e8e079c17288ab176a21a44168f9b1151079e33487690e621e9c29c416b89f20aa205ac289016a078c63c410f8c722c5c1db82ad034e09c4317862b1e223c0c75f831b234d02d612380b505520aac83e8195034e02fc05e82f714ea0bec7888a80816b091c05a863f0c7a139a05ac289048e003433487671b2e079c05a866102d502d61238289001a19a405a831709ce09543b38d970ede1ac408784c5079a0e6218bc289001a19a43fd87690e620e5212ac2e5069d02d6144800d0cd21fec3b48731016a0da458b83b7055a06540d385390a2e09c205ac2470512003433487690e623d640ca82ad162e02d412a4247851218e432d831703c61ffc01685db058a05942938575187e091a18bc289062e3cfc094907c862f0c5c27182ab04be41f218bc3170c8218fc49384c5161d0c5e144800d0cd21da43b787310e820f1c19890cd147503b607683171db10f1e1e387a9034210921e3c65b0c720f1c45a8599034216f4613836903a20f3e28c855a878f1cb44858f59162e43821e0c3ff24d50e5e154863917c90e568668f58816b192c33487671b2e1dbc3588395072e131405a90a713c50e5e49e83cd12010e5632586690ece365c3b786b10ed20f042628395072e44c417f810b021e0f1c1b443978e62139c46489eb0576043c6c983430806372a1cac39515720e5c55943c18c9619a43b38d970ede1ac43b4839907820f36270913105fe042c1b4893f078f09d46ff43c18e8e1cc427388c911ae0aec6c98f9b0686100c6e5894887330e544838903072f170c85341e792421cb447e913103ce39b2087c10f214e27144f2913113d50e5646784c513890e4e2ff83898806101a198d2ab0fa2134c45a830f1d9a1aaa18dd1290ccd0a26005802906360aa40d38289036e0cc218dc00b051200a418d838589a644bc3d6801f0026171a18dc00b05120cfc144800b005206843d8428980520c6c544828908fa0542196c6570bb6149c2b685270bb6195c6c3832d0b3e3a44809428995120a22177c2ef02e636421c0c35700c90dc600586570a4e0fc21a2c49925290cfe2508be682f7195c2ed817a8343134c2cc86bf0bee068219cc4bd15810cde56184bd15690cd62618aae8663134c83685c6865f16ac735432781460e7a18dc111142d04c60db81a702620d343ca40019dae048c00086308603036463485ab159d0ba62648ef882e7086408b8f8082df05bc0b98930820f1a9c21084a1020d0b5e24583f0859f16c420b8932857313045454231811608c490342b79d860edc93542b59b8e429a145c0a7068602da13ac4c90b7a03a2011c0230ee9098e1bd8d2484b721ec261888a849338d429a423580e60d2c00242258a560892101c135082a16ea0f0c51b1c19008e01186a882f7149c7b88d870ad905b61ad908082ab2b9c2618b14827b0d34634412d8c722faa08cd0c913ae0e241fe801f06762b342a54113955a2e62084c25f21323252083d2c102f61452081c49d1cb1040606c87ca81931ecc0104079a2f205b43f1406580ca115202cc3f51731013e29392471796168a025ca9305aa22b2019cac7043627d2017d18b0065002e31c802f0096002c92d804f055219cc5b4404f809618e40058f150556002c15481b70362013c03c80c90096013433181b9005e419431c925b0052296c210828b034e06540668101041a18542de87ad1b6a297488b87b3087a05d4259851709921a243be87310dea040c02c81550a7a0d14873410384b62aa2080c42101f60e846da89ed074903ee7548dbf218d013e155800b009610848d8802f055206dc0d3804f026e03dc26884ff185903de0b884b4809f10848d881b7034e401c0b884d109aa23ec048804f141d03260258ca1001700bc00591c5055207840d3926481730dec24e858080b7016c66e400b805e1eb400f81e101724ae411a80290096013452d8315001617a43888c19003a044c07b80fb0202315205cc02f03c200a4025804d14b6419400f83150016044c4a780b903d2032454e80290e22))) (q (q (ReplayFast.packedGroup 6 0x344609834d07c90616084818509022b920c2c185000e0a240849065016a2094325800d0cd21d9c6cb87690e8e1cc483288d111a611d40f38fc3032a0d0c156877307520ac44238643154e3a0457541e791a643ac23a4185821241941a282890c72001c08d81db0cb6042483283c70551042631c8289000e0aa40ca81a7036e0614103810903ce120405a82d10f5a19841bd8db51f650b460f38481001a347c1688f5923061e6c3978af309260cec81a8d9709923d1a0f3c00d0cc2079c191d18320ea3ada0f3c52515e618f40f34207830a0aa40db81a7032a001c144800d016a081c35382a708421994240860300aa123444988991102143417f85c50436132487142a78c9619a43b487670e8e365c12d8bb50cfe0da426182a7164d096e33487690e6243ac7ac8aff09862cba103c64b0cca0c8429290eb0925042600382ab20fa07f405f8108830b0aa40d38007051218e418b82890cb60aa40db81a7000e02d43328639030a0aac066811b053a07ce07d800303e310241d04185800e0a24154865b036e18e41fb411b8cb632c46eb8c26804f460c83a86f2800f0aa40d380070556009c8328300804f001c01382a9036e0aac0888119a0fa025e60880bf1e21009e00380b5004e019e8328562804f001c155847d162d001e15481b7034e046c05a85a70512081c01380070dd6019c1558c6924fe03441924067800e419415481a7036e1bac15580d100cd001e14482a9040e009c00382ab016a169c0068665012e37ec25483211a8204440be832319ad025e0d385a70c72083404b82411cbe1f7c296859d1e36173430587cc812f08342d3809707460e9c71589d7067648cc2ce4097911e12a2013c1b7034e18e43308329059214b461a4007816a0aa40d381b706d6081c08d8289001a19941558185034e169c2c685f503e637ec0f881190642009c04b8bcb1b9e40bc00382c2830b08342d38119074606147154119895249bc3538119047d081e15481b7034e046c05a85a70512081c375825b055649fc14a80d10a5a3934192c5a7045e171c1de88f30b9a13ba12dc2a9040e02d46c381b7034e0aac068825a840f0aa400182070512077c0db81a7016a169c00686650c720c9415583910652122c05e82f705f20c1c2cd8610872337ec254832101fe350418e83231ac2335c89c82bc864b18e415481b70512069c08d8425065214b43178d87040e077c05a87ad0556198483e8181064a3c848d0831908fe0e442f58614884b02d415481a7036e0dac00182070cca07c41554409a4de0e8a0f8c5a71bf612a471583a30b9e07c40fe423b857a0bda10ec17115c506164eb85ce812f340c6078d1b1a82025c0c2823b04390dae72f836b0fbe173a1f6c2070c25082e36e820b1ced0e2e0ef82b485d3122c2168020856b38748d084b484b700841de875a845f122c5fc8020823702d42d38c1d0511032e005869f0d5902d615481a701960aac09e80cb055206dc0d386eb016a1204227410181a2036431c80211b6a0402065c289019600b40f1865f0c72149c8ae82a921fe1d8a065c0b509020a2431c822f05d20ad433080cb05520aac6e18ad518ee0f940db825902360c146da8ea907da1a42065c289016a0ba415a822f08120aa40ca825b0196109416840cb851202d411782e9056a1024154819504b6032c212838a81970a2400680b5045e0ba420482a9032a032c15a825b0cc2104468f842581721eb2208d02723da1412065c0cb1eb20b9439888b9106622f43ab8084881308bc1748289016a0ad431c82a9032a069c12d83ffa1aa14c48c1425b89021fb412d42b5a19a0ad21fbc25905550fc60d382a887db1bb41cf43998cb60c3c718436d8a6205d215ac66511322204301813f08ee0152117c639051202d415a82a90556069c0db822f032a05c40888c1106da3c4412d436d8cca07f4608837723260bec44c8881027e409c02a422f8cb60c2479f82c5058e02f45d491e71d5208ba15ac2a9036e0a2400680b505d20ad4330836d05560e3e06684f886db18e4144800d016a0ba415a82a9034e06dc194862f032a1204087825b099e1c5a12dc38b0d9a347c1688281205a0b9412d434f83be084a192c00f017e03cc38b8f211c1e468215ac66511321234301813f00aa44c42e182b48637122c19442e98cca0a2405a82a9034e06dc32d848108120c8427184370e2d08be2408c8e838b122c01087b30b3a168c2f1822e816b0a2405a81c50cbe078c01682478a4e32720e2c1c5055602d415481a718d203440ca824705124194006831b072a0bec1a786690ed21dbc3b387470d62365c192836d071e1de41d982e8872b0aa40d38231118a077c39f438f8e9e27547af84c7126d0db65bc8b8313ee02145bf43258cd21dc437f87690dc21cc487588af1eb22e1c4fc8325127d0c6e05a82ab0552069c63481b70dd603440ca824705124194006848b060213e42e383bd1c9a18ec26486690ece365c18d89830e9e408c497431b8cd21d9c39187690e6213241e6853f1eb218841a1834106da118c42341c58552069c0ca8289016a4194123800d0c7207141e3863b0cd21da43b787670e8e1ac46cb831b072a2ed41cc8c46838b02d421882a9036e069c123828920ca00342ab8c69038a0edc7888f0304e23afc31582c9058e077c8d041c5871e0d0c79a84310aae) (ReplayFast.packedGroup 6 0xb1c0af8dd30285016e70e8e25028500ce03d80a3001600b483280070066238c5784033805a41940038af1000e01ec051800b238a00b4773906505560aa40d380cd01ce00cc37886a70842394c28692c11ba6016c001820d05861ddc30a405b87f639da019ca9d22f617a4388815500b603dc68e8d7100660a1c6c440f78c062d4c02a848705022adc56f8b3916820f14898405b832a1c442f48a9d04820ccc3ef9259097212cc12b813709921e34001805b05862bec09782fb0986452c4fd8b331672042422b40e7805a18e403d80a300164714773906505560aa40d380cd01a6039c378842101ee042c001820d02e2264c30a82770569042e0f88cf513ae03ec31692590e4a12ca07bc6f104820ccc3ef839b24b212cc67a872481cf028c016800b0556001c83282a9032a01ec7738a5d225a18e48e281a7153a033406985e90e2216ec33d81350a1213f407b817102be047425983a913ae1f7c1d0800300b61cfc57d82fb09861a0c4fd80e716662ce4084c2810789028e8e287af0146001c2a0802c814701ec01686391cd6028c32d8ee705564194154829d0b76034c06681a7049a196c0f9811a814718e40168e6b00f60aa40dc85bb0556108404cc109238101ee016863900f6026400582ab0552034c06681a7063502663d780a3000e2bc403d802d0216002c15582a90cc2034c1c7407b805a001c31c80a300f6026400591c51dce0aac15480d3019a069c24587ad022a3d54578411595e21954399829d0f6603ec33b83610b39026603d80a3000e1ebc578407b814600b4003863924b6042c00591c51dce0aac15480d3019a069c3d6848b222605c492c85c7077a095c26884b924d604ec09b867700f6087408a84c9025213ec04c8a9c80f73abc264807b025314543c68403117e22cc456825d117501ee23d807b1b0e29b2085c3850059028e832802d805a0aa415591c5036e042c6e18c1104c6002c05186610c720aa40d381b9021631dc3f08c12821700b4131800b055206dc31c80a30cc20aac1f180d10252464c48540a38146242c0038259014700b415491c50216370c094876304c6002c52c82ab072a0a2405182a9238a098c00581b9034e0aac2dd8df70d52082e32a84a50201042e131800b005a0aa40db81a702e218e4158810b0caa1ef41f1852d02520ddc18389c08217042c10542b18216001c12cc04d0f41042e15481b7034e0aac003825902150a9e7ef8ec085130aa40db81a70081098e3d7826284b318e406886eb091618c43de864f0015012600586551bd612940c0907d05560b2416380bf0715009e31c925f004d00b6016800b009237b41314049805a002c31c80490556098c773865505120964007907c851300b4005900904c7001c3d0800702170aac06c8262809300b400586390092042c15582891eaa013432a829d0552060416482c703be000c7008319011a431c82f42898416042e003802d001618e415580d901a2122c085865504c70aa40d3816f8082236a03dc215155a385439f402d80f61964016869f09c61a641088f50805b1ebc016816e816b14bc634402d80f61a846e684d9005a02d44af87db201a41f2016c07b1b9a1364016849d055641f40c080bf242900b603d8e9d0ec209dc26c86a11ed601fc0b28263005a10ec1f2428796062bec2bb8a48806700cc5be420b800e1e820f3c3f90d29038e07187b30ee505be00388da80f71ebc003807b11b503fe32d82c7243e1a6203dc0070f4201ec065c0ff00a6041a03dd1c500f63b9c31c85bb1cd501ee3d782ab03ce01ec34f85cb0b4e0aa406583ed03022e4a03dd1c5000e2a0c15481b7255e30440c089ad02fa0c842548a9d02de01ec3c68281041a32a2103c54702e9079e00382ab01a2036416b864f067e236a030c8bb106221e445688030502018205ac6a1016905b621d83468213134c350813702da042207fc107094203fa0e9c9430aee24ea0e7c3431e1d05b631689ac82af137c189413d9b52073c34b41099ce2056c34c40b592be3a7426c808d1ce501ee4ed84c313d101ae0358073008e107c143822700f6021c1da834b23a501ee0ab8146800f4714003406789d24592016c6a11d3a127454b8478800f3b9c05a8007005a169c0e9800b005f197c0f1807a800f00bc144866100ce0aac15480071b8602f40db81a7004202d409e8ad5046230bc0518108827b198456a83050552069c1188c2f0c7243f434886a70826144c26b88fb137900be003828900ce0aa40d382310556370c05e81b7004202d46178639027a16c436c91cb076605c401784b2827b0a2405a8067185e001c15481a704620aac6e180bd036e00840b6839501470c140d386f1027a028c15e83b906f23be41d086fd235d05b6003828900ce0aa40d382310556370c05e81b7032a02d4617800d0cca042487e8691072a1a9c1828413136e0a9a084c067000e01d615482ab1b8606dc6084067816a0424033828900ea198405a81090c7205b415580cd07ca06162d8841706963f7c1ea416d80ea042400382890c720aac92f83fe80eb02d40848067016a042433280750db20c8203ac0b5021216c44478109016a105c2d88007051200343328639095205b412a81850de201d415580cd07ca0d2c4a0839e830b105c2d8869f212e082c08d407580ea247c3d4924321ed042608481850556)) (q (ReplayFast.packedGroup 6 0x44fc000c01514ee002c3d780150016195c00486390556001c3f380d3221e3c14091800102ea0c2c0d382250d2244444b14007800e005400586570556009449180150cae009492f81fd00121a8420284d3083a0c3483687a30dda00843b18053238200dc0588566804b005491b84008013009400481dd002900960058015121e002600a80091bbe194434e800b03c61ffc1558013817645d2004c015001231740054009801200540f187ff0cae009a004c0150cae18e400487ad003e004c29481748013001c004892320ca47140038ee70012012c00a8033004a146c0168f271e62011403e821119e500b631c8431002a195c01986e301a20364016404582fa3b9c0038f351e4e3cc403c839b06860434156819500c100ce1b88014804f009c1624009802a3174004402782ca07ea011c25708d9002600a863900161a84050802300124a240bd8026805b00543ea86570c7202ac31881a70efd008e00a800b005a008c35085db19d20eac022822302ad00b600a800b065a008e3508bd30cae008a013c657092a080c4e6402581fa22da011c4d304de28648384015802a008c3298de7002a127c011c0150c72009415482ab238a008c32a805b004e1eb40668db51d521ecc0194027802a0094011805b0caa0aa40db81a7238a0aac0168639004e01d46e18231017a01240b883b30fc201ac259407580ea0aac15481b7023200b203ac02300ea0aaa012c015005a009401182ab0552034c0d391130f5a1ebc3998677014501d600a8655238a00b431c80d101b245d40ed87331bce113406440499dce18e40d381b706d9009600a80250091009e0268014804b1ebc00a4023802a1ebc00540158c72009401391c50552069c0db8023065201d400a848b24c901d601382a9036e069c31c802306520aac773802d00ea14c474581fc80eb0aa40db81a700460aac3fb91c5005a0c046088f1080cb10341ec4023804a009c15591c5005a18e401186d90b62019474987ad0d221db41da85cd0c120f6409d80690475008e01280270552069c8e2802d0c7201943d6816b00464992032c02d004a009c15481a70556471403281b702e2370c05e83e5076612cc118805b03fa2b84020806b8c4e462c5a54065a38a0aa40db81a7055600b4180809701b9016e15481b7238a196c1848f3f01820e5a013d1c5005a009c02d800b004a40cc31c85ab065e1b2c3ba80650ec61c0c8224065855a49440668087137608b43468552804f3b9c02d800b00ca009c32c863902da01ac153876280d718e4156878903fa01ea032c10900b74714012806500b6005a032d1c500ca016c03a802480cb001c07380f680b700940138639005a002c197805b0952443c03281b705560334381848b0456299a032c00b0c720ab492880cd0916000202dc1311db5009e0038639005a002c19789230c7200b4012877506ae016c362802680b70ab42668455086a1d8a013c6390eea03641db8e4a804b00b431c802700b601ac00582a90cc2069c01281850d69009607d806b00160aa40ca80651dce016c33091c5000e009405c84bd16da2d6c5b8841116c502e601382a9034e016c01680b90d6903ee01391c508fa00b2035c2a9005a009c02d81a7036e21d202dc02d004e001c03591c505563b9c15480d3019a06540d382e900b616c436c87ad014705c41d984b90966437409d918b07b1016e388805b172a2b444fe8b81172244b404cc2ff17e5016e38880a300b6026407d8b8f171244b417f87b681f7371439787391b2e1b948988d8d13fd026638880a300b62b4c17f89fb204e086c5c4405b9596272c02d85770eb2429a035c639004e026415580cd0cb6034c15481a701f601ac773811b00060e6401681a300ca175c25487e10745028e5638b7713ea028c5be410b89520e8a051c28112f10266003802d004e019415590e7013212f454582d51145026620a8098804b2adc0128b3280d7009c0168639065e11f40d8806a80cb4194013c065004e00b400386391e2a248a032d1c50146009e0138007021e4714032810b055206e40db8a4f11ea253406e811104be27a459e915f09920a042bb868682230374957825f192a13241d48a4f098a1ed44a3410b805a0aa40d390d50529019608791c5000e0ab40ca81b902160192087c02d021e2c5c01691c501a203641f882e8821f009c00591c5005a043c085c3810059009e01681a3004d03fe3d983da8147158c0164027a38a009a032c065149e0094262893b129623540e98cb7128d00964f48b2b167a2ce414085770049019648284c5156d016e5658ac71b8a2b42013c02d00b6019405180ff24c2009c15540ff8212019602d865b005a18e415481a7037206dc032810f21aa0db2032c02d055206dc0d3805b0cb618e41ab806501a203fc064c0c91c9503fe154805b0cb600b41ab806501a245d40018639036e069c07d839901fe0c44513802082133a2c016405b800e016c07bc4e511f20b5415c405b805a1a8420a84d30342016a073d28f0059028e0c1802c80f710dc298905c80b747041e18fff0bda13aa019c6551eaa444c8ba8691000614b4399867724d6161c2ce402d80664714154802d034e499401681110067028c00580330caa379c31c802d0146002c8e28ee70556419415480d3019a069c019849f0caa45d40ef8003053a03ec1d08f3900b6) (ReplayFast.packedGroup 6 0xd947888f030242122c0ec868f0125012e2d5804b1b563c4a025c1230095079e8e983b51239077689785c683ab17047a7896907121df20e9c5ab056d07161be846a837f21dc0f341b9817a466a0b4d1bd06de40ac8a0416182d205842444127876e07645a78123024e19f20dbc5ab076e07640db85dd24d506de1db811d096d06c600f9050834f12046f941a389021de20c7c4c90f6906366ff82750ef103966f984a101c9059617781d90df616f40b24185a08e09d46f041838b7a101a0bdc07106b63ee2072c3b70b5610c474583571df23c440b180e482db16b476f8229181505ae7ac929b0e5d01de1728076816b10bc7e3852d016905963c2904682b30b94171880e80f31f4432d80790d2a3f8c26e855c82af169c7cc415585ca063205ac0b51f41054e2938f66828f408c22d8558826f125c463411f8b52047a09ac52d14c904c621982c080bb0174031412f86c625fa094c19d0795047e04792be822b312486b40ada12226940f19011042602b414c4111822203dc08a80b90a91046e16f9060822b0d74088c2a90219043e2618104821b1994085c1050213130c50e4101886222d495584d301fe12cc18783f90e1d03fe45a92ab23820c3c76240fd89a61e1a029cad5240e0be4182813700a503ee26d86ed0a1e3ed41bf870e81ef0aa413640e785be0f4a071c1050cca035e26288e68183190431f8a30817318bc0ea845481470b8c38a4075945a28a450f90ab14410126172881b100e206440e8f9b101900ae3328007000245aa003c049000e00ac31c80a3152a01d2051c02b000e012432d82ab019a034c05081e522e901de171881680eb0aac3f3808703ca423a015c2a9000e012432d863900560aac06680750356021c3f087b323a501d615482ab0092034c0668075000e196c0008e5b01ee10dc8ba402b8056056431c82ab0092035c003865b00ea0a741548001005602a412182c5062203348ba82c901a603dc2338473064d00ae00380490552000403a82ab0c72196c03b81ab0056021c21e83171bf2019c12b40778c7201d402482ab01ae001c32d829d01a6028c03a802b0552001c32d86391cd616ec0de81ab040d01d6154800700920aac06681af037e196c00086390f720814658924504ae0302015c2a9000e012432d80010c7201d41848f3f221e3cdc179822d023e3e5c36786cb0fc21ee41658799010e378c015814702fe02cc3eb4075800e012415480770cb6000431c82ab019a034c03a85ab0eea02e40d58073123a1f8407f40b98cb6396c004868d058901d602482ab01a6035c0668007055201dc05c865b0c720a7403a80a38552001c32d8001125203dc21b82a9000e196c25480a280ef02e432d80010c7242c40df81af0b52148403b8c850c62033406182cb018a0c4481d40b98cb6000431c8e6b0b5a16a492980b901a6396c07b82c922ea119c28840b98fa21a8426988b50bc61c12055c953097a254204fc3df013d02860b8815280ef16a40e240498142001c024807701560aa40de82ab0cb602e406e856109c6403205cc1e50c7202e2055c007009201dc05082ab0156000463940b9952a31a2055c65b0c72147c276824f03860aa2050c077000e31e402480770552038c0d58639152a0a5203bc049000e196c00080e700ee0aa40c38e030156028415581fd10d902ae3dc80f3058d01de00080e71f2e0124003865b1c9a10bc0c780b903d6456404082670d2e19dc07d80ab1d1601da055c007009239340c780010156396c06c8f188157001c0248e4d0a4631a405540fb800e196c0248e4d031e0ab424c8100816b02d472640e785560124003865b0c72038c1548035035606fc16282c9061e03cc0c08e4d091614c47548db5085e126438b83a3073e02bc07540e385560124003865b000218e415482c901e6060421782048157114c024c0070cb61b2402440a58ea6480a024c2ab000e196c31c8049014a0aa401a80dd049e15840c080bf0a4e147c8d387ff01ee0c441878003015616e473584a908320e92055c1fd23e204ac08540a5800e0aac024925f0cb6000405281eb22b2022c12b82c6814b0aac00080070cb618e405280bf017637e2052ccb1000d012631c80070556029438e80490155029615580d1000e196c000863901ce029407140e785560344003865b000218e422480e3855232c46fc82430116095a055c639000e0aac055871d0cb6038c3178c6903ca309a071c0ab055603640688639173502ae00380ab055603640688639014a37c407140a581b2001c32d843308960292055c2ab01b2034431c844901ce35fc05540e7800e0aac22480e70cb6036415480f7800218e473f40e38cb6038c32d856e81cf001c31c865b055611243188001095d032610d8d0e814738ac01580a2818318bc0008639184e09cc0f540b9800218e48d1914c814b38ac051c0010c72385c04180af21a5028600088a680eb18e40d581bd0b5a01d433d4097a092029203dc121247101e62f185e1012101d62e3868b045d01ae25f89d080c300ac0fb405b9b6a474a029c6ed0a29012e1db8f11096e18bc34581d8806700cc4094049855206ac14a4015835e0052022c2e321f500de4c084c7119500ce2428810805b1d4c2118e16804f26342618980804b266426088ca802b1f64359400b931a13144654009a4a625f2003c00112e2)))) (q (q (q (ReplayFast.packedGroup 6 0x12f440a40558112015433288e7098e131450e8e8b02090156332808911ce024c4048533098e131450e81050c6e10c408b81a700a9045e84d865b0fa2230c0d088b5135a376475f85d1250e1ffa02ac2df05ca20f4320800d0cca022447384c5020a10c42638a1d0076208c04980e5039e0152009c0130ffd028e32f8527045609c2044c09300760b7c1728823014604140448665098628747998f7f1d6e464c27b81330752045c28d821b0b2a1d3443986fb05e22932044c10500760b7c1728823001a1994073883d0c82130c3348a1d0ed21dbc3588089149a196c3e888b501fa16f485392bc81130b9416f803b001a022441b80171e0a0bec0c6408985be0bfc6ff818d09ee13842e292bd011231c2051c09301463e840678125826e1b6c583801f0249028e31b803b05be024c3328809001a04fc240821d06860d7c114801b03b610c446683e724b22934638873f0a320aec17d872f0e62365c0518df523ea4af209fc2df05ca20f4320800d0cd21da439886370076208c0498665101210c410e8343057601540a98c708127046c10780930236199405340938126046c332825a8127046c049820e8233196c36440938cca046c08c82df05ca00ec4118225001a20f432086690ed212fc50e874708823124049813309ee0154875821b033e0caa08cc225023600343328a4d048a1d9c6cb82df05ca20f47408e2f1e0e20da086ca41097a28b205fc5ab076e372c205926b0c5e3c4478181632315028e2e18757028e429c4d840898b62106c353855f12aa060c39b40558cd21da43988ff701121cda01dc0a30076043409f8055055206ac1558035000218e4330823520fa06040fe87ff25120ca42b0886509fa46ea02ac03b005604fc08680a3055206ac15580350c72105412780bf1e2a015205fd07d017e06041548195006a18e4006865f0ffe000c7b385610a2e0e841d28343090241dc29d4055807600040aa802b0c7a04341548195001a01548758119098a01c208cc03b027e043415482ab006a046209fc03b0002056401d810d00020b9417184c3102101563328055027e40b42e1831d02d50436051803b01f70aa406ec1ab055600d402040a38076000406e85b902b2028c832810c81bb00ec15481ab0556199406e9065019a028c0f8803504b1028e01d80010145037606e803b005618f415481950002003407d816702da068c0fe416d82fa199419084a921d624b466b41678cca001c15481ab0556000431c82950e3a1adc35484170c990436263815481bb00ec15481ab055600d433280dd20ca033435a810d075a07c409ac1670c121db2086c03b001a18e415482ab006a122c4b281ab032a0004050816c81bb00ec15481ab055600d4000863901f6043406e80bf02a607f40f5410d835604d414a40fb807603de000815501c7131c0ac40c1844e077201dc665101200ec06080e308be12742f340e398e2030401d86651012003422f849d257a038c08280f70b7210542888a4d098a239c03981b91e8213da07bcc71021a038e06086651012117c95e803b093a19840068dcd180e10bc7458a4d06860aec208872f032a365c0ef80f72046132407d40c18236083c08d86650076029e74584bf143900ee33288090182197c11581e3014e00ec08280e30986287420a800500e6059c3ff815f01760512071c0e30077199440480c10cbe08ac05384a1041200ec11440c1814e1994404800d08be064c08280c101ad064e6388209014e12843328809001a00ec114801b03b6069411591a5196213dc52685c50325082605386651012239c1088208814f085c08d86651012029c12d90ff0cbe08ac0f1803b00421ffc06789dc814f029c10bc11b041f12f408240a7844a199440480a7051e31c400682251f961dbc3a087690e62146412a8665101214dc1e68343032a083c10b81d103b601443e5855b073a1eea053c11b18e200347e5876f0d621da439885190cca202495e8dc50a6e06541a1822d014e096e26088e683bf077c30b4235846a1ad2038c2e313110016038835b0009096620b816683fb198415481ab055607f40c0886d1c060b22127c0cd02cd07ae3328321001a00ac254907d030205f4127877905f60b0c0f582671a45093e264825e82db1994190802b1f7a1d9c6cb87690e6218f40ac84c304b60f347ac816d161e2c6c7408ab283470aa40d581bd05561fdc1c1800d20fa07f40c0900d10da396426482fb034509362e08392848b0b7c51a408d811602342f94135826a0d441da824507b5030633280c1020a4af463880e7098619a428c83cd143a1da43b781950e621ac41454241947a12f451441478e7a1df40a3423b8daa246c3fc4231a1360242116c0010cca287425f811a832718b4315844f03260d0c10c9058807701b40d9805106be035401d422b8036076c8ba42298f161f2a112c2df145d0876787845d0c5a18bc21a843301aa2edc64e4211894200041ab8df11e9a4a4c002420780de2e5a0dcc00103ae45041d881b902ee081a0dcc073186e06e40a1420d80de3c22103c70f0d36088c7d8420581361112101c5ab076e134426a83d900d2024493b862f03f7122c0908f1083e70f042ce41f1800e2fb2093c0730b560a1420f8047186e050c1118227204202f414d83d90c320f72025c04b1e2618bc09340938c6e16ac2188be3076e) (ReplayFast.packedGroup 6 0x3c32d87d10152483447d8091084e055c3e8865b0d4e03f436e812a801f00ac000800f000a008c00c801708be067c21086a70986131450e88e70b6225541068e410a9602341fc84d123be019409c9006802f00ac00c80010046067c00285a70d4e000426184c5143a239c20d83b707b201a411f8e411841003e0028019001e1f445e981cb0ba225b2007c005003200bc0f1865f058a003c2e985d5002e0af43ff8427052645d40af81a90cea20a48ae40179c023a7c85982b4801f197c4aa87be800b008c00c800f00a2001432d822b02321f44350802b0002067c46688b5255603fc198830f02f21b9c3ee84c30bae06fc4ef8a1c800b00ac00092bb0086067c01c80010986131450e88e70246005c78282f91baa00141828307067a08c201cc02b0002019c0d185bf149a04cc02981d1007218b45268067033e130c2628a1d00fa239a029c1f90e821e0489840518046006402886a10fa201e404086ed0d4201e40418081005600040cf84d30fe6035a028c02b0002008c0cf80190002130c2628a1d11ce16ac20a820d04063c0c07181dc801f008c00c800f00a21f445e981cb18661bb404890d901624702028c02b0002068c0f1865f2576029c52686470b820b1401c82fb060a0c1c3ff87b702be086474740398056000409980a7149a191c0d1822b033e0b1417d8e270f6e086c0a984c3098a28744738fb11c2a47cc0b0400f8072149c32f822b03c6000429982910ffe309c8ba8305060e057c33c800f1e16073402c403980560004011819f0032000426184c5143a239c1db84150372028a011c019000200ac29986370046198424b8fa1180e01440d180390d4e02bc04c81331c9a19cc6da85310322014c585409980023734526802b00ce17143228098815f1b6c7d081e30176245a028c019019e00e600c8023180e0d0c0008dcd149a00ac95d803900ce010c32285c3016e1cbc6cb873b09620f3c17d86c08073069c011c039023200e40158001003229340118051019e00040d1806700024ad426487b507523e740654051803200e401180df0056000495d8067015e0062011c65f03c60a443ff8c9d060e008a01cc0190a6600e432d822b01aa014407287d10cb618dc21880fd022e04aa072c1010661014600084310d7e014450e40d583c610c44d6815f0ffd00e60158001014e0064526803900ce035406f80010346171432381330133026422f815281bf00ac00081a3149a00ac00080432576019c00c843101be400450e40df8862006400084c707920144473877d0036076c92c84b105f61cfa06ac001005602bc95d80cf8c6e496a057c001149a10c40728a1d098e0144473801b03b64964787873f06860bec7f980b680a3131c47384a108a208a201cc03903c6197c21882c5056a09a42ea87a48073000401c8051143a0004526802b03464aec2e0865f0456078c0538647026610c416282fb1c4e0ad43db82690436054c7d880de80a3197c1158001098e239c25081a1045100e60f1865f048d00660158001032600ac000801900ce014401c40a794660b7444b407d8b8a191409982ff1f1a05ac3db877d032a086410d82eb0dea107c71989b480a300ac0009109097e287431b90e5000200ac88484bf143a3cc421884c111ce293473082cf01ca0ea409d81a3031e12d201cc039005600040539108807300ac00080510071019e45982dd148d014688484c111ce10c408a4039803200ac00091090a6612fc2608a1d11ce0d5c79884311be6035406780390cb6019c11580210766474c25c87cf1fb60f5c1ce834f083100e688484bf143a10c402192bb0c6e1aa452680e51b4244b40d18b8b0071010e95d816d0aee0b74459403982660bfc7a786d30f6e059c3be8ed305d626d437a8e328033197c0f1807d007200648f0804305221ffc1828307057a03cc0ff8b9911f64364057867522cd010e02181e318463f043e392350baa03d418c403980fa078c0758c9b05221ffc18280f318463f041c189170a4e17bc02883a10072084a075c07d03c6308c7e083830c4a18bc293923504ee0c7c8068bbd07ce0c640288c510bca085401c890c8087078c00c80431b16174405488fb01d6185405790d8834f078c6118fc1112a149c18f92348347412c39b407d8056000403e819282a720c416e89b480fb18dc87f865f04560684375802102a602ec044845502be0d5c03e41a183c6197c0079174833f42b444441939d360b740c6ca3f097a28aa05dc0bb0111060e39787311b2e1d5c0aa417d8c8e07520b6ca4b0aee291a0b3c755214d058e5898a29163e279c59f8ab5166e3a04150821b0efa1bd465c41558b862004258406b80d61e4c4f041479e0607645908f110c4e058c588413f833a4342092ce671075038e316822a8113078c3ff4087868602fa02ad18f133500ee4f984bd13d500ae02a8001010e022401d85330056229c7d080d1024900ae00082e505c605540158093898a2042015c00100760554299802b09020aa492989251cb645d43168df101c500ae01d800105ca0b8c015800d0a663ef43b48731055206543958f590cbe2062043c055000218e401d853320ca0aa415581951252494c01a80871cb6062c17282e31022460c00691751026197c24283e11031022602a80010112055417282e309822052044c0550002419417282e31022)) (q (ReplayFast.packedGroup 6 0x14cc001800b85520aac06680d300ea06ac0504003804e0024012803f000a00ac01b804100160354015803f012a021c32f8181058e0bec15582a90026000c002802d000e18e478a85b90196161407288bf02fa225a020c087006e0aa40de80090556004c0f28041004900de04380050a66229c0048087000a14cc15582a90026036472d40278012197c04386390a4e309c0f280270556033406980a0804f002404386390cbe149c61381e5004a31f431c85270c621bac21a80d9025a1172004c025010e18e42998027006e0aa415580d30012014c0d5832280a7021c31c80050a6607240c59182805b130c06f4009810e00dc15481950556034c0668025000a009c330803f000e18e4015853324b615bc24580cb0afe10e43fb8069123a061c14b8009059207dc33b8471005900de0028087004e14cc01b81fd114d00de0128037026e009a01bc0270cc2009404380050a6600dc45386391f42034421786db0add00de05a81fc804f009401f8087000e18e4002802b0a6600dc83282a9032a014c030857f019e3c54013406180c23c5401380df09860256170888880a714cc0028087006e419402d862b0552065415580d3004a00fc00386390056496c065857f00d2014c48e81ab0161014e31c925b01a6001c72d8b9d052e00240fb86771cde00b41008e1702860e7428982f5186100de012803f000a00ac29980bf00a600dc2bf80cf015e1084262898d014a041c2508c56806f00fc0158087000e001401b82a9032a0534030c0cb0e2201a485280d4806f00fc0158087000e18e4002853300c20aa445380351252029472d8b9d1e2a00dc06a81f722fa183c1df809480c3027c14b80ba80a7009401f8005005614cc029857f0b4e0182029c0bf004a021c00280e3055206ac029862b029a021c15481ab000a16b46428195004a00fc003802b0a66032c03480dd03020b0c17d82e1013903964cf827f03d9038e05f8025010e00fc0038639000a00ac29982a9114e065401a92530916496c06580e300d326ac03489a681c718e492d8297006a396c003800903ee19dc250802c80c314cc2bf80cf015e49fc262898c80130a5c00481c9190a0182004c011030e00240fb82f51c2d037e1708878819f15ec06740d793e212f44f440d585c222da067c2e11165009601f8087000a00ac012906501520b8474d4025807e0014015802505c21392065c9a905c222ea05fc2ab010d02ee2f480ba8027197c00940bb8e22350a058c5ad077a07cc0ee40af919615ec4a140a9933212f44c64087807e0014404403f8caa3eac01f40818fce06ac0ba402383ca008a02dc0810556014c0d582a8807f19547a980a9010e00fc15481ab055600d432a8633000a05c40ba805b015e24743f387b31b6a014c25991d31d821324207846903ea2bca057c2e10475016e1aa8715123a0ecc02d40a9810e00fc15481ab04160aaa043c087000a0142053d025247e1642051c41f008e0d0c132902103ad021e32a8de7097a00142528083810e0b6c041409985c220e2048c80f05ba2562043c08712b502362018be0810f0b74408408385c220ea034c1831eb100fe32a80050a6600fc8048f5300d219c403a88a6810301d402c82ad24a601f68ba8e0304860b1c04580f880eb0aa415580d3019a396c8ba4069800a014429981c7052e4a6403a807d05ba01a203ec4bd102101d603a858504fa338203cc4c1123501d617082db1045014602882e105b620fa028c81505ba257201fc195000a14cc1548051007e0b741708195055219540028de7094a01a625e895a80b3497c029c05322b2403c8ba4053858e0b14922825680a304fc403819b1045010e7d88073008e474c0c481450366216a01cc3a9031d003e00781fb028d00be2d581c5076a0d02007c1fb03a500160028671001d005e44284bd113d003e00287af000a01340028f55001e195402180530e6619dc00b40238caa18cc3178c26802f00040328059005e008c02880170aee191416e87371212075417d8c5f0ff900be25e8039005e006416e8577097a01d439b8a130efa1e04358824c80b30164044406585ba1b0a02cc15f0002277405d8dd32189014e8048004808700147aa800f0caa37ac39984a50cee162400086d5024a010c43f88a50ff2130c438889f111a191c2998053113a075417d82ff18be219a029c1e3011245d405d89dc80871b5425e84bf111621f444287f510de132c2e086470a361a047df877d07521cc43a385930432010c7be834323a61a444138bf110c5010e0ca819d083e209a007c0050f5e0014338800e805f0b74514400f800a013401780051eaa0004007804300a6016403284bd0aee130c16e8183142a021c05b4065897a008a02cc4bd00a1010e02988a10aee016426184bd008621c202cc4bd1149014e25e801680a30b7451e402f800a01340028f550002003c6f584a5003200bc01c82dd145224242bb804383060b9c05f403985ba28b2017c87f10fa221c44584cb0aee060c12e84bf0576100c794886e80470b74520401991060b7451240179d7628e2007c6550c66078c2938c26800b00640028873000a00ac0008023033e00646508001149a00ac00781a3002e019c02184c3098a287447384371efe01f200bc1e3093a308c7e083830c5e48d418f8fb4801f00042618f331439001600c80050d4e) (ReplayFast.packedGroup 6 0x1be292840f0296242457984690c920a7c2e185190aee188a034c4b322ca0eec34d400f8b5a00cc03383b703e618bc0bd800e80cf052c166890880cb146c3db861f1995018e031826b02d1018e0238ea51f61018631986a31c923a4c035405b80de0d9c1ed4059859a1fc2029c0030fe101464e284bd138d012632483030d061df437a83e902e638b2019c003037600cc16686c28067000c0dd800105a60d52016c02d186e2fdc05e8073006600b45fb8c37017a031a019d27b006500b6953807324f600b42db86350a1601cc2db83d9005a3fbc1d7817902ee16dc31a867b0a0644bc1b9803311fd00b636885b7005a00640f88026805b1b4431a802d0d523682016c46f005a44e431a843f225e44dc3a8815d0ca6075c93386310a86011a017c001005d010617686f90df61d2c3c28ccb21b6187434189a2807f0c0c6654037877e0fe416c4033838206b4010402f80064282013c0031415009656e8a78802f3a0c08f8bca8027022c0094015850609ec417401380fe0a6a006c96712e5002e8ca82f6800b024c3f54003801a002c00280030a3e1e3c154400d800a000c00582a90556000401a81af004e1e3a001c00b000a00040018671002d002e020800500160034009865f0a3e18e40f2885102e9002e0028015001a197c000800a802b000c0028001002e010400a91130f51005600680050026079431c871d18d10036002803f05520aac01a80cd001a0054012400d80a20014000803f20ca0094377800d05c60b94019400d855200940d781e900020aac066807d0cb6003432a863b0c5618b483286690ed21dbc3a386b1005e056401b82e3098601c44c58951010a261a01bc2ab00020aa4066807d0c56196c012809b00020aa42d48037035e07a415580cd12f6022c39f8dcf04ee273a017c00106a616d40f886d7005e04ec1718a7500910146002803f05520aac0668035004a00540028001007e0aa415580cd00fa195432d80250dde07a40d7846f00a2027c14b90650e523a5c2f4871124ca45ec68884c303dd014606f8980807f001401f805901ed00fe002803f00a6016402881af038605bc3d040598082001401f83590b6a00044dc854480af2074140880680a700fc00280410002195402e805880a30aa400240418556001201fc005004b00040018009002f01dc4d082e111590026000865500b60aac068807d05510016002800900c1001600488090ce2005c01285b70012202402886550082147c7db8de7000a00fa020c00900a2009425f8063025e00fe25e808280730f448c640278c6a18bc2918026805b212c01081c1018d009e33086b9004100960048040803318cc00c4009802e00240268025036a210c9418111143a130c0cf40258012013400192808013005c01285b7001240c49418912804b000c012928080331a746d04009802e006400491d106ba242a00cc0172506002200bc02d002e00640018e5d0cca202442183870215006601680170006397401c80190d4e16bc6fd849d08421eac11f4019805a199440480031cba00e40138c71002e4af400c8a1d1086043a00cc02d0cca293400680191f7a1d9c6cb876f0d62055201cc02d0cca000c72e8017007e287401c85af24fe043a01cc02d0cca29340068017000639740298fbd0ece365c3b786b110124af401c815518e100fe01680031cba005c02b86a7083600fc7f589d71bd1015e01680031cba16d400b80530cca293431e8809001a4af401c83591d2e31c402b84f680a71994404884301cd006601680031cba199440480170902006402980e680c7024416d8098805b00b400b8061a2262022020c0031081009e01380ac805b00b400b80412226210c0cf810900a71274458403f8b5e09841ac90c8805b010431a803f002e01048898053033e00b41c38108805b005c020911300ce014c0cf8a4d021237a42da802d07520edc3ce81a3031e44ba029c0411086005a020c0031486013400b402d9fd600b201cc635008100b620a8de90b6a0d646464017805a046c00b802d00a6130425e84bf020a0d7401c8a1c80af19a43b786b101d9014e01680031cb900b60168017221100fe32f90ff03c602b428f8089058a053c06182be805b00b400b803e8083197c0f1851f184d00fe25f8a1d0982064c1ac803991ce02e47ee402d802e000c521402b8b5e24548d6846f0041009e0f191e12372053a00cc1311e1a088464140178f5e1954319800300322104338866f0cee005c28f8fb7005615ca00bc0030032210433886550cde19dc01680631eaa0144013801722ea01f402b854c806f061c64240198ce2009c01286550e6619dc3ce80370d2200641638def225d00664ee80f104ad005e34884bd04a200640b18f5d002e24243b5848f0e6e0984140819512f1005e348801709760484897843f007212e200bc017104e218c28e821b05420bfc66540378c6614845d992a70c6244ec0628096804b000c8048025097a288a013c0272012019436a87f8805b19543198bb30a423a5c015c7071752309a013d00900ca01e2004c0030012009651b82dd1135002626088e105ba2672002c6550c66111c3184003810e18e40048003000a0aac06680d314f900160018009004a021c00282ab055206f40d587f701f606040814005800600240128087000a14cc3f488a68007002432f8087000a))) (q (q (ReplayFast.packedGroup 6 0x401b8041002600e4166810c8073004c00780490b7a170c91582cd132d00de009800f066e2dbc018c2ef1c72061200ec013004a007416982b2804b004c1698020803b004c00e82d300a90076009800f009216f42e1922b05a60fba009c00f000e08e40198003001a007401d89610502004c01880010c520a5c0128a450b0a066449c8043150e00e42d583b70b42013c034831505fe337a012c0330006004c018803b001e001c11c85b5136607c434e8025040a1bba012c0030066003c0038239001a007403482ff062a00ec009803100020a5c4b08281150e086c2e08d0b1b52349a009c00300762584019800f000e08e4006801d05420b7c0128045148a1ebc0098069150e0bfc01b404580060b6c31482df004a00cc00780070472003400e82a100762584140819d008600e432887af0cde01a418a867705fe011401b8a86808b0edc29383f5009e491c5908cdf1b0e044a021c007000600ec4b082810066003c11c800d003a37142bb851912f21cc47538a870eae017c2d583b7178a181201dc003001e00ec314879f05c6009201dc003000200c400785b105be3cf40124039800629cc25e8a84806b0034009401796ca12f459a4013802e2eca007c00f0e2a004c1718af08027001c0078715002606540cb82a91211004e003800f0e2a09ec11c803300261a442498039047a1b7c374803b008d004e003800f0e2a08e40198043121201ec00982d30295004e319865505520aac01a80130ade10dc03e404380060b340a5403b800e08e4019869109261c7c01c4017876e005a01bc21b005900c650284bd140500b62e082ed19961bec30e87851e9d008e4ca84bd131100864bb84bd12e9007652884bd14a9006e19c8ab080170ba40c49254800f000c003800b02a22bc2003c00b000e12f40019043003a001c25e800b0006006c53c401d800e12f400580032086000402240078016001c2dc8033000600840148a0903ce31bc0f880ef123a007c00e813480430094166818d0037000416980a8800f002c00d80d7000e0b7c3b5401b8016035c019806b001a014401d801b0992014c15780291e0618bc0b2401b8016035c31e803300d6003402882ff0d0a1df437a80030fe20bbc014400b8006006c005800100b21daa00dc00b0156000c16987f0802718cc1f380a114fa008a008c121087e3c42006c04b0d21002e03086330066002c021802d0032003400881231e4a01bc5fb8655050a0be40d88bc320920cf455f401180c2003401980430b7200b4005801103622f0c00980212092081c018811d016605fa009c00b001a00cc021802d003200440ca801b0312062c0c38fb124aa09e40098e1500c6400c128838d148a25843148a870b0a2e7a008c0730b72004200dc00d001600da008c12708ca38ec008801b01c100de01b82cd25510106166848e806f12f416982cd12b500360198043005a002c01b800d008212f41698984808300b41698990801b00dc01980430032019c1f5802d001601c4159800d00ea12f44bb899b0546192403689950a3617047a780410efa08643989263083e110c91e40758066010c00c806707d6002c038800d056600dc03991870b7200b44c789750c9201b41518063131217040ea80410aee08641f7841f1f6219440de878301b501c6169803680db01cc8c385b9024e01240de81ab0b7a08ba01bc0330086019c016800b12c218a452280330086019c00582830b0a01b401b8a8680db01cc09383b71f7206548a083430119019e03991870c66195415481ab0fc224741d991d2806f00cc02180190016146c03387310eae180412885c1006e01a653d84bd1519019e29c8537032a028a021c043008f000c0a5404380160b4c38a403980720cd45514039897a1d2201bc6550c660aa415580350101002e005800f80060004033400b8f5e002c0078001006618cc01685b900e600dc35e81d722820ebc01c869b008e069450388350a62048427781450ca644ea01cc03300e604743e48bf7028a44dc897919a806f00cc0398001081600dc045811d0f922fdc0a2815b226e41548978a0701c2107c0088712806f102c20c869b1f62011c10f803700720d2c0908a06806f011c0d98171005a18cc8e98043076641d450381212276194c4e0400b8f5e3e24328800f000600cc319806d001638d4038862f0a5614a49388249011e00dc0458068806f44bc2598a07069200da038c56d0ae20ff4755400b8066048c038837300160502038c2190066132403784930a4a103c0a581e115e501be091800b17ed01b60198f2d0066003c037912f0ca218cc038806d03663102036c0710066000c007806f1f1219440008633083e124c292840f02962424579851b0c920a7c036863108561d7c3be90a880db44bc328806d0fa901be0378071834a2392037c6510c6601bc294807102420084503806d80da402c11b40718c5e20a45fb84b91f6205741d7869a80df18c40ba84ad00da06cc0a0824b02ba499a034c38309dd003e00180330c6616b481883750d3a003c328852707ea01a403784ab0b4501be2d68223044e05d40d9806d04a618c438d84ad028501a60078527000200cc038806f051a06dc033400f800200cc007806900de01c60d981a503b901be2d682530ef601b40604069800200cc13c828d00d210ac317806f076e03a40db83f32281) (ReplayFast.packedGroup 4 0x960138029009a0092014c027009a001a013c0171091009641f84bf1bfa20e2010c66f1011002e2e085b90015007616a80138026000c00e80211f162814170800112d5008e02e8010804312fc2608013000e000c00880211bfa23aa010c013000e41940098007097e004400180211bfa2802010c2dd003b004400e84a500061ebc430801d0042214c00988550eba379c6db885d0c5a216422790ab06861df439880b700ba215a010c49b1e5d0076009800680371ebc41040178cca0042009c04d002300bc013400f84360192006c51d0b8a086c151803e8017146c0398f410806029a003c00f0026001c2d88017054a0b4c79e800c800f00cc003823900161a44009801105a60b34006848f04821cdc15182fd043600b43d7810c802300041528033000e08e4005869100260b4c0108023001a0acc15182fd043600b43d78054801b004c157800b0052063400080a8801700cc00785ab0016001c11c800d0466004400bc01305aa0b340924011875a1a740f8400b801e001c11c8033001a003c2d58013000e08e40198017076e004400d803114d6016c00580c6803700cc0078011002e001c11c801b004a00ac01a40178026003c00383b7003a052401b8031002e0bbc37b8701059a2f64086800100a900de00980250002010200ec013003a)) (q (ReplayFast.packedGroup 3 0x1a9435d880d10362084711800b05fe003c403401b802e16ac73e8010802f203c00b801b1029007e88a8818803700440118004801300440028639001a205c351801b0d5a008431686510ca63bcc3398819102600244068f0124ca134427a801f0079008e261881109461c9a010c4a70037205400b86a317e9005e25f880e800b001401387eb098e37cc4074011802e207a006c011009a008c0034009804216cc40385a7103614cc2a784590012202c006801a804316cc40385a71036086c2d8880f004a0a84094917f00420bfc41040218d46193c0104003800625bc16a881c8053000c4ab4015802a015a013c4a50021) (ReplayFast.packedGroup 2 0x140008007003a000a002c01d000a0092003c2d3002500161668012800700a4001800520ca001a001c0090006003440b8011001615dc00f400b8012006c00880170c72001435286bb101a206c005864f1cd6006409e91e5100e0054064400b8012000c00d8011002e003440b8639000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27536 : (runProg 6 (evenMask 217) (s27536,get4 s27536 0) p27536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h89 h94 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27536 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4748 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z987 28),Z5316,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2024,(R Z7007 u116 116),Z2024,Z2024⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4862 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1197 32),Z5480,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2242,Z7323,Z2242,Z2242⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u28 Z549 28),Z4973,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 Z1560 32),Z5744,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2489,Z7624,Z2489,Z2489⟩,Z3620⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5146,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1797 100),Z5860,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2675,Z7831,Z2675,Z2675⟩,Z3884⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4767 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1051,Z5375,Z1051,Z1051⟩,⟨(R u100 Z2073 100),(R Z7186 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z344 7),(R Z4886 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5532,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2279 100),Z7436,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u109 Z632 109),Z5018,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u32 Z1614 32),Z5772,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2538 121),Z7701,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3713⟩,⟨⟨Z885,Z5181,Z885,Z885⟩,⟨(R (R u100 Z1867 100) u116 116),Z6733,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R Z2769 u125 125),Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4793 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5402,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2136,Z7241,Z2136,Z2136⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z424 65),Z4906,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z5566,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7463,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3388⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5048,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1706,Z5788,Z1706,Z1706⟩,⟨Z2593,(R Z7728 u116 116),Z2593,Z2593⟩,Z3789⟩,⟨⟨Z909,Z5218,Z909,Z909⟩,⟨Z1924,Z6812,Z1924,Z1924⟩,Z2827,Z4310⟩⟩,⟨⟨⟨Z267,(R Z4812 u76 76),Z267,Z267⟩,⟨(R u7 Z1146 7),Z5457,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R Z7276 u116 116),Z2207,Z2207⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z490 u76 76),Z4946,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5716,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u109 Z2438 109),(R Z7520 u116 116),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3528⟩,⟨⟨(R u71 Z745 71),Z5083,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1754 100),Z5844,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2655,(R Z7792 u116 116),Z2655,Z2655⟩,Z3837⟩,⟨⟨Z950,Z5270,Z950,Z950⟩,⟨(R u7 Z1984 7),Z6897,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2865,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4752 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z999,Z5322,Z999,Z999⟩,⟨(R Z2055 u36 36),(R Z7020 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2912⟩,⟨⟨(R u71 Z329 71),(R Z4866 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,Z5491,Z1212,Z1212⟩,⟨Z2248,Z7366,Z2248,Z2248⟩,(R Z3237 u61 61)⟩,⟨⟨(R u28 Z556 28),Z5002,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1592,Z5752,Z1592,Z1592⟩,⟨Z2499,(R Z7632 u116 116),Z2499,Z2499⟩,Z3645⟩,⟨⟨(R u65 Z843 65),Z5153,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z5864,Z1817,Z1817⟩,⟨Z2684,(R Z7851 u116 116),Z2684,Z2684⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4775 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,Z5379,Z1058,Z1058⟩,⟨Z2080,Z7193,Z2080,Z2080⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z364 71),(R Z4890 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5540,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R Z2291 u76 76),Z7440,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3315 u96 96)⟩,⟨⟨(R u109 Z644 109),Z5036,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1663 1),Z5776,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7705,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨Z894,Z5190,Z894,Z894⟩,⟨Z1871,Z6760,Z1871,Z1871⟩,(R u126 Z2803 126),Z4154⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4797 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5413,Z1114,Z1114⟩,⟨Z2166,Z7247,Z2166,Z2166⟩,(R u57 Z3031 57)⟩,⟨⟨Z440,Z4915,Z440,Z440⟩,⟨(R (R Z1391 u89 89) u92 92),Z5576,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2401,Z7473,Z2401,Z2401⟩,Z3427⟩,⟨⟨Z705,Z5053,Z705,Z705⟩,⟨(R Z1734 u36 36),Z5807,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2610 u116 116),Z7778,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3805⟩,⟨⟨Z913,Z5229,Z913,Z913⟩,⟨(R u46 Z1929 46),(R Z6827 u116 116),(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z2852,Z4350⟩⟩,⟨⟨⟨Z288,(R Z4820 u76 76),Z288,Z288⟩,⟨(R u71 Z1163 71),Z5462,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,(R Z7288 u116 116),Z2220,Z2220⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z514,Z4952,Z514,Z514⟩,⟨(R u28 Z1418 28),Z5732,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2443 109),Z7579,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3546⟩,⟨⟨(R u71 Z751 71),Z5092,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5848,Z1758,Z1758⟩,⟨Z2659,Z7798,Z2659,Z2659⟩,Z3859⟩,⟨⟨Z964,Z5275,Z964,Z964⟩,⟨(R u7 Z1995 7),Z6912,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2872,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4758 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1019 u116 116),Z5338,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u100 Z2062 100),Z7033,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4871 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1224,Z5496,Z1224,Z1224⟩,⟨Z2255,(R Z7393 u116 116),Z2255,Z2255⟩,Z3256⟩,⟨⟨(R u28 Z563 28),Z5008,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1598,Z5757,Z1598,Z1598⟩,⟨(R Z2503 u110 110),Z7642,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3663⟩,⟨⟨(R u65 Z856 65),Z5172,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1849 100),Z5869,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2740 u54 54) u61 61),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4782 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u69 69),Z5385,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7199,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4895 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1342 28),Z5545,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u109 Z2339 109),Z7453,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3335⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨(R u65 Z1692 65),Z5780,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z7714,Z2556,Z2556⟩,Z3776⟩,⟨⟨Z901,Z5199,Z901,Z901⟩,⟨Z1900,Z6784,Z1900,Z1900⟩,(R u126 Z2812 126),Z4210⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4803 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1127 u94 94),Z5421,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u110 110),Z7262,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z3046 121)⟩,⟨⟨Z476,Z4926,Z476,Z476⟩,⟨(R u28 Z1398 28),Z5584,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u109 Z2429 109),(R Z7481 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3489⟩,⟨⟨(R u7 Z716 7),Z5063,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5813,Z1743,Z1743⟩,⟨Z2619,Z7783,Z2619,Z2619⟩,Z3824⟩,⟨⟨Z917,Z5259,Z917,Z917⟩,⟨Z1951,Z6855,Z1951,Z1951⟩,Z2856,Z4570⟩⟩,⟨⟨⟨Z292,(R Z4852 u76 76),Z292,Z292⟩,⟨(R u71 Z1171 71),Z5467,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2225,Z7298,Z2225,Z2225⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z531,Z4960,Z531,Z531⟩,⟨(R (R Z1471 u30 30) u61 61),Z5736,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z7601,Z2454,Z2454⟩,Z3583⟩,⟨⟨(R u32 Z774 32),Z5100,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1788 u36 36),Z5852,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2663 u116 116),Z7814,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3864⟩,⟨⟨Z969,Z5296,Z969,Z969⟩,⟨(R u71 Z2012 71),Z6935,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2876,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4763 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5369,Z1023,Z1023⟩,⟨(R u100 Z2069 100),Z7144,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u7 Z338 7),(R Z4875 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u96 96),Z5502,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2270 100),Z7420,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z621 u45 45),Z5014,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1603 u96 96),Z5768,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2509 57),Z7672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨Z877,Z5176,Z877,Z877⟩,⟨(R u100 Z1857 100),Z6723,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2757,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4788 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5398,Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z7224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z4900 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),Z5550,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7458,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3380⟩,⟨⟨Z680,Z5044,Z680,Z680⟩,⟨(R u65 Z1700 65),Z5784,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7721 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z905,Z5211,Z905,Z905⟩,⟨(R u109 Z1908 109),(R Z6791 u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 Z2818 126),Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4808 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5426,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z7267,Z2189,Z2189⟩,(R u121 Z3056 121)⟩,⟨⟨Z486,Z4937,Z486,Z486⟩,⟨(R u28 Z1403 28),Z5712,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2433,Z7485,Z2433,Z2433⟩,Z3505⟩,⟨⟨(R u71 Z736 71),Z5077,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1750 100),Z5840,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2634,Z7788,Z2634,Z2634⟩,Z3828⟩,⟨⟨Z942,Z5265,Z942,Z942⟩,⟨(R Z1974 u110 110),Z6869,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2860,Z4614⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4857 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,Z5471,Z1182,Z1182⟩,⟨Z2238,Z7302,Z2238,Z2238⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z541 u76 76),Z4964,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5740,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2479 u64 64),(R Z7610 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3594⟩,⟨⟨Z799,Z5114,Z799,Z799⟩,⟨(R u100 Z1792 100),Z5856,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2668,(R Z7825 u116 116),Z2668,Z2668⟩,Z3880⟩,⟨⟨Z977,Z5303,Z977,Z977⟩,⟨(R u71 Z2019 71),Z6985,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2885,(R Z4744 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4749 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z988 28),Z5317,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2030,Z7008,Z2030,Z2030⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4863 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u32 Z1200 32),Z5488,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2243,(R Z7330 u116 116),Z2243,Z2243⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u28 Z552 28),Z4974,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1566,Z5745,Z1566,Z1566⟩,⟨Z2490,(R Z7628 u116 116),Z2490,Z2490⟩,Z3635⟩,⟨⟨(R u1 Z814 1),Z5150,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),Z5861,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2677,(R Z7832 u116 116),Z2677,Z2677⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4768 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5376,Z1053,Z1053⟩,⟨(R u100 Z2074 100),Z7187,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z361 71),(R Z4887 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5535,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,Z7437,Z2280,Z2280⟩,(R u126 Z3301 126)⟩,⟨⟨(R u109 Z635 109),Z5019,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5773,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2541 121),Z7702,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨Z886,Z5182,Z886,Z886⟩,⟨(R (R u100 Z1868 100) u116 116),Z6744,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R Z2770 u125 125),Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4794 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5406,Z1103,Z1103⟩,⟨(R u46 Z2141 46),Z7243,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z428 65),Z4910,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5569,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7469,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3390⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5049,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,Z5797,Z1712,Z1712⟩,⟨Z2596,(R Z7732 u116 116),Z2596,Z2596⟩,Z3799⟩,⟨⟨Z910,Z5221,Z910,Z910⟩,⟨Z1925,Z6815,Z1925,Z1925⟩,Z2830,Z4330⟩⟩,⟨⟨⟨Z269,(R Z4816 u76 76),Z269,Z269⟩,⟨(R u7 Z1148 7),Z5458,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,Z7278,Z2210,Z2210⟩,Z3069⟩,⟨⟨(R Z492 u76 76),Z4947,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5719,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u109 Z2439 109),(R Z7562 u116 116),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3531⟩,⟨⟨(R u71 Z746 71),Z5085,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z5845,Z1755,Z1755⟩,⟨Z2656,Z7793,Z2656,Z2656⟩,Z3839⟩,⟨⟨Z952,Z5271,Z952,Z952⟩,⟨(R u7 Z1987 7),Z6906,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2866,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4753 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z5325,Z1002,Z1002⟩,⟨(R u100 Z2057 100),Z7027,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2914⟩,⟨⟨(R u71 Z330 71),(R Z4867 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1215,Z5492,Z1215,Z1215⟩,⟨Z2249,Z7369,Z2249,Z2249⟩,Z3245⟩,⟨⟨Z557,Z5005,Z557,Z557⟩,⟨Z1594,Z5754,Z1594,Z1594⟩,⟨Z2500,Z7634,Z2500,Z2500⟩,Z3647⟩,⟨⟨(R u65 Z847 65),Z5154,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),Z5866,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2691 u36 36),(R Z7852 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4777 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1064,Z5380,Z1064,Z1064⟩,⟨Z2083,Z7195,Z2083,Z2083⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z365 71),(R Z4891 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5541,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u109 Z2332 109),Z7441,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3318⟩,⟨⟨(R Z646 u69 69),Z5037,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1666 1),Z5777,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z7707,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨Z895,Z5192,Z895,Z895⟩,⟨(R Z1893 u45 45),Z6761,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z2806 126),Z4162⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4798 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z5415,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2171,Z7258,Z2171,Z2171⟩,(R u57 Z3032 57)⟩,⟨⟨Z456,Z4919,Z456,Z456⟩,⟨(R Z1393 u89 89),Z5579,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2407,Z7474,Z2407,Z2407⟩,Z3430⟩,⟨⟨(R u7 Z707 7),Z5054,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),Z5809,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2611,Z7779,Z2611,Z2611⟩,Z3806⟩,⟨⟨Z914,Z5233,Z914,Z914⟩,⟨Z1931,(R Z6837 u116 116),Z1931,Z1931⟩,Z2853,Z4362⟩⟩,⟨⟨⟨Z289,(R Z4824 u76 76),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5463,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2221,Z7289,Z2221,Z2221⟩,Z3103⟩,⟨⟨Z515,Z4955,Z515,Z515⟩,⟨Z1461,Z5733,Z1461,Z1461⟩,⟨Z2444,(R Z7586 u116 116),Z2444,Z2444⟩,Z3550⟩,⟨⟨Z754,Z5095,Z754,Z754⟩,⟨Z1763,Z5849,Z1763,Z1763⟩,⟨(R Z2660 u116 116),(R Z7801 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3860⟩,⟨⟨Z966,Z5276,Z966,Z966⟩,⟨(R u7 Z1996 7),(R Z6915 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2873,(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4759 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5363,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2064,Z7038,Z2064,Z2064⟩,(R Z2926 u116 116)⟩,⟨⟨Z334,(R Z4872 u76 76),Z334,Z334⟩,⟨Z1227,Z5497,Z1227,Z1227⟩,⟨Z2258,Z7412,Z2258,Z2258⟩,Z3257⟩,⟨⟨(R u28 Z565 28),Z5009,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1600 u96 96),Z5758,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2504 u110 110),Z7656,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3665⟩,⟨⟨(R Z859 u89 89),Z5173,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u100 Z1851 100),Z5871,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2741 u54 54) u61 61),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4783 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u69 69),Z5388,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2117 121),(R Z7200 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z369 71),(R Z4896 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1344 28),Z5546,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7454,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3351⟩,⟨⟨Z657,Z5041,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z7716 u116 116),Z2560,Z2560⟩,Z3778⟩,⟨⟨Z902,Z5201,Z902,Z902⟩,⟨(R u109 Z1902 109),Z6786,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 Z2813 126),Z4254⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4804 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1128 u94 94),Z5422,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,(R Z7263 u116 116),Z2186,Z2186⟩,(R u121 Z3047 121)⟩,⟨⟨Z483,Z4927,Z483,Z483⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5586,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u109 Z2430 109),Z7482,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3498⟩,⟨⟨(R u7 Z720 7),Z5066,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5814,Z1744,Z1744⟩,⟨Z2620,(R Z7785 u116 116),Z2620,Z2620⟩,Z3825⟩,⟨⟨Z926,Z5261,Z926,Z926⟩,⟨Z1957,Z6857,Z1957,Z1957⟩,Z2857,Z4582⟩⟩,⟨⟨⟨Z293,(R Z4853 u76 76),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5468,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,Z7299,Z2230,Z2230⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z535,Z4961,Z535,Z535⟩,⟨Z1487,Z5737,Z1487,Z1487⟩,⟨Z2459,Z7602,Z2459,Z2459⟩,Z3589⟩,⟨⟨(R u32 Z777 32),Z5101,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1789 u36 36),Z5853,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2664 u116 116),Z7818,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3866⟩,⟨⟨Z970,Z5297,Z970,Z970⟩,⟨(R u71 Z2013 71),Z6941,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2877,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4764 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z5370,Z1032,Z1032⟩,⟨Z2070,Z7177,Z2070,Z2070⟩,(R Z2930 u116 116)⟩,⟨⟨(R u7 Z341 7),(R Z4883 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1233 u96 96),Z5504,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2271,Z7423,Z2271,Z2271⟩,(R Z3261 u125 125)⟩,⟨⟨Z628,Z5015,Z628,Z628⟩,⟨(R Z1604 u96 96),Z5769,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 Z2512 57),(R Z7683 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3694⟩,⟨⟨Z879,Z5177,Z879,Z879⟩,⟨(R u100 Z1859 100),Z6725,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2758,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4789 u76 76),Z87,Z87⟩,⟨Z1079,Z5399,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z7236 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3018⟩,⟨⟨(R u65 Z415 65),(R Z4901 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5554,Z1358,Z1358⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7459 u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3382⟩,⟨⟨Z683,Z5045,Z683,Z683⟩,⟨(R u65 Z1701 65),Z5785,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u58 58),Z7722,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3784⟩,⟨⟨Z906,Z5212,Z906,Z906⟩,⟨(R u109 Z1911 109),Z6806,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2821,Z4290⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4809 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5429,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z7270 u116 116),Z2194,Z2194⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z487 u76 76),Z4941,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5713,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2434,(R Z7486 u116 116),Z2434,Z2434⟩,Z3506⟩,⟨⟨(R u71 Z739 71),Z5078,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1751 100),Z5841,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2635,(R Z7789 u116 116),Z2635,Z2635⟩,Z3829⟩,⟨⟨Z945,Z5266,Z945,Z945⟩,⟨(R Z1975 u110 110),(R Z6872 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2862,Z4654⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4858 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1193 32),Z5472,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2239,Z7303,Z2239,Z2239⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R Z543 u76 76),Z4965,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,Z5741,Z1553,Z1553⟩,⟨Z2485,Z7615,Z2485,Z2485⟩,Z3596⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5138,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1793 100),Z5857,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2670,Z7826,Z2670,Z2670⟩,Z3881⟩,⟨⟨(R u28 Z978 28),Z5305,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2021 71),Z6987,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2888,(R Z4745 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4750 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z990 28),Z5320,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2052 u36 36),Z7016,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4864 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,Z5489,Z1205,Z1205⟩,⟨Z2245,(R Z7341 u116 116),Z2245,Z2245⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z553,Z4977,Z553,Z553⟩,⟨Z1590,Z5748,Z1590,Z1590⟩,⟨Z2497,(R Z7630 u116 116),Z2497,Z2497⟩,Z3642⟩,⟨⟨(R u1 Z823 1),Z5151,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5862,Z1805,Z1805⟩,⟨Z2679,(R Z7844 u116 116),Z2679,Z2679⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4773 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5377,Z1054,Z1054⟩,⟨(R u100 Z2075 100),Z7189,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z362 71),(R Z4888 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,Z5536,Z1288,Z1288⟩,⟨(R u100 Z2282 100),Z7438,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u109 Z638 109),Z5020,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5774,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7703 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3722⟩,⟨⟨Z891,Z5184,Z891,Z891⟩,⟨(R (R u100 Z1869 100) u116 116),Z6749,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R Z2771 u125 125),Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4795 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5409,Z1108,Z1108⟩,⟨(R Z2160 u58 58),Z7244,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z431 65),Z4911,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5572,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7470,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3424⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5050,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,⟨(R Z2607 u116 116),Z7772,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3801⟩,⟨⟨Z911,Z5225,Z911,Z911⟩,⟨(R u46 Z1926 46),(R Z6816 u116 116),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2836,Z4334⟩⟩,⟨⟨⟨Z270,(R Z4817 u76 76),Z270,Z270⟩,⟨(R u71 Z1158 71),Z5459,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,(R Z7285 u116 116),Z2212,Z2212⟩,Z3071⟩,⟨⟨Z493,Z4948,Z493,Z493⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5720,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u109 Z2440 109),Z7569,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3534⟩,⟨⟨(R u71 Z748 71),Z5086,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z5846,Z1756,Z1756⟩,⟨Z2657,Z7795,Z2657,Z2657⟩,Z3854⟩,⟨⟨Z958,Z5272,Z958,Z958⟩,⟨(R u7 Z1990 7),Z6909,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2868,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4754 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1008,Z5330,Z1008,Z1008⟩,⟨Z2058,(R Z7029 u116 116),Z2058,Z2058⟩,Z2920⟩,⟨⟨(R u71 Z331 71),(R Z4869 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1220,Z5493,Z1220,Z1220⟩,⟨Z2252,(R Z7381 u116 116),Z2252,Z2252⟩,Z3246⟩,⟨⟨(R u28 Z558 28),Z5006,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1595,Z5755,Z1595,Z1595⟩,⟨(R Z2501 u110 110),Z7636,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3649⟩,⟨⟨(R u65 Z849 65),Z5155,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),Z5867,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2719,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4778 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,Z5381,Z1067,Z1067⟩,⟨(R u57 Z2086 57),Z7197,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),(R Z4892 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5542,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u109 Z2334 109),(R Z7442 u116 116),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3326⟩,⟨⟨Z652,Z5038,Z652,Z652⟩,⟨(R u1 Z1672 1),Z5778,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z7712,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨Z897,Z5197,Z897,Z897⟩,⟨Z1894,(R Z6762 u116 116),Z1894,Z1894⟩,(R u126 Z2807 126),Z4182⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4799 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1124 u94 94),Z5417,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z7260,Z2177,Z2177⟩,(R u57 Z3034 57)⟩,⟨⟨Z472,Z4922,Z472,Z472⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5580,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2423 u45 45),Z7478,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3443⟩,⟨⟨(R u7 Z710 7),Z5056,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z5810,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2612 u116 116),(R Z7780 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3809⟩,⟨⟨Z915,Z5234,Z915,Z915⟩,⟨Z1937,Z6852,Z1937,Z1937⟩,Z2854,Z4366⟩⟩,⟨⟨⟨Z290,(R Z4825 u76 76),Z290,Z290⟩,⟨(R u71 Z1167 71),Z5464,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2222,(R Z7292 u116 116),Z2222,Z2222⟩,(R Z3118 u116 116)⟩,⟨⟨Z517,Z4956,Z517,Z517⟩,⟨(R (R Z1469 u30 30) u61 61),Z5734,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2446,Z7597,Z2446,Z2446⟩,Z3551⟩,⟨⟨Z758,Z5096,Z758,Z758⟩,⟨Z1765,Z5850,Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z7807,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩,⟨⟨Z967,Z5283,Z967,Z967⟩,⟨(R u71 Z2007 71),Z6925,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2874,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4761 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5366,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u100 Z2067 100),Z7064,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u7 Z336 7),(R Z4873 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u96 96),Z5498,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2261,Z7414,Z2261,Z2261⟩,(R Z3258 u125 125)⟩,⟨⟨(R u28 Z566 28),Z5010,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1601 u96 96),Z5759,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2506 u110 110),(R Z7658 u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3670⟩,⟨⟨Z864,Z5174,Z864,Z864⟩,⟨(R u100 Z1853 100),Z5872,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2744 u54 54) u61 61),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4784 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u69 69),Z5389,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2119 121),Z7201,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z370 71),(R Z4897 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1346 28),Z5548,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7456,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3372⟩,⟨⟨Z663,Z5042,Z663,Z663⟩,⟨(R u65 Z1695 65),Z5782,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,Z7717,Z2570,Z2570⟩,Z3780⟩,⟨⟨Z903,Z5206,Z903,Z903⟩,⟨Z1903,Z6789,Z1903,Z1903⟩,(R u126 Z2815 126),Z4274⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4806 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,Z5424,Z1129,Z1129⟩,⟨(R Z2187 u110 110),Z7264,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z3048 121)⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5710,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u109 Z2431 109),Z7483,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3500⟩,⟨⟨(R u7 Z725 7),Z5071,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,⟨Z2623,Z7786,Z2623,Z2623⟩,Z3826⟩,⟨⟨Z938,Z5262,Z938,Z938⟩,⟨(R Z1971 u110 110),Z6858,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2858,Z4594⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4854 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z5469,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2236,Z7300,Z2236,Z2236⟩,(R u126 Z3200 126)⟩,⟨⟨Z538,Z4962,Z538,Z538⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5738,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2461,(R Z7603 u116 116),Z2461,Z2461⟩,Z3591⟩,⟨⟨Z780,Z5105,Z780,Z780⟩,⟨(R Z1790 u36 36),Z5854,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2665,Z7822,Z2665,Z2665⟩,Z3868⟩,⟨⟨Z971,Z5301,Z971,Z971⟩,⟨(R u71 Z2016 71),Z6942,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2878,(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4765 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z5371,Z1046,Z1046⟩,⟨Z2071,Z7183,Z2071,Z2071⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z342 7),(R Z4884 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1234 u96 96),Z5505,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u100 Z2273 100),Z7425,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u109 Z629 109),Z5016,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5770,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u57 Z2518 57),Z7684,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩,⟨⟨Z882,Z5178,Z882,Z882⟩,⟨(R u100 Z1862 100),Z6726,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2766 u125 125),(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4790 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5400,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7239,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z418 65),(R Z4902 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5557,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7460,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3385⟩,⟨⟨Z689,Z5046,Z689,Z689⟩,⟨(R u65 Z1703 65),Z5786,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7725 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3786⟩,⟨⟨Z907,Z5215,Z907,Z907⟩,⟨(R u109 Z1914 109),Z6807,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2825,Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4810 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5430,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z7273,Z2196,Z2196⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z488 u76 76),Z4942,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5714,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2435,(R Z7488 u116 116),Z2435,Z2435⟩,Z3519⟩,⟨⟨(R u71 Z740 71),Z5081,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1752 100),Z5842,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2651,Z7790,Z2651,Z2651⟩,Z3830⟩,⟨⟨Z947,Z5267,Z947,Z947⟩,⟨(R Z1976 u110 110),(R Z6879 u116 116),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2863,Z4666⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4859 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,Z5476,Z1195,Z1195⟩,⟨Z2240,(R Z7305 u116 116),Z2240,Z2240⟩,Z3211⟩,⟨⟨(R Z544 u76 76),Z4969,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u32 Z1554 32),Z5742,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2486,(R Z7616 u116 116),Z2486,Z2486⟩,Z3613⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5141,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1794 100),Z5858,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2671,(R Z7828 u116 116),Z2671,Z2671⟩,Z3882⟩,⟨⟨(R u28 Z979 28),Z5310,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2022 71),Z6988,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2897,(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4751 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z997,Z5321,Z997,Z997⟩,⟨(R Z2053 u36 36),Z7017,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2907⟩,⟨⟨(R u71 Z328 71),(R Z4865 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1209,Z5490,Z1209,Z1209⟩,⟨Z2246,Z7348,Z2246,Z2246⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u28 Z554 28),Z4978,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1591,Z5750,Z1591,Z1591⟩,⟨Z2498,Z7631,Z2498,Z2498⟩,Z3644⟩,⟨⟨(R u65 Z840 65),Z5152,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5863,Z1808,Z1808⟩,⟨Z2681,(R Z7846 u116 116),Z2681,Z2681⟩,(R Z3978 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4774 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,Z5378,Z1056,Z1056⟩,⟨Z2076,Z7191,Z2076,Z2076⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z363 71),(R Z4889 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5537,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u100 Z2285 100),Z7439,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u109 Z641 109),Z5024,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1659,Z5775,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z7704,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3752⟩,⟨⟨Z892,Z5185,Z892,Z892⟩,⟨(R (R u100 Z1870 100) u116 116),Z6755,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u126 Z2800 126),Z4130⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4796 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z5410,Z1109,Z1109⟩,⟨Z2164,(R Z7246 u116 116),Z2164,Z2164⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z436 u89 89),Z4914,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5575,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7472 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3425⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5052,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1732,Z5803,Z1732,Z1732⟩,⟨(R Z2608 u116 116),Z7775,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3803⟩,⟨⟨Z912,Z5228,Z912,Z912⟩,⟨Z1928,Z6817,Z1928,Z1928⟩,Z2850,Z4342⟩⟩,⟨⟨⟨Z286,(R Z4819 u76 76),Z286,Z286⟩,⟨(R u71 Z1161 71),Z5461,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,Z7286,Z2219,Z2219⟩,(R u28 Z3091 28)⟩,⟨⟨Z503,Z4950,Z503,Z503⟩,⟨(R u28 Z1414 28),Z5723,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2441 109),(R Z7576 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3545⟩,⟨⟨(R u71 Z749 71),Z5088,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z5847,Z1757,Z1757⟩,⟨Z2658,(R Z7796 u116 116),Z2658,Z2658⟩,Z3858⟩,⟨⟨Z961,Z5274,Z961,Z961⟩,⟨(R u7 Z1993 7),Z6911,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2869,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4757 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5333,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2061 100),(R Z7032 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2924⟩,⟨⟨(R u71 Z332 71),(R Z4870 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1221,Z5494,Z1221,Z1221⟩,⟨Z2254,(R Z7390 u116 116),Z2254,Z2254⟩,Z3254⟩,⟨⟨(R u28 Z560 28),Z5007,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1597,Z5756,Z1597,Z1597⟩,⟨(R Z2502 u110 110),(R Z7641 u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3651⟩,⟨⟨(R u65 Z853 65),Z5156,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1848 100),Z5868,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2735,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4781 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u69 69),Z5383,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2112 121),Z7198,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z367 71),(R Z4894 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,Z5544,Z1341,Z1341⟩,⟨(R u109 Z2336 109),Z7443,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3328⟩,⟨⟨Z653,Z5039,Z653,Z653⟩,⟨(R u65 Z1689 65),Z5779,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z7713,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩,⟨⟨Z899,Z5198,Z899,Z899⟩,⟨(R u109 Z1899 109),Z6780,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 Z2809 126),Z4186⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4802 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1126 u94 94),Z5420,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u110 110),Z7261,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z3045 121)⟩,⟨⟨Z473,Z4923,Z473,Z473⟩,⟨(R u28 Z1397 28),Z5583,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u109 Z2428 109),Z7479,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),Z5062,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),Z5812,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2613,Z7781,Z2613,Z2613⟩,Z3823⟩,⟨⟨Z916,Z5258,Z916,Z916⟩,⟨(R u46 Z1942 46),(R Z6854 u116 116),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2855,Z4562⟩⟩,⟨⟨⟨Z291,(R Z4849 u76 76),Z291,Z291⟩,⟨(R u71 Z1169 71),Z5466,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2224,Z7296,Z2224,Z2224⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z519,Z4959,Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z5735,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2452,Z7598,Z2452,Z2452⟩,Z3566⟩,⟨⟨(R u32 Z770 32),Z5099,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1787 u36 36),Z5851,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2662 u116 116),Z7811,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3862⟩,⟨⟨Z968,Z5292,Z968,Z968⟩,⟨(R u71 Z2010 71),Z6928,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2875,(R Z4735 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4762 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5368,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u100 Z2068 100),Z7078,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2928⟩,⟨⟨(R u7 Z337 7),(R Z4874 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1230 u96 96),Z5499,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2269,Z7419,Z2269,Z2269⟩,(R Z3259 u125 125)⟩,⟨⟨Z599,Z5011,Z599,Z599⟩,⟨(R Z1602 u96 96),Z5760,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2507,Z7659,Z2507,Z2507⟩,Z3689⟩,⟨⟨Z875,Z5175,Z875,Z875⟩,⟨(R u100 Z1855 100),Z6198,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2748,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4785 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u69 69),Z5397,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7223,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z387,(R Z4899 u76 76),Z387,Z387⟩,⟨(R u28 Z1347 28),Z5549,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7457,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3373⟩,⟨⟨Z679,Z5043,Z679,Z679⟩,⟨(R u65 Z1698 65),Z5783,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7718,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z904,Z5208,Z904,Z904⟩,⟨(R u109 Z1905 109),Z6790,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2816 126),Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5425,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u110 110),Z7266,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 Z3055 121)⟩,⟨⟨Z485,Z4936,Z485,Z485⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5711,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2432,(R Z7484 u116 116),Z2432,Z2432⟩,Z3501⟩,⟨⟨(R u71 Z733 71),Z5073,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1749 100),Z5839,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2632,Z7787,Z2632,Z2632⟩,Z3827⟩,⟨⟨Z940,Z5263,Z940,Z940⟩,⟨(R Z1972 u110 110),Z6868,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2859,Z4602⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4856 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1175 71),Z5470,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2237,Z7301,Z2237,Z2237⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z540 u76 76),Z4963,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5739,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2472,Z7604,Z2472,Z2472⟩,Z3593⟩,⟨⟨Z788,Z5108,Z788,Z788⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨Z2667,Z7824,Z2667,Z2667⟩,Z3875⟩,⟨⟨(R u28 Z975 28),Z5302,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2018 71),(R Z6944 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2884,(R Z4742 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4766 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1050,Z5373,Z1050,Z1050⟩,⟨Z2072,Z7184,Z2072,Z2072⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z343 7),(R Z4885 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5508,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2276 100),Z7435,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3292 126)⟩,⟨⟨Z631,Z5017,Z631,Z631⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5771,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2535 121),Z7698,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨Z883,Z5180,Z883,Z883⟩,⟨(R (R u100 Z1865 100) u116 116),Z6731,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R Z2767 u125 125),Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4792 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5401,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7240,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z422 65),(R Z4903 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z5558,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7461,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3386⟩,⟨⟨(R Z699 u94 94),Z5047,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),Z5787,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7726,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3787⟩,⟨⟨Z908,Z5216,Z908,Z908⟩,⟨(R Z1920 u69 69),Z6811,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2826,Z4306⟩⟩,⟨⟨⟨Z247,(R Z4811 u76 76),Z247,Z247⟩,⟨(R u7 Z1143 7),Z5454,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z7274,Z2198,Z2198⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z489 u76 76),Z4945,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5715,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2437,Z7513,Z2437,Z2437⟩,Z3527⟩,⟨⟨(R u71 Z742 71),Z5082,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1753 100),Z5843,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2652,Z7791,Z2652,Z2652⟩,Z3835⟩,⟨⟨Z948,Z5268,Z948,Z948⟩,⟨(R u7 Z1981 7),(R Z6883 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2864,Z4686⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4861 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 Z1196 32),Z5479,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2241,Z7306,Z2241,Z2241⟩,Z3231⟩,⟨⟨Z545,Z4972,Z545,Z545⟩,⟨(R u32 Z1557 32),Z5743,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2487,(R Z7621 u116 116),Z2487,Z2487⟩,Z3619⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5145,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1796 100),Z5859,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2673,(R Z7830 u116 116),Z2673,Z2673⟩,Z3883⟩,⟨⟨Z980,Z5312,Z980,Z980⟩,⟨(R u71 Z2023 71),Z7005,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2899 u54 54) u64 64),(R Z4747 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27536 ok27536)
