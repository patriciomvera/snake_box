import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s24086 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 94566053412904) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 1144039658134208570) (lf 1450033) (lf 1450033)) (node (lf 53332690051105) (lf 134702926594110) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227975) (lf 936859785516154954) (lf 3227975) (lf 3227975))) (node (node (lf 7526974222789667537028) (lf 864785690750517292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 139650863194294) (lf 1144026463994642508) (lf 139650863194294) (lf 139650863194294)) (node (lf 1908964) (lf 7674566185375712411656) (lf 1908964) (lf 1908964)) (lf 3441023)) (node (node (lf 6107389979) (lf 8053538868) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 139646433427562) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523817079) (lf 6125012668180596998164) (lf 8523817079) (lf 8523817079)) (lf 9060565088)) (node (node (lf 55528894308389) (lf 918834385984782390) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107603027) (lf 1130500273828397082) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 936849887898239002) (lf 3260675) (lf 3260675)) (lf 1035913683047759900))) (node (node (node (lf 1597587) (lf 12214255656) (lf 1597587) (lf 1597587)) (node (lf 100067571941522) (lf 105559559405632) (lf 100067571941522) (lf 100067571941522)) (node (lf 59930430971941) (lf 1130534361105285182) (lf 59930430971941) (lf 59930430971941)) (lf 3490133)) (node (node (lf 14026940553) (lf 864785692092792876) (lf 14026940553) (lf 14026940553)) (node (lf 7121298999747529801888) (lf 7114326100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315693613) (lf 1044936277747367944) (lf 7315693613) (lf 7315693613)) (lf 9060384808)) (node (node (lf 103914386186381) (lf 8053653556) (lf 103914386186381) (lf 103914386186381)) (node (lf 1679437) (lf 1103478674856214536) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 7674593213570546450452) (lf 2056315) (lf 2056315)) (lf 774704900767809564)) (node (node (lf 100066766635142) (lf 100063611977782) (lf 100066766635142) (lf 100066766635142)) (node (lf 1827015) (lf 1103490771094913056) (lf 1827015) (lf 1827015)) (node (lf 3293453) (lf 936849888300892192) (lf 3293453) (lf 3293453)) (lf 1026906483658915868))) (node (node (node (lf 13221568645) (lf 981896874993221672) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841255) (lf 12885884992) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003074085041038983332) (lf 5460866824533992112136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506533)) (node (node (lf 1220629) (lf 1026915279752134700) (lf 1220629) (lf 1220629)) (node (lf 15235342531) (lf 14630518874) (lf 15235342531) (lf 15235342531)) (node (lf 974947) (lf 5682272791614206427148) (lf 974947) (lf 974947)) (lf 918834388870463542)) (node (node (lf 516123) (lf 119853881704500) (lf 516123) (lf 516123)) (node (lf 121510062301325) (lf 1130488178260787212) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581)) (lf 774704903452196892)) (node (node (lf 1400875) (lf 105561169854522) (lf 1400875) (lf 1400875)) (node (lf 104576584816600607743361050) (lf 1103509463061299236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244331) (lf 8560054952304818077732) (lf 3244331) (lf 3244331)) (lf 10469670940))) (node (node (node (lf 1155211) (lf 125351037239336) (lf 1155211) (lf 1155211)) (node (lf 11585104751532957843482) (lf 139646433312840) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870068535266394278) (lf 6493929528659879837704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251)) (node (node (lf 1237141) (lf 100061195714612) (lf 1237141) (lf 1237141)) (node (lf 1026932878448541828) (lf 126451891093600) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023651) (lf 8781370831999322030092) (lf 2023651) (lf 2023651)) (lf 9060679752)) (node (node (lf 6644080675) (lf 983092) (lf 6644080675) (lf 6644080675)) (node (lf 16040714443) (lf 1130500273559961622) (lf 16040714443) (lf 16040714443)) (node (lf 141304358756543) (lf 7674755344256643710998) (lf 141304358756543) (lf 141304358756543)) (lf 1144000075715215388)) (node (node (lf 59926403915789) (lf 8053751866) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820749) (lf 1130512369530224682) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 8560081977201117233194) (lf 3359035) (lf 3359035)) (lf 126454307012636)))) (node (node (node (node (lf 1138821) (lf 4832264232) (lf 1138821) (lf 1138821)) (node (lf 106114751766673) (lf 868410) (lf 106114751766673) (lf 106114751766673)) (node (lf 1585320401323032608) (lf 134704134553680) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195211) (lf 1071984267011932264) (lf 3195211) (lf 3195211))) (node (node (lf 1187979) (lf 94564442865708) (lf 1187979) (lf 1187979)) (node (lf 175926223028272) (lf 9371981929517390020684) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930565173291) (lf 6272631650169745866760) (lf 59930565173291) (lf 59930565173291)) (lf 774704907143184412)) (node (node (lf 981870491076804746) (lf 981890277923356724) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 57729796874249) (lf 138001460928574) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523800631) (lf 7305604288900155785236) (lf 8523800631) (lf 8523800631)) (lf 139647037456480)) (node (node (lf 125905692565637) (lf 100062001266742) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728659) (lf 1130514567479771162) (lf 1728659) (lf 1728659)) (node (lf 3416479) (lf 7674701303260138422298) (lf 3416479) (lf 3416479)) (lf 1144000075715264540))) (node (node (node (lf 1409359877) (lf 125351036928040) (lf 1409359877) (lf 1409359877)) (node (lf 11363716796102272647188) (lf 12885590080) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 107598678076773038304280612) (lf 1130525565549002822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440987)) (node (node (lf 7674638256168252833928) (lf 105564659515436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9445602264933327044768) (lf 125351439925332) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906676909) (lf 8560172030501967134728) (lf 15906676909) (lf 15906676909)) (lf 94567328546860)) (node (node (lf 121506572181645) (lf 1026932871938015284) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336231399437) (lf 1130507969201946632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007675) (lf 936849887495585812) (lf 1007675) (lf 1007675)) (lf 85767544438812)) (node (node (lf 22542605918217) (lf 9371972910223507357750) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630359) (lf 1130525562998865952) (lf 1630359) (lf 1630359)) (node (lf 3391773) (lf 7674701306558673305632) (lf 3391773) (lf 3391773)) (lf 1144000075715379228))) (node (node (node (lf 13221666949) (lf 13690830888) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 13690830920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108608643271) (lf 6272523563778688778248) (lf 128108608643271) (lf 128108608643271)) (lf 3457387)) (node (node (lf 46732801122309) (lf 1026915281094344748) (lf 46732801122309) (lf 46732801122309)) (node (lf 42336097181763) (lf 1035947768177016922) (lf 42336097181763) (lf 42336097181763)) (node (lf 1007699) (lf 828747003226963980) (lf 1007699) (lf 1007699)) (lf 100064887128118)) (node (node (lf 778303) (lf 786484) (lf 778303) (lf 778303)) (node (lf 8707854109071898132676) (lf 1130496974353940492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007261) (lf 7674638250666331865110) (lf 2007261) (lf 2007261)) (lf 94568469331996)) (node (node (lf 1342130966965354539) (lf 981896874993221690) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 9224371956933029675162) (lf 134702523793446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211569) (lf 936849888569327652) (lf 3211569) (lf 3211569)) (lf 8412697168098940895260))) (node (node (node (lf 1155085) (lf 139646433230888) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 112156629172300) (lf 12684992669) (lf 12684992669)) (node (lf 66527500755045) (lf 7453160220494521352200) (lf 66527500755045) (lf 66527500755045)) (lf 3187075)) (node (node (lf 1515671) (lf 12214255668) (lf 1515671) (lf 1515671)) (node (lf 179225227747394) (lf 983136) (lf 179225227747394) (lf 179225227747394)) (node (lf 2056403) (lf 828755799320117260) (lf 2056403) (lf 2056403)) (lf 981896878281670732)) (node (node (lf 12013838499) (lf 100061195747382) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 1103489670912180246) (lf 1712209) (lf 1712209)) (node (lf 9445881521099734106334) (lf 6272613645666841002010) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 8043600157037493141532)) (node (node (lf 97318390292621) (lf 119853881704506) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832853149) (lf 1130534359763107882) (lf 14832853149) (lf 14832853149)) (node (lf 3506491) (lf 1044936280431722544) (lf 3506491) (lf 3506491)) (lf 85769960898588)))) (node (node (node (node (lf 1138823) (lf 6442876968) (lf 1138823) (lf 1138823)) (node (lf 12886352016) (lf 17046683706) (lf 12886352016) (lf 12886352016)) (node (lf 7181492323) (lf 127555697860712) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 8560289157077627813956) (lf 3211601) (lf 3211601))) (node (node (lf 1695879) (lf 1144008871808237612) (lf 1695879) (lf 1695879)) (node (lf 106115691389105) (lf 139651667968076) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609034) (lf 6494019600652427411464) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85770967253020)) (node (node (lf 18143888236557) (lf 105560230330420) (lf 18143888236557) (lf 18143888236557)) (node (lf 1486246157188948034) (lf 1130485978969063432) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 17114783927) (lf 6272613642368306118676) (lf 17114783927) (lf 17114783927)) (lf 15436177510)) (node (node (lf 125355399856260) (lf 100063611879478) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132995510293) (lf 1103472079396962336) (lf 51132995510293) (lf 51132995510293)) (node (lf 3178761) (lf 7674584212968361459744) (lf 3178761) (lf 3178761)) (lf 864776896805077020))) (node (node (node (lf 2483134469) (lf 139646432919592) (lf 2483134469) (lf 2483134469)) (node (lf 65424633159703) (lf 119859653066816) (lf 65424633159703) (lf 65424633159703)) (node (lf 128108474425509) (lf 1130525565817438282) (lf 128108474425509) (lf 128108474425509)) (lf 3408225)) (node (node (lf 1812127763) (lf 918828889097732140) (lf 1812127763) (lf 1812127763)) (node (lf 5570601027) (lf 15435874388) (lf 5570601027) (lf 5570601027)) (node (lf 69826438324327) (lf 8560289124092278980616) (lf 69826438324327) (lf 69826438324327)) (lf 100064886702132)) (node (node (lf 8117414157133615939724) (lf 1144026463994478644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912724082885) (lf 1130512367248523272) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007709) (lf 5903651740395191353366) (lf 1007709) (lf 1007709)) (lf 85769020833820)) (node (node (lf 57727112241161) (lf 1144014369366818870) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568218308758) (lf 1130494776941264932) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195173) (lf 7674737335355692335136) (lf 3195173) (lf 3195173)) (lf 8486421093999130017820))) (node (node (node (lf 1368199) (lf 7114227752) (lf 1368199) (lf 1368199)) (node (lf 9076653868811560468630) (lf 14630469704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805324288199) (lf 5903624711100845686792) (lf 135805324288199) (lf 135805324288199)) (lf 3482023)) (node (node (lf 85771907383428) (lf 11543593004) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042054213) (lf 1144034160576118874) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 7674539165976971395084) (lf 679987) (lf 679987)) (lf 1138746)) (node (node (lf 10805813393) (lf 15301640244) (lf 10805813393) (lf 10805813393)) (node (lf 8707854107422429315212) (lf 1103509461450686476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1810621) (lf 1044936278686892054) (lf 1810621) (lf 1810621)) (lf 864776894657495068)) (node (node (lf 11476942986) (lf 13690830906) (lf 11476942986) (lf 11476942986)) (node (lf 1810525) (lf 1130514568285077542) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 828759099599880230) (lf 3424565) (lf 3424565)) (lf 1035913683048071196))) (node (node (node (lf 95118293082253) (lf 1144039658134208552) (lf 95118293082253) (lf 95118293082253)) (node (lf 69823350956091) (lf 112158239785036) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500738633) (lf 5903651732698609958920) (lf 66527500738633) (lf 66527500738633)) (lf 3416479)) (node (node (lf 12416458889) (lf 4832313396) (lf 12416458889) (lf 12416458889)) (node (lf 15503777987) (lf 15301689444) (lf 15503777987) (lf 15503777987)) (node (lf 1728691) (lf 882806691430170636) (lf 1728691) (lf 1728691)) (lf 1106004)) (node (node (lf 15235080355) (lf 100063611666486) (lf 15235080355) (lf 15235080355)) (node (lf 184724396580940) (lf 1130525562327777302) (lf 184724396580940) (lf 184724396580940)) (node (lf 9408965512754617893054) (lf 7453205266386399789082) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 100066027552796)) (node (node (lf 103915460010125) (lf 125351037239354) (lf 103915460010125) (lf 103915460010125)) (node (lf 69825498701915) (lf 1103490772168654896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408193) (lf 1044939579503476798) (lf 3408193) (lf 3408193)) (lf 819749693805658152)))) (node (node (node (node (lf 1204363) (lf 100059450884136) (lf 1204363) (lf 1204363)) (node (lf 3557187619) (lf 918839882737614912) (lf 3557187619) (lf 3557187619)) (node (lf 15504007363) (lf 1130517868430622782) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 11879456909) (lf 100067101294636) (lf 11879456909) (lf 11879456909)) (node (lf 106115557105825) (lf 14630469716) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742821) (lf 882806691161735176) (lf 7315742821) (lf 7315742821)) (lf 85771235967004)) (node (node (lf 10478164982626875817996) (lf 119852807815220) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 927853687049044106) (lf 1130493675550572552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1693419988264583272) (lf 7453205263087864905748) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1106040)) (node (node (lf 1324087979945549858) (lf 119858981978166) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12544308438262509764628) (lf 134702523744288) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3326217) (lf 7305676353091263610912) (lf 3326217) (lf 3326217)) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 105560230330408) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 1035933475465379904) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003074085041039229124) (lf 1130534362313244752) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539297)) (node (node (lf 10403111059) (lf 94565114216492) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 983124) (lf 14161584323) (lf 14161584323)) (node (lf 16040902862) (lf 828743704692031500) (lf 16040902862) (lf 16040902862)) (lf 125353654517812)) (node (node (lf 270359) (lf 688180) (lf 270359) (lf 270359)) (node (lf 112713566560397) (lf 1130525561388253192) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 7674566193072293806102) (lf 2056429) (lf 2056429)) (lf 774704901304713244)) (node (node (lf 57727649128457) (lf 105558753935418) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232909840411) (lf 134702523777060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 6272640672762163413028) (lf 3211559) (lf 3211559)) (lf 981870486714220572))) (node (node (node (lf 145140366778372) (lf 1035947767908483112) (lf 145140366778372) (lf 145140366778372)) (node (lf 34638576050203) (lf 15301640264) (lf 34638576050203) (lf 34638576050203)) (node (lf 127008828350631) (lf 5682272789415183171592) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 1499287) (lf 139649520484396) (lf 1499287) (lf 1499287)) (node (lf 125907840311429) (lf 15301640288) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007267) (lf 7010483400919983849484) (lf 2007267) (lf 2007267)) (lf 9328820296)) (node (node (lf 105563922071696) (lf 126451891093556) (lf 105563922071696) (lf 105563922071696)) (node (lf 14966989007) (lf 1130491477466808342) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902529118) (lf 7674728322658879438870) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 85768349843484)) (node (node (lf 59926672416811) (lf 6443139130) (lf 59926672416811) (lf 59926672416811)) (node (lf 6241869853) (lf 1130531060959739942) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 936849888703545382) (lf 3359031) (lf 3359031)) (lf 1144000075715575836))) (node (node (node (lf 112710479093893) (lf 868392) (lf 112710479093893) (lf 112710479093893)) (node (lf 140200686117047) (lf 1026932871938179148) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638249700) (lf 7010483398720960593928) (lf 15638249700) (lf 15638249700)) (lf 3539325)) (node (node (lf 828750302433935496) (lf 6442926132) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 57729259987013) (lf 15436021862) (lf 57729259987013) (lf 57729259987013)) (node (lf 958549) (lf 1044936278015803404) (lf 958549) (lf 958549)) (lf 14630871130)) (node (node (lf 1351717) (lf 864791192066850870) (lf 1351717) (lf 1351717)) (node (lf 114912791199888) (lf 1103472078994309146) (lf 114912791199888) (lf 114912791199888)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075)) (lf 918820090991296540)) (node (node (lf 8707655931444491223180) (lf 8053850170) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 17114587355) (lf 1130517867491098672) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 1044942878038360132) (lf 3547567) (lf 3547567)) (lf 1026915279751708712))))) (node (node (node (node (node (lf 548899) (lf 1144008871808172072) (lf 548899) (lf 548899)) (node (lf 35737416605737) (lf 126450951569466) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332689952801) (lf 138001461477438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 1044946176573243466) (lf 3293511) (lf 3293511))) (node (node (lf 7527046280383705464964) (lf 94562832252972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 17047216310) (lf 1026932872340865100) (lf 17047216310) (lf 17047216310)) (node (lf 61030211084363) (lf 8191075019440519381000) (lf 61030211084363) (lf 61030211084363)) (lf 3506559)) (node (node (lf 120407060603027) (lf 139646432919604) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729796874309) (lf 17046683768) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147495) (lf 6272586620770541846548) (lf 8121147495) (lf 8121147495)) (lf 1106016)) (node (node (lf 55528894341157) (lf 8412634131997808754742) (lf 55528894341157) (lf 55528894341157)) (node (lf 12470404363979179180050) (lf 138001058578458) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3293443) (lf 1044936278955327514) (lf 3293443) (lf 3293443)) (lf 85769020981276))) (node (node (node (lf 1597603) (lf 5637619752) (lf 1597603) (lf 1597603)) (node (lf 29140480991253) (lf 1026926274868314176) (lf 29140480991253) (lf 29140480991253)) (node (lf 57731139018789) (lf 1103490773510832196) (lf 57731139018789) (lf 57731139018789)) (lf 3539285)) (node (node (lf 11879587985) (lf 864785692898099244) (lf 11879587985) (lf 11879587985)) (node (lf 9445602264933595545776) (lf 786516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315497005) (lf 1071957875511640072) (lf 7315497005) (lf 7315497005)) (lf 9060483112)) (node (node (lf 121506572230797) (lf 139646433034292) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535388921925) (lf 1130500272620437512) (lf 44535388921925) (lf 44535388921925)) (node (lf 1040507) (lf 8781397857995132813332) (lf 1040507) (lf 1040507)) (lf 85765396955164)) (node (node (lf 126455045701766) (lf 8486529194683838267446) (lf 126455045701766) (lf 126455045701766)) (node (lf 2023647) (lf 1130512368859136032) (lf 2023647) (lf 2023647)) (node (lf 3326221) (lf 1044936279357980704) (lf 3326221) (lf 3326221)) (lf 1035913683047874588))) (node (node (node (lf 11074117765) (lf 112156629106728) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 1144019866925072448) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 46732801122323) (lf 11543511084) (lf 46732801122323) (lf 46732801122323)) (node (lf 15235375299) (lf 119854821277786) (lf 15235375299) (lf 15235375299)) (node (lf 974931) (lf 7674521151578461880332) (lf 974931) (lf 974931)) (lf 100064886947894)) (node (node (lf 778267) (lf 14630469684) (lf 778267) (lf 778267)) (node (lf 130306155323533) (lf 1130491476795719692) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105565) (lf 7305658333195195957270) (lf 2105565) (lf 2105565)) (lf 8043555121041219354652)) (node (node (lf 58827831877675) (lf 7114129466) (lf 58827831877675) (lf 58827831877675)) (node (lf 122610245001371) (lf 1130496976098770982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 828759099465662500) (lf 3309867) (lf 3309867)) (lf 85769960718364))) (node (node (node (lf 1269899) (lf 7114326056) (lf 1269899) (lf 1269899)) (node (lf 11585104749883086422042) (lf 983112) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076843046387410583718) (lf 828744803935240200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473785)) (node (node (lf 12416458903) (lf 100062001020980) (lf 12416458903) (lf 12416458903)) (node (lf 125358017388676) (lf 868448) (lf 125358017388676) (lf 125358017388676)) (node (lf 2023635) (lf 6272631652368769122316) (lf 2023635) (lf 2023635)) (lf 139647037456456)) (node (node (lf 2886000675) (lf 17046683700) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388927) (lf 8191291199919214952470) (lf 140204310388927) (lf 140204310388927)) (lf 819740897981153308)) (node (node (lf 11068532859376786292772) (lf 139646433132602) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6241820701) (lf 1130517867088445482) (lf 6241820701) (lf 6241820701)) (node (lf 3391803) (lf 891813892698193962) (lf 3391803) (lf 3391803)) (lf 1035913684256079900)))) (node (node (node (node (lf 1204357) (lf 112155286732840) (lf 1204357) (lf 1204357)) (node (lf 105564995944592) (lf 8053932090) (lf 105564995944592) (lf 105564995944592)) (node (lf 1859683) (lf 138002669437008) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 7674737355146901635140) (lf 3244363) (lf 3244363))) (node (node (lf 1187975) (lf 94565113954348) (lf 1187975) (lf 1187975)) (node (lf 175926223028256) (lf 13691076684) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930564976683) (lf 828752500516749320) (lf 59930564976683) (lf 59930564976683)) (lf 85771235524636)) (node (node (lf 119857170497674) (lf 105559559241780) (lf 119857170497674) (lf 119857170497674)) (node (lf 1663051) (lf 134705744666728) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647)) (lf 125353654567012)) (node (node (lf 94569074278532) (lf 1026920777310175286) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 1130517866014703642) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 7674737332057157451802) (lf 3449251) (lf 3449251)) (lf 7527136358968959959068))) (node (node (node (lf 2483101701) (lf 126450682773544) (lf 2483101701) (lf 2483101701)) (node (lf 1387172460461588500) (lf 105561170018368) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 107598678058756990325784612) (lf 1103509465343000646) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490139)) (node (node (lf 1543675923) (lf 11543314476) (lf 1543675923) (lf 1543675923)) (node (lf 9445602263833815416992) (lf 15301640276) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906480301) (lf 7674737322161552801800) (lf 15906480301) (lf 15906480301)) (lf 819749699509993516)) (node (node (lf 6936696433977169445004) (lf 112157300195380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535388872717) (lf 1103489669972656136) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089211) (lf 7674728321559367811092) (lf 2089211) (lf 2089211)) (lf 981870486713860124)) (node (node (lf 57727112241189) (lf 9371981917422762115126) (lf 57727112241189) (lf 57727112241189)) (node (lf 2023575) (lf 1103509462792863776) (lf 2023575) (lf 2023575)) (node (lf 3440925) (lf 7305793446681575456800) (lf 3440925) (lf 3440925)) (lf 918820091528314908))) (node (node (node (lf 13221798021) (lf 119852807913512) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 6443139144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108608643239) (lf 828739306377019400) (lf 128108608643239) (lf 128108608643239)) (lf 3244397)) (node (node (lf 10182981046450943836164) (lf 9371972904725949218860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 46734143692867) (lf 126458467762266) (lf 46734143692867) (lf 46734143692867)) (node (lf 1007667) (lf 7010456379322219577356) (lf 1007667) (lf 1007667)) (lf 12214951990)) (node (node (lf 1318945) (lf 8053850164) (lf 1318945) (lf 1318945)) (node (lf 8117504253868195217548) (lf 1103478675124649996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007229) (lf 882806692101259286) (lf 2007229) (lf 2007229)) (lf 774704905868115996)) (node (node (lf 1342130966965346338) (lf 1026932871938015290) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 9224371956933029609626) (lf 138001058676774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309873) (lf 1044936279626416164) (lf 3309873) (lf 3309873)) (lf 119857237147676))) (node (node (node (lf 1206988891270258692) (lf 1035953265466703912) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564735) (lf 1026932871938080844) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 7674521149379438624776) (lf 57731273498665) (lf 57731273498665)) (lf 3219847)) (node (node (lf 1319061) (lf 100063611633716) (lf 1319061) (lf 1319061)) (node (lf 1468229558448218178) (lf 17046683744) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2056371) (lf 8560054939110678544396) (lf 2056371) (lf 2056371)) (lf 112159515033676)) (node (node (lf 15235063971) (lf 100062001053750) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 1103490770423824406) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445881521099734106302) (lf 828750302701420570) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 819740900531290140)) (node (node (lf 95119232770189) (lf 14630469690) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738461) (lf 138001058758704) (lf 14832738461) (lf 14832738461)) (node (lf 3522875) (lf 882809992917844030) (lf 3522875) (lf 3522875)) (lf 10469965852)))) (node (node (node (node (lf 1204359) (lf 426024) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 139646433427514) (lf 1466419) (lf 1466419)) (node (lf 15504023779) (lf 138004682702958) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 8560226107782356140102) (lf 3244369) (lf 3244369))) (node (node (lf 113259362467974) (lf 819749695013699628) (lf 113259362467974) (lf 113259362467974)) (node (lf 106115691389089) (lf 1144026463994839116) (lf 106115691389089) (lf 106115691389089)) (node (lf 109412288176133265261609002) (lf 7010528434717234380808) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 85771235786780)) (node (node (lf 15944730714125) (lf 12885426228) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 1130488177992351752) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 828750302298767380) (lf 2023655) (lf 2023655)) (lf 1138794)) (node (node (lf 125355869642884) (lf 1144014369366638646) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308438262509879364) (lf 1130493677161185312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3211529) (lf 828753601639006240) (lf 3211529) (lf 3211529)) (lf 8412580074508629049372))) (node (node (node (lf 4630618117) (lf 105558753935400) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578662) (lf 12885688384) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 125909316706469) (lf 1103509465611436106) (lf 125909316706469) (lf 125909316706469)) (lf 3440993)) (node (node (lf 10403094675) (lf 112161729380396) (lf 10403094675) (lf 10403094675)) (node (lf 5033746499) (lf 126451891093588) (lf 5033746499) (lf 5033746499)) (node (lf 201219084509286) (lf 5534689831825006821388) (lf 201219084509286) (lf 201219084509286)) (lf 112159514787892)) (node (node (lf 8117414155484147122316) (lf 119852807913524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912724082829) (lf 1130514566271811592) (lf 114912724082829) (lf 114912724082829)) (node (lf 893021) (lf 7305604289999667413014) (lf 893021) (lf 893021)) (lf 10469310492)) (node (node (lf 26940786647049) (lf 12214796342) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794139) (lf 1130496975964553252) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 8191246169420499304480) (lf 3227941) (lf 3227941)) (lf 112160655638556))) (node (node (node (lf 1630343) (lf 688168) (lf 1630343) (lf 1630343)) (node (lf 12953526455) (lf 7114326088) (lf 12953526455) (lf 12953526455)) (node (lf 128108608413863) (lf 6272559592575707807752) (lf 128108608413863) (lf 128108608413863)) (lf 3359091)) (node (node (lf 1237015) (lf 94566053920812) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 14630715482) (lf 55531042086981) (lf 55531042086981)) (node (lf 111830139851395718072385586) (lf 8781343810401557757964) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 105562176749632)) (node (node (lf 12953329821) (lf 125352379449396) (lf 12953329821) (lf 12953329821)) (node (lf 8707854109071898083468) (lf 1130496974890811412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445858999802391134396) (lf 7305766419586253045782) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 918820090991247388)) (node (node (lf 1417261) (lf 112158239719482) (lf 1417261) (lf 1417261)) (node (lf 6510321755) (lf 1130517866820010022) (lf 6510321755) (lf 6510321755)) (node (lf 3473717) (lf 882806693175001126) (lf 3473717) (lf 3473717)) (lf 85769021292572))) (node (node (node (lf 112710479126669) (lf 126450951569448) (lf 112710479126669) (lf 112710479126669)) (node (lf 69823350956087) (lf 1144026463994544204) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500738601) (lf 6051252706886319079432) (lf 66527500738601) (lf 66527500738601)) (lf 3441021)) (node (node (lf 1319049) (lf 112155286782004) (lf 1319049) (lf 1319049)) (node (lf 15503843527) (lf 15301804132) (lf 15503843527) (lf 15503843527)) (node (lf 9224480056518695862450) (lf 891813890684928012) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1138772)) (node (node (lf 12013887651) (lf 864791189650931766) (lf 12013887651) (lf 12013887651)) (node (lf 14027440332) (lf 1103509462121775126) (lf 14027440332) (lf 14027440332)) (node (lf 17249067201) (lf 7674566195271317061658) (lf 17249067201) (lf 17249067201)) (lf 819740902141902876)) (node (node (lf 130303739076749) (lf 126450683084858) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510338139) (lf 1130512369932877872) (lf 6510338139) (lf 6510338139)) (node (lf 3440961) (lf 891820490707484740) (lf 3440961) (lf 3440961)) (lf 94561892663336)))) (node (node (node (node (lf 1335435) (lf 100060390408232) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 918839883542921280) (lf 3959873587) (lf 3959873587)) (node (lf 15504007331) (lf 1130525565012131902) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 14026940557) (lf 918828887084318764) (lf 14026940557) (lf 14026940557)) (node (lf 106115288670369) (lf 119854821228628) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742797) (lf 891813890416492552) (lf 7315742797) (lf 7315742797)) (lf 10470121500)) (node (node (lf 10478164982626875768844) (lf 6443040820) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 981897982156300426) (lf 1103473177297993736) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1693419988264583272) (lf 7674566191972782178324) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1138808)) (node (node (lf 1324114368224616482) (lf 1026920777310273590) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1827027) (lf 138001058627616) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 7305703374689027883040) (lf 3178765) (lf 3178765)) (lf 864776898415689756))) (node (node (node (lf 9463472261) (lf 12885426216) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 12885770304) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003074085041039229092) (lf 1103509466953613406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391845)) (node (node (lf 12013756563) (lf 11543412780) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 17046683732) (lf 15235326147) (lf 15235326147)) (node (lf 17047609550) (lf 7010429357724455305228) (lf 17047609550) (lf 17047609550)) (lf 9329000500)) (node (node (lf 516129) (lf 8053751860) (lf 516129) (lf 516129)) (node (lf 121509793849485) (lf 1103509461182251016) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056413) (lf 8560009908611962896406) (lf 2056413) (lf 2056413)) (lf 6715389547731715719196)) (node (node (lf 10920940892388331929636) (lf 105559559241786) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 104576584825608357357961290) (lf 138001058660388) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309863) (lf 828753601907441700) (lf 3309863) (lf 3309863)) (lf 85768350105628))) (node (node (node (lf 1188989886728839172) (lf 119853881704488) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 32439015923739) (lf 15435874376) (lf 32439015923739) (lf 32439015923739)) (node (lf 135805726941383) (lf 5903633718300100444168) (lf 135805726941383) (lf 135805726941383)) (lf 3375481)) (node (node (lf 12282159251) (lf 100059450884148) (lf 12282159251) (lf 12282159251)) (node (lf 125358017388738) (lf 125352379449440) (lf 125358017388738) (lf 125358017388738)) (node (lf 2007251) (lf 7305631306099873546252) (lf 2007251) (lf 2007251)) (lf 9329000520)) (node (node (lf 1335331) (lf 868404) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 1130493676490096662) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902529086) (lf 7674737329858134196246) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1026906483658752028)) (node (node (lf 24741897609229) (lf 125351037141050) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510321749) (lf 1130500274902138922) (lf 6510321749) (lf 6510321749)) (node (lf 3408183) (lf 999900283486847014) (lf 3408183) (lf 3408183)) (lf 8486529180390187106332))) (node (node (node (lf 112711552835717) (lf 983080) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886466742) (lf 112157300359244) (lf 12886466742) (lf 12886466742)) (node (lf 15638249700) (lf 7231844327605877866504) (lf 15638249700) (lf 15638249700)) (lf 3359103)) (node (node (lf 1269787) (lf 125351036928052) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 139653412798566) (lf 40136939708425) (lf 40136939708425)) (node (lf 958517) (lf 5682272796012252938260) (lf 958517) (lf 958517)) (lf 1144034161448697946)) (node (node (lf 55528894275619) (lf 12214403126) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027440272) (lf 1130493676758532122) (lf 14027440272) (lf 14027440272)) (node (lf 3195139) (lf 6494019610548032061466) (lf 3195139) (lf 3195139)) (lf 85767544586268)) (node (node (lf 8707709976289488486540) (lf 139646433230906) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140202699612367) (lf 1130525564072607792) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178821) (lf 936857586492899398) (lf 3178821) (lf 3178821)) (lf 1035922479140667432))))) (node (node (node (node (node (lf 1161964990027153412) (lf 100059182432296) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1369129474381414440) (lf 15435874362) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1585320401457348688) (lf 138001998348358) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3342663) (lf 1044949475108126800) (lf 3342663) (lf 3342663))) (node (node (lf 7527046286980976582794) (lf 918828887084269612) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1581121) (lf 125358016593996) (lf 1581121) (lf 1581121)) (node (lf 61030211084331) (lf 8560009900915381501960) (lf 61030211084331) (lf 61030211084331)) (lf 3539327)) (node (node (lf 85772310036618) (lf 918839882200645684) (lf 85772310036618) (lf 85772310036618)) (node (lf 44535120437257) (lf 137999716098084) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 828747003763834900) (lf 8121147447) (lf 8121147447)) (lf 1138784)) (node (node (lf 88255274378863047984037892) (lf 112162400469046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794259) (lf 1130507970409906202) (lf 1794259) (lf 1794259)) (node (lf 3318163) (lf 7231979445490303877146) (lf 3318163) (lf 3318163)) (lf 10469457948))) (node (node (node (lf 7158066364012550996100) (lf 119852807700520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461703204) (lf 1035933474257272896) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 59930162274341) (lf 1103509465208782916) (lf 59930162274341) (lf 59930162274341)) (lf 3359067)) (node (node (lf 14027071633) (lf 8412580083304722071596) (lf 14027071633) (lf 14027071633)) (node (lf 9445602264933595545760) (lf 8053850196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429720636300764741676) (lf 7305793433487435923464) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1138728)) (node (node (lf 103914654638221) (lf 112155823800372) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535388921869) (lf 134702523547656) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007723) (lf 855785094202769428) (lf 1007723) (lf 1007723)) (lf 864776894657396764)) (node (node (lf 126456052375686) (lf 1026920777712959542) (lf 126456052375686) (lf 126456052375686)) (node (lf 1826967) (lf 1130514567882424352) (lf 1826967) (lf 1826967)) (node (lf 3195157) (lf 7231979448788838760480) (lf 3195157) (lf 3195157)) (lf 85769021095964))) (node (node (node (lf 13221601413) (lf 1026932871938015272) (lf 13221601413) (lf 13221601413)) (node (lf 105015642742935) (lf 112155823800392) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029808136231) (lf 5682227753418909384712) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 29139004465157) (lf 1026915280154820652) (lf 29139004465157) (lf 29139004465157)) (node (lf 8338874188302428700867) (lf 1026940568922259546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974899) (lf 6125012663782550487052) (lf 974899) (lf 974899)) (lf 981884783653765174)) (node (node (lf 516119) (lf 1144034160575987764) (lf 516119) (lf 516119)) (node (lf 121509793800333) (lf 1103472078054785036) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105533) (lf 7674593214670058078230) (lf 2105533) (lf 2105533)) (lf 8412490002516081475612)) (node (node (lf 1342104577746755618) (lf 589882) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 8560081973902582349860) (lf 3457325) (lf 3457325)) (lf 1144000075715477532))) (node (node (node (lf 1400971) (lf 786472) (lf 1400971) (lf 1400971)) (node (lf 12953559213) (lf 17046683720) (lf 12953559213) (lf 12953559213)) (node (lf 9076870067985174806694) (lf 7231799291609604079624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 1319063) (lf 1026920777309929524) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 8053932128) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 8560027917512914272268) (lf 2023603) (lf 2023603)) (lf 139647305891912)) (node (node (lf 11208532131) (lf 139646433427508) (lf 11208532131) (lf 11208532131)) (node (lf 16040714439) (lf 138001058545686) (lf 16040714439) (lf 16040714439)) (node (lf 140204310257855) (lf 8560226081394077073430) (lf 140204310257855) (lf 140204310257855)) (lf 7084369465202851627036)) (node (node (lf 11068532859376786243596) (lf 119853210615866) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6241755165) (lf 1130525563669954602) (lf 6241755165) (lf 6241755165)) (node (lf 3440955) (lf 1044936280029069354) (lf 3440955) (lf 3440955)) (lf 9371981903129110954012)))) (node (node (node (node (lf 1335429) (lf 5637570600) (lf 1335429) (lf 1335429)) (node (lf 12886352044) (lf 139646433312826) (lf 12886352044) (lf 12886352044)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 8560181070686570725444) (lf 3293515) (lf 3293515))) (node (node (lf 1695889) (lf 11543150636) (lf 1695889) (lf 1695889)) (node (lf 1441187619047604256) (lf 1144026463994724428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076801067) (lf 6272640657369000624136) (lf 61030076801067) (lf 61030076801067)) (lf 819740903416971292)) (node (node (lf 1286173) (lf 1026926274868150324) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 1103458883646619656) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114783975) (lf 7674539170375017906196) (lf 17114783975) (lf 17114783975)) (lf 15301959780)) (node (node (lf 125355869642914) (lf 100062672355382) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569875) (lf 1130525562596212762) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 6272631663363885400096) (lf 3547567) (lf 3547567)) (lf 864776895999770652))) (node (node (node (lf 4630585349) (lf 7114014760) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1144019866924777536) (lf 1499191) (lf 1499191)) (node (lf 107598678076771388835266596) (lf 1130534361642156102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539291)) (node (node (lf 1812111379) (lf 918828887621337132) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 125352379449428) (lf 4765294659) (lf 4765294659)) (node (lf 130307430383788) (lf 8560181037701221892104) (lf 130307430383788) (lf 130307430383788)) (lf 94567060471852)) (node (node (lf 8117288054694580748428) (lf 13690830900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928820162573) (lf 1130511267736879112) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056411) (lf 7674737328758622568468) (lf 2056411) (lf 2056411)) (lf 85768349745180)) (node (node (lf 26940786663433) (lf 12214681654) (lf 26940786663433) (lf 26940786663433)) (node (lf 14967005335) (lf 1130531060557086752) (lf 14967005335) (lf 14967005335)) (node (lf 3490077) (lf 7674728328156437577760) (lf 3490077) (lf 3490077)) (lf 918820092333621276))) (node (node (node (lf 1122439) (lf 6443139112) (lf 1122439) (lf 1122439)) (node (lf 9076626847213796245654) (lf 125351037141064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131407277777095) (lf 5534689829625983565832) (lf 131407277777095) (lf 131407277777095)) (lf 3285391)) (node (node (lf 10537312403) (lf 126455380754476) (lf 10537312403) (lf 10537312403)) (node (lf 46734412161093) (lf 14630600794) (lf 46734412161093) (lf 46734412161093)) (node (lf 811091) (lf 7305604284502109274124) (lf 811091) (lf 811091)) (lf 119856096297018)) (node (node (lf 6510092321) (lf 139646433230900) (lf 6510092321) (lf 6510092321)) (node (lf 8707800064226900869260) (lf 1130500272888872972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941725) (lf 891813891356016662) (lf 1941725) (lf 1941725)) (lf 819740897712701468)) (node (node (lf 11544125578) (lf 1035940071326974010) (lf 11544125578) (lf 11544125578)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375413) (lf 6494019617145101828134) (lf 3375413) (lf 3375413)) (lf 981870488727535644))) (node (node (node (lf 1207006483456303108) (lf 15301640232) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 35738356244535) (lf 112157300260940) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755017) (lf 8191029983444245594120) (lf 66527500755017) (lf 66527500755017)) (lf 3375485)) (node (node (lf 12416360585) (lf 1144014369366392884) (lf 12416360585) (lf 12416360585)) (node (lf 179227241021511) (lf 139646433427552) (lf 179227241021511) (lf 179227241021511)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795)) (lf 13691347020)) (node (node (lf 11476983971) (lf 1026920777309962294) (lf 11476983971) (lf 11476983971)) (node (lf 1513262256791060552) (lf 1130512368188047382) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9445881521099733975230) (lf 7010483408616565243930) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8412535038512355262492)) (node (node (lf 97318390243469) (lf 119854821228602) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510666272924) (lf 1130507971886301232) (lf 121510666272924) (lf 121510666272924)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935)) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 8053489704) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 105559559307328) (lf 3691421747) (lf 3691421747)) (node (lf 15369789635) (lf 1130512370872401982) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 8560289163674697580624) (lf 3342673) (lf 3342673))) (node (node (lf 9731940489) (lf 8412535047308448284716) (lf 9731940489) (lf 9731940489)) (node (lf 106115691323553) (lf 119853210615892) (lf 106115691323553) (lf 106115691323553)) (node (lf 109412288167125515646877738) (lf 828759097586614280) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85770967449628)) (node (node (lf 18143888187405) (lf 105561169854516) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 1130491476527284232) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781943) (lf 7010483405318030360596) (lf 16577781943) (lf 16577781943)) (lf 9329115242)) (node (node (lf 1368103) (lf 981884780768084022) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879316) (lf 1130494776672829472) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3227913) (lf 7305658338692754096160) (lf 3227913) (lf 3227913)) (lf 8486367050803601473564))) (node (node (node (lf 2483200005) (lf 105559559241768) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578646) (lf 105561170116672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108474179749) (lf 1130525566220091472) (lf 128108474179749) (lf 128108474179749)) (lf 3490145)) (node (node (lf 12013707411) (lf 981879282807242796) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 868436) (lf 13356277955) (lf 13356277955)) (node (lf 140203773452495) (lf 5903624713299868942348) (lf 140203773452495) (lf 140203773452495)) (lf 9328820276)) (node (node (lf 8117414157133615890572) (lf 6443139124) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 121509793849541) (lf 1103496267042521096) (lf 121509793849541) (lf 121509793849541)) (node (lf 1711434936395595868) (lf 7674539171474529533974) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 85769960357916)) (node (node (lf 57727649128485) (lf 139650191573046) (lf 57727649128485) (lf 57727649128485)) (node (lf 51133398278219) (lf 1103478676735262756) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260709) (lf 8560181050895361425440) (lf 3260709) (lf 3260709)) (lf 918820093944234012))) (node (node (node (lf 1122313) (lf 139646433132584) (lf 1122313) (lf 1122313)) (node (lf 12886417590) (lf 786504) (lf 12886417590) (lf 12886417590)) (node (lf 131407143526599) (lf 828743704423596040) (lf 131407143526599) (lf 131407143526599)) (lf 3391859)) (node (node (lf 12282159251) (lf 1144008871808679980) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 139652607492186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023669) (lf 6272613637970259607564) (lf 2023669) (lf 2023669)) (lf 12886040640)) (node (node (lf 106113677893777) (lf 1144039658134208564) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027448523) (lf 1130507970007253012) (lf 14027448523) (lf 14027448523)) (node (lf 2089087) (lf 7674701301061115166742) (lf 2089087) (lf 2089087)) (lf 85767544537116)) (node (node (lf 26941055131685) (lf 1144026463994478650) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241869909) (lf 1130525563401519142) (lf 6241869909) (lf 6241869909)) (node (lf 3506485) (lf 891813892429758502) (lf 3506485) (lf 3506485)) (lf 10469769244))) (node (node (node (lf 112711552868493) (lf 15435874344) (lf 112711552868493) (lf 112711552868493)) (node (lf 69823216705591) (lf 981896875395989580) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139051561) (lf 6125039683181291503624) (lf 57731139051561) (lf 57731139051561)) (lf 3473789)) (node (node (lf 1515681) (lf 5637619764) (lf 1515681) (lf 1515681)) (node (lf 1035941177349128326) (lf 139653278580836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991349) (lf 909828289194442764) (lf 991349) (lf 991349)) (lf 119856096428122)) (node (node (lf 15235113123) (lf 8412580088802280210486) (lf 15235113123) (lf 15235113123)) (node (lf 114912791199888) (lf 1130534358420930582) (lf 114912791199888) (lf 114912791199888)) (node (lf 17249059008) (lf 8781370839695903424538) (lf 17249059008) (lf 17249059008)) (lf 9371765730346996776988)) (node (node (lf 6936768500368374268044) (lf 7114326074) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8523620447) (lf 1130514568956166192) (lf 8523620447) (lf 8523620447)) (node (lf 3506497) (lf 909834889216999492) (lf 3506497) (lf 3506497)) (lf 864785690750451752)))) (node (node (node (node (lf 1597579) (lf 1026920777309929512) (lf 1597579) (lf 1597579)) (node (lf 12282388643) (lf 112163071557696) (lf 12282388643) (lf 12282388643)) (node (lf 1876069) (lf 1103509464806129726) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 10805715081) (lf 94565114003500) (lf 10805715081) (lf 10805715081)) (node (lf 141300197695665) (lf 125351037239380) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742765) (lf 936849886690279432) (lf 7315742765) (lf 7315742765)) (lf 1144000076588236828)) (node (node (lf 88521223397517) (lf 125351037042740) (lf 88521223397517) (lf 88521223397517)) (node (lf 981896882577490058) (lf 1130494775062216712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 206716307161204) (lf 7674584206371291693076) (lf 206716307161204) (lf 206716307161204)) (lf 17046757502)) (node (node (lf 1324114369164140578) (lf 100062672453686) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1728711) (lf 1130507970812559392) (lf 1728711) (lf 1728711)) (node (lf 3195149) (lf 855785095008075808) (lf 3195149) (lf 3195149)) (lf 9371810766343270563868))) (node (node (node (lf 10000343173) (lf 589864) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091735) (lf 105561170198592) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003056068993060733092) (lf 1130534363252768862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424613)) (node (node (lf 14161240211) (lf 8486484153190006341676) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 139646433427540) (lf 13624729795) (lf 13624729795)) (node (lf 139654017630414) (lf 7305577262904345001996) (lf 139654017630414) (lf 139654017630414)) (lf 1138740)) (node (node (lf 778273) (lf 139646433132596) (lf 778273) (lf 778273)) (node (lf 121510062301381) (lf 1130531058946473992) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056381) (lf 6272631657866327261206) (lf 2056381) (lf 2056381)) (lf 774704901707366428)) (node (node (lf 10920940888539839889416) (lf 105560230330426) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 104576584825608357357961242) (lf 1130507971080994852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457321) (lf 6494019616045590200356) (lf 3457321) (lf 3457321)) (lf 1026906483659014172))) (node (node (node (lf 9731907717) (lf 14630469672) (lf 9731907717) (lf 9731907717)) (node (lf 11585104751532957909034) (lf 1144040757645852744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135805189808295) (lf 6051207670890045292552) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 10805764245) (lf 864791188308672564) (lf 10805764245) (lf 10805764245)) (node (lf 112163408068740) (lf 1144039658134208608) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007219) (lf 7453205258689818394636) (lf 2007219) (lf 2007219)) (lf 1105992)) (node (node (lf 2617548835) (lf 8053932084) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 1130494776001740822) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902398014) (lf 8191246163922941165590) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 10469408796)) (node (node (lf 59926403964965) (lf 7114227770) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510321741) (lf 138001058709546) (lf 6510321741) (lf 6510321741)) (node (lf 3424567) (lf 1044936279760633894) (lf 3424567) (lf 3424567)) (lf 125354795368476))) (node (node (node (lf 112711552966797) (lf 17046683688) (lf 112711552966797) (lf 112711552966797)) (node (lf 139650863194294) (lf 13690994764) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638249700) (lf 7305631303900850290696) (lf 15638249700) (lf 15638249700)) (lf 3383707)) (node (node (lf 3959660571) (lf 7114014772) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874311) (lf 983146) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 7305586274501646270484) (lf 2007269) (lf 2007269)) (lf 125353386082400)) (node (node (lf 29140078370853) (lf 918834385179476022) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027423888) (lf 1130494776270176282) (lf 14027423888) (lf 14027423888)) (node (lf 3227907) (lf 855785094605422618) (lf 3227907) (lf 3227907)) (lf 981870486714007580)) (node (node (lf 8707709974640019669132) (lf 125351439925306) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 17114587343) (lf 1103509463866605616) (lf 17114587343) (lf 17114587343)) (node (lf 3162439) (lf 999907981276201030) (lf 3162439) (lf 3162439)) (lf 94565113888808))))) (node (node (node (node (node (lf 1106053) (lf 105557411659816) (lf 1106053) (lf 1106053)) (node (lf 167129056116776) (lf 126451891093562) (lf 167129056116776) (lf 167129056116776)) (node (lf 1585320401457348640) (lf 138002266783818) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162443) (lf 1044957171689521246) (lf 3162443) (lf 3162443))) (node (node (lf 7527046286980775231620) (lf 94563637559340) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35738356162593) (lf 126457528238156) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930565173323) (lf 8781370829800298774536) (lf 59930565173323) (lf 59930565173323)) (lf 85771235426332)) (node (node (lf 119857237680266) (lf 105558753935412) (lf 119857237680266) (lf 119857237680266)) (node (lf 57729259970569) (lf 138000521404464) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800679) (lf 7010456383720266088468) (lf 8523800679) (lf 8523800679)) (lf 9060679776)) (node (node (lf 125905692565667) (lf 981884780365381686) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 1130512368456482842) (lf 1728707) (lf 1728707)) (node (lf 3326211) (lf 7305766421785276301338) (lf 3326211) (lf 3326211)) (lf 85769960505372))) (node (node (node (lf 872488965) (lf 6442926120) (lf 872488965) (lf 872488965)) (node (lf 1387172460461703188) (lf 105560230494272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 107598678076773038304280644) (lf 1130514570432561222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391835)) (node (node (lf 14027202705) (lf 864785693569187884) (lf 14027202705) (lf 14027202705)) (node (lf 9445602264933595480224) (lf 139646433230932) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676941) (lf 7674728314962298044424) (lf 15906676941) (lf 15906676941)) (lf 9060679720)) (node (node (lf 121506840682637) (lf 112156629106740) (lf 121506840682637) (lf 121506840682637)) (node (lf 59928551710789) (lf 138001058430984) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007707) (lf 891813891221798932) (lf 1007707) (lf 1007707)) (lf 918820090991149084)) (node (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (node (lf 2023623) (lf 1130517866417356832) (lf 2023623) (lf 2023623)) (node (lf 3277077) (lf 7305766425083811184672) (lf 3277077) (lf 3277077)) (lf 10469572636))) (node (node (node (lf 11074183301) (lf 112157300195368) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 112156629106760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563847118798886) (lf 5903588682303826657288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441003)) (node (node (lf 46732801187861) (lf 125355869110316) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 125358956118106) (lf 1613893) (lf 1613893)) (node (lf 1007715) (lf 6272586616372495335436) (lf 1007715) (lf 1007715)) (lf 100064618610742)) (node (node (lf 778263) (lf 125351037239348) (lf 778263) (lf 778263)) (node (lf 130305886822541) (lf 1130493675819008012) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007277) (lf 7305703369191469744150) (lf 2007277) (lf 2007277)) (lf 774704904928591900)) (node (node (lf 1342130966025822242) (lf 112155823800378) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 9224371956933029675210) (lf 1130500274633703462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801)) (lf 981870487116922908))) (node (node (node (lf 1663115) (lf 8053850152) (lf 1663115) (lf 1663115)) (node (lf 12953559197) (lf 981896874993287244) (lf 12953559197) (lf 12953559197)) (node (lf 1908841) (lf 7305586267904576503816) (lf 1908841) (lf 1908841)) (lf 3539321)) (node (node (lf 1237129) (lf 100062672109620) (lf 1237129) (lf 1237129)) (node (lf 56629748359235) (lf 139646433312864) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056419) (lf 828753600296828940) (lf 2056419) (lf 2056419)) (lf 112159514853452)) (node (node (lf 11476967587) (lf 918834384642457654) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 1130507970141470742) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 6125039693076896153626) (lf 140203773386943) (lf 140203773386943)) (lf 819740899725983772)) (node (node (lf 97318390292645) (lf 1035947767908483130) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832853197) (lf 1103509463463952426) (lf 14832853197) (lf 14832853197)) (node (lf 3473723) (lf 891813893100847152) (lf 3473723) (lf 3473723)) (lf 10469851164)))) (node (node (node (node (lf 1597573) (lf 119852807651368) (lf 1597573) (lf 1597573)) (node (lf 11879678096) (lf 983098) (lf 11879678096) (lf 11879678096)) (node (lf 7181475939) (lf 134705745166440) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 8560226106682844512324) (lf 3457357) (lf 3457357))) (node (node (lf 1695883) (lf 94566053478444) (lf 1695883) (lf 1695883)) (node (lf 175926222913568) (lf 13691191372) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 828753600028393480) (lf 61030076604459) (lf 61030076604459)) (lf 864776899690758172)) (node (node (lf 18143888236565) (lf 1035933474257109044) (lf 18143888236565) (lf 18143888236565)) (node (lf 1486237360156401730) (lf 1130480481410842632) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2089207) (lf 8781343814799604269076) (lf 2089207) (lf 2089207)) (lf 126453166194790)) (node (node (lf 1026915284114751620) (lf 12214501430) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132995625029) (lf 1130534358689366042) (lf 51132995625029) (lf 51132995625029)) (node (lf 3383707) (lf 7305649331493499338784) (lf 3383707) (lf 3383707)) (lf 8043645193033766928412))) (node (node (node (lf 1409392645) (lf 475176) (lf 1409392645) (lf 1409392645)) (node (lf 34638307581975) (lf 981890278326222912) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108474425541) (lf 1130517869235929162) (lf 128108474425541) (lf 128108474425541)) (lf 3318163)) (node (node (lf 5570207763) (lf 8412634126500250615852) (lf 5570207763) (lf 5570207763)) (node (lf 5033730115) (lf 1144039658134208596) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999)) (lf 11543863340)) (node (node (lf 8117414157133615939732) (lf 112158239719476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 100344827939109294114897932) (lf 1103490769484300296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007725) (lf 8560226080294565445652) (lf 1007725) (lf 1007725)) (lf 1026906483658653724)) (node (node (lf 57727649128487) (lf 100063612059702) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966907031) (lf 1130534359092019232) (lf 14966907031) (lf 14966907031)) (node (lf 3522845) (lf 8191237162221244547104) (lf 3522845) (lf 3522845)) (lf 8412634117704157593628))) (node (node (node (lf 1237127) (lf 125351037141032) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651826838) (lf 688200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131407277777063) (lf 5682263782215928414216) (lf 131407277777063) (lf 131407277777063)) (lf 3309935)) (node (node (lf 10537312389) (lf 9371981911925203976236) (lf 10537312389) (lf 10537312389)) (node (lf 55530505183301) (lf 119854821359706) (lf 55530505183301) (lf 55530505183301)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059)) (lf 9329000506)) (node (node (lf 53330676293661) (lf 125351439925300) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854109071898132620) (lf 1130507969470382092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941693) (lf 936849887629803542) (lf 1941693) (lf 1941693)) (lf 85765799706652)) (node (node (lf 94569476931722) (lf 112157300195386) (lf 94569476931722) (lf 94569476931722)) (node (lf 9224371956382669815962) (lf 1130512369261789222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391797) (lf 828755801064947750) (lf 3391797) (lf 3391797)) (lf 1026906483659112476))) (node (node (node (lf 1207006484530044932) (lf 125352379449384) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4362592315) (lf 13690896460) (lf 4362592315) (lf 4362592315)) (node (lf 66527500754985) (lf 8559964864919107715080) (lf 66527500754985) (lf 66527500754985)) (lf 3391869)) (node (node (lf 1515669) (lf 105557411708980) (lf 1515669) (lf 1515669)) (node (lf 179227241013314) (lf 126459138850916) (lf 179227241013314) (lf 179227241013314)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763)) (lf 9329000532)) (node (node (lf 12013854883) (lf 12214288438) (lf 12013854883) (lf 12013854883)) (node (lf 184723389907016) (lf 1130514567211335702) (lf 184723389907016) (lf 184723389907016)) (node (lf 9445881521099197104318) (lf 7305631313796454940698) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8486322014807327686684)) (node (node (lf 130304007577741) (lf 1144034160575987770) (lf 130304007577741) (lf 130304007577741)) (node (lf 1826911) (lf 1103489672657010736) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 936853188446388286) (lf 3375425) (lf 3375425)) (lf 1144000075715772444)))) (node (node (node (node (lf 1597575) (lf 139646432870440) (lf 1597575) (lf 1597575)) (node (lf 3959857203) (lf 12885491776) (lf 3959857203) (lf 3959857203)) (node (lf 15369789603) (lf 1130514569895690302) (lf 15369789603) (lf 15369789603)) (lf 3277139)) (node (node (lf 10805715085) (lf 819749697295401004) (lf 10805715085) (lf 10805715085)) (node (lf 106115557171377) (lf 1026940568519524436) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 855785093397463048) (lf 1941613) (lf 1941613)) (lf 1035913685531148316)) (node (node (lf 10478164982626875818004) (lf 1144019866924613684) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8043708269824413548682) (lf 1103472077786349576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023607) (lf 7305631310497920057364) (lf 2023607) (lf 2023607)) (lf 139647305891946)) (node (node (lf 56628540153895) (lf 981884781439172662) (lf 56628540153895) (lf 56628540153895)) (node (lf 102762974726246480931749908) (lf 1130496975696117792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293449) (lf 7674593220167616217120) (lf 3293449) (lf 3293449)) (lf 864776897476165660))) (node (node (node (lf 4630683653) (lf 1026926274868150312) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091763) (lf 125357211287616) (lf 105015777091763) (lf 105015777091763)) (node (lf 130307497435301) (lf 1103509466014089296) (lf 130307497435301) (lf 130307497435301)) (lf 3514795)) (node (node (lf 14161191059) (lf 1026915279752036396) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 8053932116) (lf 13624713411) (lf 13624713411)) (node (lf 17047609574) (lf 6272559594774731063308) (lf 17047609574) (lf 17047609574)) (lf 119856096297012)) (node (node (lf 270363) (lf 125351037141044) (lf 270363) (lf 270363)) (node (lf 130305886871749) (lf 1130517864806744072) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105595) (lf 7305631311597431685142) (lf 2105595) (lf 2105595)) (lf 1144000075715117084)) (node (node (lf 57727112224777) (lf 1144014369366933558) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133398278171) (lf 1130500274499485732) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162407) (lf 8560226086891635212320) (lf 3162407) (lf 3162407)) (lf 9371864809538799108124))) (node (node (node (lf 145138219294724) (lf 119853210615848) (lf 145138219294724) (lf 145138219294724)) (node (lf 34638576115755) (lf 139646433230920) (lf 34638576115755) (lf 34638576115755)) (node (lf 131407143526567) (lf 7674512142180183867400) (lf 131407143526567) (lf 131407143526567)) (lf 3506547)) (node (node (lf 1237139) (lf 11543707692) (lf 1237139) (lf 1237139)) (node (lf 125907840311491) (lf 125351439925344) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056437) (lf 828750301761896460) (lf 2056437) (lf 2056437)) (lf 112159514787912)) (node (node (lf 12953329809) (lf 15435874356) (lf 12953329809) (lf 12953329809)) (node (lf 14027448519) (lf 1130488178931875862) (lf 14027448519) (lf 14027448519)) (node (lf 69826438225983) (lf 7305793441184017317910) (lf 69826438225983) (lf 69826438225983)) (lf 981870486713958428)) (node (node (lf 26941055131661) (lf 119852807913530) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241869901) (lf 1103509463195516966) (lf 6241869901) (lf 6241869901)) (node (lf 3522869) (lf 909828290939273254) (lf 3522869) (lf 3522869)) (lf 85769960816668))) (node (node (node (lf 95118293049477) (lf 1144040757645852712) (lf 95118293049477) (lf 95118293049477)) (node (lf 8523341883) (lf 119860458373196) (lf 8523341883) (lf 8523341883)) (node (lf 66527500509225) (lf 6272613635771236352008) (lf 66527500509225) (lf 66527500509225)) (lf 3506557)) (node (node (lf 1515657) (lf 119852807700532) (lf 1515657) (lf 1515657)) (node (lf 44535120453701) (lf 15435907174) (lf 44535120453701) (lf 44535120453701)) (node (lf 958565) (lf 936849886958714892) (lf 958565) (lf 958565)) (lf 14630838362)) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912791199888) (lf 1130491477735243802) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162371) (lf 6272631660065350516762) (lf 3162371) (lf 3162371)) (lf 864776894657544220)) (node (node (lf 8707709976289488486564) (lf 786490) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967070927) (lf 1103496269726875696) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 936856486981271620) (lf 3522881) (lf 3522881)) (lf 94564442800168)))) (node (node (node (node (lf 1335443) (lf 1035927976698888232) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 918839885153534016) (lf 12282388627) (lf 12282388627)) (node (lf 59930162520101) (lf 1130531062570352702) (lf 59930162520101) (lf 59930162520101)) (lf 3473749)) (node (node (lf 11879456905) (lf 11543199788) (lf 11879456905) (lf 11879456905)) (node (lf 141300197630113) (lf 126450683084884) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693645) (lf 999900281473581064) (lf 7315693645) (lf 7315693645)) (lf 112159246352424)) (node (node (lf 86322065875085) (lf 589876) (lf 86322065875085) (lf 86322065875085)) (node (lf 981897982089117834) (lf 1130496974085505032) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307144808) (lf 828753600833699860) (lf 206716307144808) (lf 206716307144808)) (lf 17046790270)) (node (node (lf 127005875298467) (lf 12214599734) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728663) (lf 1130511269347491872) (lf 1728663) (lf 1728663)) (node (lf 3244301) (lf 891813892027105312) (lf 3244301) (lf 3244301)) (lf 85768350007324))) (node (node (node (lf 11074084997) (lf 112155823800360) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 1144019866924957760) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003074083391570215076) (lf 1103512766159634536) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381)) (node (node (lf 7748434236364146507923) (lf 119858310889516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 1026940568519573594) (lf 14161600707) (lf 14161600707)) (node (lf 1007735) (lf 7453151215494289850380) (lf 1007735) (lf 1007735)) (lf 864791193341919286)) (node (node (lf 221207) (lf 119853210615860) (lf 221207) (lf 221207)) (node (lf 114912724033677) (lf 1130534357481406472) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 7674584207470803320854) (lf 2105589) (lf 2105589)) (lf 7527046286976412385308)) (node (node (lf 10920940892388331913224) (lf 12885426234) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 104576584825608357357895706) (lf 1130525563267301412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195179) (lf 7010528450110397169700) (lf 3195179) (lf 3195179)) (lf 85769021194268))) (node (node (node (lf 79174032212100) (lf 1144034160575987752) (lf 79174032212100) (lf 79174032212100)) (node (lf 11585104751532957909018) (lf 868424) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394310) (lf 6272568599774962565128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424633)) (node (node (lf 12416376981) (lf 100060390408244) (lf 12416376981) (lf 12416376981)) (node (lf 125357547602052) (lf 15435874400) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056439) (lf 7674566187574735667212) (lf 2056439) (lf 2056439)) (lf 1138760)) (node (node (lf 2885984291) (lf 139646433312820) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 1130496975025029142) (lf 14966972619) (lf 14966972619)) (node (lf 141304358887647) (lf 8560181045397803286550) (lf 141304358887647) (lf 141304358887647)) (lf 85769960456220)) (node (node (lf 26941055082509) (lf 688186) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510321693) (lf 1130507971483648042) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871)) (lf 9371972895929856196636))) (node (node (node (lf 6346382602072256233604) (lf 819749693805723692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 17047224511) (lf 112158239883340) (lf 17047224511) (lf 17047224511)) (node (lf 1908966) (lf 7453205256490795139080) (lf 1908966) (lf 1908966)) (lf 3408255)) (node (node (lf 50031738724379) (lf 475188) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120453641) (lf 17046683754) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 7674521155976508391444) (lf 2023543) (lf 2023543)) (lf 126452897726560)) (node (node (lf 55528357437477) (lf 8043699250522946633782) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728595) (lf 1130496975293464602) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 891813891624452122) (lf 3252619) (lf 3252619)) (lf 85768349892636)) (node (node (lf 8707709976289488437388) (lf 15301640250) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 139652943790286) (lf 1130534360165761072) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211591) (lf 1044943977549987910) (lf 3211591) (lf 3211591)) (lf 11543085096))))))
set_option maxRecDepth 524288 in
private def p24086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x270a2aec52d13d239042ae8a0a8cf71e0c06389dc8abb253c32d867d0cf639fc1f889f489af1574473855d10f2148410b825f0bc219f42e6865b135e13ec29589b109ae139c29c85010a360894233847302f210ec4d2494f8a02146a2aece590a4214ac10d855d02f2253c13e8b091de624424a7c94f1d2e300a788cc131d123af400f800b1d72062a4a7c52b050615745c2894f17da0a6c313c0630a5a042c083853d0a76007c00580b30c4e062a4a7c0630a7a14b429b8201054e054c083462783da04d22c4c6710c4d15767888509043614842c4825f0bd617e43428f1f0ab9162628488790a4213d42c4894f0a36197433885e31e0d253e26b84e70a72119c239843b129d162627a821b0b113c4610d88790a4214ac58084f50a0a16244af4e598a560a1413e89ad15fe148410d825f0bca19842ee85e10cfa173458488791e2239640d3822512b53c7e2958b010a5a2b3c1f88ae49e3b198432f4f1b970a064c5b34f1998263ae278bc1931705186e338861a9e2b13ec10b82269e2714ac44e88d504e2229a788cf071e1f0a242f7c5ef0bc13c3610b82249e17018c0e64b4d83820a6c75e8b47169a076c5db411f80c614b408f4f0980c614b40138029169e2d5408fc0b3023e0422783c21b04ea097a782c52b1e070d6c25d4f018cfa19ec73f4ea99d521ffa77fcb7f091e2e22754c20116ca3ba47548bcb034e06b45dd8b271dfe3a4e04e8e929dff00fc02f4e399c722c4a77ec52b1df70d9c25d4ef98a5608f41414ef78a5612ea77ac0b31d113a8627d8ea09dd7023425d4ee98a560a0c129827e974b2e9409c8b6e9d43085c7794b979dd62d5c09b8b5896932e5c09b813916fe064c5af457988ca39542bc4b479d422d1c5a44ea183be075c5d945958cb2165274fc52d166639545984b95835a3ba25aecb6516ba064c7508b7d026e2e525aecb6516ba04e474f8b949de708940b8825e9de319f42f04eef89f60894776ce7d0a3517262e4859c9dd704e409f8b768b9317241034b4783aa2d1a774c02900ad3b9e2e782249dcb14ac27584df1d3e09341414ee397a211146134ee18cd6167276fc52d16fa2e242228e55170d38ae26985351c56194a2c7c58f0ab93a66021807e9ca70ebc0a18be48af32f447298ed68007009c000805b0336164400185790bfa0baa2c2c3551d3100062db85bb0af216142c8860300013b760808a048003000402d4edb8cb2180276cc52d15ee2b2c50281c3040e171c2bc85b71dae04045be4ed782c6066a769c4451da53a66030852d1d313b560e18a049da70acc1774ecf803e0742748cbf51caa2fca0c9c06303252d96767853d0a6e14ac7488ecf0a5609fc141824516c93b4601f8e3c96cb2d9409f8b8302a63ab22e4c66b0b913b3e295823b0505172e2c285ca9d9b04fc0a18b70800300041754b61970204fc5b04ecb96fe04fc5af4ec983022232763c051047606825f5cbeb03662c9a415c52b038620c4258882a9d8b05b40e84ec38a560a4411d827c9d83013401d805e9d7f08b41428e509d4b3a942db4ebd823a3ab2728c2051ca2066275dc6690b6d3ae629e85391d6f07ec75ac1ff1d6301947584eb383fe3ac60b381d09d5f19a42fe457f8afe18041744c138a560a5413f4baf975e304a749c53d0a6e14ac7494ead8a5a3aae03181069d5313ac26f804f00a2093474b4baf9d3e2eba753c29104fd3a7e295829304fd2ebe74f8bae9d4b19a42c845a58cd61692751c06503993a66199831a9c8f019c72346458ce219120c9c52d1d3106360c6800d03253a86295823d052609f274fc52d026e04e45c78b751d3b018c74c4e9b82c6066274cc0b902153a5e29582829d2b01440b281a09d27027c748c2ab04fd3a3e280855b1d1b388428c4e8b801e008c0c54e35808238d22c7c67b0b1e19b633685349d1314b4736c0630215388e2808e228bbf145c12980d9043a092a2c6c58d0bbd162612f85e10bc6163c2c485cd0cb6176c112851b035608ca0b8ce6d0bc105be0b7817109e5397613383eb1cb93a1e06c824c9d0b01cc1a94e838a0611b428c4e8181fe045a73fc5011ce5399673285e09cfb197473dc6710b9d162e32f858b0be60a2273cc16b004917be2c785ee9cef14242ae45d98cfa176273ac14f051539ce291855c9ce31744145858b0be539be33d8e6d8cfa1732735c2271c9314d472485d09cd313d428e4e67842a065c119461d8cc2187230cc6190c4b19f43124e658cfa196a731c58b0bba08d2730c5ab1cbf19842e84e5d82aa01cc0984e5b880a0df632f86610c650dce1b9808d06f9396628482730465395e005802105b93956033835d057a0c7a729c2071ca316dc33485c69c9f14ac2b982650aa51146029835d08930bd4224845109e5393604780910049392e29a863d1c931984339416b82d205ac2794e4786be0c7a722c3670125390e1ac837a9c8314ac5064e3f809a027c02f4e3d809a017a71dc0a30536084271ccb3307722ce271bc053056a0bd271ac04d0142017a719c35907fd38c629a82890cde19c42f84e2f87d609a42a94e2d87ae149c186849b077614d43128e2b8cfa19b2714c4f50a3610a4713c65d0c7719c431d4e2587a60ef2711c51b0ab6388632d8e1f8cfa19ea70ec4f508ee147a70dc4f50a0a147270cc49d10f1385e294821b04da097228cc4f50a31) (q (ReplayFast.packedGroup 6 0xba24e6c141169a171c1af852b0202273460b827f0522301a4e6cb4d06ce137c1b184e708ca05045d6852b091e280c2228bb08b8f05044e685c709ae2d945ef45c7969a0d9c0a08bad06c6139c26f84650202171c50249cd8282273426b8a3f17bd27360a08b4d06ce2eb41af836306b2139c26f846502022efc4e689d50a3a2f7c6098b4893ab05045a78c13026e2d0a4e6c53b0a7201a4192834f0a56273c4ea84b113992ede01382b3064a01b42cf86590c022eda5eec36306ce30b25ecc08d041d2efe7718a04977b0d641b38c3897770e845f04bb785fe0ba22e3c52b142212c450445b786420dba102c52b00ca3b147518bd503a20a0c13f81d302b6059c1168285177e06a40cc85b70cd2171c102813717f6304c5d44b5d96ba2f2a5d9cc1504fe0a446024bb1979a09fc1488bca975b2ebc6104b93804e01ba5c1c08d04212d6e15982ff05d52d360a1814118362d347664b539d36000422184b6813701940e880150a7a14e403281cd03a2024c0b3809a969b3be46064b0586c23bda04dc09b03fd2c0604b8092947f3b0c5ee49c3820e3bfc5c74311891e0c424dec2e509be13a41d8494f8b2a184a469c1d3040d197e24789e88cab123c5ef462781ea300a302c6710caa134a2f1c1a90056015a2f0c33f06e9170e31785c28ba32edc7588bda8b9f173c5c741e782ce079a2e7c25917d116f60b381fa8a4317b4302451d80c207a40e641eb808607ac0b3818a89af0194762428791ce0a3a0f3c06503ce073a111c1651d8d047e2ca859e820f015443c84d71706047c2e88107044614842f08ef504a6234c143851d0c4e16f40d88bc68a3b21e426b811f0ba22e0c08385210bc2015477a825311a60a1c28084f5032a253c23b851d0cba197c33886610b9e17cc2f1828904e2270a4a7c257037626bc331428789ea06e40d68bd904ae2eb411d865d183e19c414385cf0bc5234e5c184d7023e174408385210bc213d423382570cba19c42e7895b1e1a28222decb8309ae015408385211dea064c27584df0b7a3ba412845bd820e21e426b8b83023e174429080551dea094c2f084f504ae197433885cf0bc6198c32885bd0326065411d81bb11a62d640a28b9c91a70a1c09c8f1a8bc726f478689108a43064c031853d09d6137c29c8ebd1e32234c125425789ea253a111c1071706018c1118e891d7a007c51f4223823e2e0c0c98b5b02722e4a083c5d1023e2e0c26b887900aa178c11185211dea094c7748f0b17662c145de8f13020e2edc0dc8203129e26f4488865d04ae19c4773410780c614f429d852d04160264083895d9d1202cc09a45219706047c2f18f0b00c621e426b852d020e3af45dd815302a214845de8f13168e082c5db4521982608ec5db81ad1761088e5c185e100c614b408385d110f214840a98a3d1416088c4ae45e39706178c0c5801f1d112986101828e8bc7018c296800b02151746295895f17061744744801f1d7a14ac506811f0326018c26b84eb09be178c46a8a3f14c23c441254a618a7a13ac26f85210a723a8413588d384a23b1471d81fa8bc73a24005801f1d7a064c27584df03a63c2c0c58b47176e304c051824b04a6082a08fcb8300c621e42958179023e17447448ebd003e28fc4af817d11a9047e46984f510f206dc0d98b8309ae01544a7865f0cc217cc2f1811f1dea094c47e891104e20a222f1c879036e234c27a894f0cbe19842f981b302f22e0c0c9806309ae01540a585e31d123af400f8a3f1e1629840be828f12222d3414d8bda94c32e0c03181791d7a3a2400f8a3f00aa21e426b81930bc61484445889d0446094c45348d390f205e45c180630bc23a2475e801f12ba05f44698a3f8a7a14e40e881fc8bc713ac26f824b18262faa2f0c95d0ba2135c5c180551dea094c43c8521147a282c111c2711e41047e43c817d036e06cc0bc84d71706015477a825309f617440c980630a7a13ac26f8539129e178432f8217044619844de889d0be60a2413582511d8a29840fe811f16a5178643c81b709f6135c5c180551dea17444a7865f0cc217cc32e86710bc606cc12985e1147e04ec1444a618a7214f47934a3f8a4226f409d825e8bc32e0c0c9852116b20a3c78f89bc8ba3135c5c180551dea094c43c852b141a28fc4af8b0109f6085c2f085d1044a06cc0db828f0bee147c2fc86668ba3178443c84d71706015477a852b04a628fc4af8b0109f6175c2e885f90cc2199c2f9828f0372147a2f0c52110f2135c5c180551dea14ac5068253147e257c5808f21032613ac26f8ee904a2065410b84fb050e178411285d30ca216f40dd847714c11786290887909ae2e0c02a8ef50a5628341298a3f12be2c0479082170a7a14e40bc81b702fa3c4c791867d0bc2098c793c1c103ee07f4792c09904213c8e27d865b0a3d3c8610b8ea104be06cc7874ef583263bd407c4f1f828e051473f825f1de719fc74cc6710bc5396605182108b4718542f685a28b43170c31785a097072e0c07a8b8309ae2ddc09d8b97047a2e12584c061013207b474c48e79e3a17ca26bc4d714122c24473451b8a36390629a865d0ce219ba584c2750a562bfa4d7c6510b79042607a8b828077002c01d81350211239e26b8a090a5609dc4d8455d81de0a9206ec0df01ba0a921bec37d080d135e43c84d711fa13ec2ae8a0b08ee) (ReplayFast.packedGroup 6 0x3ab4172831182a60aaa172c143000601546098ef4828714ac0e484bb09be13a41b3814281fb000c04d84eb09be14ac13f828305223c5c1264003813614b407e8b851e36018c08580210c02026c07e8f1b020e000c5e684d717be123c5d681471dfa306a001c09b01fa3c6c5c2852d00c6042c0598b551d5a04340018f0917da2e542c9866b0b3a051c09c8c1b173a28fc75e8b4f04b70c9403640fd84b6026c07e835f0621096e12d809b05ca064c0a280fd07422db2172c09b170e051407e83af16ad096e2df809b020e096c26b81c90326174213bcbf517b6123c5ff425b8b7e096c2e3831084b70b9426f84e708ca026c2958b8f16fa1114502827715f5050e1b283b08007026c083852d04b6000c5c28f1b175a018c08580210286123c300cc17063e0d7c0a38c1a8287050c001c003062314b429583ff062115e629e853b0a5a15e20e4c09b1385000e04d800301fa023c04d81070a5a0d645de835f171630bc085848f003e07445f140038136000c07e808f0136041c5ee83a106be07242478c268007096c00185c7811e14b4085801f03a2064c04d81070b8e0d7c2e8c14516ea2dbc2478b5e8b8f064c4de40038136041c5c7800309ae3bfc1af80fc8007026c5c782ff020e2df422280031dfe0d7c18840038136079c28e8b7b168206a40014311813603f212dc09b0a7a14ec2968f050b7e2e1460c80631d5a042c00980b30622026c5c28f0906c20d9460b8c150566096a2dfc52b0976026c1b380fc8af3018c756810b002602cc188c0930132028c09a425b85fe171c02c42059d5e16420a1c09b0a5a2e145ef80630285072604d852d170e2f840a1cecf021503f60a2814916e2064c5c6409b81fa072412d85d106222ebc5b2809b0c0214b427384df0a56209442f885b0962070c247857910b1026e07e85d106222d945d7825b0b7e072407d852d09ce137c295860b0286026c5e181ad10be216c258885908ca394c76541438b7e096c2e8860b06b2050c10245fd835a17f2188c52b0b7e050c18884ba8c1714ac141822d04fe0a145f180651d8a3a8c0e88bd303a6056c0d68e508ba316fc0a08a3f1699173e190837684b716fc07e81c90a5a14ac5fc8b070c16197c5ff8b65178e17445f985cf06ae026c5ed848f13d22b4442d825b036206a44a08acf044a140477645d196ca2f1c5ff853d0a5a139c26f853905ca11142328ac913ce21640d485d10382123c0e18bf5117a16140fd465f8c1609ac2df80fd17f212bc1ad8b428c1703f40a08bec8b9f14b474845bf81fa072429685cf16ca16fc42e8601835a2d722dfc60b01fa2d4c2e78b65175e16fc07d814316c20ebc5fd45cf96a6182c0e4852d0cbe135c36685cf16ce27ac30082591775173e5a9865f09ae072430586cd01f6173a32fcb530c1607245018141027e197c5a646cd8a5a2eb460a8bdf1caa27322e7c5cf0d992d9e296852b1761280e27384df140630b25a9c60b1dee0d9c1b281431851197e1d78b668c1703f40e484e709be0b9432f860b16ca2ebc501c4650ca9182e305852d0a560ffc5a6465f9dee182e07e81c90a5a182c26b865f16ca05045a68bad17be0d7c4e6cc17091e2b32366c1c90a5a27aa32fc60b0a560d9c5a689cd1d99182e17281c909ce137c305846502822eb432ac52d0a562b5456684b11595182e17f80fd0a560d9c0a18b4d17aa2fec13f8283035a0a1411685fd16a62f922fec08f03a207340ad81d31ca1171e2c886690bfa0ba207ec65501fa05045018c130b8e2d32188c36706b630d207ec65500a207242968311028204fc5018c1301462d345b38093075e018403386cd182a2d3c60b80fd176d18062968c2917ca30f472a82590cbe30c2188c655062209ac6098a0286230c440a08b4d06c63052188cb9b0caa072417f8141027e2d345d68b6706be305c15983110c1619643008c0300a208fc0d2844305d92e6e1b38b4c840b08145f246558caa14ac13f8291182604dc5cd4655977e050460c80a7039214b45e78ef7175a2f4460a80531caa305c049852d00ca195437a4bd1975a2f3429684e709be0b945e84bcf977e050460c8bcd039214b427384df06ae0d6c60a8465179e2eb25e8c465179f11145654bbf82822f345a6852d0a560ffc0e4836306ce0d7c60a8bad182e11141598b5b062218262ff866b0c112ece03280928637019c18d4bb18aae2b52188c311061e2f7c192851d169d2d360a0814318352d0e77b8bac8b7f139c26f852b179e16fc5f941c9969a14b429581c907fd28fe296852b1c663062501c0fb0a5604dc5cb8b9d139b091414145c78a5a14ac7198c131831072e033831e839305045a684e709be14ac1b18367175a072460a81cb17e62d945e785bf88ca06b42bfc87510f212c443e41cb8a5605045a68363176607260a08b4d06ce2eb41b1835909ce137c0e48c1903962fe45b28bd308ca11140d68874839714ac0a08b4d06b2072460c827f0522302a0e4c141169a0d9c5d6835f0b8e07240e58b650afe305a0e5cb4d06ce07240a08bad0b8e0d7c1b180fb09ce137c23281cb0aff123c0808a0883972fd45e88ee3035a3b620e4c141169a0d7c4e681c9182e3b0c60341c9820227340a08b4d06ce2eb42e382ff011a0244159848f0392068c0ad81cb0afe17020e4c44316b617fc107866b03a616fc0e449d58566))) (q (ReplayFast.packedGroup 6 0x1a0e31a868296bf0b1c1c942e3857a0bd216dc2db001e0b8a5aec04506722d6e15b82dc96b3188432b4b5787e20f4c20344cd8c3618ec21384cd07252d5606c8b538a2e0ec25a7c51704952d3610a827304692d26325864309292d1e276843b0872012c15c82dc9687179472f8f149683145c06c824a967f0fbc1e44b3d882e009259cc61d07292cde2808e68966719747344b318c6218cc30d8b2d9e3a0e542618e68964f2c9c1134b29882e10540124b27898a39a2591c39507260304163813506a6052c1b48408963f0e141e44ac987aa2b2258ec8e705152c66135828a962b14d425f8e68962719b410b8ef104c52c461fc856c961f085c1314b0782ce073a582ce411cd12c060a7811895f73c747344acf881e1252564c381078128fe0308b00940b002c0c54a0387d63974133809300c204c24f4c3e70799279e0228080939b011c0c849c389fa0642102c20500b10fde1fb89bd870a0f1a05cc0b9020925062558350917b027c42fc0411c79216e019832b00dd116e22a845b09e50afe16082bf09e52166148882a853f0aec16e4299853e0a642a9419982ba178c75281989057029c1084297852e154a33ec059023e01b211ec291047a09ea33cc5730ad517060af81c70b820612174c2ad05d119de15d82de8ceb0f8429a45a183b61682339c02700ad19c610b825c8cdf0cac03641f383e607c42a944bd8ace12f2335c015031519a62ca805a85d70ab417541f98a1e15a20fac1f90a9e07d2330c2b505bd1686018815f00d616840e346598a6a17dc14542bb85760ae427946538bb217322e0c5b30b81093e32b86350809091e12384e5049d163e291858e8893014c2244451857a1142328c5231c45193e2948f068003000471c464d8a463a3a324c5231ced125629284948927149424944918a4a12421dfc527077d0eee29383ba885713dc215442d89ee10b2114c4fb0451089e27d8226845713ec115439989f20e621cbc4f9072d0e5627c8394844b13ec11245598a46156212ec52904b90f0629383c0877b149c1de463d8a4e3892131c52904c50986294826084bf14a412f451f89ea147a1c9c4f90725156e291855a884f13dc213442989ee10a22eec6610bb918de330863c8c0f19c432945a98ce216a22bec6590af916ce32c85b28aef19a42bb45f98cd2181a2fbc5f90bed17ae2fc85ea8baf17e42eb45af8bf216ba31ac6370c6918ae31b862a8c4318dc31045ad8c6e16b2321c6510c9118fe32886428c1f194430746158ca218fa2c3c67d0b0d17b62f686148c5f18bc32743838c9a0e0a2bdc66b0af516c633585b08a6b19e429a46578cee14d2329c66f0a69192e33a85348c2f19cc29a44d38cae134a2c3c65309a5129632584a48707185c1c140058b0e00122c1c583000916062c080048afb15f4002457b8af600122bbc5770009209627d8f0c8ff70294721431780ce0c5a043c061010d020e0308082887713f421d41a180a2068218cc06706310c76033831c834701440d141a580a206920e8c06503a1073e03281ce8ae314ac2b8456f8a5615ba2b5c52b0ad515a629585688adb14ac2b643c98a5a0f221e5c52d07950f3629683cc878f14b41e342f580a60bd2040c061010101fe030807e810b0184042443989fa10e2220c4fd088110f627e843c887f13f421f410580c604121e7c52d079d1b360008e9e8cbf00fc71f465581423b42313c001167d182e0008b388c03000459b45fd80022cca2e8c0011661171e0008b2c8b8b000459145bf80022c7a2ddc0011639169e0008b188b3b000458a457980022c421bbc001161d0c7e0008b1285cb000459442a980022cf2150c4a70aa509de2ba8552848b174c096c6510b8904ae0968551025508ee25581f6839b0734088810f197d073666e81131a3107262558348831f0ffc1c283cc821702941bb41078a861544151409585521514150405f80763a5c27584df1d0e00ec2958ea6807700ec0e48c028077041c01d80f3031d00ee0e4803d020e00ec02680630a7a14ec2968ead021602cc09a809500bd072600081c901ee2ca20e4c10701ee063e0c98001028a2c4201ec001164d00ee01e80630a7a14ec296803a82b705940c8410982ca063a083c15b020e04220adc107170a04ec5bb41078282189c08341438caa111476e4107828204dc5ce40fd812a3b0204dc0650a7a14e475981cc80070054006805e800314ac00180010506091404d80fd18262e5c0e4835f0af103f60008b650005026e00181430003000c296815b00ce00040c9810b00420c7c1af8ee5039100060ad806701fa000c04d852d0a562df45c0800116fe09fc14181d1050a08b401185fd063d000607e809b17022df40d6852d02b639545c3830b0006041c27384df160a2ebc2328edf10561fec76b8eb90002161417f8b8a82b714b40ad80630216007c0e8852d02b6018c085800b003e064c07e80030136041c11d8baf04ee0b9475e8eb91d52062c5a343af8c9a169a172c09b020e2d242478ba48477000c0c9852b1dca3bec0e4c193039204e40a38ba883932d6409e8b7082b703f4001809b0a562df45c081ad0392019475181d103a609fc141815b1d7d07260d6809b1712000c29581c916fe0a0c1168e9b0b7612ec25b862f06b60d94221860317162d6c5c341438a560a0c122823b04fe135c29e85370286) (q (ReplayFast.packedGroup 6 0x197473d8f1481e3037438d80f10da2122435746ab8d52089a244c6e900360684132806100ca1b2c2828489095207f40bc86bd104a1aa62eb86671cd11226148829b09120994030806500361c344e6871703f91226030806302561a6c354848904b21aaa38bc6a50a0a125c389871703021af238bc40f0d4a11cc71446e984ca1ad6030806503f607d425481d88d0f18542e9420b842a089a078c6d10e36037435a8bd101e21a1c07a8bb681e3006c0e98009031603c400d81a103a601940318d771b72082c3748dbc8417018c0328d7700360684148820b0e3d03c600d81a103a60224032817d0e2e03c45df8c8d0366083c6e64bbf80c201940d48bbf18be3124148820b192631dc11781110d1903c607880ed0d521a2a38bc1d30112018403280630e2e331a374c1ad191203c4374465189ea09d432846ab80c2018c355848897a3070c3894bbf8352069c6484bbb9c9220925dbcbe50d511ba6374869a8e3f1c7c374868c965b197473d88248e2f077c1078d7a8dd7103c21446a980ca1aa4375811102263442375c6a900c2019465b810f19a91ba6030806519c604446c646e787b613d432b86170c422cb235bc49d0dd51ad6133808f002201840318153025604c450180c107a20fa43598f150baa175c31086b50dce1be437446b58a5213d438b46b38a5213d435986b50d6e128c5e84ba9861a124238fcdbf1a7a08bc6dc4717894614d237dc39507021b1237cc38107291b961ee86168db70e5436cc2270dab175c31146c98012006c0c546ab8d5608bc67d8d31022a330206ec0dd0e351afe06982348d7715cc2b646ab80c2018c6b38d01022a33122f3c26500c20024032801b1c9e0eb64e181fc8757190c2f340dd8da20eac06e83ad0d561b2c13686d48d5709ac044820f0d551ac63258615084d1aae2a88543020e038c15346a980c201940318cc71ad2045468143ad87561b445ed80dd0d360f4404783ad09761aa4355806100c61aec3588cd301c2039468781151ae91aee033806100c6333c07080e51a1604546b846b189ea14a4241848f0a6a17ac36d82628d571b2413a87168d531b445ed80dd0d36019c03180ff0d520e141d283ce8d531bec13a86c48ca707ec0448210875b0eac287854301ba09ac2b5856d075a194c2a4853b011e006400d84b904421a3e20984f28ca7153403280610aa207f40ecc0090036064206ecbdb01ba1a6a0e6c2350b1a146206ec6d101a6037406086cb0ca61af206ec6d10756076406e8283039a1b6c35483d101a613d429486070a6a176c2f5825f01fe1a3c36246a980ce018c34ec38507f20f3a34cc5290c0d08f6354849d0d7507361d585510a9a018403281cd03f61c4c24e86ae839b1b441d581d901ba1b2c10d85510a9a034c044806700c2019411e8295041e07f40bc868f17ea176c0e68e7b1d32089412e848b0d75037634c85510a86037234cc48901c601840318bba8d1f141411a46898a522ea22eec70d09321c4a0ecc3ab17b61b4413d81d90d1a1afc1e884f50a52018403185dd0c0e17c4145814b0912037c5db8d7c8bbb15442a6806100ca2fb435581fb03fa08040bc82890be239ec41286b083b30eac1e885510a9a13d45ed86d10a52034c03080650436141434c868f046a176c2ee8e990c0e17cc70b8289040207640fd86888d3309ec5ed808900c2056424480df176e018c6be448980c2018c34c8bbe87571be407480e501c22f6c36883ab17f21a321d5c6d107561be407480e501c22f6c0698bf909110eae1d283ab17b61b4406986d90db61b943468bbd04d609d42b6869c8dcb1b4407080e90df203945fc46db8436085c35846d98df20ea45ed86d1011e022403380610a8215cc141837b069e1b2c044808f06f61c1427a869b003a002416e80ff0e3e1b6437286d70db60e041f88e2c8e3f018c5f982750e3d2fce6c48d8505ee361a37ccbe10df12ef62828bf28d332ef468a811319b11226282821b09ea14a4349868f07020f5413682350bb63a6430286071c2e122434c4bff9cc61a025dfcbbf1ad92fee2c682349787175c5e14bf981fe2fd603080631ad6332408a8d0497e708d4734858d8b1a199a5f6c49d0d912fae1bd834e97d3085c7354be5803200240684be387e20ef25f0c06700c62f7e1c283cc8ca7141410d82270ca608d25eec15305492f6e030806301c203940954bd5822a043c6684bd38112083a5e8c38116732ce430b4bcf96b20e4a5e6c55105552f1e27a85190cba18ec30384c708512f0e3338518977f341c08a8cca977b043c0888cba977735f467781131a492ede67781111b392ec60b681a2810701140414bad89f639ec30381e104552ea624e81c30cda3bc412e4ba582e605d42794b9d82ca068a2bbc15d0aed082e051829b04152e6e18c81cb07ce2c7a5cbc1b91bb92e3e283855a971b028c0494b8b852a09ea5c4cf010cb52e1e7138518885b103c2164b8589ea390470d4b8186ca15a2160c3a1058215a422a82f484b7009c12d43b987720c3a4a7c94f06dd2dfe31a865696fb02ec7364b7b886a06425bbc04b00492dd61048265095601d40fd4087887e129c25480868b9317240374003811a000c0d142e386ba0b8a5b8c3db080a18c4319861b1e3a0e641ca82f9098614625b7ce5f0be52db61f5807d02692d9e4b0881308e625425b0c40d0851) (ReplayFast.packedGroup 6 0x2e546ab85990bda005c00382dd06420dc25b5cccb19a6319c184830519a204e4029804d0ba2013c00b800716d6355c6af8c170539334e5fa8053009e04e46ad4cd199a22fd40298cd3199a04dc6c54cd380260412668c013021a0664082810f00a6013c09c8d32999f09c46534ccd99821a52665c1990182013c02680f88243004c0908104998f047c5ca466b800e19aa662c0530026043463ec105046d319e0268053009e319c64d80f5027231f2660c403023932fe08a806c991b058c2bd4c7b80a6013463d8c8105ee31f263bc04f009a319417b8c6a989b0bf463b4c1583be01ba350c6630a3d066664680ef03310a763508296833331340cc804f17ea051c67f4297982a0a7414b4c4d833232fc17f804d009e051c6264cbf833232fc029804f028e33f265fc0ef191932ee0e18e16991b2fd40cc804f191a051c6a74c8d8332323417f804d009e051c6314c8d80a6349c6fd80eb009a014c64d8c8d1b3d32de28c8e7d044d329e5c4825697872f0c1054c93802e001c27e82de9923022c10746f987aa1be2646c053009e0bfc644c1391a991aa63548f14990b36ac17f8dac8d5b09a4356419983321c0a62fc4c5044d315e0d686a28e0314642c3865a8dfb0b1c205842f0dfa1c0424c84268333013408e819918be2fd462b4c7785f2329a637c40f093210a262fc1990122022c1bd8c5e98db104c21d4c5f809a04740778c9c9807120423f8413087d1a8604584810952083a0ccc6a101de0474048808b0332300c180837b1a5d311e73d822a98070474048808b00a6300a0ccc11d0122022c029819918070dec6964199823a0bec5fa8d2b00a2348438c8d1d03520662350c11d0122022c350837b1a511a8607586a097f32fe418382fb1bfd2fe66f983011bf12dc66fd86a785f637da350c11d009e2fd4103cd4f027236820ccc6a716e21a820acc37b1bf50476029804f0de206646a6811d1a4e03ac09c8d9e823b066402986f1009a326c6138309009e35341b580c117f2164c2cb8ee10b9605146f68c4719e6081c07c8159023a04fc6bf4207809e014c6a6804d018201446ea808b000e379c601820703a601fc09f80f9023a35fa623c04d00a6326c014801500da2e4c086811503a6367c0e781591bc6075c6f34bf9809a014c64d8dff00a237542f18dc70e3310d45fc4237846e35bc0898cda846f04540878ccc83331c6418286f100a6013c00b800703320b7c11b419983320c14029804f046f355c07a81391b5506661848053009e06646af80f5027236d20cccc4700a6014402780f50332350c09c8d94833303d421a842f09fa014c0278013002a066469b8d5d07460e6c279813b1aa608dc110419989fa03d40298013002a04e46c78db303520e8c1cd819909e608b4110471d8a02156238cc6f1009a014c07a8c7d009a014c027813918cd1bde255807d06a51bc617e82ff05ee1c6428f865d0cb6199430d8e1f0c6a1bc41ed8393080e130c1c086f70272013c0268c6d07f21c7409d8e7298a309c473f4c4f85660c3a624c0131cd9311e048804d0a5614b41ff860a988b1974620ce7b044930f60c088248913122428f4c39987231446208111189d30e661c8c47022631c261cc115021e311261acc27193530c6029804d19360bf46504c2f80a6013c0268c6f05fa319a616c053009a321417e8c7c98530f4c2c74c2785fe0c146f94c218952393a60fc4a90aa5306e34382248d0b17dc3424b6d84d22db260cce7b044d305e1f582dc982b022c1084c0d87d2154a605c6d51e29301e0d681a91b85301620984629807014c0268c9b035a379a5fcc007002a06425fac09101160dea1d6c54b07592fce00681a097db0fa409a466986da19a43094be586ca0bd25edc2b7062d0566051829502b12f46288856a977f05bc0d042c3870e0b0c2794bbb87ce0c4c1fb4bb7963a147a5d6c0b31cd92dfe1b082c30631124632586430921273632e863b084d1c7e28685688e27145c2794711881e109a382c0d90a2e1bea36dc4c3098a1b6a35dc51104f21aea37dc385078e0b8c1d8460f85a21332197c64b0c1e0cba374c269095601f40fd46df84e60a2a362c4fb17751b0e6478dd305f63752352c01b034203c4047806700ca12e436586a50e221c4c0cb8dcf1bae123c6ef46c18e361a9423b86de8d6f185c72f82248023004436846b38a161044715468987b613e410d82750d110046008871a8d5f103427b8e2a8d27019c03183e907951a2e00d81a089a72dfc203401180221c1211ec4d3003318841c940118d5e0064078823d00221a2a346c3eb069d1a2e078823d0a0a13d4294806100ca1a4c1ed868b1cd2197473d8607104a07840ee8ce88023086c27a8529011e0044030806304ce054c098812b14060f441f480c10d66089c2eb853509461ada11ec4f50a522fb434682670d860f6c32b86210c6a0f6c03080630d82052c098812b07d208f2360c3db00ce0184204840707de1bec1f583e90d821b141c086e907251bee1ed806700c2018c09983cb047b030437d401980321b0c35780190a0a0f7c27a8529160a127437740198d5e03c41ef871f0c42043429480610032002411e80c701a20e542618e6919722eb432e423d87be13d429486cb1c36197411e86068e3f13d429486650cae386c5f647179a2634140888cb88dd30cac1918cf48913)))) (q (q (ReplayFast.packedGroup 6 0x386a38cc2d9031210fa384c7eb018e2ae2383c5e50e07397c11346ff89ea13e449d46fd85b20d4a37bc5230c0e197412b46f18cba1462348c0050d21172e27b85ca8da7053c08b46c783a2007c08246ad829e2902351c7e70d3f12643ee4695975630ec2018c368cf327cc25889fa8cd7126455545cb8a4a12642e545f9872a178e26882268bc314a458945cb881e2d222d9c5230a022c122d8ce410a3d1696294852511f9166e291852512bd165e4a8849912b50b061d382c0875b151c1d6428d86d20a322bdc031182915de1808c4c8acb0fac37b442d893210b22b0c2730c9114862b9827917a10d0600f800b03210cd62878678861f08942688392833b058c0ce42e787f22c7a159c04701a10a7614b8af1093e2a2a14bc49b09322a12146c2ff03dd066e28a841308bd066604f821082bb247452680c70f4105661ec8e80823b13cc15d80ad88360092048c5011d1a1562045c44d17c901fe03f808b0e7206043a2408b82fa05fc3ad407f8e421cbc0c1872280d7144c22f405782a6099c2b982a4802705bc0d14007893e109a002c04f009a00140098057000e01ac07a8c5a80d70244045837b05fe013c07a8d38800f01ac027804d000a15e400980570332014403f802905f60bfc1808565000e0c8408e80ad17ea35146b28cc3053a32fc6638d48815b0f9c6248bf50642014402785211a8a35946618d35066a1c6465f80ad1ac20a3469f411d800e056408e83410a410566048808b06f60c8417d856505fe013c0268579012201442908d45068e0ce414b85531ac235241598b950b2217e4187813b027a0ecc6aa8d630ac20ffa003c0910116005c003837505ba1482090c3eb026901fe0268005009e2fd46358cc10e0501ae00280570122022c03582c705f60dec63b406b802603d4027804d000a015c0cc8091011601ac62d8c6500fe31ac1ba815906420cc46218c69005e0acc65f859b0bf20c3c1d98c49026e316203fc04d000a013c0098199185e330438c8c5d02ba31840cd8c43024201fc62c8269021e1a520cdccc1033204540ef86ad199905762a8854b0a9e013c0268579052d01ae07a85510a96153c027804d0af2014401482ff06022fd42908d651a8a1c6469f81a91a72178c2c885931dc201ac14b8d4880d73aec02780511a8a05740cd82e700d6330c0908d35015a15da035c11500d515960278c9316d104962cf85b3030901fe045804f009a001c090807f18b2049409b8c5a8a43013c63b82fb05fe356225ec37f072511161ea838107250bbe32e823187aa0e0411842c98ab23884734428d8b360acc2bb400580260a34002804d00a203d409c8c74800b015c0cc8013051a0b24222856501ea04e400240ab8b16147a002c0ab0122013463f8c2d05661c64639803502ba00142908147028a3b4c1778c8318f2321c22184bc8acb2fd407a804d02723202222c28d002603d40268139028e04fc6418c71078631221b8c4db09aa0ec2164c28d002603d45fa813918f50a365fa80570332004c07a813905f60bfc18080290156014c0288c851b2e36dc38c8d9102ba06a42f185911d7615dc173819a8463186c1c94013809e01340098c63028e004c026805717ea327417b8c9918620bf40288c8f00a6013c64f86f10e0e08c4363824704d6329c38485670aca328c126844509de119437f42318e0e013464f804f18c601446478053045e08c464b8ca70a321c2432e85670aca18ec65184450dfe1bf423241598122022c2f0411d802e001c1a282dc8027015c18082ff00a601440098bf516e2376470285e302b1004e02b830105fe066401480910116014c028804f002a164c770801317f237746a88e0501560dd41908331067e380c67c82b300de32340e981cf1bc9004e2c9811d17ea0a340cc805705fe3b840148017000e0b740098321067233dc036810d022604146c0428d8332015c17f804f1a9e02ac0288dd90b2200a470082b30aee056638c8dc8823b015c17d82ff17ea37da02bcc6700a60b24048808b00ae37fc184815880af0b2402780531a9a015c0a38dfc80af0b240298057009e35345fa8dfb08ce01446ea83ef023a1c1c1b8828d04d608bc12386c6851b014c6f3814b1bda0a54369828d11ce147a1b8cc6700a60b245fa8dfb07de04740288c571ba901ae0ef806a859303d402b41ef83de0c141838e1283df382c1848e0c83d70c1c611405798ce0664029805106e2367c6ca81eb1b36015c64881ef03da363c0d4808b00a6024434f83750d460dac6d841ef992207bc0298ba1009a174414b8341068a165a02bc053009e34dc05580511b2a00a400b800719b6331402b859f00d601b40e983210cd6363c2f1815d0b2615ec16482dd1b55015e029804f1a6e01446ca80290b2a015c2f181450362363c6d38db50e3221642cbcdab060a36c20f5c19900a60dc4633801303d6043463e819918ce0dc402981eb021a01446ca8b950b2e172c0d6808b000e234c03f41eb80a6013c69b80ab00a236545ca85910b2616c42d28ee10052032c5b58db1182e36ac16682cb00da323466d8d9903d615dc6c74c1780a6005c00382dd06420cfc0368cda96d701440298d95035a005c003801506d20c141848c851b6a1c6416f8d8f083a05740c281d303aa073c6cc43718332319c0298051009e2fd45b581391a86356c6a383051982) (q (ReplayFast.packedGroup 6 0x366e138825c992b37446038c949b33088415d4d9784e609c44b840b7816a02dc2794d9582a2024a6c8c3eb1281363e1f483c69b1b0e1c1624d8b842e08544b54d45965a095a53eca7d07b63512027c04f04fe091a6c4c0710261361e1c683c8842307dc03882109b0b09a4038820903f536062898460936b140428289b49aff070418584949afb11c4239883c9af71454230455b8d0a156a66dccdb085102b628984f3083202b26bbc4d107791c8e28087228d431a842144c1b87b6212a216cc1b085935c624c8d709aeb11cc43e46a18c2a1a826b1cc870cb918de31b8d628dd71bac28f4b338a0a2cca6b8c5190dd7389c3754d599ab21732683cd07012535be16982d1149135b642183d710ad35a603c812093e727cc57548038306200a6b3c3db1271359607d812e9007200c44843958c2e348430e839499c7338c24e8499118d358e20784928d0f06043434d5387b6354a6b0c3db07a62a5a30cc6190df11a1e54186870dd5357e0c18d5d98361baa562c5270a4a2b12458c5270a4a2b32223cb6f044d038e0cb844681bf037c071812e915f22bc4584c5f89ee317a36ec4390096062a002c0050db916ce27a85b286370d7c18d4d5b870e13ca6acc6250779355e1b58a4e9aab0b1c2224d5387a62a6253eca7d154524961ee83db124935262a082aa94fb0f8453e4d4786be0c626a2c3dd14dd350e25785689a7f104c21e4d3d84a62d02687c3bd14eb0fbc2b64a6794ea299a495c2cd0889231672d8e68915b22b4251849b117122b6536849d1159222e462892b111518f61c0863c94d3003401182dc94cf29a41ee83d314cd29a653483d7152908c61188d0e8d1f13f43474a45948a0f745254ad18a4a2b4258acb150bae089426584c516092f8e1c08be29a3b13ec68e4d39956a127445d46fd87d6129c03c86fc9a6f219423b8a549a6b11144a14d33842a14141194d3187b60f545614d2f84060a22696cac307022a925f5c06100ce02240478bea9a570f6c1cc4a9b87a62a6a4d5c5010a0a140c4d54d2989ea181a692c81308ee247a2d8c4f50b6124ae251892a9a4313ec73549978a4e14944cb4b158cce2c5268ec51f1e3a2dac265861692ff0f741e9897e8397072c1a84d199cde089a68acaff093a2362677ccef093612744594d13959a127445f4d1195fa127446b4d0f99de126c53b4d0b893a2262683c155054d34160be8224932b26541eb89809a0703ec1e04d01818e1b4a568c5230a4e2b4267fc17d150533f62828c64991b149c6464cfb8c0e17c41474cef9516128c4684ce9856e0c72671caf109422342381c703097e132c3554cdd9c5219742678c4099b7131460d46d387be1b4a3fbc18303021fda66cc183030220023e6c7cd15860f643eb47cd87a60f7c3e64cd599aa1d641ec893e99ab0f4c1ef87568e0713d43814cd3842a1aaa668c4f5160933361b5840499971e3c1e987908a3713d428d470398ca185c2628702951314042818a88998f05f44304cc5842a2daa3d7ccc507ba0f7c3d74cc594f20f943e74cc3829e1b7a3a9c753124e0f943ac475387ba0f7c3a94cc1893612645354cbf89f6181a3dcc7b907a60f643dd47b9952a0f7c3dc458b8b1614625c3c499170e1c4263cc20118f1190625086068033006432047f5830606043fa4c9f87c6327a651c3eb1d091b9e06386e6993f0f541ed87c6992f012c16f4c938a063192648c4b10a0e1562646c381179d2cce10a86051665321e16984cc990b0f541ed893e94eb0f541f083db14e92da60a78b6899070f8c6394c8182fa213a36cc6d90731200e0c0880298ff0f6c3b54b3d888210ec16c8b3c98fb148c2808c6498f713cc16384bc8d1f145c3474bcf89f22f3a622cc451c3531e60a5828e8aaf155c476490f921e245a63bc1831507085411248af893222ba462c49d09362212458c8c50942127c45848c5918a128c54148af893a126c4574c7589c60f22639c0c717111eae3d68c730f560f743dd4c7387be0f9453447ad87c20f6c1f187ac98e3010c0404c6b829e1962634c20103ed2e2636d8b88921f12c44874b6984e62da25b0c18116c1319e0c088508bc714442b643978bc60e5a632c4fb16092d665ac839898c70af41ae831898c312643034c5f8a4a103c24c8c5d9c9610a2622c21518891246292840f0932124262dc4130a2613ca621c52b188531661aa837a90d711dc236886a923b2474734495792ae193262bc21316d5313673e851e989311c448f4c4788e21e9a0e5c1cb06aa0d4a621c50f09e52bee2f286478a022bea31bc6470c6e1c42618c14f185f09b439046e3800a1b8a370c0050dc130b60a782730e41308e6018440982f007c0e84c159d322fe607d8b0e96472c8c28f4287850e39a2567c499159d2c8e1f5865d0cca186c31a8b2297eb15cc2b447018a4a1044281870097d314a45e8c4fb17d12e8613882571cca19c25cacf151cfa095a0bac17502ce10ea5c4ce690bf3197473d861b0bf10e56268839496e302941bd4b6b988a147a5b4ce7104152d2632e851e963b181c30b865d1cbe317c28c4b138fce031c55a49f389622b7a4afc4b11561255e2588956923b311c32e48fd871213ca06dc4ed01b602fa469c0db071202fa42cc3f1194d1e865b7828e8e8b003c0c8473989aa154a00ac01503a11cbe10481fe8e472e247344721963a) (ReplayFast.packedGroup 6 0x34c454d8aa48d1b12ac3464339867233a265cc267054d076e65c8de103b6371265cc1df03ae370265ac16516ed32ce65a8f01196532d609c8cb501ea32e274ac16d1d2a07f2788c2ff00b50bae17b82ea9e1f02941ad837a9e1b0d6c785c0a706f5117622c845d09e53c26226847e96f70bdc17442f582ca2dea001c45300060bd2783c04d013e024a5bbc2bb16ed2fce5f98e3c9e0303a465c4b43968639c238bc26900e204d223ac4750e2d3bfe1d3839d09e53bf6515879b018e24522dacdb7169d056e27e815a875f0ebc2da4ef980960b8277ac04901a1219e0c088669ddb168c1b74ee984aa303a773c27104e625aa772c0bb020920de4c989e304da28b2403c8070fea20da654c2ff05ee32a2771c14f02b13b7e1f08c649d77031c75d45cb9c36399470b430d861a172a67dc4f519f51a163428560831f14b4047806700c6063a248c4f7092138be2558e2e98d70f7c6354447842e111a0f7c467060207ba76ec3df0a52053c67d4cbd8b3e3b6c4ea4beb894e2faa11bc23719793b66008827a9daf0e141e74b3d894e2cf2110c02300420882769c4a708713aa62098ea88d0f12643434bb383fa005600a8bb29d9f3b3c3bf83db0ef53b3e1ef83e313b127a6010838b020a27a2766ca2107be1e32765c7c307b61f5a737c5331a0f11cc7374ccb87be0f6c3de49e584d2341a3becccb13ca0f7c3be4ccb87b20f4c3bf4a2f99960f7c1ec8a2e810307f404c808083f30fe40fc455b84e2156c6cb4ec784e239dc6cb4cc785a61c42267cb3b099e30da620c11f1725198617f83050cc230aa267c2ff18550eb600d8065001201841d68010885718ec62084cf08552306408894702fe22223fbc7f7198e2302762c4cf04493b0e27e84809a0f39846834ea789423a9a330cc2500961982525ca4b018e1e7a2fdceaf0bf53b06770806c8cc313f43304ebf8302351275ec6bb1b961482071c50b01c537766ee8d51045e37c2634c26d1c2e0a240e08c689d770f8c6904eb388ca0e6c5df824109e53aa60b684649d4f060c66d44cd899a1bc20b7c4f308ca05bc12081a09cdf060466d4e27895210ea6f4ce270049372e1b38b8c8b1b09d4282846f1b96163412b4dcb832e39ba10cc219044d370e2a6854f026135ae1f8871c9a1315342a881fa902b09d410d825c88eb342423a88149a2f129c2204d09822a205266bc4b709720d9c2b646df9c2e09b478741ab8356372c6f481a71bb906ae36f81b50356374236fcdc3035e36ea342c6850dbd332627c83e30c0d32f665e8d170222342240accd7021e332223ac1131ad511a6234847510f52006437881503062002752c17d02fe254a234cea508d221b243fc87f11ca05f444a487f830205fc43f446988d221d2752c46f08e62bba23acaf308d62be2092c47515e500c601881df024a15ea345c68b01250f5e1eb87ca97b7099c098435f86be0f0c5ed4ea19d5a0c7a74fc02700b13a6e10d825e9b33008c0108d989d2f00fc0c8818b1d2312a421c416d82da068266ec2b71a8d336e66e84c119b5337666e8518966713ec5994dad98ba36dc6d64e8f87be134a62ec41905e2118a5e3c4f7178e130425f8c5c862f0d7c18b4e8d80963732744c3f91b6521e643c849b10912ffe2848bff0c9139de73b85f094eb09ac53a442d830210b2743c3db17113a1674c85f11b2d3a061368e709cfb0f743034e779d3239c2739c0c7041539c610b825e9cdf086c1194e6b81f6193a707c2fb1c1d398e74c825c86fb0df47414e25870a0fe41d84e2387c60e626c8c5151c4a13bc1284ba5974a074264fc07d1b211ee664f87b88e3312ac38c471189321c426c3c3e91b0d28362548e228d67148c506434d8a4a1aca1a5c34d0a9a0d2a016c305005a01623d0c7a11e29190627b864096b313e45ac4e618412024a72dc3d70c2d394e0638f149ca3012416e4e4b9cc23c52724c313078d111e2238d969c83053c1ef84069c7f11dc43c4e3b95fa126c5474e3983a207f2397c0710e5d38b6030806706a138ae03180670799389e6db88fc9b7f09c46df4c8d888210ec20a82dc98270f546464a47982600ea118c65d046222b2522ca4507b60f845234e258a2a118a711c417030e10ea0bac17503a1388608180cd0265356e28b8d5a8bc3070c2f046dd8386078a1bbc5c50dba0dda706c2171bcd2dbe0be8b6e9c1707541444a0d8a52149450649ef8a4e14a44f74e03898a39ca6fec1c10ce137ce1388d2e9b9b019c6e64ded87b621526efc52d1bbd379e138825e9bc70f6c2044ddf9b6e1c4a6c3c1031b0d1c4e1c2871292bb154c4ae8130831f063c1e546dd9d463aa40eb85be8cdf00cc337416989de05a436e4a05803e28126e6c2b700491bde27a86f69b7f39c411246ff89f61bfa124c24901d209426cbc27105152dbe6978b6f10492fee2808bfb166d325628a8db709e527d66cb89f4980f32546458c071b7536f60be81ba993705f44124b0585fa0c2464d48fd8a2e23f24d5c4f513562c126dbc21d1b6d013e028804e9b73035c07c470189ea1c026d9c3851b1d32566d98c949b6f087c01242c98a020b226dac4c3072524461ee891093eb270413a897892230dac204490f921e244233cc67913e936ce0d981a7191d36c628b8389043e13ca6d6c5171d0d36ae10b8b6a8d1b01f43464da181b2091a6cec4fb0bc1))) (q (q (ReplayFast.packedGroup 6 0x24164e38c830ef11e2e3c58a18906f3cf43db8c8314e507ce277805307de09a42b084551e8a0e142a88e2b04ca152c29e85450a9e10fc0bc81f3031236dc21c8f3308ce20dc46ec90511e624c4667892e906f084c62b8a9314fe274c3da8a1f029e36fa342c68f0025014e3838685070a15441e3856104d22c7c05c8b53057a014c28b8e2b106e339412884ef1e02318a46dca19120a1e2e641878a906f0e142a883c704d22c7c05c8b53057a014c715853d0a9e20dc3478c6d031236da41bc3850aa20f1c1348b1f01720b8c5a947c395f63832383c2690e0d1d8e2a5853d08ba09423adc953128e1d6c4868955029e3cf2383c5970a663d1c24c8f5915f91a162b0826908aa099413f4455870a15442a5854507f207e41738f53078e0d8405c845516a5158613285450ac20fe47af45618a6609a413287630e0e1a142b0826d04e21dd441b80c7171226da2b0c8dd0e0e099413487630ac223b43e1898911b62a923e1c2690e0e23742b088ed04ca1d8c0a7876711b61f0a476caa7029e1f122b0c8dd0d0a1c1c13282690ec614cc2b088ed018e053c5c48aec91db085c3f78775177a386c475c13f1e75158646e86850e0e09941348763029a14cc475813d0ac123ae3b580c71712268246ec26504d21d8c34282170e0e14cc1c28551051617c42fa8e7b1d3218d41138e7101f60f241f7840711ba031c3ec85610ed52376553856113111a16383826504d21d8c34288ed0e9a238c0a78f3d11d51a16383826504d21d8c13686850e42236c3b0814f12991a164b2870704ca09a43b1821b0aa2252c3af814f0d0a0fbc58f80fb1d0a379a383c2650e0e2454132870711ba245c134876311b7142413a85510e4639a41f7865d163e3a6473547779c963ce2383c26504d21d8c10b8777148625e477e89f50e0e0fbc68c470784ca09a477e8979042e154458f80fb0e0e3a6a3bbc26504d21d8c2a883850c921d9464189728c93141473486a90cba196c7978e991c3e09d43278b3f0c911d8e2998763137223bc3bb80c7171227023b1c76312061d3c47c88db04e6053c39089008ec714cc6168b69018e1d8a5b4cb8913f22da45094c2d985a25a23b1c77b1ed21d8a5b4cf6d042a14245b486ab0f0d3db64b48b8912e13dae3c489e31906284a616c9e313c21dec61689d89ed3085406387890f0e09cc5de81470e453d9e5ff89de8cf719ec4ad4bff8f0a031c47f456184da086c5ff85609a333464324445588aa12e27b2caff09322bd27b1c9a7093226b27b0c49914753d7e28784269e8724bc3da89d3143e29fc7a18a929ebb12c416446ad95d21ab43f54f4589362ad47a8853304d23d145078c730f093d167a882691eba298c7a287ea9ebb3d4424d82691eb13d6e0878d969eb32ad464187e69eaf1b541144f5584e21c8a7a9c38505ce3b946214f518936256a7a7cf410df53d3647c890b18a225327a5c2691e8d3d263c980c714453d1e3ee8951155631cc5794f45859a302a7a1c14f088d3d061d280b9163d1f7e6288aaf19061f7a59fc0fb167d3afe27284dd1d7d311e62387dc97030ff45c04ebf89d613c45d243cd820a0f32643c49f190d32a617e8ca893d30c544f446dd893a1b7275cc4731d7d1cbe133872e96030f7c5804b97835a2e5a20cc51308312fce04f8bf286ef3ae41bb405b804e016a62ec51318b93cfe29584df09ce12dc2318365097508f627c823c9cf3099471c4d5d8932357258ac4fb1629357e24e8d5e8e2714b43894637893218da5f1c3d517c5059e0c6819102ce3422723c0471cf130d61e18e46899b30d46fd43bb87ba0b4c266424f89ea0e0432b8c130c56093c1dd4f3d9b2e239c59b4f3b8cba3a6474d4efb82aa0aaa73fc5731cfd273628d8519098e27325eec26717b91a160a7868488bf104c77d845e82ef067c0bb4d6581823592643c3e1190d307e27e8c1e9c47031c7114f39818e0f8c08b4f3795aa03fc3f64f3595f212c457e4f3387ce129c18a82d706a13cc609e813b194d3cbe51680c70f39293627b84f914993cb620d81d09e57088415f4f29842e08a2009c01304993c9e2068d82967313e459c4e7f9cfe15b2791c5050a353c8613585709e3f060430a4f1b8a52086c3024f1987f23b1e1f387048c2b13ec32585350c2a175c762cec50851100613885b3166e1c8c33384011d8d2d361388b4d0e453b1e2fb8d9697ff2ffc33f8e991e312d361f78401163e03ec76345db8a12085427d85230c0e14d42ed85eb169a3c6609f8de6965b2cb459b4f1787b63192731c4851cc535be6b78a4f059e29ba666c3dd19993c4e2b38efa9e0313f438c8dde9ddf12d42b44e7f8ae60a941518dcb0ad535de73f867f1d3216246bb825e803f007c0118a69167a0b7a042c097010936d66da8e6897bb094c5ee4ecb8a1a15b2213c27b0ad9093e1918327049d0eae30b84c7084d097624983ab04b902462328463095e119c04849b793ea26da435c47110d538c62948cd09c53085c7774de589f638c2216c2d30859360e169800699db131c7144ceb84d204ba20cc41905e2117a47ec239033e088c01d88fd16ed09666f88de504b2360a672c45305c5076e0ed8ced19ca07546754cb58a82153c15145e189f61782028c0511969302e1f180c718160e626f0c4a9087d37060e188149a6303345b64ce99d960f8c1ef8aa49537) (ReplayFast.packedGroup 6 0x141422e84d30f1e1d441c08c4519fa2ccc7348179083e102c32e87930c362d7c6f044d3818e244a22ec2651452115610d826d0e4204e45de4447926a0fc449944278516239c12b44238382155a200c49b12590f36504849b13a1036e27780da872b0994489437d81fe031c3bb427d81fe356478a411981fe0f646bb409184d23d9a00bc28b0be217cc73d8f1d164d003e5c489b88017002c28b851309fe0994134800f01220df400b86ff0aa2046413e839519d21e6c3c385db0ee50e56291839507b626aa1cac77b0f1a2d3463e427d8a460df42a883df0c0e19b42f88ef104fa163c1f78b1f01f626ac1ca427d8a4626ac4fa41198a461bfc08c842718d609f44fa411984fa2452048c26504d2003c1be800b09fe144c28b80170a461bfc048890b0eb224d477383e30b1e04f432c40918016145c1328269001e0df427f8513002e148c6c580910efe3aec4ec40918016145c6c5826504d2003c1be84ff0a26005c29180911d761f5c3e8876b0b1a1cb2048c00b0a2e0994134800f06fa13fc2898017154a2a7c4c4858d1099005e00b894d0fb227ec5538d8b0a523aea00bc45d002e14a41e64017802e1d8478b87c4802f0f7c4d5400b84ca09a41be800f070a154400583c907de005c22e86ff06fa153c048894d0ec2245c48183df029e134a048c0910fb227ec22a8aa681233dac294809107be181c31886e71c8228b2048c7890f3a1f1429483db1e2e181c36285b11926130c33f817908ce1f945e78c6d0ab5005e048826504d20df400b40918a460994134800f0a9e13d4048804f0c2e397c30e86f70232119c51489130f32031c1cc8f29058e05e42118441146d046613289be812304644a481190aa20e1400583c907de09a4007840109ea148c048874e823315441348119088e15441c2800b07920fbc7aa89f68233003c63e400b8232141c00583ef001e148c07d85610c671404668456184ca09a42a8856107be0f8c32386331441191e132826906fa3d3432386808c6718cc76745618ac21d643bf87910c6731447798e0c8ac3013c1ed8755088f2d34767411984d209941be8119088e1f641ed87c4888f0f7c1f18aa6823309a4132837d02320f367b589028233141c134826506fa04641e6879c8233003c28384f504ca09a41be85290c0e18c400583ef0232253472087608233141c134800b1dca0fbc07d826506fa003c1c28529192616c436281791b3a070427a866d1de239c410b86170c3a181c33f865d04d214f408c84470f8a1f946da868f0ab7108c3ef411989ea195c2d682691d7623b408c8cfb00d2155e10081f48a0f09a400583ef04ca0df400785070fde2bb44b28a431426053c1ef84fb09a714a4269450784d2002c1f780fb04ca003c29186ff19d2181c30b866d0cae19fc72f8ef10b5a141c4fc89c10f0e240468089e08a0f141c1388e031bcd141e77e8f15122911763f7896514262af422ac52900a5114629485b08017154413480b90df6002c1c283b104ca0df4228827f0ec511461348ee4884f1d7c13e8760872b0e544b889b71ce10e561ca864f1d02290a1caca131382330c3c342bd84da3a6a13ec5b307be1d3c2008750820b0f7c2d8400b870a15441e3826901720ec415e826506fa152c29e8ee5020a13cc00583950df61144209845b08ba09f43ad88fa84fb09f422a842704aa38247038ddd0aad109e13e82df04aa109a22acc4912c1109e6f88deb18922484168893a872b0994134837d0d660e5407d800f084e013c6748ecf0f861f141ef8aa6884f2ae467e85b313250e5627d838504d2154407d826506fa003c2138ecf17fe0e52213c4fb042e3aec21384471ce217ac29a8ce907b61f0c3ec444784e209b43ba44278f3619243b2437d8a8a0fe42878455084d0cbe664863109f20b341b58b590812045419741f387b61d620a6c14f1b2d004e27780128123053c747405387c6031c5e8404f9d9a0f8c1ed879080432aec1ed8aea802f25843f586ad14822c0c5078ab9018e111a007c70700a60e842a8826907de158422a85171e8a14cc1c28e2b04ca152c29e804f001e005c010814d0d1e104c11c8f0101221b8a0a6c1f30a0e156c3ec87a90fca05341be455b8e460b24138878309621e02283c79d0f2e3d743ca41f383e60f34164890f18e628942588a26879b28b4641891683e707cc1e68e410c663c74734850314ba387443b43cd929a320c55341f38e460b2459b82710cca18d47208678804314f42a5855104ca09a47a2856108aa014c007801707de0e1471586e11e02104c010895b12021d7c48a896512960f344ac402180421f5c3cd87870fd21f8c3f78507096205342ad4021804207cc78a8efd018e2acc5528ab7157a0f3628384b1029e156a0f9c9f91382284c5058a071c821a0c64840218b9a175470f86350042390451c8a3d1922290a010cae115ca32445764017802e1ed4538892f018e3d0a00bc8db0d0a2414479400f8ac20e1413485510a96008c00b8021001e10541e68dcd03e61c4a342c3ef0d0a104c5448e690cb6199470f863518a22a0472087b68d0b0e146d88d470799013e029855104d23d041f7856108aa145c7a283851c5609942a5853d0a9e013c34284ef1dca087410f8bdf03e60b1c15b8ef51d1a3734780843b0082119c07c814b11ba1e2c4e987b5181629c23c5c78b106e)) (q (ReplayFast.packedGroup 6 0x29041368a0e883f00fc0c884131d2d0f063f3849b0f650efe0b2819b03210ace1598ef5087d0e561a289e6865b010c0c843279606258c6418aba838f285c3d3814f14a9058e0b181c6859727cc571428f86c20c62001c00308a6008c0d1428780ca391211ec13d028e34ea10cc803102e05fc0c0889083eb15ac6e5856c83e304ac09a83e91cd9072e79a8b0282e3313c30489d4822f01f425581ca8123128424f88b2806303ec269400b801e09a43f5800f04d2002c0b8811703e227e43e68aa5158603fc2a280c71ca602442e685d51342189477885ad0a2e00c20f8c00f00162b4c0f880ff001e283a0f8c11703e2031c0b8814f001e002c79c85ab1cbe187437c8e5313d907c60078ab882e3003c1328a4082bb1b5437c41598a4e14a447b41198382098208bc00f12c102461058171057900c67388e0d0da609ac5768ac31a5a343a007c117006204640078091091211dc132883a8237141465b41178232003c10b85290122002c13485451e2a17343128ef1022e046c0ac8b95196e130c27f8ac107b203fc690825f161e0ef41e0826b07de122c2b68ae682b31514134800b012204640078031022e046c23b886482373c5473d85f10bae199c2ea86350b5a2cdc3698e750d52390413584ff07de15b479b4117823202440078f150bae199c018800b04d21ee470e8b890e5100c604881190062045c00582690f722e240078f150baa16b43e08ee31531045e1328a168063099450a800f0016045c01882690f3d045e134811b022e1e7a08dc00b1581045e08c8091001e3c542e68ef1042e097c1358e0d161e1894294854507b2348452b850f0ada0fbc1df848b14a500c607f8ac0802f13d458e400f93ee002c048811904d21df400782691712005c3bd400f801609a43be8119012209940074017829e005c14782870be2131460c4017829e005c135854502b200c448e822b09fe14042ea86351c820fbc2b68a1080631c0c0a78017084206d40188e69098a089c2ea85ad022d00c632e86650b5239ec31a811b04321024196803082b3053c00b851f0cba16a408bc141022d0466048800b04d209942a28cd502ba046447c88ef11ee056447a41618ada18d40b04159829e1be45988e4116ae188c1f789030bee143c22a41199292002c4a1854504ca02440ae800b0232053c1ca411982b216ac2d785ad0c3a18e42fa86f9120e0a2c135826d02c223842f1811882c30fbc720415d84d21d72061c09d1da10246061815d0a2e002c1348cd50122099411e81f1126a241c3aa8161029e34940fa423d99aa242449f87571232203c0a784771e7a07d44a241f1818609a4132809103e21d443ac84230ec2040411e41f18186002c1348cd5012214a42a8854f01fe0b2c48d881108ee16c428f865d0c3616242228ac9058e0c9c168830b124e251c1a881f118450b2e04880ff0186002c1348cd504ca14a42a8854f047a34942d8851f0cba16a430d8589088a2b245f182c7064e0c2c48b8931160201a41a8423d8186057428b800b04d2335404885290a8a34942d8851f0cba3a642c48ac90c7a0fbc2b6826b04c2122c4ad4119927a09c4223811882c324cc483842312790576061841f11d1030e13280c31452099400582690186031c3c7838102ba28bc04882170a52153c0b08179047a119c28f865d0c3611141638de108261e5c3808794847b1104636843b058e1e542058503047905860638091104a175c333845d0a3d0576061809104d209940ae80c71e921c9423981811b55057613280c31451036e281846f0a3103261388426818b2ad424d8a6e8187031406380c3001609a43e540c384d2031406386910192030c00580c10f72024410b8529083e0e0422e851f16d616c432e81790c361114163842502ba0b2c166816101b63d2c252c4131bc1058628f865d09ea074c28187010c0a05842be84a481b7002c13485510a9e1dbc34b87db0f62378420a8417039601ec75580db00490576134815d1bc21e9420987010f45117622e850784d21e9a22ec26908ee1cca211c3f11ea9031606282690f8107d628f86650c6a15145db8a75080d03160058a9901221174062800b04d21ee427a81d301fe07d42118a4f029e03fc23884770a0e20942ea8e7b0b5a18d42f88b01122217241474507829e03fc269826b1e7a085c2a285571cd2130c27f85070c62101c1f7856d1575141e74c858904c6141c1e04557829e085c32e86650cce16a474c86350bee2c041318911051e057c0184423829e085c28f8b6b0cba199c0bc85a91d3217dc5808263051e01a4211445d8122002c134845d0aae2a5407f87ba8aaf09a4525800b0f72024410b8529018e1f1c1c085570a3e16c432e861b088a2dac1638179084a1f3c6f087d308261c043e8455788ee1cb222ec2691496002c3dc8091083e15142a787c30aae09ac2ad80c70ed61f1c3ec8517070215b41f783bd0c52397c78e88250a3e3a0c0bc846708ba311a2adc091001609a43dc8a4b0aae09ac3e182170a52107c2a28a9513122a9c28b856d07de213423b851f0b62197474c858904c60efc2458aa08aaf39c426985e50bd23c743158e6909862b0409e83bc8a0f122c2e044d39cee0a2a0fac5291dba1b1429a8d9d040205e42d781c103ea01a4580445d98da1f4222acb190ad9107e048800b04ca09a422a8a2f0a52) (ReplayFast.packedGroup 6 0x2d5222cc04d08ce34fc01f84bb009a119c69f8041082613f413f853901b20b1c28a819b08c23bfc02684a7092e13d436082390d661c043d586171e3a18742d98db5157509fe026846718da104c21c827f1d160b5602582dc84ff01342338c6d140a1b0402684fd08ce104c21c8c6d00960b5c2d48515004a0b5422c8c051e7e3bfa128c04d0826119c3b184a9087238d423384131c4e06242548439141a1d9427e86c106e63c2c1bd833f05ae02942d480250a2a1dac13f82508ed703545ba8253013602dc07c47638ec601323b2c35706b6066a3b1c46706e6129c63684131da6012c0c58f0308b11cde40b88550e6e302c41847618a52278a3adcc7103f51d4627787508eb313bc0b4475189c21d423abc6c108ce110416b85a282d305a421d4751849a0b540d140518826145427e86c108ce36c477f80511809094606c851516821824128474f818e2ce2396c49f1cf91b8629486e08e4b36cc05c8ed68e47099c5f6472187b60f84421437780be0dda383c1f7065a07ea380c5b5019e03e237fc50107a60fc446241f387c607ca37dc6bb06ce1482239c25308e509f61ec827c8dd70f8c1ea87c88dcf12d4049467984f219e2371c3dd07b629aa370c52513f90976135825c8dab2aac7a386a999960f8c3e74697832a06ea348c07d07d604c2345c5f70c491a161f88c288a8b15145314683818e32da2a2c9c50a8a1a0c13a821b0a0239a44758bfa8d0729644e2854511be3ae440d4545838e2992224c3eb0a890afe15f84488d030f7c28d467f8a1e2c4233cc51104a6187a32bccd70ad519260268a59138a298c28f865d1cf6247c61e883c89670fe4259464787fa024a320c573052a07d2194c32906471904192832319e119066fa832b19e90ca667b8e01065237da31ec2791db2024a31cc50f07fa3bba318c1790c4918be541820b02f218ae060862596da31e421b45178dd6256a143c2690a2d0016002828684970014125438d800a0e32211c0050845188e0028e4683eb00140fa461f800a39fa00fc005003d182600288fc815b00140564603800a36b22ffc0051e0117ee0028b768beb00144f245f3800a32522f2c0051651176e0028ebc8b93001434545c1800a39822dac0051b2916be0028dcc8b5700146ef45a9800a36da2d1c00516790476002811c8b1f00145c6457d800a28fa283c0051405024e0028092804b001401244b38a1e3d3a0e3c1c714c5097e2558e4e838f141c1fc81c7149e296422e86bb12f629541ed857d19fa247a0e3c50707f22714527850709660f9c52c8a4d08ba29541ed81c712f614442c684c5070a0b9c1e38a5f01f60c2c24c84910cda12bc778825e8b1b01345278a5914aa0f6c22e851b0afb126452f41c7942e117470d826d0cba199c3908e990c8217dc0e38e171156158614481c104021ba2259ca4f14b211745228a4914c635bc259855b979e130c668401987f21aea003c3e105a60eec26084c30032001a2abc26b1ce11516134807d193e04cc1858d028a0f293c528804d0a0e298a28bc4ab00fa07f2283ca5907aa117452f84990b6113fe00280931cc23bea12fcf2104bd134e6438b488967127c52c447384f2015a22ec529138911660cf8d7a88af05e4622445589362ea2225c26d1c16385a223c5271cb5046e10a811a886f09a403e841f895607fa1ddc49f07750efe136828a86d705546c4428d851a32bc7078e1285eb140c282881e851b0a346548cac85d727141b589d085ab105c0b2843a855b0c945c9429f8fee230213dc27b0226044468d427b9966043c66f424b80c6024a103cc0f009b0134092cd7d14b211dc436404d94c6049443d403f85be0b742538c6c806709ec5fa82828007013401f816502b638f40d08089173a1454019800308b2107c15a8db7004a035447e84231d2616d20dece23018e3d5a019c03f02ca056c0d08e3d173a00cc32f808d1dee0644227841f0a2a0b1c21b818b01fa05e40ca8055040e092c14f8213037a293c48f80c70a0e3afc0fd41bd837a293c5228398837b187c31189af0bae08a449088091a4a06f2125c04d007e05940ad81a11c7a02245ce803308ae023477b8191089e107c16b8de8840f03dc0b2803f1c7a02845ce8033089e068406c80c3040e030c1258da305fa367a125cc8905fa042609c8d50806700cc125803f1c7a2e74026808902ca06841df844b0186056c0848ba3028a11746d341098272092a019c03f1c7a2e740b281a1077e030c05082f5049600cc09c8ba7007e38f45ce804d011205940d083bf02b6030c050844b05ea092c019845d088d00ce125803f173a05940d083bf0886030c07e803302120bdc17581470c0618bc2338443027233840a284b3194e298a084c03301fa03dc678403382ca00fc0d080c3173a110c12583bf089614540ad803302722e7c0a281471b4a3acc6d7403385d600cc2ff841d1dc204240e9885a80670cac01982f7055a0bac2fd82d4849700fc71e80f708aa02846a78473007e2e740b281a1077e064421a80f708aa119c28a817909a6092c10984ff05ee352a27fca6316d6247a269c04d007e38f45ce808902ca06841df80f70896056c1208e93084511ce22a80f71a991176120842288ab059406c81a0888f04e40a28da8884f080c46b406f864a0db42d1806e8847356c6f4438d871a0e2c01244219366))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3e2828a830b16069c699478d906a1dec419477596da1b8e72c84368b0730bc47f45818dc62a7201cc5050a32197431d8c6f0e22191424c8e991cf614946328c7702f600e21dbc5250b610ed63fa880702fe22021c1c7531e450ac624e88a8838b126c50e417b8932386c32d85250a0a08541c78c64815f1dd444240398072103c292820b02f62ccc15880af0b0616042e18383076a0edc56782bd03891e2624c87888f17126c4c247899ae2103c5c38179058e1dca160c78105810dae132836a8eef12fc3bb401f8036007a2d1c27f0b451e062878b8084ff105413f477f87b62c8a127c3d3049d0eae27b83aa8ef70f6c28d47778a5e33b200fc00d003d198618486608d8b14a43624775997623ca3b9c2871afe327a3b7c26d11391dae6fc8dff05ee38123b4c03f1162161e53385b08093012417042bb857639421c7c4f5081e2e1c1c785868ecf267c1ed898e8ecb2aac66487dc8bf714b45f085fa8ec72abc1ed8adc8eb71acc2d847578eae0f8c1ea87688eaf261c1ec87668eab262c1ed899a8e9f358454e4737807e16c2224c2c708910a5e5788a3715560a5c4a8472787b62182390c8bb1976277a38eca7709362b32019c35906b600ca1efc71d0f820f7c551471d87b60f8c3ea470193162394639876c8db323a435bcc830ee11aae10a896e8d530e241d846218a0a140c4d146098a52149441645e1924a24d41f089268aef15dc4c083e1131116d64ce83db131915de1ee83db12f915762da898907be1d9a2adc55b112a126444b455b893a12844d244bb8a4614944d8446d89760f8c236425199961aa454e403f807e09421f2c75b03ed0f5e1f180c70db10c3e04b81fa83df07bc1eb87b283df0f941ec8a76837b07bc2bb8ca5060632aa092cb05193a0c046fd403f824a104c01f84671a4a06f400784131c4e05e435541bd88ce389c0bc800f08ee3114410403f807e293c01f847710a500fe01f8d25024a003c23381bd07b62b8c519899f1186130c4fb41bd89920c3c28289ad113212740de8b14899314a42928a08861f39a432e861b1cf6104c6688497087231b41638179061d00fe01f891f007e22ac007897b188a0cbe0be883c837b05e42ad82c71a7d00fe69281bd024a104c0078467007e05e46228621135a14942f0403f837a04942338d3f18da129c2a682670992143429584fd001e366401f8e51008a054c09a41bd824a003c23381bd12b623a43ae888d0a4a15720dec413037a05e46368497065d06f66228621037a180e29289ac865f31b425387ad065e141467e8cd30a4a031c3f3432f8f5a26b43b88985133e149419744c98c1205e400784c90c061adc4ad892311be252434488f08d6f05e400786ab988a25ea264c6b3001e11dc3048179024a104c23384c90c42204c2f0c267188a26b444c81530bc20f6c4cf45e1893a304c4cc83e916b20304097896f01f61782310c2c7059a3b4c4c28c45125906f60de8c4509a226b444c8771093a0f8c3a74609824a119c0078c6d094e125c69f82c70d6626d42ad8e6907c219744c28a9111662a2c74c8dc113a106f662281bd0ee1132600789b508ee20846928733018e334a1c9c4c90725180e4498c45110517ee1c280ac8b6b0f8c63f455f842e06f22aec49d07c62e12261c1c30b950a5e10a85050a4a386c6418c450d56199c3ee8179018217dc3128a85052e3b7a22ece651b811066075855c86ff14a4292889c84ff0b5c769424390a611bc55842298802256a023c043008e04d20f9c5b50269066e0f9875507be24d2007c00f1a4901462d98b7f03f1003e12886c103360134028827f06fe29a469b82c709fa14ac2098db10a2213d4233845d098612a40078e2703122d1c0bc85fb05ba084c15a841918ba2d5425a86090486000c1fc855f183e0fb42da80f9018208a42ea85d70c4214d469580c48987117413f8cef19a2130c5e78b1510a605f445d445d8a4a38fc22e40518d82066c026837f09fa14ac2098db1094e0b6416b87570b5201422d9c3f913790dfe0268467082634fc0bc837e897720fc1f2872888db0f84393419b8336094222fc503119d116643283db10a50b5670c87fe85932bdc24e88cc84a3094441e846f14b5094623b846d10e908e657f849b1521066e06c819b009a094407b80f5047215e409c859c8473119c2098e27031212a421c8a0d09fa1b046d88051004a08e462e425181b2066c02684670826389c0c484a90872094428a86c10c060b2427484eb0a5a14ec5a7845916aa39545b281ed05e20d3c16a44598742117a164c467009a104c0cd8e270a2a1b040c48603000603642548439058e05e450684fd1b62014401284f104260b5c15a841916aa12bc1f7836708b203e42da82c90e6e11dc532445984fe349406082290b9a175470f86210e3a0e6455d437f88ce10e47698497162a09fe35b8a448337013413f837f02f2129c2a6849708ce349422c82f303360d841fb85b288b30134209846708b212ec6c046b788ee1876390885288b30dfc13f804d0826067c026818b0006129c69284fd01b205e424b84590e2616ce5338b1488b3349402684a7092e13d4360821304721acc38087ab0d6d0dfe026827f094e119c69f8459058e153424b851505e6066c22f836116aa0fdc1bf8a6715a22f3c2d98aba88b3119c0268d3f0a2a116415c82b508be) (q (ReplayFast.packedGroup 6 0x6f40e343c590560f14346477f91860f6c45d4427884e21ea3b8cce30b611dbe07483b086b30d6c1ac856e884f109c520476585ae1e5a3a7ce5d01250f661ec8d6c8e87128c4e8472b8e5621b23a0c17f18bd0736282821b03991cfe24f89848e57127c42443d987a60f7442043bf877e0f641f1884a898f146428d865d0a4e131c2948ac50c76275c6c189c8822f0fac08b4721870a310a380cafd09322bca375c2d9087d1b5e2228a6e8d6f33bc2d8402b80563c42353c7ab0b611a7e34f83e307b222d2250c9ff0942227a34fc74107aa1d0a341c3db13e119ae4fb83db13bd194e4dd83db137119466a98ac107aa2a8a318cc5906a10b2e31783db059518be55d895f15690b1627882c48c4714b46064081810207da2f0c3fd0761172e033806106521b5a2bcc5050ef508be6a78def045e3762266c0e107610c7e16d84cc832704dc09c831f032615e22c0c36517e9156e6478dd505fe3762266c1bd0a890c1e6e382ff1b910a360148027196506f60de828c86070c1c266830906063262266cca1060a37e2092c1250ab5130e26684c30d4e32722adcca11c0a0bfc6ff42c589de0b12268ced51199130e61382f719310c1e7028c9d060e37da224c52d07d2307a1dfc72b07aa1ca21ddc6eb152e0f643de43af93d216a21d5cba5050d0b9e7068f5b1e2900d601a82e713590e3e3b8898f190623a2173c2e7006a1d9a173c035133e149401f82e70b6200d468542e7806a23a401f803505ce0eac4bb838f0d6e263a1c7c51f0cce17dc32e8e7b094e263c1c788e887570b9c01a8525007e13d428f865d0cce39ec30385f7092e12642ad897513362394380898b071f1dfc5c484d1018218c411242e7806a15dc01f80350a4a1e2c2d842bd92fe265214bc96912d625b4003896684a3126424d898280731cc40638850806b00d401c895b0a0a00fc28c865d1cf6199c2fb865b0bb23a643b788a719fe20e2071c06500c2194a01cc039006a141401f895b042a2c4c65b404f8a523c8a01cc0350a0a00fc01c85190cba199c73d85f7009e18bc4ad404f809e12a401a80390a0a00fc28c865d0cce17dc74c826912b633140bc8c691411013e01a803901c6013c4ad84970a0a00fc28c86670bee197474c8269198a05e463489ce809f00d4071804f14d9038e01a8505007e146432e863b1e3a038c56b8aa1093e0b4c1f083aa81c700e401a80e312b6127c24b8505007e146433385f70cba3a641348cc502f231a44fe40e387ba00d4282803f01c60eec3708c6512b5038e4ad8cfd0a522772027c95b14f60f6c67e8529139d00e651d8035806a013c282803f0a32197401c849d052e227a01cc505007e146432e8e990a4a1c843bd89f71976230a01ac03f009e00d401c84ab0016038c12889490eba30c447f42518a0a146433385f70cba3a6473d8cc5041605e46348bfe81c7141428c86670bee09443e083af13bd00e60278035007e00e4071800b07d614b460f85050a32199c2fb865d1cf618bc74c857505ce03ec15e88fe81c700fc28285190cce17dc32e8e7b0c5e038c49c41858df21114060844881c712ac4a480e3128500e601c81850a0a00fc28c865d1cf60e3c34f8e730b2d0e3e28285190cba1494664851b0eca141428c865b0a4a0e3c10a875c80730614027803f0a4a19ac01c8f22875f053c1df42979d320af409b8c2e84a3141428c86670bee197474c893513b20ebc66241f380ca01840fe4039833600e412841c58ca2121440a404f809e00fc15885250a0a146432e8e7b038a1dec485878d1145071628285190cba39ec158852511421e34483404f807e013c28285190cba39ec3cf404f806a013c01f8297038a0fac5f5807d09fa002c2968bbb070a3ccc60f85750a1e0fe46c38ba503e6188c14342978a0a146432e8e7b120e085465b8a83018205e43ba41c5895628cc0718a30809f00fc02781858a0a00fc28c865d0c8a00d43c48296809f013c29285050a32146c32e84991cf61e4a071c3810efd032e20884b101c502be10a8682806b130c01a85250a0a00fc3d585cb0196146c6418185093a1cfa01ac4c3021a071470d865d1d32149401f8581083a00d405782150f1e386c32e8e99093a226c13682bd027e2ef201ac5250936061479185e107ba00d44ec4581807e22bc3a7858089871494282803f09861784200851a898700fc0e284c30952002c70d86670bee197474c8cc502f231a43d2818513a11e9601f8525018a1e3e53e8f228987002c0e28e1b0cce17dc32e8e99007e16040c2874f093224a466281790986125c634474f830a14942828f230ef6178401c8a78830b14940c245818a4a330479185e1007216020e2c5250a0a00fc28c865d0e9e071427a86070ef60f8450d474f8a4a288450c849b07ba146a2e5c03f115a146a261c4990936272a1d7c17918d108d63a78d6107aa2afa0c2c49b07c23c8a0afc49d1119032e01f888b1e4502c607e88bd03fd00d666285050a32197473d820b006a085432d85d91d32130c13682bd0b961e3c11a80b102be06141d780ca8f4723d41ed88f88f3f1e644898e7314511e4e48687931ce6288a3cec2c70f2d1e6e29284f518c11e5e2538c031a2d1e362828cff0f191dfe134877e8f2b052c6f1477f80fa1dfa3c8c5050a4a146a3b7ca83007e1e443c78cff0edd1e463fe844b1059) (ReplayFast.packedGroup 6 0xa5c15c85788727299c45784c685eb0f6417a851a849f032c2878bf4848f0fa42d9838518c61dba027ca67049e22bc21e8393009e357c123443d915e341a127c8b1115e256c21e8a670e82203c408880b049e203225dc0cb0ae607e21c6cc7517e90e0e02884bb00a2172c14e8d0701960e0c1c682650d7a19e22e5c0cb07060e3413280510e1a19e21c1c051070612ee236872b0c1216c21c1c5af070606043bb8e6f09761cfc30a44bb8b5e0e0c0c08cc4870723a42d785a509260e0a003c65d0f4a13d43a9865d0976001c3a98d63124d16be02882bb857625422a7c5c103ed130e2e0831089771a644794493893e24b2224c29d0dc227fc79182170eda3aec4c5438d80a20e3445784491a0e117e75387fe88931d4c40988af111a05fc5e3443d911222140038886809f1fcc02787f08727085410b8818871f1914249438d80a221b402888af0f5e25444ff86c502fa231a048c0911052013c40e431182ae0a9a15ccf2310fe1b12065c051009a032a11cc40f09321a82065c2b9019608e41888d0710f90c4624f8a908573032c0288af4819708e402882570cba18ec14e838d0622032c15c438d853a2b640658a84862327dc75c8864856b0f8415a42dd8f56127c3d985f914dd0aee3ee8c8315550ae64248eb9030231bc4e742b5893e32fa159c2d31279091e4318847000e214211cc05116ce24b411c8949000e24e211cc05112a108c66ba8af4844339bc3a9421182a632e20d4cbc117ae06a459d41f184420b0a0dec1bd01ee1daa0edc06300ce0f2a057c95b030221ca040c2670c4501460288413015e37842548083001629a471c80450c7e084404041cf84d2112205bc4c30b9502be67780af03e200fc05b8769070a3a241fc817598c62d52042c3e902e9014602884a9184602140288a6904d212a422f8e3880a3073c6778247184610f42a0854d00a21da20e7c083041a11fc0428a69039e0b1c123803f0a3e08c478e823903b62d7474442318a3e08c43b44247810600fc0428575016e09a42248a670a3e197430d8ad1095216c438e82c71845090630d839282df14a429289dc810b00fc3d5816f0a6602120f8c03f19de1eac0b7417587f21c120b7c5b10a5214944ad867b0e0502de53e8cef0eb5004e27684e700250216062822902de031c1e04083815e02142398083016e02142548c23015e082442f803f02ea094c0a9857682eb1acc53e80c10b6205be062838f045102de677803f14fa1d6a042c0b70952099404284131bc2020c10489e70c7e07f205bc083010a02bc30284130a2a2f4c10785db013e14ac27e82530cf215dc2a78095816e0aca042c083010a12a41328209184611fc4f38094810b02bc0428604812b05d40fe40858ae609e42888cd70a41020e0428413048e099c04184a90cad020e12380af08e6091c13380831846150425d83108107021412380af082613f425d815304ce145404a82ab0a6e150c0f88083008a3bac16e82b9056a05ba0f8ce5714d2099c28a81f117b6033c15d8e5100c639b42d7838d04820ad41e38f1308c9091e0428413048e12a4132865783ee378431fca6903a1091e05780850976181413c85210d7632d4636844f074a091a302ccef007e18120bbc21d02ed187623f8e268c0b1acc3534085815e021425d847f04ce03640a98d490c09117e23f8c23008a3232042c085095209940fb847f141a0742042c0af0f5612ec23f808501b21812042ccef015e00fc2a0854f196a0aac13c8ea3010a1acc0ed86f708be146a302c751087515de06c80f88977094c057440b90221dec40642bd857a181a065c3dd0ded02be06580af006a099c2bb840b0c0612ec2b98449132e1cda25dc0cb0c0615dc01f84ba8c071e2c4d6440b819615dc20544bb897616c2205c60307eb00fc35b40cb81960fd4282803f1162102a1fac3f5015e00d41f484fd0952393c359803f0a0a032c205c61d10f2146a1fac0cb007e141467786090c3a146a11cc37f19de13d446186e5116504a62878656824718e404940cb815e00d43d684a909fa1b6c11c803f0a0a146432d85d90cba186c10a80cb1c9e15cc1fa82c71bc213b427784e1082e104c73c86a5024604a43d880bf0d7e195a1fac71d0ed1032e458803f0a0a146432e821509ea0fd41638de10816104c065860487eb00fc28285190cba186c1fa86d6819700fc28285190cc618fc065838115761bfc53740cb95aa2b340658aca8daf1b5c53b43f5807e141428c865d0c361ed433286350dfe11145608a5107ea333237fcaa31532355c37f471d818a111438e47b595aa111455d47b18952105c2f280771cf108e636d80af0f5a0fa427e84a9006a393c0a98a7d007e141428c865d1d321acc2828bc319fa030467580fb079a193c11c47ad8db600fc3c78cef0a0a00fc1bf87a991761dec46147919a6a24e236dc03f12b610042928505125a24e41f0851a8bf3031c1c7c6db0bf21462057c38f0f5600fc0578ab5018a1e42057c505007e02bc28c865d1cf60f047398228815f00fc3d485790a0a02ba3d4c505007e1f9c3ea85250ef51e9634c88f48f3f22ec73987488f270edc4ad46bf84d61afa2bcc95b1272252447485250af119ce62086728f1f05f4662478d911a388c3a443938726181a21ec47f0879128e68589ac812302443fc84a310891d0e3a1889e8f13))) (q (ReplayFast.packedGroup 6 0xa16455832f123d020e0e78a65038e298c27e852b0ace1e9c13385730542020c0bc891f1b5627120e7ca630aba247c53182570cba39ec0e78179104a27120e7c1cf142e247c2b387a714c6095c32e8e7b00a227145ca80c102a62db44558c9b1079073e53182570cce17dc52a8649107a0a142aa85750cb6387c2b387a714c615bc45581cf14a20fc462889c48adf37cc4e245678ace247a1f1c3e30bf1159e5318c83149d15760e38a650a0216322abc61b1cf63324110c3e30441154e0bc804e848b05f436e8245193510be2178a368a8b22fc101885c8a2f027442f45078312061c012428d851a016218dc31b100e24340be88a489ff22dc640893689ef336c28b44cd80c2019c1a7436f93220f6c4d042f785ee0dba13dce391e4a07da11bcc3904f60bfc11b44c799e6312c17f8cf6897f3b042dc44bb8a862f32256c00f0c9910be4368203118d108e13f8d3100f509ee13d8d7304f62f54686421f89fa0b5c16c842f0b5200942118ead043d01ee50680250312168a006c4a9001a062403d8e78892712a420b8187087d0c3e18783e4843f087c46941699b42177c5a081a309de113c0b4417b818e18640bd42b1856228ea23cc3eb094e2572150c3eb054111c616b82d90b5111b6234847b1b891146106804d0902371221ec4f70e59109607d855688372ba4203c3db15710f4e1e9884d07aa215a1e9c3d318350fee0c08c5e87b3359c4a443b594660f6c5144397840622320bfc17f1d921ffa0bfc17f0306204a1c9c63106e50e0e57683db15790d1e4a583db12750d0e51583db1469033e1338153019d0cde2918760866b0fbc76343239bda21a2162c2f105890c7e4a683db12790c6e20e83b485bb019403081fa814303f476880a106a50b3e031806500c2370c0fe42b99cf63a641274297807200d2141c0f501de2db2108cca10ce633e201cc03f007104861fd8e4880e70fac133812117b60334736403980720844141807304ce0fac2b984ab052e179c12f807d056608243208bdb0636024a159c6e91d6210da039c03902a601ca06fc36306ca15ba039c2830ae600e410883eb0a56099c167855305ba0aac15c8ed901be0c6c31e807305650c6e1fe8bbb0f023a741b840df84ce15cc15583eb1cba141c06f86470f020dc2167c03904ce0a0c2b982dd0556084416782b285eb0fec25a871e859f084401c82830ae60ae420e8073068e0d0c167863c85bb107414182b90ae614ac01c821107d6099c14882dd0aa6120460742dd85060ae401c821104ce083c72e8073024202cc73680a7013e2f641488573083a143c1fc8e89070a07e419b84cd097211341818544859f18e43c0854508f206f215cc2830ae600e41088267054e0ae4039820e857300e41338211050615cc15282b381de0482141c03902a60a0c01c8211056610745b6848101de368c09d8df08567107467186b3136a15e475387a8852f137c39c40cf819e35a211ccc851271084628f865d1cf6013c0bc82390c7608447624239809e05e411c895a8047008c3a2424f9e2a3594738422f831a013a0bdc0ff17c5058e2e18162807300e4238841d0a8900e601c84990a4a0a5c1178505049e1a04343817b109908be01c84990a4a08ba14bc039093214940cd8f230e9a0414471424f82f61f0201cc03912b5091e3518c83156900e64d68505198a2f0c0c08038845f15742d8422b83021cc2087c7b90eba250c49c89490df20fc45f1810f080d0846662873e8357085c35540cb807e1e4a003c5af0f5608440d5800f019608ac11780070a3d032e0d5800f00a20b74065422f9a0e005c063883e845711443bc4221818e08ac21283968423127c1088d0708da127c1088d070356003c0d082d30356003c2288822842308bc11081ab001e084424f805103420b3c0e3422f8356003c24f875303420b4c4064211893e1d4c37b82b3034106ae0278034834313d44e684c1097e1ac20bbcf511251001e3d584f5000d032e2498950802f005c25f84cb196d024620d817680af0a742d8404f819615cc0278279007e2f741c1404f819600fc1c1804f00ae06840488209171606ac25a824e8357032c028803f0706013c02b80911716068411782910412159c34986e708f6381c09e8da28123015c06581a10ace158c027803f0706099c2b986b5035612d404984ff048e02420d5c051019600fc1c181a108f60694108829d116206ac06581a100a200fc1c18267009e1ad4108809101260d6c1b2847b01ee0c7a108c4b906c23a220d0c0cb007e0e0c0278057097606845c580910422093e133809300c601846e18bb2845f0a4414e803f08f630442c342118a1e0ff45fa41ab83560bd20d0c0cb007e0e0c02784bb04ce1ad4048809307fa093a048c26702aa1cbc038854d1b8602065d6813480af013c02880cb007e0e0c2b982110412020402b80911d9612d418d83790c8e1724004801d00c203c406e86ed0d960b84191822e8123032c2b980810a1e335a02bc573012212d42fa80f100ad024625c8cd706c20d9c2718d8e81030cd4065404f80a2013c01f829707261414410404f809e0144065803f070615cc1f484ad0102136c26a84d90122159c1e38c6306c20c6425c80230342120423140918ae612b404084d51621013e028803f0976299c12783ef009e024414bca67116222bc01f83930a0a) (q (ReplayFast.packedGroup 6 0x375a03ccb071b9d017e09e8d92808f029401ecd93004304f409c8ddb074a350200ac03d002a19ac05981c300421b7c1018458807b1d9c01e800f083500f620d803d08b1008601083b4807b0f6453e8321004200541ef810d02fa00f46d58652807b05f42998203007a146406d84c51a0a174c4d7812d1b7a06fc0f181e5033a009c25f403d807a199a010ca7d008e106c010800f020200540e985310a66017c06683230a02102c7538d450e4e13fa02fc0470836008400781010232095c32e8e7b022e0f62023c021010e104c1e883df0ca213f4080818f04ce00540e9805f1d1601e418985ab0dfa2dc40234079802a074c1ef8e8b0826129c27e83d1031e01e42d5405f8ca2021c20984a707a213f40108101031e106c21f828500bd008620d803f002a00844ad85b5188a05f406740218202005420d866b00421d9c22e82568203021c1ef8651002a074c20d81cf007e11cc008803902021d5408185050436070c378857305ea3a6413180fb0e9d021e043845882331d8c737831e822f00542998d0719360402043c1170836021c73783d8822f19ac1ef81cf0042106c00a811715be11bc12b865d1cf6326c1ec411787be073c01082cb002a106c29983db04862ac412b80b30cba070c208838e82072b5c1ed8aa8819f218c1ed8850819b209c1ed882281672ad41ed8ae2802b033454d801507be29f43bf80cf016608d2066c0cd002a0f7c23983df002a29f43bf83d1031e01f425582671d6e2eec2e040cd819a00541ef8a7d0efe033c54d80390469033653e877f095600541ef83d1019a097c2f384db0242170415940cd802a0f7c53e877f019e03343b180390705033600a80cd0072106a066c01507be29f43bf80cf07a2040c3aa803f0a02146432e8e99019a040634189da819b14b4255826704ea329c1f788150c9e070407d86e90d220f2426d8298802b005453e40b1826607045fc40158162101c00a40b1802a02c43bf40b38a660332058c11707b614cc49c8d0708b100563bf8117002a0a5c1ef834301660dba00ac77f022e040400a8ae501620d1c10b88671ab9005600a83b4819b08e468383d2802b1dfc08b8533002a1e8c6838826802b1dfc08b83df00fa040413483d10a66005411c8cdb02f2033200ac77f023214441ef811702020f442998385027600540bc84f6802b048429584ab04d20a1c21b81c1002a1b8c415832f19460eac4ad8691062a0b1c29f8637186a350a08cc3df0202046409d894c823309a412b80c904e21974333814b1d3217dc3488289040203ec08c86e88277085c28f848916d61584333411787be026c0434103955a0f6c56d4101807e106a066c287017a07040608625026630542f840bd9e2a1734778821704d20a1c21b81c10402098c3d080fb02961a42059c0b1068e09b401840b193c20f6c4fc407780ee07fa043caab07b62b6203cc07905b20d4202fc2d90b5500f62fb8d2f0276298201dc70912c10006273809b1d5a14b4254805f1c4e10e40bc82c700760ce419f80fd0c020aa404182fd0ba20e840008a9913d61f2c2af8942807714f401d88bd1d6d00ee01d8377044600f202fc08700be061c0e8405f810e135c04d853d09d6139c26f84e909520f0c0588ea10b4e02cc02f81fe8167135c2dd852d03d217140d3885d020220ba043c4e70e3214f404d84a9017a07f4043823b117a291c05940bd8a7a14ec25484351c5a02f40fd894106a60d540538092817b10d4296852b01360c840e98b09017a161432a8e330076171c75085bf0bfa182c7828b65055e0ee45d785bb0c1a123c0b140bd80ea12a429d84351c5a0d2405e80fd0c4e0d8404940bd81362c2405e8b6500063a840a082e4817b14b429d843509520d2472a830b00ea026c76884af09be139c2328ea10d9a050c2dd40b38326167204dc4fd04d201f404d847901362db413486910166018c03e80bd019a14dc04d8b6d04d21a44059806300fa13f4081850705ae3ccc64f8b7d0585040e04d8b6d04d21a440598e6d086e09a404d8691019a14dc06784fd078a2e92066c53701362db413486910166018c27e84e309ca138438c80cd0b4602b423f40cd813615ba05ec173050d026e06783eb0952026c2b284cd05ae1b8c2838c171cb21ba204dc39308460fac5f580cf00fa09a425484fd141a01ec0668133020602ec05e81171c7210cc4158c430dd2026c13b4423819e0fac5f583930dc601f41f58269086a141c71081168727054403e83eb09520b5c1c940cf8846033c21a8c9f0aca0d545b880cf0adf15bc03e826916da1a4405981738a0e3ccc73640cf884615bc27e826909520a1c0a98b6d0d2202cc06785e5087e0b5c012817308fe39b41f585fa8847108c2b7c0670112023c1bd868c8847054c211456182f217dc31540318062030478a85cd1cf63bc42f885610ce100c61f5807d04d22db4099814b006114e628482750d0913b627d8698878713f421f853909e50c5e1e18316817f13b427780be8acf26cc2aec039134d0d3e0c68bc105430a84400418b808e062a197c51d014e0d3a150c2a11d4a336444742a190de3a9446442858eca01420e7c26709fa14ac2b982a08107020c01f8a628107298c48f89c5042e020c0bc8b6a810727140e78a650106285c48f81c70ace1e9c53180511b560a145278a551d0e147c060868b0ccd) (ReplayFast.packedGroup 6 0x9fc03d40b3960609c452040b1967602ae61582fb1849027e2a98c6e813b0d8c2c0409786f200cc1ac40798d3e0efc66a878f0ead01b627e8c5a80d321fc40287f10306207202fc21910e2232c0be895480b700fc4ad806d11fe24e4043894307aa0e0427a8079080201a402f875d01fe016c28c865d1d32162456483bd0916121c1f782611e3609ac2f188e880b7057c03686bd0a0a23a402d800b0cf101e649c8087012e250a036c939010e250c1ea852712c601b44ad815f0c6501b60368963007e095c32d8e1f010e250c6b5894880db258c01f82570cba186c4ad80790a0223fc49c808712860f5448f8791059a24b404d806d090638c2036c9630a0223fc043894312721d7407f8ac90c5218b478e85eb0a32193c03640978a3e19741ea85271a51016e01f851f0cca18d432e85890c3600d44898949010e1004034875d021e258c288805f00b5021e4ad8525010e08a401f8939125a0f842d84089859a020a043c95b00f224e447f808711d200d4044809b039e22344b186891291022647f808711d2086c2828035007e256c0cd808912c6095c37b82750cba398c326408992b6149401f83e700f213f449c825f02be025a043c03f12b60f9c03c84fd01121d740cd80cb02be2524043896300be144412f805b1225021e4a4895b11fe00fc28f80890eba066c065815f0cce17dc03c86bd029a244c00683af010e00fc4ad852d00f2255c1c2868e811300fc28f865d0c8a23fc4ad852507ce01e449c809b00d222340e180890616125426080978ef62522044c95b0a4a16cc4b180150c6501e603c8948810f09ac69e407992a2312449c83db12b6165c1db406f92b600fc5c3406d801e23a202fc573006a017c00a84f5001e147c47f865d0a52181c034c95b0b2e026c0af405f8a8615cc4a4805f0eba1af42d9831512b600fc01a8525020a165c0af85ff08263c6202fc9130eba250c02f800f0a3e199431a83f31c81017e489875d029e160c474405b829e2edc28f826b02c21992010c197004101661c08184806f0fac134807d01620a1a017c485005b09c4256402b809a00ac0c6820d005a10bc4638a3710da25440be8cc508da269c28a851f16d602ac331821304d609244d78696805b0134015817f005a00bc4468cdb0a3e197473d8c3d094100be015804d005a05fc0c6802f12260e5c228402f80560134753402d88be204a015c427031a0a842284029834a14345df402180de00846c980e500f237540168dd700b6347c6478029005608144ea402b9a82156c01581471bb500ae0158e42805b00b46c9811701b600b6015802f19ce00b41aa833306f100b66ec80591ba600dc2c8802d01e6323a01bc0591ba63abc5bd806c805f03cc034805b1a3e00ac01781131af200dc1ae824a806f323c02c8dd300b63754361828d0b223abc174402f991e016c68f80591ba600dc015802f06aa01bc36185cf0cf901665ae805919cd00be6ec805b1a3e00bc03c8c8f00be375c192867d00de156a02fc0591bb2374c02f806d80de375202fc11f0cdd016603780591bb20cc4036405980b201e46474059810e017c02c8d9280bf016c68f811500bd016615b808700b6347c01780590b3217b404480e51a81022609f81471af2376c2db8316810f0da42ad807981e6364c073810280df0e84067406d86aa00ac1ba405f819a009c74f85931dc201b412d81370642046202dc0eb1b2604e40708d40808f077c339404186420b6a01eceed00d900ae01e802b00f2033c6ea403d8082364c051809d007a01bc67340418056033201ec05f005700ac1d28d41022e364c09f8d7902a23b92015c0471bb204046ea809719ce00ac6e9832b028500ae015809719ce011c6ec8041010e00ac04f8dd1012e339c0238dd9007a016c6dd8eed0af5016e01580b317922f2c02083a3073613cc21986768057025c67380471bb204046ea80b3007a02340448c8f022e364c2c78dd1025a016c01581631ba604cc21a8dd7038e0ffc1d98170823f047c2cf4163808e37640a1c2f70c26047e76d8b7a805737446dd802b023e15ea099c2b7086a325a096c3210166025c67380471bb20c946eb832b19ba374a08ccd7906be375a04bc0b3012e364c08bc3a5020704e46a04101874202ce0238dd9011a2f245e58ddb0202100c6c9809d0afa028c6478ce71ba201e46ea80b300b60e9c1ce82be80b700f40238dd9129e016a059c10100f2375404680471bb2376c2018d930afa339c190832518c6375a03cc08d008e37646ed84031b2615f467381031bae02cc04680471bb2100c6c9857d19ce028c6e88079011a011c6ec84031b2615f4673809d191e028c6e8803d1726167c76d859500b600ac5bd82ed1ba6110c21a847c8207011c6ec84031b26028c6e8808d0afa339c04e8c8f007a01e465e82ac80f3074c0ef81d700f236ea080cddb00be339c09e8d93013a028c037c10100de375a080c09d191e009c0518dd1008e376401e810106da19a43088c071dc22e4c0e981d700f104060238dd9011a02ce190832b0166374a02fc05f1bb500ae6478c07005636ea02dcb9700b5017e04b805e80df323c0138dd1008e376401e832500de19a40e981d700f2301a06dcd93019b04f46ed403d807a0334067cddb0752051c6a040cd874200f6023855b013a00f2059c2b70631021e190832516b6)))) (q (q (ReplayFast.packedGroup 6 0x99c0408bda8013099c031801b001201840b0813080bb001c2e0809300e202a400382670ae60aac00c807301da01740278167026901fe2398007800e148401c811508d201163ee805b07c62aaa003c1150902011403f80070216030c0118be51df21e22085c35b021501fe022811508d201fc24081c70ae612ac094829b1e1a073409287810b8104a60228f0f00fe099425582dd0cf201fc08a852b02520d941718be51c6e143c0e485491e5504a6022811508d212040e380f50249011608a846900fe0994240857302ee12e404686fb06ca04a41538563038e14ac0de885f099e366464b8044825315cc23481c7024a0a4409441cd84ca006c0048161099905de1ad817680ff016c08a81cd038e21ac2ae81cd0072331403f8c8309fd04960848124839b148437d8177897204562408019022a00e41dd817704d62b140e68265007e076c2d884b5092e177414e80930b822dd403a8eb483b715cc38f803900322b14286803f0b62177414e8f63021e141410a8e690cb61764119819508c23cb45ba8646839b006408a8039158a0eec0aa41778ae6143408a803900320eec2b58ac502aa00fc76583670b62177413285730986191a0aac03f0ee1045635d83a10032120475581c7022a053433286350d760fbc13c800f1b22135c1298dff0212096465089f70efa0bfc2024115874a1aea089c1130b8100661fc81cd022a1aec01c801902ee055407d81db0d2607820edc015007e11220aac50f02ee073408a86bb007200642b9856d17ea09ac0ed83e903ca1a4c0aa41e586c20fda0aac3e904d600e400c809302aa1c5c0608b4313fd076e01f80070f5e07940bc8cc504a2269208ac3e704be076c08a4177839a1aec01c80190d7205dc1f3825f022b136c08a83c9012608245ba82b30d8d05de35d80390032239428286e1129224a41ee817719a1079637084f50a6a17ac01f8f231ce225b20f0c3e907920e341e5838b06c21d3c18c41cd8d76006467180390dc200fc0d5415f911620943a1401989fa15cc00c81f902be07341f381cf0966104c7a9415f8a1e3a2434e815f1dca0b0439041cd8a1e13f429581f1051d050e0a1805a835700542d84157893a1e7c685412d8f1a34e206ec10f188a128a06bc00f1a39034e32f88bd088103463758050819f1d1c1f188b8816b127450440ad829a197400784f50c0e1bdc4f740a383121c6402840118a9a104c21f85510a1a15cc29588bd014600442b58bf5052202541d280f8802314342a68551082610ec051801100a210fc45e8eab0a561134786809501a21faa051c573052a028c0fa81f3041d0046295850d0826153404a843f067a0b6410082c70876119c1e884fd0ae602d400882910ad615b425a80ad01e206ac06740b58a561434209854d012a10fc19e843b117a15cc75580d11e1215ac1488474812b13f404a40ad8a9a308c0568ea317a6024410f40ad8aa215340f985c0802315442b982a504f222f429580f9073e035c06e80ad0c7217042b984e51d5622c41e8855108ce00441638639016a15ac30f8419089a03d407b82a70402033c068c2370105033e45881e30b62147c68982ef1a7102d6135863d02ae02d414880f7015102d61e8855108ce15cc09684bb040202d406880f901a60ea423a81e30106033c39d81cd0e79033e06784c703c216c20f1c74b0ebe1e1c3f482450e6902d605a8db8805300a4277861c805312a413281f30cf23afc25484f109d6137401481e3096a09940f9854e83c709940f984ef09ca11945fa8ebf06c6153a0efcdf7086a37220ecc2eb13ed044e0ec811283af124c0e841c38a8a28c20dfca9919061f2a0d5c2090c8d00de01b85ef0c4904260798da301ce04220a1c1ab0285032e13280ca834f11ac5b041a3818200da0cec4f90ce9066e0be81048327113c0d14185883a05cc0e9802a82e700e40078ea7021d05c62de81fe82c7384470a8305196105862a6819103e5021e2d884cb010d057e1fc87251c49057620a8d8c82a30744005827a824304844a4414d801e147a0a1c225021d021e1128086827f1c0471d809b1a21049e09384ba826f0594196413383a207ea022c2db05be011420f407789520e1c1c4850700ee0092096c8bd0a2e0aaa090c82513ed047e27d8de50d8a14d410081790bd637f40fb4119893e0f7478f410590ca204c08280c110a63a1c43d41059026214c00a887b19061ccc08f883b0242208470d8c450cba199c0bc8e990bee04143ba8118820b2124028886d0e560b4c0824121802a204c43d8853023e320c399887b001e147c32e8e7b102620bc276882502f20484028872a8243204c43d800f105e20ec09d82d4823f204c43d885319061ccc00a8267023e2084007851f0cba39ec74c882f09da20940bc8153009e00dc1f587ff025e07745fc411f902621ec4298c830e66054c429887b0a0a39a432e8e99045a00e4436881319061ccc133812110fa047c1f5812f01f6193c417411f823e204a090c22d007221b440981cf023f115c0284119905e112c3ff411782ba082a009c4e1002504561f38120822709a4167410f80b62582082c4f90481004e26c801281ff031c1c080ff04fa29d45a141038a0a09cc01f858a820300542fc8aa281c3104422a40598c36162402c40db92b6149463040cf860e322a066c4fd1841032e25481fc80f7) (q (ReplayFast.packedGroup 6 0x258c548830b058e060c1a881e911b1018657884b115e900f627e8aef007e079c5e081c1002e12dc61f862f0a92151c14b814d0cba18ec32280af0e22331c56782c7150e0c2c28e8350804f005c01f84b7187e18bc585800717ce009c57b84fd15de005c317803f052e053432e863b198e2a1c030803d021d0186242803f091a0a5c0a6865d0c7610a40bc8711058e19143b984d0807b155c3f04027807e2f9c00b84fd004e12c42428af512c60a5c0a6865d0c76069c0824027807e2f9c58584fd12b62bc414b814d0cba0ad42ab802715162eec03040278126009c04c8b50804f024c78380a71676168461b80271782198401e406189fa2bc456683d5002e256c27e8297015a3d9450480599d720412003c54909fa0194033808f0d822f845858be7186612e42ee8c3f091e1c3c38a86ef12b61b3c37a870b0a06085c003405784e2196201bc0c1006d0126064814b004b09c4127401f802a2e12003c381000d006e0c0882c802f0054002803f029a197473d861b0036007c012804912b6031c11080168093006c002814d0cba00543cd40258032006c0028015004a1494024822b12b5009600c801b083a00140a680250cb9007e00c801b083a00140a6865d002a0094292804918ce256a00dc03f00ae006c00f83e300b5007e002814d0cce17dc0018a2900362a8c0a7828b04de277a00dc05b0032001400d847f0006053432e861b1cf6005427a801d0c0e125c3c2882502f2066c61182c7003e0544096401b821e000c0028059029a199c2fb86650c6a00fc00c850f0a56006c0808c8300c628a200dc7e7029a197473d8413002a13d42928607092e1f0434d8785104a05e4142801a80b3015c002814d0cba005427a80db000a053433385f70cca18d40018059154628a403080639c82052473a4061803200fc00a87bf07f61ca202cc005029a197401f81c700320054307852f0049015e00c86d4809314bc29280d712b5009600a84f50c0e1264123810e803b14a426585250b4a19ec11340198032001200dc4fd029a197430d80d1087e16a463d4019804a006c04d805102f2053432e8e7b001e005400e80250036026c0288179029a197473d800f002a0062012c01b00060094024810f001e28dc09d89fe8093009400784c90092043c7b0849902762822024c14d0cba00546944025829a1974007801509ea0a740128607034214a4292816f05a6273a012c6e10c0d006e27a8015029a197400d802519c6181a012c37f030a1b8200dc4c909ea00540a6865d0c0e14ac00a814d0cba043c00d84a707d62fac73d8029104a05e4012861b010a1e7402b402589fa104c6d880d1050a009475180908067326c0824029816a227a00ec011010d006600880188037053432e8e7b001e01440bc815f1a39006627a86071a3a0562008c229104a0f32003c3d50d5d001601a80038006001c00d8265095203f4002847f141a034c0994005800e006c00180fd04ca12a420980a31c7a082475b4003800a00fc0bc800300650016002801b000e12a4611800700a2073c00d8209019a00641ca80cb0022187420b81d0800b001c00d80cd04ca12a40028051047607fc1a281d6800b007400d8265000e061c25482dd019a00640e881fb000a024c03a83ec800b006c13280070952061c0e881fb003a15cc00282ab05ba143c066808d013a0f941ca833b07fa057428380e90d51007600385730036099400282ab030e12a416e850f03a23614049809d01d2178425482dd00ed0016003801b030e00140668293003a049c0e88d08803b143c2b980191d56006c003818704ca12a406681d103f60c3c1a2857d067602740c481870c720574726847f01ca03ac05f8e90800b001c00d80cd0ae60994002810701ea0a9a002c01b0412143c2b9856b0ada0174003800304ca12a4323800500c6007403080670d821b4407881f304b23c2c0458435069602da001c0070036000c066801908e60fb2001c321029a198c4d7852104f2003c0038573003609940e982530bbe34f433c8da1054600a403081950326000c10081790376084200dc0070036012413c8521094e094c0b440498032001c00d81cf116200fc03c803f0a3e197473d80490b620b54087815702fa033a024c03f0091015e68984451a71012606e85b0806731340a1401b803222c400d81ef07e9006e2398019000e01440bc8cef116200fc28f865d00b639ec27a8225042a0af2003c00700fe006401c8ac5002a0552004c0810261001e2878007009201640a9801b009e002403f80330a9a015a02cc57302a60d640898cb8806700cc7588d850125015e003857300e20064736804900fe0dac04b401b80920da403f8039000e0fac00a807d007e006428f865d0cca18d402b84090296006a02bc015157e01645514049800e054c024800704ce00642b9852b001232e415285c101be017426a8e2f00e6013c03880231df2015a02ec56d06ce15aa02bc50d1cda11ec09580ed0f1101260248153000d0126135807f0072001c133857300120174024803f0c72188428c865d00b60ae44ff4049800e012403e83d100fe00e400c803f158a015a039c1ed009d0126003807f0072099c00c801b07d601cc09580a90522013c0118179009200fc18e83291306331449440a98a9a3ad46844073800e006400d83eb1cda01c61a0804e8037) (ReplayFast.packedGroup 6 0x39ec01f800f07d22544024801c805f003c51b401d801e27fa00dc02f1b35003e14b800f003a134c01c801b13a100e6294801d007200f42808061003628740a686670bee196c70f8c51027a365a030c14d0cba0b4c15a806e807b006c00b800f003a00f42698a8c807b006c00b800f029a197431d801d083a0a742948e7b09ea1c44663860707223c5449840398036107414e8039029a19744ad801509d900e60a6865d0c76003c00d809e803b006c537814d0cba005c19b843d1545006e00a808300b60a5c0a6865d1d3239ec0078039007a007402e801b13ba0b44215401d803a00f402d8297029a197473d87830456209200ec03d00b60a5c0a6865d1cf6043400e8557156900f614b814d0f36197201cc061007a00e40a6865d1cf605fc44f882500b5018e1e3800880c305cc01e4007800e2e6a01bc6c502f200da02fc0c7168501764128f1502f2068a003c00703e10166003825e80ab001c5d2404f800e116a025c0070be5011e0038db0808b001c389401f800e16aa002c0070239000e0018051003e0fac04d803f0f3a13d400a80050a3e197435980430c360e640608e99000a1acc01a82670b62043c06e8d150052054c09782b901f609d45878d0b03ba225a021cd390c0d007e02286d90006014402284a718460b1c01f80430a3e197430d801507320014292851f0cba3a6400f810f07c61fb40e28f66808b263c01f80050086149428285190cba3a6455d801f038a277a021cf5912b501061f38008800700d4023855d0a0a00e40018e690cba39ec5558e730fb9000e0208043008e01342b380030072011412b865d1d320fac0a982670236030409780fb0c9e148c25081aa808b26a402f8cc4808708bc020c083008e010401c8043109e11dc02240438072320c3ee4041808e00e40018083008226a44388e1d0cba39ec021815316da030478a8a008087020c001887108ee141402781791c522802020cb370cba186c025800705b6054c0278039010601341b9848100820c0c0de82a901de0e841d3839d02c605ac0c880430e4600241f88a7912562a8a025c153009a12041418f311b45011e01c8950808303dc240810880472dbc0824019802a181a004c0470012008c5698a31020a266402581c30206010400c8ad480972b4c020809b00a2250c0bc8cc508ee020a023c00915a60a5c563400980962b1c020800915a6053432e8e7b013601440bc80471285002645f8ad3029a197473d81050012250a025c04b020a06044a1404b92862b4c0a6865d1cf6011e41289ea8047008c569800315aa250c02c89ea80472b1c0238ad300062b5401f82570cba39ec0118942808f2b4c020809b00a205e40018ad512862cb44f54037806e02f2020cad3037e250a01ec41d0055008e45f81050013326c4f54007800e03dc00380f301ce2e6409c8b62800f041400484fd0046001c27e8009178a01842408bfc804f0c140414023804606e40d6848117ad008e08284fd00122c6c03080648013001c27e854b0a8e002423d846917622cec5fe8023004e2f040fb81b30ffd009e00384fd0a96151c0b28054804713f40e9818d000e2ff45e081d517cd002627e802700460024240803c804f009c0118453167604140d98c0f1782088c02e8c1d028a2dca01ec4cf0105009e003802317fa114c0038b2100122fdc5f882ff0105008e00480070a9213f42a58547004e2fdc0208165007a04dc0c68bef06a62d2c01187068083001c0138b21176a06dc082403d8096056a013c03d00122cd4003854909fa152c2a38105036a2c5c0b2815b026e06340258353161a1c1c595802382da0cac0078a8e80130104041802309fa009c03184811782011c00483a1075208f461d4047800e2ff40d984fd05b60cfc190804716a101962408b3a804f039401340639d862cea013c0a50ff60dec1ab83708047008c0134061800e06c40d78b2080bb001c27e854b0a8e059411f816d00ab1c1c0c6402781063b0c0138ec300820e841d48c3b028e2dca011c04b000e13f42a58547031a008c4e182e1067e05c201ec1b90209002602a80090155009e0588009801207ac597400985f20c0459540079d86001c013825309fa081a003c027075a001c5ec8f07000e13f40c68bd9004e3c2c0418481009a00f42678bc105360e8434a829e800f009c0048555075a001c27e84d909aa010404184810b820bcc231806b1e062fcc267404189fa0132004c027075a0024003820900822c0c01c84fd15e9010629f81228013009c27e818d00820a845dc829105362c0c27e818d05422e4410085490a9614fc33f820f01322d140048eab03c604445bc404189fa005c01c82311352017c6628954807b303c60483091649009e01e80411706151c2a580e31e0e20ac7928e95004d010612a84fd031a2ee4150831b00d2005c140805f04e6300201ece5909fa20ac7928199004e3b0c0268bab181e08fc09c8b72804f13f401581d3010612040268c3716a22cec1828661184a06a40208672800f13f423d84fd08d201840138063181e0a4400384d50a7e170402e803c80c713f41a74061800e13f42348b831dd203645b9858f02722eaa01ec4b7039630fa013c01709fa00fc25b8c3f0c5e009c0f38bc1007a018414b814d0cba18ec3228f2700c6256c0c0857e80c710340e085490a8e12c424c84950e22))) (q (q (ReplayFast.packedGroup 6 0x175c0028c9b003900260878009008a0f7c0008074801300040178009003e001c00a810f003a00dc087801500021b14087819b00090026087802f0aaa148c00d84f900fa000400e8049001200b41f0819d00ae175c2f5814b004a002c02d4009803a00c4011800480030064000800309320042000c10f0012004c015801b007e00e400580010012004c0208c1f002e15d2004c039021e004c015801b0012143c02c857301fe0072004c01f000200a408780130056006c01a8011001200740068e5302f6173402080651c3e0084023803d19222e3c1f7826b00c601a42d48d3c80430194209806d009611c403482c48013004400f80010052004c01d810f0056006c01a8497001e085428480210826144c04a8e7307ae045c2e685d5058e01040368e1f0c6a308c050804300ca144c29980090ede0fbc2ac8405095e12140138ea918a5002603282f10742141c05d8008808701c462a83a9004e1e5407c4021803e004c01d84b7007a011c0078105034a065c01080ef1a45005e1ef80350a1e001c020805100ca01cc03180fb01720ec4171801d002e17a42d6802900560114369802e802f0144003804100ca018c185807301f6004429580171ce215041358571095e113402784910176000c03d8758802f014403984250ad9001e0828077003a043c10b802d0036004421680030952010c066803504ca15cc33c800f00aa0234104831104d6001c00b8082800f006c087850f003a14ac015806f00be019402880fb000e01aa02ac077008600740878217005a006c008842d0006033401a850f0ae60154015806f1ca601442e6856d010217641358061008d015603b804300320154041407780b6043a019c6171cbe00cc0024043803a14a400c810f14fa13ec3368ef100ee01fc039805100ca03ec0318e7102ea010a03bc01900ee00b201fc03f06fa007202cc04100b101b6032806c80b729f46778005020a05f4362801c80ab004401a801d021e085c03e801b0a1e070429580550c8e01941ea805b00f212ac254802d061a000a02dc573019a016c207800280f309a400a850f038201f4017801d021e13ec29480350a6a192c08f8d9d0bae17ac321826b01f60174016807300f2191c2b840838952026c53e801d021e085c27d8013002200d40668d8500ce006c287838108e6003c1a680470c8e02062b986e70ad101fe03e803b021e00641e8807480fb0fac01683eb0032019c03bc077003501e625786e7008e038400840778112304a03acbe9003901c662a80711a4d01ce0328051001101c617d808280df0ecc1f6400987920022035c3cf001101a618a800880cf0fa40044065870a0022030c50b1ccd016e5fa856d095e0972028c3f90011000e0018af28093000c059403b800600ea023c00315f1011600187088087000c210403f80061ab201ec0031e6900e60018d10806b000c38d402f80062902016c003151d00ae00187ea8053000c574401f80062c0a00ec003141d006e0018ab88033000c71d40179d621cba009c003027d00460018afc801f000c4d9400591ae000e087800f000a00440018179002a00fc68e8cc50c06263c04d86d880230014008800312b605e400a803f01ba3472008c525000a005401f80110dee095c32e8e99093a227c0e28d0a8023001400a8017007e26d468a851a800b001400c814d0cba005400b86b309ea010c00780110c0e031400684a900b639ec4ef86f3104a3c540bc80c104a6004c28a84a518da0364238821f033e0932009c0190026003a002c105002e003c00c814d0cba004402d803f07c61acc73d80150036129c3c28825193605e43a48265001a07cc00280138c3a179412980d500250016000814d0cba186c2098515094a011c1638471097a001200dc4f50782181a008c01904a60044004814d0cba186c0078017007e016c00d817900a2026c00e401b80b6053432e8e7b02422094508801b13bd004600b814d0cba39ec00a800f007e04140148413008a020c00f805106e605e402d801109da27444ef81d9059a077c702401f843a0fa400b818f0032099c00784a701362eec23887591846007c0c58b710df900a600a80290d66053432d8e1f0cba39ec00a84f500b600ac3038cef1a2a0b2419a8c9080531acc0a6865d1cf613d404d805102f20044303401b829a19742c4885902822f8a00cc017006a006400a814d0cba13d435986068033006400780291476126c50e809b003628a2014c019006a053432e8e7b001e00a404d805102f20042014c017021e00d40a686670bee197474c8e7b00361f044ef82e71575006e00b810f0052006c5ff8e8713ed00a619387ec803300d40828019005e043c1588029029a199c2fb803f1be600b45d0848511a100be01f8019002a1bda00cc035029a197473d8017020a13d468a80190996149446a8d050b35007e21886c91d16007a015c8d11936282200dc035007e095c32e8e991cf6394c10b87e700361e6200ec10502f205f445d8d550f2d003e00e800f0575007600e802b005e00fc007805b13fe095c32e8e991cf6351402e8552803b0414017803f04ae197473d800f003a254464d88c6805f005c0078af4805700ac0178035029a197474c8e7b001e254402e801c805f005c0078af5053a00d40a68f1d005e00e4004800f09ea111c542403984d200d40a6865d1d32) (ReplayFast.packedGroup 2 0xb40828029000a000c087804d02310016082800509520024132801b005a0f8427c8001000e007c29185350bd6175c087800b003a00a45f486c5018205e40a9872f001a003c13a853900ce093a006c00904a615dc42f8c228017043c00d802b1ca60072002c10f003600b41f084f90002001c00f85230a6a)) (q (ReplayFast.packedGroup 1 0x13e400085350bae17ac001805d021d000e0038003003a0054000810f02fe1b12003c001003613e4002801d002a026c2948033021d0016003801f0a46) (ReplayFast.packedGroup 0 0x10f003a006c001802b0a5200040294003803a14a400a80050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24086 : (runProg 6 (evenMask 217) (s24086,get4 s24086 0) p24086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h28 h30 h56 h64 h76 h84 h87 h90 h93 h107 h108 h117 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24086 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5071 u84 84) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,(R Z5576 u93 93),Z1182,Z1182⟩,⟨Z2458,(R Z6534 u28 28),Z2458,Z2458⟩,⟨Z3645,(R Z7754 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z295,(R Z5195 u90 90),Z295,Z295⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5737 u112 112),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6788,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,Z3883⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5338 u90 90) u93 93) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1828,(R (R Z5871 u117 117) u124 124),Z1828,Z1828⟩,⟨(R u57 Z3019 57),Z7055,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4658 u112 112) u117 117)⟩,⟨⟨Z879,(R Z5457 u112 112),Z879,Z879⟩,⟨(R u57 Z2089 57),Z6252,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R Z7357 u28 28),Z3323,Z3323⟩,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5610 u106 106) u112 112),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2573,Z6600,Z2573,Z2573⟩,Z3713⟩,⟨⟨(R u71 Z367 71),(R Z5237 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1653,(R (R (R Z5770 u106 106) u112 112) u117 117),Z1653,Z1653⟩,⟨(R u62 Z2790 62),(R Z6846 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z686,(R (R (R Z5361 u90 90) u100 100) u124 124),Z686,Z686⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨Z3124,Z7102,Z3124,Z3124⟩,(R Z4904 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5492 u112 112) u124 124),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6322,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3378,(R Z7448 u28 28),Z3378,Z3378⟩,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5140 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1378,(R (R (R Z5650 u56 56) u120 120) u124 124),Z1378,Z1378⟩,⟨Z2612,Z6713,Z2612,Z2612⟩,Z3782⟩,⟨⟨Z440,(R Z5292 u112 112),Z440,Z440⟩,⟨(R u65 Z1701 65),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2939 57),Z6901,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4328⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5393 u90 90) u117 117),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1965,Z6040,Z1965,Z1965⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4927 u106 106)⟩,⟨⟨Z1023,(R (R Z5519 u93 93) u124 124),Z1023,Z1023⟩,⟨Z2320,Z6394,Z2320,Z2320⟩,⟨Z3521,Z7510,Z3521,Z3521⟩,(R (R (R Z5018 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5172 u84 84) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1471 u30 30),(R (R Z5704 u100 100) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2661,Z6753,Z2661,Z2661⟩,Z3861⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5317 u90 90) u106 106),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1763 u106 106),(R (R Z5845 u112 112) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2955 121),Z6945,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u1 Z821 1),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u71 Z2019 71),Z6192,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3247,Z7278,Z3247,Z3247⟩,(R Z4951 u90 90)⟩,⟨⟨Z1095,(R (R (R Z5549 u93 93) u106 106) u124 124),Z1095,Z1095⟩,⟨(R u62 Z2365 62),Z6468,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3589,Z7641,Z3589,Z3589⟩,(R (R Z5048 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1222,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1222,Z1222⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6550 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3663,(R Z7768 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5201 u90 90) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5746,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2726,Z6794,Z2726,Z2726⟩,Z4056⟩,⟨⟨(R Z650 u93 93),(R Z5344 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1837,Z5918,Z1837,Z1837⟩,⟨(R u57 Z3031 57),Z7061,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4670 u112 112)⟩,⟨⟨Z909,(R (R Z5466 u106 106) u112 112),Z909,Z909⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6272,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3331,Z7365,Z3331,Z3331⟩,(R Z4978 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5109 u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1312 u28 28),(R (R (R Z5614 u56 56) u106 106) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2582,Z6644,Z2582,Z2582⟩,Z3737⟩,⟨⟨Z386,(R (R Z5244 u56 56) u120 120),Z386,Z386⟩,⟨Z1657,(R (R Z5775 u106 106) u117 117),Z1657,Z1657⟩,⟨(R u126 Z2816 126),Z6861,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4192 u90 90)⟩,⟨⟨Z696,(R Z5367 u90 90),Z696,Z696⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4911 u84 84) u106 106)⟩,⟨⟨Z973,Z5498,Z973,Z973⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6340,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3452,Z7456,Z3452,Z3452⟩,(R Z5001 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1389,Z1389⟩,⟨Z2642,Z6719,Z2642,Z2642⟩,Z3806⟩,⟨⟨Z460,(R Z5301 u124 124),Z460,Z460⟩,⟨Z1713,(R Z5828 u117 117),Z1713,Z1713⟩,⟨(R u57 Z2943 57),(R Z6922 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1971,Z6056,Z1971,Z1971⟩,⟨(R u126 Z3205 126),Z7243,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5534 u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2344,(R Z6410 u28 28),Z2344,Z2344⟩,⟨Z3546,(R Z7526 u28 28),Z3546,Z3546⟩,Z5030⟩⟩,⟨⟨⟨Z247,(R (R Z5177 u84 84) u112 112),Z247,Z247⟩,⟨(R u126 Z1546 126),(R (R Z5710 u106 106) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2668,Z6758,Z2668,Z2668⟩,Z3866⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u121 Z2959 121),(R Z6972 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4524⟩,⟨⟨(R u65 Z845 65),(R (R Z5421 u93 93) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨Z3258,Z7295,Z3258,Z3258⟩,Z4958⟩,⟨⟨Z1105,(R (R Z5562 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u126 Z2384 126),Z6492,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3595,(R Z7695 u28 28),Z3595,Z3595⟩,(R (R Z5052 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z5585 u56 56) u93 93) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2518 57),(R Z6563 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,Z7815,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z329 71),(R Z5207 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1637,(R (R Z5751 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2740,Z6818,Z2740,Z2740⟩,(R Z4074 u100 100)⟩,⟨⟨Z654,(R (R Z5348 u90 90) u117 117),Z654,Z654⟩,⟨(R (R Z1897 u5 5) u39 39),Z5964,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z3057 121),Z7070,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5471 u106 106) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2154,Z6294,Z2154,Z2154⟩,⟨Z3351,Z7406,Z3351,Z3351⟩,(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5114 u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1361,(R (R Z5629 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2590,Z6664,Z2590,Z2590⟩,Z3759⟩,⟨⟨(R u1 Z398 1),(R Z5264 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1668 1),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2836,Z6881,Z2836,Z2836⟩,(R Z4256 u90 90)⟩,⟨⟨Z702,(R Z5372 u90 90),Z702,Z702⟩,⟨Z1951,Z6004,Z1951,Z1951⟩,⟨(R u62 Z3182 62),Z7173,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z980,(R Z5505 u117 117),Z980,Z980⟩,⟨(R u107 Z2241 107),Z6352,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3489,Z7469,Z3489,Z3489⟩,Z5007⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1393,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1393,Z1393⟩,⟨Z2647,Z6733,Z2647,Z2647⟩,Z3830⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1726,(R Z5834 u117 117),Z1726,Z1726⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1975,Z6094,Z1975,Z1975⟩,⟨(R u126 Z3209 126),(R Z7255 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4939 u90 90)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨Z3566,(R Z7578 u28 28),Z3566,Z3566⟩,(R Z5037 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z5182 u84 84),Z287,Z287⟩,⟨Z1557,(R (R Z5715 u106 106) u124 124),Z1557,Z1557⟩,⟨Z2680,Z6764,Z2680,Z2680⟩,Z3875⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u107 Z1805 107),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2963 121),(R Z6993 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4578 u56 56) u106 106) u120 120)⟩,⟨⟨(R u65 Z853 65),(R (R Z5429 u93 93) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6224,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z3263,Z7301,Z3263,Z3263⟩,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨Z1119,(R (R Z5566 u93 93) u112 112),Z1119,Z1119⟩,⟨Z2404,Z6506,Z2404,Z2404⟩,⟨Z3615,(R Z7739 u28 28),Z3615,Z3615⟩,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5088 u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1244 57),(R Z5598 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2547 121),Z6584,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨(R u71 Z363 71),(R (R Z5219 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1646,(R (R (R Z5765 u56 56) u106 106) u120 120),Z1646,Z1646⟩,⟨(R u62 Z2777 62),(R Z6840 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z676 u30 30),(R (R Z5355 u90 90) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1920 u117 117),Z5976,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7076,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5485 u56 56) u120 120),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z2162 u44 44),(R Z6310 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3359,Z7427,Z3359,Z3359⟩,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5123 u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R Z5645 u124 124),Z1369,Z1369⟩,⟨Z2607,Z6688,Z2607,Z2607⟩,Z3764⟩,⟨⟨(R u65 Z424 65),(R (R Z5273 u106 106) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6891 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4292 u90 90)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1957,Z6020,Z1957,Z1957⟩,⟨(R u126 Z3197 126),Z7197,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4921 u90 90)⟩,⟨⟨Z989,(R (R Z5511 u93 93) u106 106),Z989,Z989⟩,⟨Z2310,(R Z6362 u28 28),Z2310,Z2310⟩,⟨Z3500,Z7489,Z3500,Z3500⟩,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5167 u84 84),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1461,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1461,Z1461⟩,⟨Z2655,Z6748,Z2655,Z2655⟩,Z3854⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5311 u56 56) u120 120),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1757,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2951 121),Z6937,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R (R Z5410 u90 90) u124 124),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R u71 Z2012 71),Z6176,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3232 u64 64),Z7267,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨Z1080,(R (R (R Z5544 u93 93) u106 106) u112 112),Z1080,Z1080⟩,⟨(R u62 Z2358 62),Z6444,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3572,(R Z7592 u28 28),Z3572,Z3572⟩,(R Z5041 u112 112)⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z291,Z291⟩,⟨Z1586,(R Z5732 u112 112),Z1586,Z1586⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6784,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3879⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5333 u90 90) u93 93) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1821,(R (R (R Z5866 u56 56) u120 120) u124 124),Z1821,Z1821⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z864,(R Z5441 u124 124),Z864,Z864⟩,⟨(R (R Z2080 u112 112) u120 120),Z6238,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3318,(R Z7322 u28 28),Z3318,Z3318⟩,(R Z4968 u93 93)⟩,⟨⟨Z1125,(R (R (R Z5570 u93 93) u112 112) u124 124),Z1125,Z1125⟩,⟨(R u107 Z2439 107),Z6516,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3620,(R Z7746 u28 28),Z3620,Z3620⟩,(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5072 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1193,(R (R Z5577 u93 93) u117 117),Z1193,Z1193⟩,⟨Z2463,(R Z6536 u28 28),Z2463,Z2463⟩,⟨Z3649,(R Z7757 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z296,(R (R Z5196 u90 90) u100 100),Z296,Z296⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R Z5739 u117 117),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2722,Z6790,Z2722,Z2722⟩,Z3885⟩,⟨⟨Z632,(R (R Z5339 u90 90) u93 93),Z632,Z632⟩,⟨Z1830,(R (R (R Z5872 u56 56) u120 120) u124 124),Z1830,Z1830⟩,⟨(R u57 Z3020 57),Z7056,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨Z882,Z5458,Z882,Z882⟩,⟨(R Z2105 u43 43),(R Z6256 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3325,(R Z7360 u28 28),Z3325,Z3325⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5105 u84 84) u93 93) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1296,(R Z5611 u106 106),Z1296,Z1296⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,Z3715⟩,⟨⟨(R u71 Z368 71),(R Z5240 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1654,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z1654,Z1654⟩,⟨(R u62 Z2792 62),(R Z6847 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z687,(R (R Z5362 u90 90) u100 100),Z687,Z687⟩,⟨Z1925,Z5988,Z1925,Z1925⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7106,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5494,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6324,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3380,(R Z7451 u28 28),Z3380,Z3380⟩,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5141 u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1381,(R Z5652 u124 124),Z1381,Z1381⟩,⟨Z2613,Z6714,Z2613,Z2613⟩,Z3789⟩,⟨⟨Z450,(R (R (R Z5295 u56 56) u112 112) u120 120),Z450,Z450⟩,⟨(R u65 Z1704 65),(R (R Z5821 u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2940 57),Z6912,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4332 u106 106)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1966,Z6044,Z1966,Z1966⟩,⟨(R u126 Z3202 126),Z7220,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4929⟩,⟨⟨Z1032,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1032,Z1032⟩,⟨Z2336,Z6404,Z2336,Z2336⟩,⟨Z3524,(R Z7512 u28 28),Z3524,Z3524⟩,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2663,(R Z6754 u28 28),Z2663,Z2663⟩,Z3862⟩,⟨⟨(R u76 Z578 76),(R (R Z5320 u90 90) u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u121 Z2956 121),Z6947,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4510 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3255,Z7284,Z3255,Z3255⟩,(R Z4952 u93 93)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5550 u93 93) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u62 Z2367 62),Z6476,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3591,(R Z7645 u28 28),Z3591,Z3591⟩,(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5077 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5582 u93 93) u117 117) u124 124),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2507,(R Z6552 u28 28),Z2507,Z2507⟩,⟨Z3665,Z7798,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5204 u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2729,(R Z6796 u28 28),Z2729,Z2729⟩,(R Z4060 u90 90)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5345 u90 90) u112 112),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1871,Z5947,Z1871,Z1871⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4680 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5467 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6276,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z7378,Z3333,Z3333⟩,Z4980⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5110 u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5615 u106 106) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2584,Z6646,Z2584,Z2584⟩,Z3739⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1658,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1658,Z1658⟩,⟨(R u126 Z2818 126),Z6864,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4196⟩,⟨⟨Z699,(R (R Z5369 u90 90) u117 117),Z699,Z699⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7147,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4913 u84 84)⟩,⟨⟨Z974,Z5502,Z974,Z974⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6342,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3454,Z7461,Z3454,Z3454⟩,(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5149 u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1390,Z1390⟩,⟨Z2643,(R Z6721 u28 28),Z2643,Z2643⟩,Z3813⟩,⟨⟨(R Z462 u12 12),Z5302,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1714,(R (R Z5829 u56 56) u120 120),Z1714,Z1714⟩,⟨(R u57 Z2944 57),Z6923,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4360 u56 56) u120 120)⟩,⟨⟨Z758,(R (R (R Z5401 u90 90) u112 112) u124 124),Z758,Z758⟩,⟨Z1972,Z6058,Z1972,Z1972⟩,⟨(R u126 Z3206 126),(R Z7249 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4935 u124 124)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5536 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2345,(R Z6412 u28 28),Z2345,Z2345⟩,⟨Z3550,(R Z7529 u28 28),Z3550,Z3550⟩,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5178 u84 84),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1553,(R Z5711 u106 106),Z1553,Z1553⟩,⟨Z2670,Z6759,Z2670,Z2670⟩,Z3868⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5325 u90 90) u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R (R Z5851 u56 56) u112 112) u120 120),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2960 121),Z6980,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4540 u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5424 u93 93) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,Z6206,Z2041,Z2041⟩,⟨Z3259,(R Z7297 u28 28),Z3259,Z3259⟩,(R Z4959 u112 112)⟩,⟨⟨Z1108,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1108,Z1108⟩,⟨(R u126 Z2394 126),(R Z6496 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3596,(R Z7733 u28 28),Z3596,Z3596⟩,(R (R (R Z5054 u56 56) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R (R Z5586 u93 93) u124 124),Z1235,Z1235⟩,⟨(R u121 Z2535 121),(R Z6568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,Z7825,Z3691,Z3691⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5210 u100 100),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1638,(R Z5752 u124 124),Z1638,Z1638⟩,⟨Z2741,Z6820,Z2741,Z2741⟩,(R Z4084 u106 106)⟩,⟨⟨Z657,(R (R (R Z5349 u56 56) u90 90) u120 120),Z657,Z657⟩,⟨Z1899,Z5968,Z1899,Z1899⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5472 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2157 u44 44),Z6296,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3352,(R Z7413 u28 28),Z3352,Z3352⟩,Z4985⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5117 u84 84) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5635 u56 56) u112 112) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2596,Z6666,Z2596,Z2596⟩,Z3760⟩,⟨⟨(R u65 Z418 65),(R (R Z5265 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),(R (R Z5781 u106 106) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2850 u23 23) u39 39) u56 56),Z6884,(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R (R Z2850 u23 23) u39 39) u56 56)⟩,(R Z4272 u90 90)⟩,⟨⟨Z703,(R (R Z5374 u90 90) u106 106),Z703,Z703⟩,⟨Z1954,Z6008,Z1954,Z1954⟩,⟨(R u62 Z3191 62),Z7181,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z982,(R (R (R Z5506 u56 56) u120 120) u124 124),Z982,Z982⟩,⟨Z2295,Z6356,Z2295,Z2295⟩,⟨Z3491,Z7471,Z3491,Z3491⟩,(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2649,Z6736,Z2649,Z2649⟩,Z3833⟩,⟨⟨Z493,(R (R Z5308 u117 117) u124 124),Z493,Z493⟩,⟨Z1729,(R (R (R Z5835 u56 56) u120 120) u124 124),Z1729,Z1729⟩,⟨(R u57 Z2948 57),Z6931,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4442 u112 112)⟩,⟨⟨(R u76 Z796 76),(R (R Z5406 u90 90) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1976,Z6124,Z1976,Z1976⟩,⟨(R u126 Z3210 126),Z7258,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R Z4941 u90 90)⟩,⟨⟨Z1076,(R (R Z5540 u93 93) u124 124),Z1076,Z1076⟩,⟨(R u62 Z2351 62),Z6432,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3568,(R Z7589 u28 28),Z3568,Z3568⟩,(R (R Z5038 u112 112) u117 117)⟩⟩,⟨⟨⟨Z288,(R (R Z5183 u84 84) u117 117),Z288,Z288⟩,⟨Z1560,(R Z5716 u106 106),Z1560,Z1560⟩,⟨Z2681,Z6779,Z2681,Z2681⟩,Z3876⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5329 u90 90) u93 93),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u107 Z1808 107),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2964 121),(R Z6994 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4580 u56 56) u106 106) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z5433 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6226,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3294 126),Z7302,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4964 u124 124)⟩,⟨⟨Z1121,(R (R Z5567 u93 93) u112 112),Z1121,Z1121⟩,⟨(R u15 Z2405 15),Z6508,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3616,(R Z7741 u28 28),Z3616,Z3616⟩,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5090 u84 84) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),(R Z5601 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2548 121),Z6592,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R u71 Z364 71),(R Z5224 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1649,(R (R Z5766 u106 106) u124 124),Z1649,Z1649⟩,⟨(R u62 Z2780 62),(R Z6841 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1921 u117 117),Z5978,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7077,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5488 u112 112),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6312 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3372,Z7437,Z3372,Z3372⟩,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1372,Z1372⟩,⟨Z2608,Z6702,Z2608,Z2608⟩,Z3776⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5787 u56 56) u106 106) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),Z6892,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1959,Z6022,Z1959,Z1959⟩,⟨(R u126 Z3198 126),Z7200,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4922⟩,⟨⟨(R Z992 u28 28),(R (R Z5514 u93 93) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2316,(R Z6364 u28 28),Z2316,Z2316⟩,⟨Z3505,(R Z7491 u28 28),Z3505,Z3505⟩,(R (R Z5014 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z5168 u84 84) u117 117),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1464,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1464,Z1464⟩,⟨Z2656,Z6749,Z2656,Z2656⟩,Z3858⟩,⟨⟨(R u107 Z535 107),(R (R Z5313 u90 90) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5841 u112 112) u124 124),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u121 Z2952 121),Z6939,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4500 u100 100) u117 117)⟩,⟨⟨Z811,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z811,Z811⟩,⟨(R u71 Z2013 71),Z6180,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3233 u64 64),Z7273,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4946 u90 90)⟩,⟨⟨Z1082,(R (R Z5545 u93 93) u106 106),Z1082,Z1082⟩,⟨(R u62 Z2360 62),Z6452,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3574,(R Z7594 u28 28),Z3574,Z3574⟩,Z5042⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z292,Z292⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5734 u112 112) u117 117),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6785,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3880⟩,⟨⟨Z599,(R (R Z5334 u90 90) u93 93),Z599,Z599⟩,⟨Z1822,(R (R Z5867 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7037,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4648⟩,⟨⟨Z873,(R (R (R Z5451 u56 56) u100 100) u120 120),Z873,Z873⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6240,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3319,Z7332,Z3319,Z3319⟩,(R (R Z4969 u93 93) u106 106)⟩,⟨⟨Z1126,(R (R Z5571 u93 93) u112 112),Z1126,Z1126⟩,⟨Z2441,Z6524,Z2441,Z2441⟩,⟨Z3632,(R Z7749 u28 28),Z3632,Z3632⟩,(R Z5068 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5073 u84 84) u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1203 u8 8) u23 23),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6544 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3651,(R Z7761 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z297,(R Z5197 u90 90),Z297,Z297⟩,⟨Z1606,(R (R Z5740 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2723,Z6791,Z2723,Z2723⟩,Z3886⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5341 u90 90),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1831,Z5898,Z1831,Z1831⟩,⟨(R u57 Z3022 57),(R Z7058 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4664 u56 56) u112 112) u120 120)⟩,⟨⟨Z887,(R (R Z5461 u56 56) u120 120),Z887,Z887⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6260,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3326,Z7362,Z3326,Z3326⟩,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5107 u84 84) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5612 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2579,Z6622,Z2579,Z2579⟩,Z3733⟩,⟨⟨(R u71 Z369 71),Z5241,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1655,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1655,Z1655⟩,⟨(R Z2795 u56 56),Z6856,(R Z2795 u56 56),(R Z2795 u56 56)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z692,(R (R Z5363 u90 90) u106 106),Z692,Z692⟩,⟨Z1928,(R Z5990 u28 28),Z1928,Z1928⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4908 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5495 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6328,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3413,Z7453,Z3413,Z3413⟩,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5142 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,(R (R Z5653 u100 100) u106 106),Z1384,Z1384⟩,⟨Z2632,Z6715,Z2632,Z2632⟩,Z3803⟩,⟨⟨Z457,(R Z5299 u117 117),Z457,Z457⟩,⟨Z1706,(R Z5824 u117 117),Z1706,Z1706⟩,⟨(R u57 Z2941 57),Z6919,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4340⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5396 u90 90),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R u126 Z3203 126),Z7222,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4931⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3531,Z7520,Z3531,Z3531⟩,(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2665,Z6756,Z2665,Z2665⟩,Z3863⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5321 u90 90),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1765,(R (R (R Z5848 u112 112) u117 117) u124 124),Z1765,Z1765⟩,⟨(R u121 Z2957 121),Z6957,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4512 u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R Z5417 u90 90) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2022 71),(R Z6196 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3256,Z7285,Z3256,Z3256⟩,Z4953⟩,⟨⟨(R Z1102 u30 30),(R (R Z5559 u93 93) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 Z2368 62),Z6484,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3593,(R Z7650 u28 28),Z3593,Z3593⟩,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5583 u93 93) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3668,Z7801,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5749 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2732,Z6806,Z2732,Z2732⟩,Z4064⟩,⟨⟨Z652,(R Z5346 u90 90),Z652,Z652⟩,⟨Z1879,Z5954,Z1879,Z1879⟩,⟨(R u121 Z3055 121),Z7063,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5469 u106 106) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,Z7399,Z3339,Z3339⟩,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R Z5616 u106 106),Z1341,Z1341⟩,⟨Z2585,Z6652,Z2585,Z2585⟩,Z3741⟩,⟨⟨(R u1 Z392 1),(R Z5258 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R (R Z5777 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6867,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4226 u112 112)⟩,⟨⟨Z700,(R (R (R Z5370 u56 56) u90 90) u120 120),Z700,Z700⟩,⟨Z1940,Z6000,Z1940,Z1940⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7153,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z976,(R (R (R Z5503 u56 56) u117 117) u120 120),Z976,Z976⟩,⟨(R u107 Z2228 107),Z6344,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3456,Z7463,Z3456,Z3456⟩,(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1391,(R (R Z5666 u100 100) u106 106),Z1391,Z1391⟩,⟨Z2645,Z6731,Z2645,Z2645⟩,Z3823⟩,⟨⟨(R u76 Z467 76),(R (R Z5304 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1723,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1723,Z1723⟩,⟨(R u57 Z2945 57),Z6925,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u15 Z768 15),(R (R Z5402 u90 90) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1973,Z6060,Z1973,Z1973⟩,⟨(R u126 Z3207 126),(R Z7250 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4937 u90 90)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5537 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,⟨Z3563,Z7567,Z3563,Z3563⟩,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1554,(R (R Z5713 u106 106) u117 117),Z1554,Z1554⟩,⟨Z2674,Z6761,Z2674,Z2674⟩,Z3873⟩,⟨⟨(R u76 Z586 76),(R Z5326 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R Z5852 u112 112) u124 124),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u121 Z2961 121),Z6990,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5425 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6208,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3260,Z7298,Z3260,Z3260⟩,Z4960⟩,⟨⟨Z1114,(R (R Z5564 u93 93) u124 124),Z1114,Z1114⟩,⟨(R (R Z2396 u106 106) u112 112),Z6500,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3613,(R Z7734 u28 28),Z3613,Z3613⟩,(R (R Z5055 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),(R (R Z5591 u100 100) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2541 121),Z6576,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,Z7846,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z361 71),Z5216,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1640,(R (R Z5761 u106 106) u112 112),Z1640,Z1640⟩,⟨Z2744,(R Z6829 u28 28),Z2744,Z2744⟩,(R Z4094 u112 112)⟩,⟨⟨Z663,(R (R Z5350 u90 90) u124 124),Z663,Z663⟩,⟨Z1902,Z5972,Z1902,Z1902⟩,⟨(R u121 Z3059 121),Z7073,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4716 u117 117) u124 124)⟩,⟨⟨Z917,(R Z5481 u112 112),Z917,Z917⟩,⟨(R Z2159 u44 44),Z6300,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3353,Z7416,Z3353,Z3353⟩,Z4986⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5120 u84 84) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1364 u28 28),(R (R Z5636 u112 112) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2602,Z6680,Z2602,Z2602⟩,Z3762⟩,⟨⟨(R u65 Z421 65),(R Z5269 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2868,Z6886,Z2868,Z2868⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z704,(R (R (R Z5375 u90 90) u106 106) u112 112),Z704,Z704⟩,⟨Z1955,Z6010,Z1955,Z1955⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7183,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z983,(R (R Z5507 u56 56) u120 120),Z983,Z983⟩,⟨Z2300,Z6358,Z2300,Z2300⟩,⟨Z3493,Z7472,Z3493,Z3493⟩,(R Z5010 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5156 u84 84) u106 106),Z141,Z141⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2651,(R Z6738 u28 28),Z2651,Z2651⟩,Z3835⟩,⟨⟨(R u76 Z522 76),(R Z5309 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1735,(R (R Z5836 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2949 121),Z6934,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4460 u56 56) u120 120)⟩,⟨⟨Z798,(R Z5407 u90 90),Z798,Z798⟩,⟨(R u71 Z2007 71),Z6136,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3211,Z7260,Z3211,Z3211⟩,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨Z1077,(R Z5541 u93 93),Z1077,Z1077⟩,⟨(R u62 Z2354 62),Z6440,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3569,(R Z7590 u28 28),Z3569,Z3569⟩,(R (R (R Z5039 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5184 u56 56) u84 84) u120 120),Z289,Z289⟩,⟨Z1566,(R Z5725 u112 112),Z1566,Z1566⟩,⟨Z2682,Z6780,Z2682,Z2682⟩,Z3877⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1814 u100 100),(R (R Z5861 u56 56) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4636 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5437,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6232,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7306,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,Z4965⟩,⟨⟨Z1123,(R (R (R Z5568 u93 93) u112 112) u117 117),Z1123,Z1123⟩,⟨(R u15 Z2411 15),Z6512,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3618,(R Z7742 u28 28),Z3618,Z3618⟩,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5096 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1276 121),(R (R Z5605 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2560,Z6594,Z2560,Z2560⟩,Z3710⟩,⟨⟨(R u71 Z365 71),(R (R Z5231 u93 93) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1650,(R (R Z5768 u106 106) u112 112),Z1650,Z1650⟩,⟨(R u62 Z2781 62),(R Z6843 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4120⟩,⟨⟨Z680,(R (R Z5357 u90 90) u100 100),Z680,Z680⟩,⟨(R Z1922 u117 117),Z5980,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7090,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4726 u56 56) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5490 u112 112) u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6316,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3373,(R Z7444 u28 28),Z3373,Z3373⟩,Z4990⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1373,(R (R Z5648 u117 117) u124 124),Z1373,Z1373⟩,⟨Z2610,Z6708,Z2610,Z2610⟩,Z3778⟩,⟨⟨(R u65 Z431 65),Z5287,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R Z5788 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2876 u87 87) u120 120),Z6894,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5381 u90 90) u106 106),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1961,Z6024,Z1961,Z1961⟩,⟨(R u126 Z3199 126),Z7203,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4923 u93 93)⟩,⟨⟨(R Z994 u28 28),(R (R Z5517 u93 93) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2318,Z6368,Z2318,Z2318⟩,⟨Z3512,Z7501,Z3512,Z3512⟩,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1469 u30 30),(R Z5701 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2659,Z6750,Z2659,Z2659⟩,Z3859⟩,⟨⟨(R u76 Z573 76),(R Z5314 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5842 u112 112),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2953 121),Z6940,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),Z6184,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3234 u64 64),Z7275,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨Z1083,(R (R (R Z5547 u93 93) u106 106) u117 117),Z1083,Z1083⟩,⟨(R u62 Z2362 62),(R Z6456 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3575,(R Z7595 u28 28),Z3575,Z3575⟩,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5191 u56 56) u84 84) u120 120),Z293,Z293⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R (R Z5735 u56 56) u112 112) u120 120),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6786,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3881⟩,⟨⟨(R u15 Z602 15),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1824,(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),Z1824,Z1824⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7046,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4650 u112 112)⟩,⟨⟨Z875,(R Z5454 u106 106),Z875,Z875⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6244,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3321,(R Z7353 u28 28),Z3321,Z3321⟩,(R Z4971 u93 93)⟩,⟨⟨Z1127,(R (R Z5573 u93 93) u117 117),Z1127,Z1127⟩,⟨(R u107 Z2444 107),Z6526,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3642,(R Z7751 u28 28),Z3642,Z3642⟩,(R (R Z5069 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5075 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R Z5579 u93 93) u124 124),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6548 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3661,(R Z7766 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z298,(R (R Z5198 u90 90) u106 106),Z298,Z298⟩,⟨Z1614,(R (R Z5744 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2725,Z6792,Z2725,Z2725⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5342 u90 90) u106 106),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1834,Z5910,Z1834,Z1834⟩,⟨(R u57 Z3029 57),Z7059,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z897,(R Z5465 u106 106),Z897,Z897⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6268,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3327,Z7363,Z3327,Z3327⟩,(R (R Z4977 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5613 u106 106) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2581,Z6632,Z2581,Z2581⟩,Z3735⟩,⟨⟨(R u71 Z370 71),(R Z5243 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1656,(R (R Z5773 u106 106) u112 112),Z1656,Z1656⟩,⟨(R u126 Z2815 126),Z6858,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z693,(R (R Z5366 u90 90) u112 112),Z693,Z693⟩,⟨Z1930,(R Z5992 u28 28),Z1930,Z1930⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4910 u84 84)⟩,⟨⟨Z971,(R (R Z5496 u56 56) u120 120),Z971,Z971⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6332,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3417,Z7454,Z3417,Z3417⟩,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5144 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,(R (R Z5656 u100 100) u112 112),Z1388,Z1388⟩,⟨Z2635,Z6716,Z2635,Z2635⟩,Z3805⟩,⟨⟨Z459,(R (R Z5300 u56 56) u120 120),Z459,Z459⟩,⟨Z1712,(R (R Z5825 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2942 57),Z6920,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4342 u112 112)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R Z5397 u90 90) u112 112),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1969,Z6048,Z1969,Z1969⟩,⟨(R u126 Z3204 126),Z7241,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4933 u117 117)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5532 u93 93) u106 106),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1542 126),(R Z5709 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2666,Z6757,Z2666,Z2666⟩,Z3864⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5323 u90 90) u117 117),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1768,(R (R Z5849 u112 112) u117 117),Z1768,Z1768⟩,⟨(R u121 Z2958 121),(R Z6961 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4516 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5420 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),Z6200,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z7294,Z3257,Z3257⟩,(R Z4956 u106 106)⟩,⟨⟨Z1103,(R Z5561 u93 93),Z1103,Z1103⟩,⟨(R u126 Z2382 126),Z6486,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3594,(R Z7690 u28 28),Z3594,Z3594⟩,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5080 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2512 57),(R Z6562 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,Z7810,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5206 u90 90) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5750 u56 56) u120 120) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z6808 u28 28),Z2735,Z2735⟩,Z4072⟩,⟨⟨Z653,(R Z5347 u90 90),Z653,Z653⟩,⟨(R (R Z1893 u5 5) u39 39),Z5956,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7067,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4696 u117 117)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5470 u56 56) u106 106) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2141,Z6292,Z2141,Z2141⟩,⟨Z3341,Z7404,Z3341,Z3341⟩,Z4983⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,(R Z5625 u112 112),Z1358,Z1358⟩,⟨Z2589,Z6656,Z2589,Z2589⟩,Z3756⟩,⟨⟨(R u1 Z396 1),Z5262,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1666 1),(R Z5778 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z6876,Z2825,Z2825⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z701,(R (R Z5371 u90 90) u124 124),Z701,Z701⟩,⟨Z1950,Z6002,Z1950,Z1950⟩,⟨(R u62 Z3181 62),Z7165,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4915 u84 84)⟩,⟨⟨Z977,(R (R Z5504 u117 117) u124 124),Z977,Z977⟩,⟨(R u107 Z2233 107),Z6348,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3458,Z7465,Z3458,Z3458⟩,Z5006⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5151 u84 84) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1392,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z1392,Z1392⟩,⟨Z2646,Z6732,Z2646,Z2646⟩,Z3824⟩,⟨⟨(R u76 Z477 76),Z5306,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1724,(R (R Z5833 u117 117) u124 124),Z1724,Z1724⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z774,(R (R Z5404 u90 90) u117 117),Z774,Z774⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R u126 Z3208 126),(R Z7252 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5538 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,⟨Z3564,(R Z7568 u28 28),Z3564,Z3564⟩,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5181 u84 84) u124 124),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u15 Z1556 15),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2675,Z6762,Z2675,Z2675⟩,Z3874⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5327 u90 90) u93 93),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R Z5854 u56 56) u120 120),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4576 u106 106) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6212,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z3261,Z7300,Z3261,Z3261⟩,Z4961⟩,⟨⟨Z1118,(R Z5565 u93 93),Z1118,Z1118⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,⟨Z3614,(R Z7736 u28 28),Z3614,Z3614⟩,(R Z5056 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5087 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2542 121),Z6580,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3703⟩,⟨⟨(R u71 Z362 71),(R Z5218 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1643,(R Z5762 u106 106),Z1643,Z1643⟩,⟨Z2772,(R Z6839 u28 28),Z2772,Z2772⟩,Z4104⟩,⟨⟨(R Z675 u30 30),(R Z5351 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1919,Z5974,Z1919,Z1919⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7075,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4720 u117 117)⟩,⟨⟨Z926,(R Z5484 u117 117),Z926,Z926⟩,⟨Z2161,Z6304,Z2161,Z2161⟩,⟨Z3357,Z7418,Z3357,Z3357⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5121 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,(R (R Z5640 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2605,Z6682,Z2605,Z2605⟩,Z3763⟩,⟨⟨(R u65 Z422 65),(R Z5271 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5784 u106 106) u117 117) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6889,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5376 u90 90) u106 106),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1956,Z6012,Z1956,Z1956⟩,⟨(R u126 Z3195 126),Z7195,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4920 u84 84)⟩,⟨⟨Z986,(R Z5508 u124 124),Z986,Z986⟩,⟨Z2302,Z6360,Z2302,Z2302⟩,⟨Z3498,Z7481,Z3498,Z3498⟩,Z5011⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R (R Z5165 u84 84) u112 112),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1458,(R (R Z5692 u100 100) u112 112),Z1458,Z1458⟩,⟨Z2652,Z6743,Z2652,Z2652⟩,Z3840⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z5310 u56 56) u120 120) u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1744,(R (R Z5839 u112 112) u117 117),Z1744,Z1744⟩,⟨(R u121 Z2950 121),(R Z6936 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4472 u100 100)⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u71 Z2010 71),Z6172,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3231,Z7265,Z3231,Z3231⟩,(R Z4944 u90 90)⟩,⟨⟨Z1079,(R (R Z5543 u93 93) u106 106),Z1079,Z1079⟩,⟨(R u62 Z2356 62),Z6442,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3570,(R Z7591 u28 28),Z3570,Z3570⟩,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨Z290,(R Z5186 u84 84),Z290,Z290⟩,⟨(R u15 Z1569 15),(R (R Z5729 u56 56) u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2686,Z6781,Z2686,Z2686⟩,Z3878⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5332 u90 90) u93 93),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1819,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1819,Z1819⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4638 u56 56) u120 120)⟩,⟨⟨Z859,(R (R Z5440 u56 56) u120 120),Z859,Z859⟩,⟨(R (R Z2079 u100 100) u120 120),Z6236,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3317,Z7308,Z3317,Z3317⟩,(R Z4966 u93 93)⟩,⟨⟨Z1124,(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),Z1124,Z1124⟩,⟨(R u107 Z2438 107),Z6514,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3619,(R Z7743 u28 28),Z3619,Z3619⟩,(R (R Z5066 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5097 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),(R Z5606 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2567,Z6596,Z2567,Z2567⟩,Z3712⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1652,(R (R Z5769 u106 106) u112 112),Z1652,Z1652⟩,⟨(R u62 Z2789 62),(R Z6845 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4146 u84 84)⟩,⟨⟨Z683,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z683,Z683⟩,⟨(R Z1923 u117 117),Z5984,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7097 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4728 u56 56) u120 120)⟩,⟨⟨Z958,(R (R (R Z5491 u56 56) u112 112) u120 120),Z958,Z958⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6320,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3375,(R Z7446 u28 28),Z3375,Z3375⟩,(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5138 u84 84) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1375,(R Z5649 u117 117),Z1375,Z1375⟩,⟨Z2611,Z6710,Z2611,Z2611⟩,Z3780⟩,⟨⟨Z436,(R (R Z5289 u56 56) u120 120),Z436,Z436⟩,⟨(R u65 Z1700 65),(R Z5817 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2938 57),Z6895,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4320⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5390 u90 90) u112 112),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1963,Z6028,Z1963,Z1963⟩,⟨(R u126 Z3200 126),Z7210,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4926⟩,⟨⟨(R Z996 u28 28),(R (R (R Z5518 u56 56) u93 93) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2319,Z6392,Z2319,Z2319⟩,⟨Z3519,Z7503,Z3519,Z3519⟩,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5171 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2660,Z6752,Z2660,Z2660⟩,Z3860⟩,⟨⟨(R u76 Z575 76),(R (R Z5315 u90 90) u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5844 u56 56) u112 112) u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2954 121),Z6941,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4504 u56 56) u100 100) u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z5414 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),Z6188,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3245,Z7276,Z3245,Z3245⟩,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z1088,(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),Z1088,Z1088⟩,⟨(R u62 Z2364 62),Z6460,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩,Z5046⟩⟩,⟨⟨⟨Z294,(R Z5193 u90 90),Z294,Z294⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R Z5736 u112 112) u124 124),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6787,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,Z3882⟩,⟨⟨Z609,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z609,Z609⟩,⟨Z1825,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z3018,Z7048,Z3018,Z3018⟩,(R Z4654 u112 112)⟩,⟨⟨Z877,Z5456,Z877,Z877⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,⟨Z3322,(R Z7355 u28 28),Z3322,Z3322⟩,(R (R Z4972 u93 93) u112 112)⟩,⟨⟨Z1128,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1128,Z1128⟩,⟨(R (R Z2451 u79 79) u112 112),Z6532,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3644,(R Z7752 u28 28),Z3644,Z3644⟩,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24086 ok24086)
