import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s39719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 53328528793625) (lf 1144000075715215388) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 864791189785149494) (lf 15235375299) (lf 15235375299)) (node (lf 16712016103) (lf 6494001588452941152268) (lf 16712016103) (lf 16712016103))) (node (node (lf 9740061028098481635332) (lf 327691) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 126450682724392) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078755344) (lf 9150639008433912496192) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 811091) (lf 7969930269934786052116) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 9371765739143089799212) (lf 62125695672361) (lf 62125695672361)) (node (lf 15034163412) (lf 8855491114249139077204) (lf 15034163412) (lf 15034163412)) (node (lf 3178761) (lf 8560289137286418513952) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 1116998268757737496) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819259563) (lf 1080963973643681844) (lf 12819259563) (lf 12819259563)) (node (lf 123710025212121) (lf 6125057697579801018376) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162431) (lf 1044949475108126800) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 864779649745649808) (lf 10469605404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263053914246) (lf 139650191573046) (lf 113263053914246) (lf 113263053914246)) (node (lf 1062978719843958954) (lf 8191327223218675843084) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1155085) (lf 1138740) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 15704342568) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 136353669906516) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 6494001593950499291158) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1117012563684425818) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 123156845821996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510733373595) (lf 9371981937213971415130) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 1044936279626416164) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 1117009263874179096) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 704564) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 8560081958509419560968) (lf 7181492323) (lf 7181492323)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 9060024344) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 1035913683047989276) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173398212746) (lf 9150593966940080570422) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17114685671) (lf 7453205263087864905748) (lf 17114685671) (lf 17114685671))) (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 136347495612456) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 136354475212896) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 7674728322658879438870) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83418980732527781374738436) (lf 123151745089560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 9150539918246993887276) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008927827197329564) (lf 7453115184498247565320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277083) (lf 936849888703545382) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 1144040757645852696) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325175) (lf 116554004594740) (lf 17114325175) (lf 17114325175)) (node (lf 15906414757) (lf 5534689831825006821388) (lf 15906414757) (lf 15906414757)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 94563100622888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 1008911876090331200) (lf 14027448523) (lf 14027448523)) (node (lf 202317723664432) (lf 891813891221798932) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1433735) (lf 1144019867529101376) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 94563771777068) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1053962166686400588) (lf 1777753) (lf 1777753)) (node (lf 17114783967) (lf 8191102054232423186464) (lf 17114783967) (lf 17114783967))) (node (node (lf 84023517546408279781031942) (lf 5771788312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612319) (lf 6124994647185017716744) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424553) (lf 1044936280431722544) (lf 3424553) (lf 3424553))) (node (node (lf 4228112411) (lf 774704903586414620) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272032) (lf 1053962166686400564) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638257831) (lf 5903633720499123699724) (lf 15638257831) (lf 15638257831)) (lf 3318163)))) (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 53330676293657) (lf 8633895967397272535068) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459208065340948484) (lf 8633941017687197483062) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1925227) (lf 7969786150348663422988) (lf 1925227) (lf 1925227))) (node (node (lf 79174032212100) (lf 119855827861544) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128485) (lf 12214255656) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159329751184) (lf 704588) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023651) (lf 6051252714582900473878) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 981901276059746388) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 864785692227010604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007636) (lf 1117012562409111638) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293449) (lf 7453232293481722200100) (lf 3293449) (lf 3293449))) (node (node (lf 10404098780955983101962) (lf 704536) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752142506) (lf 105558217064500) (lf 12752142506) (lf 12752142506)) (node (lf 123710025179297) (lf 7453223270889304653832) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 8191327254005001420868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079184) (lf 123155772080156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177349128326) (lf 1116992771199696950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974509) (lf 6493929535256949604372) (lf 1974509) (lf 1974509))) (node (node (lf 81000834017446539126980612) (lf 9060401204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 116553870311464) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 15704342614) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7674593214670058078230) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1144050653854679160) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880016) (lf 136350985551916) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 120410684874907) (lf 9372063002007264231514) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 8191327236412815376420) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 126450683002904) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719620923834398) (lf 15704342580) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1859747) (lf 1044936277747367944) (lf 1859747) (lf 1859747)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 105562176487448) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 8486511165991677591580) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 12885524544) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114685615) (lf 6125057704176870785044) (lf 17114685615) (lf 17114685615))) (node (node (lf 647199) (lf 100064618528822) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1080987063388209192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972894631594852500) (lf 136354877866086) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136904835801273) (lf 8191327228716233981974) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 954848892909928580) (lf 11543085080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091763) (lf 1035922479141011500) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690001999) (lf 5903624711100845686792) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 7969885243834116915238) (lf 3211553) (lf 3211553))) (node (node (lf 121506572181645) (lf 819740897712603164) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551833759) (lf 1080980466318344244) (lf 140200551833759) (lf 140200551833759)) (node (lf 129757540286628) (lf 6124985642184786214924) (lf 129757540286628) (lf 129757540286628)) (lf 3227993))) (node (node (node (lf 188423) (lf 10470121500) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1053936877918584872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 8043735284817523802176) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 7305766418486741418004) (lf 16175177961) (lf 16175177961))) (node (node (lf 1695919) (lf 704519) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1053936877918650412) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 1035944469373567060) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243140798) (lf 7305703374689027883040) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 100065692762246) (lf 131948911951896) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 9371999926323713490988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9371954918371161129118) (lf 7453160220494521352200) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 1044939579503476798) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 819740897712701468) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1053965465221333044) (lf 4765294659) (lf 4765294659)) (node (lf 15504007335) (lf 7453160222693544607756) (lf 15504007335) (lf 15504007335)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 87046201075363972919787536) (lf 864776895462899740) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 116561454579844) (lf 116560447045686) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630361895557480490) (lf 909828289194442764) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 106507) (lf 819749699241558060) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1008911876090232872) (lf 1400875) (lf 1400875)) (node (lf 131956429430928) (lf 16643981388) (lf 131956429430928) (lf 131956429430928)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1144030862645379156) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645356941328) (lf 8633941012189639344172) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1558297154224275530) (lf 1144040757645852758) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301))) (node (node (lf 10671595675) (lf 15704342552) (lf 10671595675) (lf 10671595675)) (node (lf 104465551409306) (lf 1008911876090232884) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709890896033) (lf 828753600028393480) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342661) (lf 8191327255104513048646) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 136349911810076) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 8855392018564662329398) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734827) (lf 8191029990041315360788) (lf 17114734827) (lf 17114734827))) (node (node (lf 95118293049477) (lf 123154631229492) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251149) (lf 136347495530536) (lf 3020251149) (lf 3020251149)) (node (lf 1531270608053633044) (lf 123159932829786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 828759098526138390) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 819740897712504856) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 1008900880974053420) (lf 1499315) (lf 1499315)) (node (lf 990912328639266970) (lf 9372063005305799114848) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 2214830101) (lf 1035947767908483096) (lf 2214830101) (lf 2214830101)) (node (lf 12953575599) (lf 116553870311476) (lf 12953575599) (lf 12953575599)) (node (lf 15906709731) (lf 8191246156226359771144) (lf 15906709731) (lf 15906709731)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 116557292929048) (lf 9463472261) (lf 9463472261)) (node (lf 10773096719422698307588) (lf 8634112140179386712092) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1495239061920055308) (lf 123158187999296) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1144046262452797614) (lf 828753600833699860) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1187975) (lf 1080963975187660854) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 1117021358502264872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 136355548954736) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531562716496056) (lf 7969714100451206758426) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 116558702747780) (lf 1008900880973791256) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091735) (lf 8265123224305089069100) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 828743704423596040) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 8191327237512327004198) (lf 3195173) (lf 3195173))) (node (node (lf 990878240020267148) (lf 1008892084880736284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356162593) (lf 123151745466420) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671)) (lf 3391835))) (node (node (node (lf 1237127) (lf 85770967367708) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 100059182432296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695943) (lf 1008911876090413120) (lf 1695943) (lf 1695943)) (node (lf 16174948529) (lf 7969876226739257507860) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731789) (lf 14630838362) (lf 2214731789) (lf 2214731789)) (node (lf 1433767) (lf 7084369473998944649260) (lf 1433767) (lf 1433767)) (node (lf 53332287332377) (lf 8855419056655101018196) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 972878685319921696) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 12214255640) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 6125039683181291503624) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 1044942878038360132) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 954848888547082268) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1144040757645852724) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 7969687071156861091852) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 8486367050803601473564) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 126456051843126) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442827) (lf 1044936278015803404) (lf 15772442827) (lf 15772442827))) (node (node (lf 1155211) (lf 100064618266676) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 704552) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 123159530176596) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 6125057705276382412822) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 128651921014870) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 11543347244) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350219) (lf 8634085152666482901082) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 8560081973902582349860) (lf 3162383) (lf 3162383))) (node (node (lf 14698127515) (lf 5771984920) (lf 14698127515) (lf 14698127515)) (node (lf 434221) (lf 1116998268757737524) (lf 434221) (lf 434221)) (node (lf 1013431976714698912) (lf 828759097586614280) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260743) (lf 8191327260602071187536) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 8855419040162426601526) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175128783) (lf 6125039689778361270292) (lf 16175128783) (lf 16175128783))) (node (node (lf 774704907479523466) (lf 136348502523956) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292621) (lf 1080980466318344232) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785989) (lf 136354072559706) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371723958) (lf 7969786155846221561878) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46731190542357) (lf 1144000075715018776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 954857684774584364) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 6051162634893771505672) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 855785095410728998) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397517) (lf 1117015860944044056) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117047) (lf 126450682921012) (lf 140200686117047) (lf 140200686117047)) (node (lf 15235326117) (lf 8191291192222633558024) (lf 15235326117) (lf 15235326117)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 126452897726488) (lf 10000375941) (lf 10000375941)) (node (lf 56627600613411) (lf 9372062967922403770396) (lf 56627600613411) (lf 56627600613411)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 1144042963649282222) (lf 8560036929110215540756) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 1302667) (lf 12885426187) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 864785690750517292) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 1080980466318344268) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 6494001599448057430048) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 1144008871808172056) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 9371927868729675431980) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862875) (lf 8191020976244990836744) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 1044936280029069354) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 6715389547731715719196) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 136347495612468) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 7674512144379207122956) (lf 128108608643271) (lf 128108608643271)) (lf 3162463))) (node (node (node (lf 22541666164741) (lf 9328558120) (lf 22541666164741) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 116553870114856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 9150566950839874437184) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 8560181044298291658772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 8043600165833586163756) (lf 35737416622125) (lf 35737416622125)) (node (lf 12691900403601495457816) (lf 9371954912317672259668) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3482023) (lf 8560181050895361425440) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 1144014369366392856) (lf 48929945346057) (lf 48929945346057)) (node (lf 136352328261814) (lf 100061329932340) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457315920) (lf 7453205256490795139080) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 936859785516154954) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 1035913683047710748) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1144050653250650164) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 8560009903114404757516) (lf 66527500754985) (lf 66527500754985)) (lf 3391851))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 35736342732825) (lf 7084369465202851627036) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 8043645207327418089526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 828753600296828940) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9740061028098951421958) (lf 1138728) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57727649128487) (lf 131948911951912) (lf 57727649128487) (lf 57727649128487)) (node (lf 132506252353743) (lf 9372026958916594040896) (lf 132506252353743) (lf 132506252353743)) (node (lf 811059) (lf 8191327227616722354196) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 9060401228) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 105564659515436) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 9150666041026793046100) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 6494001601647080685604) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421454868) (lf 1144019866924613656) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819259547) (lf 1116992771199516724) (lf 12819259547) (lf 12819259547)) (node (lf 123710025212113) (lf 6493992579054663139336) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244351) (lf 999917876880851032) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 116558702215196) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177349128326) (lf 1035927976699068470) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 8560289126291302236172) (lf 16175177963) (lf 16175177963))) (node (node (lf 42334217805837) (lf 9328754740) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 16107044904) (lf 15772016811) (lf 15772016811)) (node (lf 14698569923) (lf 14630469718) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 828753600967917590) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 1144034161180262490) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880044) (lf 126455380754476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610245066955) (lf 8855491117547673960538) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7969885242734605287460) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 1144030862041055256) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956079) (lf 14630469684) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892579) (lf 855785093397463048) (lf 1892579) (lf 1892579)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 9060122648) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 1116978477548617756) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173196812426) (lf 9371954895824997842998) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772475599) (lf 7969714097152671875092) (lf 15772475599) (lf 15772475599))) (node (node (lf 385035) (lf 100060658843655) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 1080983764853276712) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 139653010145376) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307046488) (lf 7674755344256643710998) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 117108525670547) (lf 139646432772120) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 9371900847131911159852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 7674476113383164837896) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 972878685722574886) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 1117024657037197336) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325167) (lf 1008922871206674484) (lf 17114325167) (lf 17114325167)) (node (lf 129757943185604) (lf 5682263784414951669772) (lf 129757943185604) (lf 129757943185604)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 819740903148535836) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 954857684640038952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 1080969471202000960) (lf 14027448519) (lf 14027448519)) (node (lf 202317723467824) (lf 972878684514615316) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695879) (lf 14227767303) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 981879282806980652) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1080983764853276748) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783935) (lf 8560036935707285307424) (lf 17114783935) (lf 17114783935))) (node (node (lf 100615985488019) (lf 123151745187864) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 9371954890327439704108) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621479630) (lf 6493929528659879837704) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162411) (lf 8191327243009885143088) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 8043555121041219354652) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 1080983764853276724) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805324288199) (lf 6124994649384040972300) (lf 135805324288199) (lf 135805324288199)) (lf 3342687)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 87045020344130017658339344) (lf 9150404801462079504412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1459212463387459588) (lf 8855301946572114755638) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 199018786078794) (lf 8560081960708442816524) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 9195012228) (lf 126452897726504) (lf 9195012228) (lf 9195012228)) (node (lf 57727112224777) (lf 12885426216) (lf 57727112224777) (lf 57727112224777)) (node (lf 131955422773392) (lf 14630469708) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 1008922873824018516) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 8043645201829859950636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1794139) (lf 1035951066443415638) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 14630469656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752142490) (lf 954868679756480564) (lf 12752142490) (lf 12752142490)) (node (lf 123710025113761) (lf 7969732104954111623176) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 7674755370644922777670) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1008911880453062800) (lf 126454307012636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 1144014369366573110) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 828744804740546580) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017453136398098442) (lf 119855827861556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 119852807847976) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 16107044950) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 7969741119849947774998) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 85764591550488) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863632) (lf 139649520484396) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999920078253867210) (lf 9150621011627589025888) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326229) (lf 8560262117887677497380) (lf 3326229) (lf 3326229))) (node (node (lf 1946378261) (lf 128649974693912) (lf 1946378261) (lf 1946378261)) (node (lf 96114251527134608588390430) (lf 16107044916) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772475619) (lf 7453367386077380771848) (lf 15772475619) (lf 15772475619)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 1105944) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8634085118581622439964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 116561118134336) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114652879) (lf 6272631656766815633428) (lf 17114652879) (lf 17114652879))) (node (node (lf 647215) (lf 981884780365135879) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 1117015860944044072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990909030104334484) (lf 139653412798566) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708339416) (lf 8560262110191096102934) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 116558702747794) (lf 954857684640038936) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957927) (lf 1080958476085805100) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 6051198663690790535176) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 8560199068592405823526) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 864776894657396764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371810785588483047582) (lf 1117009263874179124) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 129757942939812) (lf 6272559594774731063308) (lf 129757942939812) (lf 129757942939812)) (lf 3277145))) (node (node (node (lf 319495) (lf 85770967285788) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 1080958476085461032) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966972619) (lf 8486457142587358347328) (lf 14966972619) (lf 14966972619)) (node (lf 16175177905) (lf 7969849205141493235732) (lf 16175177905) (lf 16175177905))) (node (node (lf 7600842271574581133446) (lf 1106006) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1080958476085526572) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 1080980466318360660) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 7674638256163890004000) (lf 3187075) (lf 3187075))) (node (node (lf 100066162565254) (lf 136347495333912) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 9150666019036560490540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621381278) (lf 7969669054559328321544) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178801) (lf 909834889216999492) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 864776894657495068) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1117015860944044084) (lf 5033730115) (lf 5033730115)) (node (lf 16577781959) (lf 7674521151578461880332) (lf 16577781959) (lf 16577781959)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 7822284264148849655836) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 12214517814) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 936849886958714892) (lf 15906726091) (lf 15906726091))) (node (node (lf 221195) (lf 11543830572) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 1116998268757737512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 17046683724) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 119855827861590) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 8855301941074556616748) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224275482) (lf 1117021358502264918) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 7305703376888051138596) (lf 3260685) (lf 3260685))) (node (node (lf 120407194837147) (lf 16107044888) (lf 120407194837147) (lf 120407194837147)) (node (lf 532533) (lf 1035933474257109044) (lf 532533) (lf 532533)) (node (lf 123709622460577) (lf 7305658325498614562824) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162439) (lf 7969930299621600002122) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 139648446742556) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 9150539923744552026166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175161551) (lf 8559964871516177481748) (lf 16175161551) (lf 16175161551))) (node (node (lf 6346382602072256233604) (lf 126452897726516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 116554004594728) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 126458467762266) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783975) (lf 7231916392896497319958) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 10469212184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1080958476085723180) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 9372063008604333998182) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079))) (node (node (lf 2214830093) (lf 1080983764853276696) (lf 2214830093) (lf 2214830093)) (node (lf 12953575583) (lf 5771984948) (lf 12953575583) (lf 12953575583)) (node (lf 15638225093) (lf 8560181037701221892104) (lf 15638225093) (lf 15638225093)) (lf 3293521))) (node (node (node (lf 10000343173) (lf 116557561364504) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 8855473069064303984668) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 126456722931776) (lf 1695823) (lf 1695823)) (node (lf 1080992568866095278) (lf 7305658332095684329492) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1144046255204073512) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 139654083887216) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904768684216) (lf 828753601236353050) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 47830433718291) (lf 1035922479140667416) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802505339063) (lf 8486484153190006341676) (lf 135802505339063) (lf 135802505339063)) (node (lf 105784551419033653416149022) (lf 7305577260705321746440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309861) (lf 8560289140584953397286) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489035404) (lf 1053928081825529884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362477601) (lf 126450683002932) (lf 4362477601) (lf 4362477601)) (node (lf 13208400238713586335782) (lf 7231790286609372577804) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3440987))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 105557411659816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1827023) (lf 1116998268757917760) (lf 1827023) (lf 1827023)) (node (lf 132507057856721) (lf 7453376399873705295892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473613) (lf 14630871130) (lf 3288473613) (lf 3288473613)) (node (lf 1564847) (lf 100067101294636) (lf 1564847) (lf 1564847)) (node (lf 66526426865689) (lf 9150566961834990714964) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 954863182198259736) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184567) (lf 12214255668) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018337) (lf 6493974564656153624584) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326257) (lf 972886383511928902) (lf 3326257) (lf 3326257))) (node (node (lf 10671579287) (lf 85767678754844) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1144042956669141044) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 6493974566855176880140) (lf 1908841) (lf 1908841)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 8633941003393546321948) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504384708614) (lf 128655075131446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772442795) (lf 8560181039900245147660) (lf 15772442795) (lf 15772442795))) (node (node (lf 1269899) (lf 105562176487476) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 14630469672) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151123) (lf 126458065109076) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 6493992586751244533782) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 136348502523990) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 116559775957036) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610379350171) (lf 9150593986731289870426) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 855785095276511268) (lf 3211535) (lf 3211535))) (node (node (lf 14698143899) (lf 126450682920984) (lf 14698143899) (lf 14698143899)) (node (lf 434205) (lf 1144019866924613684) (lf 434205) (lf 434205)) (node (lf 1013431976446263456) (lf 7305703361494888349704) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293511) (lf 8560289168072744091736) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 9060024331) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 8634031075386093895708) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 9150566945342316298294) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175128751) (lf 6493974571253223391252) (lf 16175128751) (lf 16175128751))) (node (node (lf 774704907278172292) (lf 136348770959412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577771) (lf 1117009263874179112) (lf 130304007577771) (lf 130304007577771)) (node (lf 117112149942421) (lf 139652607492186) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 972878684648833046) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 3489988632) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 8043735273822407524396) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 6124949611188743929864) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682651) (lf 1144037459110920216) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117039) (lf 131948912148532) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906709701) (lf 8191327221019652587528) (lf 15906709701) (lf 15906709701)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 136348502523928) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 94561490010152) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214727) (lf 954868679756578880) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 6494019607249497178132) (lf 1974385) (lf 1974385))) (node (node (lf 1433739) (lf 105562176667712) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 11543150636) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 119852807929932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210015244697694) (lf 828753601639006240) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 84022336846697872777953286) (lf 100059182432280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 8486511174787770613804) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862863) (lf 8559955857719852957704) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 936849889374634032) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 7084324429206577840156) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 139646433148980) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643239) (lf 7969660049559096819724) (lf 128108608643239) (lf 128108608643239)) (lf 3211615))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 5771788328) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292496) (lf 9371927879724791709760) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1085497268139327664) (lf 7674755343157132083220) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957257) (lf 16107266160) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688745) (lf 8264961094718503436332) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900407449987498008) (lf 8634112170965712289876) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3514795) (lf 8560199065293870940192) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 12885426200) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644513974) (lf 981884780365135924) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457315872) (lf 7969714090555602108424) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424567) (lf 972888582535184458) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 1053928081825628188) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 105565330604086) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 6125057699778824273932) (lf 66528037642281) (lf 66528037642281)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 8560036924712169029644) (lf 16712081641) (lf 16712081641))) (node (node (lf 79174032212100) (lf 116557292929064) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241161) (lf 136347495333928) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353681) (lf 9372062987713613070400) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 8560262109091584475156) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 136348770959436) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 864785691555921964) (lf 62126769446953) (lf 62126769446953)) (node (lf 16644776148) (lf 9372026969911710318676) (lf 16644776148) (lf 16644776148)) (node (lf 3227913) (lf 828753601907441700) (lf 3227913) (lf 3227913))) (node (node (lf 10330573011789929414664) (lf 622616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819194011) (lf 1144014369366392884) (lf 12819194011) (lf 12819194011)) (node (lf 123710025212065) (lf 828752500516749320) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277119) (lf 1044953873154637912) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079196) (lf 10469687324) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457193447558) (lf 1053942375476985910) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941739) (lf 5903633724897170210836) (lf 1941739) (lf 1941739))) (node (node (lf 80999653353768227677749252) (lf 116557292929076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15771984035) (lf 16643981352) (lf 15771984035) (lf 15771984035)) (node (lf 14698569875) (lf 15033172054) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 7231871356900223533078) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1144037459715145824) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 128654404042796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 9150639022727563657306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 8560181053094384680996) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 119852807929880) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 15033172020) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925347) (lf 972878683709308936) (lf 1925347) (lf 1925347)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 9328558104) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8486484144393913319452) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 8855491097756464660534) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772475567) (lf 8191075026037589147668) (lf 15772475567) (lf 15772475567))) (node (node (lf 385031) (lf 100064618446902) (lf 385031) (lf 385031)) (node (lf 130304007577741) (lf 1117012562409111592) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217476) (lf 128658296356966) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456473) (lf 8560199059796312801302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670533) (lf 94561490010136) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 981879282807259180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 8559919828922833928200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 999900283486847014) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682645) (lf 774704900767809564) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325151) (lf 1035944469373550644) (lf 17114325151) (lf 17114325151)) (node (lf 129757943185572) (lf 5903624713299868942348) (lf 129757943185572) (lf 129757943185572)) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 864776899422322716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 94563771711528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966989007) (lf 1116998268757835840) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792259289136) (lf 999900282278887444) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1008900880973856812) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 1117012562409111628) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310257855) (lf 828759099197227040) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 819742003734659206) (lf 126450682724376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 8855491092258906521644) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 828744803935240200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 8560262124484747264048) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 106115221553312) (lf 1117012562409111604) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608413863) (lf 6493929530858903093260) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 87046200935750735069642768) (lf 9371765730346996776988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295802051) (lf 9150449851752004452406) (lf 14295802051) (lf 14295802051)) (node (lf 199018786078762) (lf 855785093665898508) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 9664798854) (lf 136348502523944) (lf 9664798854) (lf 9664798854)) (node (lf 57727649128457) (lf 954868679756480552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1080987069898670224) (lf 15435874380) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 6493974572352735019030) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1035944471588290644) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 8265006130714777223212) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909905995) (lf 1117015860944044118) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765))) (node (node (lf 10404368998033204142090) (lf 15033171992) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12752076954) (lf 105558888153140) (lf 12752076954) (lf 12752076954)) (node (lf 123709890961617) (lf 8560027915313891016712) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195205) (lf 8191264204709729747014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 128653330300956) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 954863182332723254) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941677) (lf 7305586274501646270484) (lf 1941677) (lf 1941677))) (node (node (lf 95117487743109) (lf 119856096297012) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 123151745384488) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 16643981398) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 8191102048734865047574) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 774704900767711256) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 954857684640301100) (lf 1466419) (lf 1466419)) (node (lf 999920078253867162) (lf 9371981940512506298464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 8560289139485441769508) (lf 3162391) (lf 3162391))) (node (node (lf 1946378253) (lf 139646433148952) (lf 1946378253) (lf 1946378253)) (node (lf 11732696719070564040734) (lf 16643981364) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007363) (lf 7674728314962298044424) (lf 15504007363) (lf 15504007363)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 196619) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 12885606464) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114652847) (lf 6493992585651732906004) (lf 17114652847) (lf 17114652847))) (node (node (lf 81605370723245044590002182) (lf 981884783385329718) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 1144040757645852712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573102740) (lf 131957099724906) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905708339384) (lf 8560289131788860375062) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 116558232961156) (lf 94563771711512) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957911) (lf 1116987273641639980) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690001951) (lf 6124985639985762959368) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 7969930279830390702118) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489084564) (lf 10469310492) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 1144030862041055284) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3342681))) (node (node (node (lf 581639) (lf 954848891969896476) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 1116987273641295912) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695947) (lf 8634031095177303195712) (lf 1695947) (lf 1695947)) (node (lf 16175145169) (lf 7453367392674450538516) (lf 16175145169) (lf 16175145169))) (node (node (lf 1187857) (lf 704523) (lf 1187857) (lf 1187857)) (node (lf 1433771) (lf 1116987273641361452) (lf 1433771) (lf 1433771)) (node (lf 66526426882073) (lf 1117009263874195540) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 7969786161343779700768) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 139646432870424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 9372026947921477763116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144036915530023070) (lf 8191029983444245594120) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211569) (lf 936856486981271620) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 10469408796) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1144037459110920244) (lf 5033746499) (lf 5033746499)) (node (lf 16577781927) (lf 8559964867118130970636) (lf 16577781927) (lf 16577781927)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 864776896133988380) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687883331) (lf 119858981978166) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906726059) (lf 972878683977744396) (lf 15906726059) (lf 15906726059))) (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 622632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 14227783764) (lf 5839167571) (lf 5839167571)) (node (lf 135255098540210) (lf 8191075027137100775446) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 123154362794070) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 9150449846254446313516) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224209946) (lf 1144050653250650198) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 7453277329477995986980) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 16643981336) (lf 10537361555) (lf 10537361555)) (node (lf 532525) (lf 1053947873035026484) (lf 532525) (lf 532525)) (node (lf 1013431976714764496) (lf 7969741112153366380552) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211591) (lf 8191291228506517274698) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 1035913683047907356) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 9371900852629469298742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175161519) (lf 7453178241490100633620) (lf 16175161519) (lf 16175161519))) (node (node (lf 702640716170477700) (lf 128652189450292) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288702989) (lf 1008922871206674472) (lf 3288702989) (lf 3288702989)) (node (lf 119311307530437) (lf 128657491050586) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 7305703369191469744150) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 1035913683047514136) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1116987273641558060) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463))) (node (node (lf 1946329101) (lf 1144034160575987736) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 119852807847988) (lf 17114341567) (lf 17114341567)) (node (lf 15638225061) (lf 7674755336560062316552) (lf 15638225061) (lf 15638225061)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 9060401176) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 9150638988642703196188) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 128655746220096) (lf 5436465227) (lf 5436465227)) (node (lf 1144046262452601006) (lf 7453232284685629177876) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 1433745) (lf 1144014369970962486) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1144050653250650152) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470535) (lf 139654620758136) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 972878684917268506) (lf 1941725) (lf 1941725))) (node (node (lf 30238650343447) (lf 1080958476085461016) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 8855419034664868462636) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424664121374) (lf 7453151213295266594824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1116978477548240924) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 128649974693940) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238713586106406) (lf 7305577262904345001996) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3473755))) (node (node (node (lf 1630343) (lf 1144000076319801372) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 426024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 8634058116775067467840) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 7969885233938512265236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 819749695282135084) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 8855446078252865290324) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 1044936279357980704) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 100061329932312) (lf 18143619768329) (lf 18143619768329)) (node (lf 12886417590) (lf 100060658843700) (lf 12886417590) (lf 12886417590)) (node (lf 53332689952801) (lf 828750301493461000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 999907981276201030) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 981870486713958428) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1117024657037197364) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 7453205258689818394636) (lf 66528037642343) (lf 66528037642343)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 9150449837458353291292) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854511622) (lf 131953610063926) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772246187) (lf 8191264172823892541452) (lf 15772246187) (lf 15772246187))) (node (node (lf 1400971) (lf 105562444922932) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 15033172008) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 128657088397396) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7969732112650693017622) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 139647037456470) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 11543429164) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510733439179) (lf 8855473103149164445786) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 972878685588357156) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 136347495530520) (lf 14698111123) (lf 14698111123)) (node (lf 368669) (lf 622644) (lf 368669) (lf 368669)) (node (lf 1013430876934635680) (lf 7453277314084833198088) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3342663))) (node (node (node (lf 872488965) (lf 85770966892568) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 8634085132875273601078) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114734799) (lf 828750302298767380) (lf 17114734799) (lf 17114734799))) (node (node (lf 253969) (lf 139647037456436) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 1144030862041055272) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 126458870415456) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264484952) (lf 999900282413105174) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801187861) (lf 105557411561496) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 8265096202707324796972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 6493884492663606050824) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 1053968763756265496) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 136347495530548) (lf 12819292335) (lf 12819292335)) (node (lf 15906709669) (lf 8560262102494514708488) (lf 15906709669) (lf 15906709669)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 139647037456408) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 864785690750451752) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 105558888251456) (lf 6375989323) (lf 6375989323)) (node (lf 62129454063665) (lf 7969786154746709934100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695883) (lf 1116998269764829248) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 94563100688428) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 126450683002956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210015244697662) (lf 7674593220167616217120) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 84023517438318590189256710) (lf 105557411659800) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 8634085127377715462188) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862815) (lf 5903633718300100444168) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 972878686393663536) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 94568469331996) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 1008926169741606964) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577798375) (lf 8191020978444014092300) (lf 16577798375) (lf 16577798375)) (lf 3244383))) (node (node (node (lf 9739988966106397196292) (lf 100059182333963) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 119852807651368) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716465226540220432) (lf 9150593972437638709312) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974947) (lf 7969903248337021779988) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 8855256905078282829868) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930389) (lf 8855473099850629562452) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 8191327234213792120864) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233365) (lf 105558888153112) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 1008906378532012084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457250336) (lf 8191075019440519381000) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473719) (lf 1044946176573243466) (lf 3473719) (lf 3473719))) (node (node (lf 14966841503) (lf 1080949679992504348) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 864791189114060854) (lf 15235342531) (lf 15235342531)) (node (lf 1621361844068098088) (lf 6493992581253686394892) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 7822239228152575868956) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953868503918561476612) (lf 8486367065097252634678) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136355549880550) (lf 7969759128750899150860) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 79174032212100) (lf 9060401192) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786647049) (lf 139646432870440) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429430990) (lf 14227767372) (lf 131956429430990) (lf 131956429430990)) (node (lf 1666396739890462770) (lf 8560289130689348747284) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 116557292945492) (lf 11879456909) (lf 11879456909)) (node (lf 62125695639569) (lf 7822284272944942678060) (lf 62125695639569) (lf 62125695639569)) (node (lf 16644833497) (lf 1035947767908483158) (lf 16644833497) (lf 16644833497)) (node (lf 3260681) (lf 7305658340891777351716) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 14227767320) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 12885426228) (lf 12013887643) (lf 12013887643)) (node (lf 123710025179345) (lf 7305649318299359805448) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 1044957171689521246) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 119857237147676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457663250566) (lf 1080963973643862070) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726061) (lf 6124994653782087483412) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000833945388945089052676) (lf 116557561364532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 17046683688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981901281160872082) (lf 15435874390) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 7305658333195195957270) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1117021359777448042) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 131952938975276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 9150666044325327929434) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 8191291207615796346916) (lf 3195157) (lf 3195157))) (node (node (lf 2214830107) (lf 123151745466392) (lf 2214830107) (lf 2214830107)) (node (lf 11732417495893667069982) (lf 15435874356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859779) (lf 999900281473581064) (lf 1859779) (lf 1859779)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 100064618266648) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 9372026953419035902006) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114685647) (lf 8560009907512451268628) (lf 17114685647) (lf 17114685647))) (node (node (lf 385055) (lf 954863185621057590) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1144034160575987752) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217428) (lf 131956831289446) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775456441) (lf 7969930271034297679894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771907383428) (lf 864785690750451736) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512780695877238806) (lf 1008900880974135340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 5534689829625983565832) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 1044936279760633894) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682637) (lf 85765396955164) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551833775) (lf 1053958868151468084) (lf 140200551833775) (lf 140200551833775)) (node (lf 127558517031076) (lf 6051198665889813790732) (lf 127558517031076) (lf 127558517031076)) (lf 3178841))) (node (node (node (lf 73735) (lf 10470088732) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 1008900880973791272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712335) (lf 954868679890862144) (lf 1712335) (lf 1712335)) (node (lf 1657386792259289136) (lf 1044936278552674324) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1695903) (lf 14228217940) (lf 1695903) (lf 1695903)) (node (lf 1450159) (lf 1035922479140732972) (lf 1450159) (lf 1450159)) (node (lf 48934106603545) (lf 1117021358502264908) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114587327) (lf 7231916398394055458848) (lf 17114587327) (lf 17114587327))) (node (node (lf 86871553228934) (lf 128649974415384) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 9150638997438796218412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621479582) (lf 7305586267904576503816) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244331) (lf 972881985465417790) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 9371720694350722990108) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1144034160575987764) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 7231799293808627335180) (lf 15504007367) (lf 15504007367)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 87046201075363972919820304) (lf 105563585773596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295801989) (lf 12214435894) (lf 14295801989) (lf 14295801989)) (node (lf 199018785882154) (lf 882806691430170636) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 9664798852) (lf 94567328546860) (lf 9664798852) (lf 9664798852)) (node (lf 10920940892388331929636) (lf 981890277923356712) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1080987069898670224) (lf 16107044940) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859795) (lf 828750302432985110) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491159056) (lf 8486367059599694495788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232909840411) (lf 1053968763756265558) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7969759141945038684196) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033136959498) (lf 15435874328) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11946770586) (lf 981890277923356724) (lf 11946770586) (lf 11946770586)) (node (lf 123709890961569) (lf 6494001586253917896712) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227973) (lf 8560199086184591867974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 131951865233436) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 8634031089679745056822) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175161575) (lf 7969669061156398088212) (lf 16175161575) (lf 16175161575))) (node (node (lf 95118293082253) (lf 123154362794036) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 131948912148520) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 17046683734) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 8560036930209727168534) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 85765396856856) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 981879282807177260) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253801626) (lf 9150666047623862812768) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 828755801064947750) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 1008926169741606936) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 17046683700) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 7453376393276635529224) (lf 15504007331) (lf 15504007331)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 1138712) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 9371954881531346681884) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920104516) (lf 119859653066816) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1144046262452797646) (lf 6494001592850987663380) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 1187979) (lf 1035927978913873974) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 1080992560946429992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 136355146301546) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708208312) (lf 7453205266386399789082) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 954848892909928580) (lf 981879282806915096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 1144008871808516140) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 6493920521460625080328) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 8191291208715307974694) (lf 3326241) (lf 3326241))) (node (node (lf 990879889489084556) (lf 954848888546983964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592289) (lf 119852807929908) (lf 4362592289) (lf 4362592289)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 1122439) (lf 954848892238331932) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 1144008871808172072) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 981890277923536960) (lf 14966972615) (lf 14966972615)) (node (lf 16175145137) (lf 7674728321559367811092) (lf 16175145137) (lf 16175145137))) (node (node (lf 1140957193) (lf 1138774) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1144008871808237612) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1144030862041071700) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 8560081971703559094304) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 864791188308672536) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 9372062976718496792620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 8559964864919107715080) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 972885284000301124) (lf 3244337) (lf 3244337))) (node (node (lf 12819112095) (lf 85767007666204) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 1080990361923141684) (lf 6644359235) (lf 6644359235)) (node (lf 15503777959) (lf 7453178237092054122508) (lf 15503777959) (lf 15503777959)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 8265006121918684200988) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027664488512300269574) (lf 123157516910646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307900137643) (lf 999900281742016524) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 614411) (lf 1008900883859898412) (lf 614411) (lf 614411)) (node (lf 10994736874783047434250) (lf 14227767336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107603027) (lf 119860995244116) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 8560009908611962896406) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 126452897726550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 9371810775139363586092) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558295504352788506) (lf 8486511200076538052698) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 7969786163542802956324) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 17046683672) (lf 120407060603027) (lf 120407060603027)) (node (lf 532509) (lf 1080969471201902644) (lf 532509) (lf 532509)) (node (lf 1013431976714764448) (lf 8560036922513145774088) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227975) (lf 8560289160376162697290) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 1116978477548535836) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385788735498) (lf 1116992771199778870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114734823) (lf 7969687075554907602964) (lf 17114734823) (lf 17114734823))) (node (node (lf 774698310208405636) (lf 131950724382772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 1053958868151468072) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 131956025983066) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 7674638250666331865110) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 1116978477548142616) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 1144008871808434220) (lf 1466531) (lf 1466531)) (node (lf 14832853205) (lf 5903588682303826657288) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 8560081975002093977638) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397525) (lf 1035951066443415576) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 123151745384500) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906660549) (lf 8191264170624869285896) (lf 15906660549) (lf 15906660549)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 119855827861528) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 9371999917527620468764) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 131954281152576) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262184165550) (lf 7969741118750436147220) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 1695889) (lf 12886007872) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 819749693805723692) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 1035944469373550668) (lf 47834326425623) (lf 47834326425623)) (node (lf 1933532) (lf 999900282681540634) (lf 1933532) (lf 1933532))) (node (node (lf 47830836387863) (lf 1116987273641295896) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 9150566939844758159404) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658223678075989245982) (lf 7969660047360073564168) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 936849888971980842) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 774704901304713244) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 131948912230452) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638257891) (lf 7453151215494289850380) (lf 15638257891) (lf 15638257891)) (lf 3490139))) (node (node (node (lf 1122313) (lf 9060122664) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 5100699688) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 8855419045659984740416) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 8191246162823429537812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (node (lf 26941189365801) (lf 819749695953223724) (lf 26941189365801) (lf 26941189365801)) (node (lf 12691792317210438565912) (lf 9150593983432754987092) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3449251) (lf 7969885240535582031904) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 1116992771199516696) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261814) (lf 954863182198259764) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 7305631303900850290696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 1044943977549987910) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 1008892084880834588) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1144046255204073524) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243881) (lf 7969714092754625363980) (lf 62129454243881) (lf 62129454243881)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 9371810766343270563868) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 136351656640566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 8560199054298754662412) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 1105972) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 15435874344) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 131955623329876) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8560027923010472411158) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 1035947770123173978) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 119858310889516) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510733439131) (lf 9150621008329054142554) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260687) (lf 999900283352629284) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 1035944469373550616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 14227767348) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7969786148149640167432) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 85771235328024) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 9371900838335818137628) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576127045770) (lf 8855446061760190873654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114734767) (lf 7305631310497920057364) (lf 17114734767) (lf 17114734767))) (node (node (lf 385041) (lf 864791193073483830) (lf 385041) (lf 385041)) (node (lf 130303739125901) (lf 123151745466408) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237781) (lf 131956428636256) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161192) (lf 7453367393773962166294) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 83417800140907063963435012) (lf 327704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 7231754255613330292744) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 1080990361923141656) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292319) (lf 139646433067060) (lf 12819292319) (lf 12819292319)) (node (lf 15637979301) (lf 8560289124092278980616) (lf 15637979301) (lf 15637979301)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 85770967089180) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 11543085096) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 981890277923455040) (lf 6375989319) (lf 6375989319)) (node (lf 202317723664464) (lf 8560081965106489327636) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 954857684640104492) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 1035947767908483148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563509310) (lf 7969741125347505913888) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517546408279848181766) (lf 426008) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 100617327796375) (lf 8855446056262632734764) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612367) (lf 6051207670890045292552) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 999900284157935664) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272048) (lf 1035947767908483124) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638257863) (lf 8559955859918876213260) (lf 15638257863) (lf 15638257863)) (lf 3277151))) (node (node (node (lf 9740061023700435124228) (lf 1105960) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 123151745187880) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078771728) (lf 9371954901322555981888) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974931) (lf 8560199058696801173524) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 16644137080) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 9150404810258172526636) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 9371981933915436531796) (lf 136354476007636) (lf 136354476007636)) (node (lf 3383707) (lf 8560262115688654241824) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 1053947873035026456) (lf 48929945329673) (lf 48929945329673)) (node (lf 16644571321) (lf 1053942375476805684) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401054597152) (lf 8560009900915381501960) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522871) (lf 972891881070067792) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 1116978477548339228) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 16175145191) (lf 7969732107153134878732) (lf 16175145191) (lf 16175145191)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p39719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8641487a0a22b027417080ea8883027c220471980ce033438c88270e0201fc003904ea2270c74075507f8222088a3cbc0cd20fe057238ec0cd0e321c7441388170e021e5c03e8009082d111604f8444a22301cc17180eaa20f07840499106a21f15bc23f510d87a2283a885c4650ad944261a08012a20f047c1a0909ea20b035c1945103807a02a2378c0f908b61bc2880c45500ce0fb420c50ff80ce106287ec0f908be173c37850fb819a1c74382807e8e471c8c06650f98982140287bc06702ea05727e6c5751f9943d638287ae8de30a3403386f0a1e71c64066504fa09e098a878c6c906f1204641588110d0d43be33c8328a1db017c0a350eb80ce09f4020807aa1d31c143b750e782ea03dc14082d700254396033804300f9417e1e8830e8ebb15d423f401380ce422c3f0875d04c2004c003905ea117019c3848735211541f683e82668f0b20043c250e38cf20c92832c0cd20ca0842834c019019a41a437647698fc21da2870c2e70cb1437e074848ea1bb01c40fd81668f1f205c3c750db8cde3f423cec7890f391bd637a80cca1b3016c15e90d78476095a38dc71b019941ae066906b03113f36066847f1f9a1c6286ad0a3041541ce11c9072a153017c85450d38d760dea868c07103f20592867c06701de029403e90cd8e0a1c42865c11f02b5432624c85450a2520260398808a18f125c2564293812a0a4a862c7310e95430e18d8256a1831ed43c48716a17f1da43f087148167026408382c1016542f617182708f7b125c279903a8df71bec3de480985c6202285dc4910af542e634c86bea16f20c43e8c82b0fa142d62bd84910d81207640f881c8e431c8406650b38f8a1fb441b47b990561ee2858c21d07c540de351854b0dbd20b6417882d206d1c9e39388290e0542be00e8ff8a15b119c07550ab88e615a2854c23904ad414603881f920a11d9606690690ec91d8e4138762a14f01547fc50a580de043c0464759902e1d62851c74b0e0b205c382509980d60a0484c408b80de014c04550a182ea082a84fc069019a41fc0b0509d8226164c114509b80a63f6a84cc03f00f51c3e414870ea093412418540b380b602ca84bc8290ec941f683e8758a12308741f2507980d642423aac1d7034a033405386f58e32209c38646f38f3a033437a87228dd71d543ae86eb0de61c043cd9078a12b1c7406646f1819a1c6438e86eb0de21c043cb9079a0f201fa849c8170f2d42461198262a11f0fb426c841ea11b047c83d508b80f600140ad508980aa3f4a843c70f10521db2042c0530109421604f908388c203aa840d07f019941ee83d80cc8e63205c398507f8e6241f640b871ca0f71c7c2ec815a8ee31bcc3b8507980121062396c8270e5941de034804101ee05d483ac07b208f03348238700a0e70bbc039834f04e11d064008740a0e301447e9505ba0b61d52837c1df02b541b641387548e7b20a439e4793904e1e4a835c73d20d320a438d50678e8e0832832d0470e8d418e0698320a0c304840b247338e6620043ad505f82b601ec82ec72d20b7209c38050598e92415e4148726a0ab1bcc3ae505390621fe641587f8a0a30d440b2504f8eba03343798720a09b08cc130504b86124126066876b208f209c38c504580e60bbc404c23904e11be637c8808a0871a6436e8fab9f561af2820c023006e095a81fc0571f793ebe08180888eff1a647d746fd8dfa1dfa81ec243048a1a5281dc4af0f7a1b0437dc6fb10451bfe37f882ca07308142bd50378d321b7a3bac82b0ee91bfe37f88190d8140d60898226a0671ac41b986cea0631a64360502f847e00e23bbc82f0eed40b624c8512a057125c257502982b20d12409c8130d0d1eee40f87ba8f9f1f3c4178818a04f180c3655025843a167237bc6f70ef60d12811c7b70f7f20bc3df502187160e3419b82a6a03f0c7c18b80eaa03b19a436b501b84920bb415350198d5613ac80bc15909b9405617482a6a0271a24808c4fd0d95403e36d865f105a20bc401500d8d7a402e2bc8491903a207c3f44487890e035c24850098b86401e36a84c4a00b1a941d08342a00712542565001803e00d42084fff847a08ec1c74ffd87160e3c04e823b05d60a9a7fdc3b507153fe6037808a9fef04940a34fc987f23f227fac121028d3fce3aa88270ed53fc60fd85648f03209c3c04fef81ae039c111442180ea1082043c10b010d178e3cc85d990021cca211c4230bb2178c34a4fed81ba038c01c423f847a08fc34a4feb80ea11a42104fe98d5a158a7f3c67b05ce3f9623980ea9fc7049c2534fe188ca3f7a73bce831c62134c73b4fdf83e21592368c6af0da13f760f682229fb7042c7e947d9904e1f62115c1210291089611580d304493f6635686ce9faf162c232848e9fab01bc08680889fa701bc0444fd182220f6c1944fcf8f263f3641387aa9f970b9c32b4fc9813e11a421e4fc78b221b5a7e2c5830dad3f0e0f882230b0a1b5a7ddc09f07e63eea7e0c4630acf01d41f884228ac7159c07385629f7f01bc23184229f7b01bc08780869f77118421e4fb988c610827dbc4310c1d3ed621885169f6717bc7cf4fb18d3217c42f98faf8d7e3eb636e8fab90323ea6417882c9f4f1a7427686c09f4b04c40cf4fa38d3e1b027d0c49f094200e27cfc24105d209e27cec54509321442147c25d051d) (ReplayFast.packedGroup 6 0x43be17283d521dd486e29a819f2433007c05a521780a202d290ac2e70ce2484e2338652a42314947d251ab814a46ac106520f821a023a906c1e50682056a905c3f1233142fe16d8233217d482607a8049089a02a28d0c6252341432e19280e909153e560b490cb1f713e362c686d69f173e3422c845f1f153e367ca84571f19481e01a8125024e10a42f3c5e70bd61a52902c0590169480e04c81d0a40314fc36b51ff9f5e072a865c34d06b20ff61fe83fb0d2941ae04a82dd20d51d9604a82dd0ec9416e82d82628e670d04865873304c147f60e380b4a3f70fdc20851f9858a02da8fbc5450419477e08391dea3eb08bc87591f3a0b609828f8c399027d47be127813ea1df045487751ed834a082a8f5c4590fd947a61f88fb8a3cf01c40fc80eaa3cb162c11451e3807a113403e91e1a19a029a8efc2c100b602da8eec1fb02d9476e00f8fd2a0cf1cb483351d98b4a170a8ebc2e706414756173866f064944d60389134a3a719dc36b51d185861b5a8e7c0e9091147360f08188a3970f2c8e4c331071d471e39e874904154716194862b059d470e1d980eaa3830b940fe912ca37f07f47f251bd8cae19542d58620a37715dc23d51b987d2105a8dbc63301d546d631382cea367018c208515583f201c48aa51b182ce46be01a8420a35b083405391ab8e1e1d228d4c263234f005c20c519788e6465a8d2c36306ba1a527f2c2f31fc9468e2378426a3431694310519f8e521c428ced0f508f5466e851820ca33311bc21051978dce45ea8cac73b0315464e22680a6a32315dc106518f8e6609a28c5d189231546362318488a317041424551898ce61b5a8c3c5bd0dad46161f88410a3071fb439187010f3a01fc8c0c009082d45fe26c8160a2fb1fb4833517b85e6195a8bcc4ab028145de0d0814ea2eb08cc3b18296a2e71b9c2b65171858e1b5a8b7c70500fd45b61f48418a2d70f5c1ba516988e203aa8b3c7ab08f54596373916385e60f2a8b0c72d20dd457e08f81d70e1a1cec0c4514f821202da85fc0a5217e0a52897c1130445441e0e386d687ef0fdc1fa8694a207016c16380b6a1ff078c3f650fd80f6417483750f780a63f4a879c7eb0af1439e0a6853f039d433e0898488a11f05d4837507d8d92181a1b7c0590386453a1b3c3670d1a0dba37ac0910de9413e035904ea0ef01ac83e475581e21d52211c07508451bc604b86f0a0bf0b5c87e46f388b61bca375c06d0dd520be0ec9076905703ec23d475d88b21d72414c2d920bd209e16f9106903f117484748178122433a044c0750111205603a912e9027076487b480f83b2439a405c45721fd200604891028ffb017c12b407f80ce01fa03dc06700f50206033808080fb019c03e408380ce020a0c4c093031109860358260815302440544295812a0a520c5c0930315063e049818e883701b420d441980da1062052c091014910d604b8434882f01b420b441f80da107a20ec06d08390636049818c84cb01ac132426980d609a2131c06b04c5099e035826682c301a40b0415d80d205720afc06902bd056e034815a8867025c21940a78122029a055c09101550a5e04a8296886f025c21b408580e202123fbc81f10251fce40f87f28f87207c3e1477b903e1dea3b0c81f0ec11e9e41587a68033205c00c47c9902e1f22394c8170e511fb641390f28f3f209c3cf47eb8fda1faa3ebc7ed0fad1f163f687c48feb202c3fe47ef90161fd23d4c80b0f511bbe41786ee8fc720bc3f747898f121fda3f0c7890fc51f363c487cc8f6b1e243da47918f121e423a9c7e10ea51f7e40087de8f9720043e5474d90021d32376c8290dd91e36414878c8ea320a43a84687902a1a1a377c80f0d0d006637780188ddb1bb400c515d83c20b741d3504d80d64132837c11f00d241ba86ac1d721a942f603990bca037027480d5015813a40528adc05f1fed3ee603a8fb89faf044c7eb443d813e10f205dc099017502de04c80b69f6701cc7d9427180e609c221fc09f087d110e04f844284f301cc13c427580e609d2139c07304e509de0398276854f0274153416b80e205aa0b6c07102d902e604c80b882d301c40b4416780e2059a7d2c09b1f49067e04d819e884b01d4212442780ea109a813c6af204d45661fc8feaa2af015c7ed4f9f80e63e7a8aac2f32159454e3a5820aa133075c1e99098a2a30604106506180e2418286ac093023a068c0c4509981f205ec0d190d52131453e08280b5813202d20b2c07103da0592720ce41034a068c6eb4e419bea06a4720514d85b203f41e88308a1970784035834121953f862c58fe0a297164c247514980b2051a8a3c1f10b12088a8a2c589044910a603a8428a287189c1665141a1161e1e3f087868f4b1e243d2513f8e1a1cee413873aa27b024407982b3008e029289dc09b03ee44b289cc1b1041944de03981ed06aa059289ac1ed01d51d963b28296a2670bb432c471f80aa3ef2066c71f01993ebe028806f1f5d44c602a8fda9fab01547ea408d81a6037c046512f822a118c075512d822a44ae23280ea8deb1bd40545129821a449e037808c810f01c40b3801f010d023e02b808ea24b0f44105512388622a6a890c095213d447e3c987008de7019c04b86f32201447639e8794a23720443f850c5a18a084283ed07d0199413616d904ca233045488a51178f2a)) (q (ReplayFast.packedGroup 6 0x4efe29c819903991f963f29018a77b235c425820911e94eee6b882831ae53b66142828d1db13b867708d7d050a3c02452c3b507c521464528850a77314e436b4e5f9cbe353c1428e4ea76f0e4c42153b580e601c41e093b386620dc2861c01b0052430c1ba487b9082221c0ac887aa763038c06884889e230a0413e8f10a75f21fc9d6c8c104ba23da9d5c8d70726227a9d4c07500e64e9e2d185f08fcb1efc3f2534f81c603449a75023892a4e948119018a74b04ec95553a38e0e1e6420b800900f948a60ed9228a7430b5c82746eb8dd6098a9cfc33107154e760f98166a71303d40f181a90a1e464c89f9388a73714e40e9516f88f645bc3d7539980ae3fe29cbc023005600c401b8fa109914e563c787a2a7273fb421453918bca4c5a777ceef05023b8a9c7c0e701ae08a29c6c0d701aa1b9c32c538b87e610f29c4c11d0352062a9c3d03d04e14e16287818ea70701a40f38720a703100434a537f8a4e3f229bec2db04d14dee0f28160a6f3103c02f85c8a6ef1a549bac46d0c32100421f4215842a4daa9b9c7f50fa94dc60b3837090a320f4428813d10852296452885f027621b2452c139026e22929b7c07304e600bc075536d8d361af29b5c53d0b314da635a83b90dd14d9e0f792d2a0a7151c9b386810cfe182c82986daa6cf151c95d9360a6cb1a6435e53638daa073c0e68059016d4a3e2e285c300c64a3a9b0c5470a214d7e2d0860aa6bb017405d535b85ea19829acc1350679416e82d807ea6af1edc9aac7bf09b93b0623c84311ef137ae04f809b0a7214ba6f3cec11bd6111c6f34ec18892112c76053538d5e1b329a8c1591d794d3e336848ea69b00bc13846778cee0c929a5c14d03a14d2631486d6a68f18843118656a68314d49a053458132027431682cca663026404e831b26614cf604c809b26794d0e29a8222a683027c04d85590a5d4cfe2fd86bea67b14f410e81ce914f10c4288486f89e240aa429c09f013614dc99c483f907e21bc422813d10a521be09c8137114d20fe41f8861027621ba814c6ab20514cee24a84e7095d439e04c802d003a026c87381caa673127429853378daa073a99ac01d005e095a999c8370fd615f22ebc5d70d294cc631582cca46b116c91a4825904a1afa997c69f265d1bde37b8832a65f0d1436088258dfa2092996c5470a254cae01e807d219a2002994c0db019e0c926fbc1a91bed4c9e7318ed503523852992c2e9048209ca991d0e5264341740ad531f85c64c5a98ec05d016d092612382490d294c6e34a8249071d4c6604a82d50e414c5e11c8272a62b15ac069848ca62716242b55311822a1232987c11107b60c82986c11f0f2d4c2e04b845d0fd94c261468f46a60f0b7c0f49094a60b1a8436e530382224c060f780eaa5ff044497ec1f101d54bee2388426a5f338640228e66905b20b440c52f7892e144a97ad2d301d6026c1c752f38892111c6e952f18cc24bbe37c8820a3df47bc20b52ed9bb605e46e050b7a16e144a975c3750d9d4ba608981051bb148c622b923108394b9e1558292a5cb00f422480a6a5c7143c21952e180be053296fc7410e26029a96ec1df023e062296dc2e506414b6687a847ca5af433405252d58b1612228bcc04d22f14b4e04e82eb01d54b467dd8dd6a59f0bbc138472789561c9c03e52cd8236047c6e147278e4e05023cbc0690f2d4b2e0318038a59316b4963c6b70d294b1606b80d50dce1952961c2d504620aac14a508788920acc054908706154b060f9812902d94a662349298a1030764840815ea57f19fc35e52bd8c1a0e7c1488388a5771f5c41b87d50fea182c33e86daa5730e0c8e5432b858a041c05b43238656035419152b787c2071436b52b5875e4ace1988388a38347041f252b1a556152c3db8fa90db54abe23c900ea38347042ce52ad84ba3ce2955c49509c612ba953c495254d4aa63f58836a54f138c81b84af0f7620ca952c53b0dad4a8e29d84c48297054400f814aa5430bac1e5529f893a131294ec4fd250d4a6e31186d6a5330fe421452978c5a1b5a94ac6290cf54a4e31386d6a5230174947c3f308214a3636586890b8949663029258a51718142e152898a8e15ea943c537093a131a942c49d09954a0e0cc81d0a5030cbc1d08344a4ff1eec256527d8d1e17142e1806307ea104293dc2a1071d40ee272903aa4f308741f052778fce15e293ac5470a2949ce41186c0a4e31e343d6526f90361b02936c53924d7066429652698b52169c01c5267893a14aa932c097012a183a889c3152225498e2428598843718fc07542158436085407552618c4a1b5a92fc65324bb184c36b525b86360f8a92cc5a50b89495e15083888f531ea43ea525584760a9a929c3b50dd20e2417684730ca5494640e87faa49f07fc1f1524d8dca0e2a925d0c924931f4c923c81d0d814916232848501d5490e24b8516a48301ac3cd909320aa42540078262a47f026408280eaa47b007c12b523b87e2108288dd11b0ba548e602e80b4a46f1c3c3ca523587da48ce20c9231a23e01fa917c1f1022644aa916c06909b2207c2f18160a45706bc052522985b20f441d35227808603e4146807ea44b0b641e892238e421e1c1d3522181e6112c02486f4a43f14f40e9521d808610648f7d11f00f9012e02591ee9beb48746bc80ef1be9487607b80f11a81) (q (ReplayFast.packedGroup 6 0x20a607e8828903f01b440f4817807a205aa56c5392959527e29b949ea927090ca49546588aa5192a2fc2e328bd51760fb945ca97307dca24542b808a50aa86dc2e721b552de0f68166a73b04a49ce516583fa459292cc62924b147e608491f8a3fb04148fe4089821a0222400c0ef1001514e2ed9452a42307dc908501b8c36406aa5ac617057e52ce78a94b1016d49ae220843f07fe49aaa58c021004652be15380e9087d52b60cc852ea9570664a54c52d0d260e3a78ac0d501ae0a9c01b843e9b3b11cc17680ea9b1336746c482811e29367613d827d1b39529e23c8578a94b0e141f154a38d1a0e2237dd4990df63e9aa50c21d26d5527e0cc9468a93b08e4138549b86620da2a4cc13b2675525e27e86cea92b0b8c13b471d8e3a000c00891eea9270d2c13a5491847209d2a47c43d234148ce92886c084cb48cc132548d8d2217c2a45c5a50c4a1712a44c1d9290f05d49fd54858cce4bbc361548381f21baaa40d05d00f951fe1ed945aa8fb0fa420d547b821202e28a6c2ab229951e623682ed0c3a194a375d2330dd551de23981fd0dce15a29bec23326f93b4602f814e9bef0e6c1ce8aec9be337c46fb8ed0a8eb4f2c6d24d338a76131a353c6a70d3a1a8c6995473a8e617d42fd8a9ea8e72a942fb8cc8a8e30434194546f871e0adc7fe52d7807a4b5a7f2c06f02063f92a36c57708fd51ae11782df04c1485e08192168457014c1155469893a14b2a33c5af00713eae34c8fab0db551961f584470865518e2ef8424a85b187421f50158482405296bc0ef25ae01ea783cf07050250b2a30c10b224d517e2f08276809f013c204545d88d6149c2b4534383764d0c0cf545b8222088411483210652516629e940c8ca307e41e5464f8c9e03a4328545785420b2aa2ac6dd10661dec3f983430d06174aa29c6890d1e40f4a28c2e304e549c6226804901ea115c1f4927123721e54849878d0f5e101c278847aa4e3113402480f509ce13ac203927108f533de27384eb09da33daa27c3e908ae113402492090dea1c440ab9093082d24568938ff901ae008c210490b922a242c2748906922b13bc2728914a86306bca18544d8b021b5aa1ed43d10451bfe37f86daa35b01148d653a1845e4e829e3c0e300564f1aa25c50b0ac95126293819ea88f076407e8796a88b095c2e4531985261da498c544381c2034419254198d86125ca0c5441894e1a526f8c1af034637c2a1fc8f710b52236140888ca87b1fac2bf543b86822322a1cc1e7286f13640ae54359f7650ce9438410a8630acc052542f8c5218b419352738dae19d419247c58d3a136c3e29272a85b09f4789542b835e03c405354298c52181a9c4c04d271146b60d791aca33f0114078919ea84f1a3c26554258682203aa11c175233601eaa10c2b301514ec62c993b0a83f168c2e1541d837202d2a0dc69d0d81506637d84aca82f0e6c43854158cf2122aa09c233209d41e616d9078a823038c0688629091547d613e91f4a81f20b485c540d8c561b5a9d0c27b2741502e35686ca9b6b038406883289a8736d42258d42a81306649cf53b58d6a4ed2a03c3af216119ce07180d10ce6122aa02d19b21d5500e2c38488846f149c9c54235846e08d437754018f32424c2ec9095001a05729ffc5a30b8936866d08d96a7fb181c2d185c88eab024c3aa53fb85be44229fcc1d91b81467e0d7919ea7ef1cb40ad53f58d321b6a9f9c3d704514fc6071802b27a94fbe1f68432a61b077c98653ed8a6e1b5a9f5c16f0af54fa63f5857aa7bb037c06882292185467e053919f02814f56311843ea7a74edc42453cd86620db247bc8f7275548ce00b800724654ef635686cc91ef23dc42553ad8c52170a91bc04300fa3ab6204878d0e0536c618d83e491ef36c4039807111ee1b2475683af06cd430e038806f27993ab66d888f70d92230447581591d5a01cc0388ea2910b4f4c4424eada75a21fa74cd237014d23de47b8dbb8d620dcc36648f79b622304280807100de4ef407180e101be0344039887f11ee3a8c7568eaf1ac21594146828b0a6e3a8474c90c3252e0c9247bc87f04ba23dc35793a89b6301c49ee8dbb20664f54365884b118236c447581591d914f5643f8dbb20664f740398071109623049d68eab277b05644754edf827612ca6ddcdbb27ba0dd49ea4dbb9b764f74358887f0d96212c06f80d10452038476f82810c0a4ef41948eec9b774f7406f80d100de36ec6d886cb27d208a49de8d7aa7d301c40378d6b206621ec819807300de4eb46ca53e7a1d61c0412f87ec9d1701cc038817903023a2a90ec4d31d313cce1f4921c9e0f3c1c1438f32a75b18049d653e584f609f46cf53e3850205fc72653e19ac605cc6a74edf80e601c40378d951d5605d476f53df80e601c403793df1ac205fc71353df80e601bc0bc81731a994f7642588eb09d623d29e9c90d04ba231a6d8c0e301be4f4a6b6c07500e201bc6dd8d6d09a636c29edc8db27b30e4c45453d7922e232412e8886a7ab038c06f8f830d9e4f4e356856aa7a336940bb8d64a79b4f2c9e68d5100e201bc9e7c16f1ac94f3603893cb00de35d29e5d3cb02ea05ec71553cb9c7a05c474753c9804e006c0a653c78c4a10fa6bec07100de35b46be816f1ab14f16470839311794f0e35886cca1e743cc41b4da184f636829e0c39f2765) (ReplayFast.packedGroup 6 0x555657783951735554e2798962aaa3008c7e9554d96022d3c0ac8958aa9704e44b6554388da1102a96c19f2a5a0e32a9ecdd52a7713646ee49f195be0e744f8451d8c521472935c6d508da49aaa82c395173153d61da94a2a9b70e744f454cb872a2e22a64c54b0db553061ce89f8a963405495a54af8fc62062870d0e10cf552ae28086caa88b14a434a543d827624ca9c0c39517294d2e1ca8adaa5174054a4d523385da0e224edc39913b5275e4eb839513d527961cc89e4978f14e4a554a5987fe4e0228ec51d2a9e286601b8023143129461cb8a509497292ca5894b314b1277e1cc89de96230e4c1cc8b0694b306649a54a5787322c42528c39d15b1292e0198035295d286620083f32889282620885c893a7016c05a451d813e4ee428e8bc713a61b5c290838d071e1a441988a09143218f421f802b222603ac166810929e928665e38a5707952826073843f07e64a2a4e9c9d327722824aa189fa9413274c9dc851d14ae27ea4e9d3b913a6550c5048864942f0bd41654a09a772274caa295432a7218dc5048a4b143a27ac50b8a19140613bc2d0869b065e1b0440d8811092a2852525d3b914120e4c4f64a0993a6550c52549d394a24ee428e8a5713a6551450449d3aa8a0e5c52893b90a3a295c4e94a518a3a4ee452b8a4b14a2287c50e869909de1b0440c8a5914292f1e06a80e9062a10fc1668023016929667d4854b27e9295e18d846d05960b3402d80b501aa0424a64867a94a329441c989fe94a313bc1c98a010d321b0440c8fa914ae27a41d08a5094af0cc41c4839f14a340dc4f94a4b872e28ee1cd8b869413285c1c989f693a70e6c5c8451da772551428e953b2a8627ec43295030c6e54e4148842b141248cc4f489f713a627e2504c39b2a7218dc148842b072e54345c88b7113a7168427794c08a3b551414e93b91412274c36b851d149628ec5e34a4b853a28245258bcb073628f2525c29d2a960a4421589fb063611b4a9e843f299617cc200848902260f8c1c086950d2e1afc40d87f90c2216845e2839b14712826302954b2a7a0adc9ba85c493a729646678a591752551414e93b90dae552c290839b14ae292c528869909de219418d95012a7a50f450485f303fe0cbc9b289d307c6206412e839f0eee0d0aa1ec46d2a7a532c2f98475287a4d9252cd545053a0a449dc842b29b61b5c28e839b2a96541418d846d2a7a10fca6585f30802122408983e3073e0e0434a86972a9a206c41886bf0dba2962aa6c7f90c221684515550587365534a82554baa9600d4aa7c46d087d5536148842b073611b4919843f006a552a919d23329c30e4c50c52338b421a6c91994e0aa97168c2ff85c50b8609541f98fed087d536eaa282910856536c18d86d708da147421f94cb08020fcc2e185f30bfe122408983e3073e0e0434a86972a96206c41886bf0dba2fe2aa5c7f90c2216845d355498b4617fc2e2554793de0e5c5c455458a6a1b5aa6dd3b929b5550e1da86d70dd21484aa0c68d1ff554fe230843eaa7b19ec2309132aa771ab4a6986d7070214749bb5539878254de35a86e8aa6b0cc4964553387f211a421f55318d260e2aa97ca81260a2a1aa96c19f2395528ea5186e8aa570cc41df8388aa530e3c1c481f5033d549e0a18038aa0f153c2885503aa0e540aa92c0e70795548e0918146aa434ff42e552778fa249daa8fc393130554762778cc2a46713bc919551b865e0cf2a8cc13b0f7932161c98c84a46748cc3085517872631e2a8ac6a507421b72a89c03500460532a88c40107e6170aa87c69909de4924a7d550d93f20e5c5c954e5a9ca20ca9b6c5f526d9542e0f98129033d542634284aea9af0ed4a6b5507873654161c98a1caa0727fc1cb8b98aa030ebc9cf54ff87362952a74c81d0d85531ea7f94e8a83f1804a0f46a18d421b6a432d4c710c953fe1cd8393143d3d6e7ad8ee50aea3d7aa7ec13d027624e2a66c4f1299953ee24b93609a17153c68554f9873e503aa7bc39b140553d6302867aa077125481d54f382721ef2a78c1eb07c553be18c82d089231244361482d905a1b02a76c54b0af553ae11d85c8a07704f434e903a93fb27f41cb8b96a98353047d154e994020e5c5cd54e784aa1722a72c81d2171538e0f580eaa9c30e6c1c98a16a10301a484054df8b9e3eaa51dc39b147553761c98c58a9b727b41cb8b8694270b8419449fb93f60e6c1c98a1293f727c41cb8b8a90cb27ec1cb8b9490bf219442f54d989c62e82a6bc6e90d6651e2a6ac37b07c1534e35686e8a9a3048c0a754cf89de138c65654cd89c62622a65c67b05da53262ff865890db0e6c436527f892a49fc3fd486587360e4c43254c787260e6c50d54c585da1952a61c39b10cd53069288610a97f13bc278896a90bf217c1cb889aa84703dca11516f81f645ba8d5c0f1235541ae0f0906a8ecb07843b2543181f651b2a16c46d28594e8e07e9430a35b03c48d64eef81f64e8a76cced91ddd4c1e0359306a2a303dc8a852b18d464ac298ac465262948c607d9230a45b079c916473385be1cca903c471240d1bce07d86f2a97b1a441c54fe581323f929a1c1eb2685515e3139456a843011ca1054bb83c64e128c9c0f523254c0e1729302a62707c4989521b8a7a486a871c11521c548ae022922aa3c703d48f1429385ba0a4a3aec0ff0eb9)))) (q (q (ReplayFast.packedGroup 6 0x2d1c52855eb8d3e1a745bc55c78d160ed4ae395c0abd32b6caf3c395170d56d6570839517192f865f0854517a92fa629f95b517d15796235856a97d312dc5f495e517b7257c2758ba0979f2f3c5f3854517b5579629f9349096e2fa495dcba9168e2eaa5e7c54b0a8e2f3a5a3cb9d17422d1c5d14be997ba2f445db8be917da10c495d4a5b94e60e5452d55e38a0e1312aefd20312c613b45e8537195d60e545cb520389ea3006274896097df0bac0e681d10042086405b4b4598020e2c0f781cc95d3041c19249ab975617ec53a49598bf617e45f7494f8fa2253c1ca8b9517123ed45c7494f95d22b747da8ae2896f14fc4ac84b7129e1274a4f81990abe556c298494f896e103c206853f12b24d244a786ad0dae16ec2db940b2b621a542609305067226ac7f695df2b05253eaee8393096e1034221853f12b24d24283952726e2480c0a18169129e57541cc8b449f270e2c1c6809d17f92d164ab84eb1699253ea938507090e253a57cc5432ba5253e1cc8b271f262be45a2894f165e0564add8ec69f272c9458c843108f23e4aaf0c09b013a0e32aefc0e12752194aaeec3991641480e29f84c70d16570490195db88e63f7aaecc1072639575627a84e91311572606780d90452439aac1cbfd007206541755527ab320654a93557f931a13b46525527ab32560c0c88166a407074c0e6931d03223b0606b856497fb0cdc19c80389357026c90144b792b212dc42981991662225e1c9957c8f9f40841c680d5296608a40e744b79356150c5fe8fe911ee12dc98295c90a7e132c0a2814301ba11ac2378fed2a4e100a25bc53f12b24d245fe848713563fa444b87cf0d1e127cae3844303fa0ed42b292eb01ae12dc11481d3016e016c2e386c907263b025fed57f1356256444b87cf0a7e4d242658bfd076a5754aebc38d013a2cc2aeac191036e15941f195cd81d2035c192557f9356256444b87cf0a7e4d24ae383b507264dc69b88b14935725643e7853f269255fc26284e12b9a1ab4ae089aaab9b14fc4ac93492afe225c3e795cd2ba62ff2760c39914ae2c2c5828ec116252ff626284e107262ff2ae9d5412b8157461c186e8ab9f0ed41f055cd872614fcabf84cb036e13142708959112e1f3c9a48bfd29ab0ed4a6a4bfd97fa2c52abfc959112e1f3c29f93490d165704abf92eb09c226ae1c9839914ae2c2c5828b13168e2c224ccc9ab08622662abfc9590d16570458a8959112e1a2cae0853f26921f3c1c9937197fa13a427a897c980307340e8810504512ff65fe869f26e12ff66018bfd1802302c6048b4788f22d1a9b8c39914ae55fc585843116092d1e21895be912f0cc41e086b50712225c153824926e254e244bc3c1066248ca3e7c959168e225c3e755cb85c20a9a44bc399112e11cc82c8564ab933f7c2b290e720b307dcad247cf8f9e25641cc959f16c22d7635695c08f9f25643e78b4790a60664acf8b31876a4084176838c8f9f41642a18b5d07322d445988951168e10c424c8fa70f9e1442ac1c33107821ad4ac18370ab8f1a4c1c581f72b8b11cc2b255c381d215929b8c4a10d261a2c1e09599071207dc80a9370a0b325645ae83992b3e2d445988951168e0ed47d394a310360a443fc8fb6a0370e2480d86948283050482c820cab830ed437449598a7e2564adac49d10a6527c0cc853108d656942b5555d88f256d2aadc3f3087d4c1619b85a90d29414e2189052969f0e645b04959a60a5574aad95c107322d3c2758958ab83561c1cc8b6916da2cdc23c8431169e56fe2a292771f394236034908ca60b5574adc93052b7b0e6458f55bb88f232da982c39920a610c458c52bd8b424af498255b987322c92adbc54b09d256d687993f4ab6708641f155a387322d52aafc54b18dd5576aae95a32abd56c634584b50d9556be1d7833126e1549e29f868f0b52169ca9384caab472d741cc8b310862568aad6c54f27e956ae97890b8ab5317c4ad3c4710841569607281fd2041568e5a392bb8932153c95d8510ab4308fc12b559f87320e4c586559d8932541aacdc13503fe0732accc33107820e2aacbc2912b2b0cc41e08388ab27117c79955918802170a525c53914962f1a9bbc6ad29a60e0c9bb528ba56a0ebc945558f87e6110aac6c5470d41562e3e187d2a9af535ca7a55778be6170aaacd5772a85295e1c98a5696a70e645a94b5b87322d6a5ccd5591731562635b85af0d2934362a785471a19561e29f9348a98353045734aef95de0e745005585841242d2ac1d01507110bae1c7838b05d60a9aac0c6d70c560a9aabfc6c110360e643e88b0d16163e74584557d87322c0a587c399161d55ee073819eaaf31a441c455778a3a14dc9a455758c52168c2ff85c2aae70cc41de8388aae318ac9f6556f8a6e1274031805f099528663148a18aadb0cc43588694a9d753ac1534b3989322ce29c0c331072129469c08ae893b7125468449d793b629444eb49db87260e6c4ed556b97260e545735569827612baa75c5a929d52d761cc8b5caacf0e4c630556587263122ab1c46108812c561c98b1493c70e644f14b9185220e3a572cae5172155862728ca48a3b1474aa14b5787322d5a937c32f102249baaafc39916a155761cc8b62aab70e645ac4b1587322c52aacc39515d92b961ca8ae4aaaf2e3c1ca8ae2962f55541c98399162d) (q (ReplayFast.packedGroup 6 0x1f0e5f787a90f862fbc5318199162a2b923f4cca509ce26323e1cbef14c61ea4a6c87c28f53066429c84b7149633dc3d48aed16c51ea625b8a4b0f5214e436b819919ee12dc2b580dd01d2035c235902126c614c41eb868b0a021b3a3e1c53926920664acc8b150dae49ac2a195f7072a2b5c56e8aeb15c211e424a85790fd21f0c80c8944976711e45d955f797122e5c5b88b8d08f212542bc87e90f8640644ae526b8a720664935852e9f5b3eb436055e98d3a492a82cc0e709112fbe5f78a630f524164af455f58bf60c14a4255eb8bf62a229f5c12d02d14cb699685788fcb1f942bc533ba6764fac26e55dd86060c0454755d788d61102acfc3010cc1557620293fcaaab17ec1809484a9f7415c3ca4bef94c62e945ce8ba3175e414c5d44b4f8a021b4a531c4b7112e298c59dc1990a72292c59d82eb17de0084019814c967714e40cc8b4e94c7298c44b905916754cce23c8b2696770e645929333096e57741cc94fb1686414c59d54fb873256f42188b2b29f60e643eb8837163a541635194c8a6670e6458c532d8fd62032950c5012815480e23c8c56a01f11e464f4fa3ac022fae02e81d097b312642a2901895db06643d48539096e480c1988aed2ad92e6680a8b8b869e0e225b1cb11169f1a4c19c853108d610fc011814d2c012c461c792a107152bb625282eb00422e2a3f1c7e310051ea63d4819914c62c445768b4f162a54125a7c7a9033212dcacd8a6316222fd45f58bbd08f22bb45fc8a4b0a862d3ca808b8315ea20d437c866306022a125a7ca6317322c4625b87a90332566c53192030a722c445a79599162a57ac56f84ef1496150c9b894cb08f22f642bc85f32b6a1f9c24a87b9095e12b409a84052c02074402d85c6969f2c4425b87a90332566c53185391496150c5a7950116c613bc7d18b6f177e2e1423c869f129d3e8e5fb8b6f8d321bfa5b1c54317622f345e4869908f2403c2fd8a78969f150c36b8b4f03fe5554a65937108f24ccc9fa4b4f99ee4d8c5a0c0d70ad52c4625b8a631786554c3d4819916822c545888833103a298ca808fa316f92d065318ae4962312dc3d48a63149657d45f64a63896e1ea4acd81991622540458a8a4b0a86298c5a7839916822cd45b78b6b15fe11e457a88370fd615e42718b4c95eb1a9436d4a63896e1ea40cc8b11162a292c2a195012b362d8c1cc8a6309de2c9c57a869f0d8220644118fa90fd64fd42bc8479166d2bd657a955d1601298e2a18b43165a2cfc34c8479201e17ec5314b63896e1ea40cc8b11162a292c2a1959b07322d8c5af869927ea20cc40e932c962b0ed4aeb4b1196222c52acdc5392691491e235843e96231ea40cc8539096e4d24acf8b1109de0e4c1cc8b0516262c2423c869d0d82491c40d87e90f7215fcacd92aa9497066429c8a4b0a5d57d62a193f49387270c437c13b10dd57ce1788270abdf08ecae555c78b46171a996d33f14cd4926314954897e718a42e547a997e62eb45f984b70f522e94864932d1746125c5ce95c715b62ea45b984310d3e0e545c3924915f1571e5d795f117512be62888af90a2d4cb6b028bf38f522fccafb95dd07322ca41cc8b1f09de0e4c1cc849716322bcc34f92470fa62c94581900b8862571c7da4bf3896e57d4aee839916520e6458f839917e62cac1cc950f08622c925f9c4ef07322bd459b869f0a8e1bfa4a7d00b0d811ea6af784b721921ea4acc818703220654af995392bf2150c5cf8ba52aae125c4a787e70af22d1c9b847a9896e57bc8649605174a2fcc5d6444f8f52113a5f9cba3265a1f4c5f981872a02555452894cb086253ea996c81d0f76431c20286c30d8226ac34c869b2aea2fc25f9d32d24862efc2188bf2ac0b12dc5cf55efabde549ab01c13b132958060e681d1020a02daaf7c8972bee54040c881952bf2061caee8399163e2cac27795eeabff125c7da55fd88f2197aafdc021006e1042af7c6992bdd57e695a90150d6a56baafbc4b72beb0e6458d55f3aa7218f42b252c78b464b1aaf8c4312a1d57be924932d892e4cb2af1cc9b0bf22a5a9eed3dd109556c61c98c50a99f533c4ca556189de5582ad2cb151731560e5888adeaa4f0e6459454cf89e2330267cccf909ea268aa5fc3012b554c1619b8388a5771a94a2a5277865e1a7c1a152038d2216a41754b8b829a2d1256fcadf072a2e2a864cba5297e2e7a67bc0d92b492fa65fe838892cf259ca6795d51663268467b8cec92cf3264ab08cc09163152c81148af9d763d0c6d28f5d1de250947b347cf82ce0d9a25bc53f16624d243e7840d2192103c25b8be90d5a416436b85bb0b6e502cad8956d09c24c144b388b1115e560a598c7cf0a7e43249a484b7174a2cc495d50c98a7e1274a4f81990a622f6e235955a968f11e45ce4b31a4062eb23e7cbe90a7e2d1c24e8853293e06642b0853116621b9c3e74b4797d214fc5a39527269212dc5d2905917b6259a82cc6ad2b8211cc2b280d920b1259e5d594cb08f256d4aab85452b7e15e421887e90f86259a5f0d0c90a8a49da5a3c53f168e1274af14bd98d7a208c3f5857908f24dc25eac39515ad2d1e29f84b717b22d1caf1496797aa259c5bf8be109324062a65d4cb15b9571e2888af9830e2be25ecd5df17d62f64275896a968f14fc5f49349096e571c5a38ae4abdb16843064b47a6e2) (ReplayFast.packedGroup 6 0x2a1c4a1813b0d361ef285fcda91ec20a047a350998a7e3e8401c8143098d40165428393152533e666a951d19f13d5e6958393219136667ae8e631e863bc47c18f1d1b4a3dfc0bd80fd0aea5012697cda525ae3852695cc59189613bc62849af9ece3d741e88ef0934f55f44d7854f134d292ea668a4a936b26d42a289ac9a4f3cc47888d989a070b5c8fa4ce5aabe314238ec06d0e39322e030814c990b04940938694990718049a94c638c021abc2f84bf9866a0da228bc5171e620a146cc4b8f8a7214aa5bdc25d2009270e565825d1a55203605781ce8f7712942964761971e153c5c646658d363442328c2e70651145e141828d1b210a3e150964f051e066429c94a9071a0bcc37381fd23950a3eb2785a50c4e0a84310846d087a0fcc1ff85c90b861944b29828f0c0a17fc337837729221b5c166853f0382071c0e48faf09fe259c7ae8da51de23d0c76a90991cc50a3eb2985a50c4e0a84310846d087a0ffc1f985c30ca217cc2e4824d006a00ac01b85172c9e027c21581a10c122fe432486412572320c13880ed015e0cb434682cd05ea4c4408886d70a7e1eec406964109c21b2463189c316f61994adf88070ec20a3c1c98c4c93870aa44e18e131e823d5c7b68049217d318ead88ba4851f2f4c5bc828f14f52dee5a384792ac9270e5d589c30726318a4e1c393240520362f983ff19624bac27086c913862dec5fa8665100a20343ba87eb0af2150c9bb935903952fd6add8c8a96f730e46718ac31a3a56ec64249c396f629f45f18bdf168e32123eac393189d1eee2f9837719ca1eec97081ca8f7714543e987d50f761be43308d2f1a06270c5fa4ce599ca2b1468d8c3b1a4e347c23c8c8584ba3d025fcd6530b4a189c150862108da10f41ff83f30b86194401585171f92593c04f92930a7e3214a0f850917f1321632b917b01aa59641c64bf98a7e0ddca8b8bf9190a0b3417394711f960ca42e680d301da0444b218569071a06fca8f4c858a7e02bc0e0838d237e259c6868f8297f332145fc45178b4a189c150862108da10f41f983ff0b861944b288516a48753949fa496d8ec61d1a328c02b0542189c19895952a564b241c483bd22f64bd433780af0599145e31385a505421884236843d07e6170c2f9802b0d76593c04f83770a2e18c433786350dae0b3429f80af0382071c0e48faf01d60e340fc839f12d9145e31385a505421884236843d07e6593c35d83770b86008c0158fc90856194406a80af059a51c428b8fab8c82181a641c38918ef1b8c34a4515830e0e0c28a85432945145e05782cd02220bd407680d301aa1aec2f996430cae15a436b838d0b9a14fc0c381bf2a3e138463b85171f561984b1c8c828a2f201440387d1103a4afc28b4faba6ca3eac2a3881b10421f4437c92430cc233d263dc3a1208531de63b8c7b07262f9a63bd3652086208437c866118720e8463b551f82d6259ca3a8f731ede3e0cac98da48ca3593c2d2862705421884236809f25721b5cb2c8651071d4ae632480eb078a5952328c6bb06ee17cc36b853f2cb20e341cf82f32572194419481ef059a3f4c0e4896d89fe1aec4b3904328ea547c4b656598322070407582e70599593e31393b905421694313862108da593c04f843d0056470c1c6819101d60c4c166965783821b5a8e1c3b1238559560c8838caca7189cb28c53d0dad593e057831905995936313920092fb312c2728c4b09e625f2b25d26d295a2e56251843e96172e545855649994226542738cac993b32742728ca8ac8f0e6444f558b92922c7c58e90178d561264218854f202e562c2885645833214c2b21c0d501a60f2ab20c68d25d558fe1f88424a02f153c80b563d82b23aeab1dc2e507952dfe1c98b7ea6e34dc4a6c563987262fda637c497092a31bab1bd2f126c9405e24c9016a27f44fc96e56358d1a42ce1ba86cc8db71a8c85986daac671e843d64a6b873229aab18cb1d2c5f0e645d0562d96560e645d750b78d46153c24c90b70db558ae06b856cac530f140c8838aa9ab0874a6a4b39892e2ce2676c497093233b2b13c3c32465589629f84c6a6e74dcc7da524fa49e15ea99dd33b1f4d588e1cc8948ac43407c1f254678cba41222d6c5ad28cd587e1cc8a66ac3b06641c550b3a16613724a6c4f509d2253252ec3930732297299dc81b1032208c3dc87bf0fd64cea925c69d1ff6061c925482d8d3220b2b0dc1872bd14d569aa8818aa2f545c5f256198412056474755e989d257a2537c39914dd585e860847aac2b125c93756138f3e1c3298cc2d5263149be34f926e969b0e645a656118f7e2062b07d5b301d518461488610ac1b03343ef8552ab3b10c4ace560ba9a64d2c2b2560986ea4ef28e3d0d503ae03fc8e35607865e1aac3fb5605830e0732ad1d5a317c557e61cc8b6cabef05c475c537187264dc2a6cd4d9172d55f62a3854b1349557e2a3955ea6374c6c17554d987322c4a9b1c5a126af1aa412e85d2a69711cca69534388d6159299cc46d14b21112935d3730c1545a603a9168a04300dc2534cf78a7e066499c4bef95da2e1eabe8b86972b0e4c5714b6389e22522576c3932695295e52b8b9495d706645a24ae5a6860f8a528ca5714a12b7e178938694c7170c3e1c06304ad1ea624a9356896f1f0c5f78a63096e1ea40cc8b1515bd292e64a84eb130d))) (q (ReplayFast.packedGroup 6 0x322c29c853d06fe0aa416782d1264a0a6418e912716624c94800853d0d4e072c9c786589663142467c8b308d4f14f428481a1037606441c287cf2582464c3538da32afe34aa684cd0d1a12346a6d1cf1b1c1a368c96b8f3904fa368a787c5a91e1d56ee5fe8039032a51ba28ed5d70a3955fe1d08b108d4f369478e8d2f04fa3d0a332c6a70cc94f3e5e190c717b94f2e2fc8c52a3274f2c6ba93cf1aa1421e31496509eab026c04e838e9e1f18a4aea4e09813e58e2703c1fd071537fe6ff8f551c120abc78b4dff9bfe0aac1598e069bff37fc1568f0e8f7711942b54197832e1eea63dc0e923252e1e9a4853f0a7a2e1c6728f56970f2e1c67295a4970f14f425b9087037614e467286290c6655fc9b285f3170e2c5c63d9043073e0e2c1988bd587262f5282cc0d320b1564e6938f5ea7bb0e7c3bf50878a7a12dc31485390c6655fc9b2866d210d4d962d29364a10f14f425b85392b260a8c9ee86330392421cadd965d00be06440e5508799ca14e429f853d27ba12dc31786332afe3d5cac993252bb2072432d85091e3a38547788f7f1e863dec7ae804701e209ec16b9086ac9f142403889672c9d4d962e293652cbf018c2e1565dab260274add801b00aa045c075565babc613bc65e85f91539418e0729062abb333941bf51d79a4e475aaddd0d72b254f7629c853d096e4f74ac990d70b4a18a4031866f0b854f762d286292bb1464e06b832099cb18a4b288629240233927ffc049232533963148ce50dad298e348823d14c5339667295bb226206ec10c85390c5254049ee8fff06363d7c1ef85f30bfe0e7c822965b19f21dfc566565b8a1255842849043128736947a18f5d0502250a7ffd5bb037633947ff8213043214e425b82572b26007400d82a3236d595e70a8f7f1ede1134648523d806648f2addd5bb2cab0c6c6d883e3075e0deab27d51f109556ee25b85a50a7233940e486292b26435c031805f0b86072c1c295baac8f2c7cb20c399174533963148ce50dad58e61f98038ac570fccadfc46d087933960e486292a5e14e4adf821903764f741099549096e1694ac985c5013a4c9415191270c6619bc67280eaabcb110c2d383f30b9156fe31481c92a5e56fc1f28629096e1694aecc66f0b8957560108037141156fe31481c92a5e12dc2d285c506f60ebcaddc66f07c5547ea8f8e431aae05d471755b182360572ac9c5a50c521884319957f943210f2a97c31b05a1547e6bd8d6b02f63a4a6bdc16f02e235ea0e4c1c90c521b5c0e3952f1b620f94aec951e9f1711747c5552f839218a436b81c127bb54041bd518989064ea276ac3ff08790726ac381c89b330db41b4856983f2059a0e4c6292ca23d5c2b4951f1b32072431491069b330a3c05886292aea02642e185cb0d22169c2d482bd071e06546cc41c98ad2547c05786292ca24f7424492eb2312118428481c1039252b47d7837f1b4a3bc47bd8e631daa3e0c287817b13154f762b4951f051e18a4b2895752a5e172434885a70b5214240588faf01324f7447e8039032a0e3c15c932506fe543e5638aa4a7bb02c4b288faf01320dfc7b78f7f2afe3bc46d293dd1cc600e40bd8b8f132e26144c689871316111ca87552f8be615a4a8f86292ca255d4284952eaaff072436b552f9f5e54bc1bf8da51de2398c0bd957d92f655961c9895eaa5f0b0415e8faf037a54bc1c786c306620ddca4895619b4a3d747a18281154954be40c8fa910361dd416082bd049a04d40de838f071a0cb4198839f067a0ddca48952f2abf36947ae82811e85547e3149651096e16942e4805b04ae595c7ff551d81a658aaa8bc2ef04e551d6af28530a7530bcc32c530dac8e224a940c6a525013fb626c930c9b333fb401c80e10cb12e3e29c84a5032e2e3c679d2470a612e3e29c8b8f0a5a10fc0cb8fec93b733b44ed8cf28327064c29645698c5248042b44d038d1a4ea45fe4b45828606545a24ce5958e21fa2b4c6292ca215a4aa48ce5057a18bc25b4ce58bfe18a4aa492912ca2468425b80af2a2d2c466088c1709de307a2b4c6292ca2366425b85a525221884992863300ba3ebc86c93650cde1b5c05b85390392071c0e0841101a603b42b4837f19ca0fdc588838b067e14241b1896728ea3d0c6d28f1d1a063d726ccc05d082218a4b2880af1b32169c2e2951785823d7aa72caa12be22a527afd1cb0cf5366602e8411051e02bc31496511f5e16fc6cc91890cf2122497585390392071c0e082cb01ce0dfc9928ac719ca0fdc1c58b1106c60cfc2848f5f12ce250ca3a89a699cb4c946724d9980ba104401b96511f5e068433786d725720b2c29c81c9038e070489980e708e61424672838b07ee2c441a989671de23e0c0ee8d9899cb0e0467254cf8d6e4d4c34a54cd807e01f2788cccb0bf22a9a563cac71b0a3c4478254a9abaa55faa38c36d26ef04b434a53658b4a188486b85c496a3431c5a8535386664d4a9acc05d229d33964b384ff06fe2cc44d78ce51f05349e06a80d70cb12b1e5638d26a6a70cd401c52eb88ca122295fcd6f09b236ca95cc2f104e5480eab0898709ea32628e5c46709113eb634c8fac9ebf3d146d38f5f1d7a203c7794d098a963422598c37f12863d0c78e827d1b492b36a678b30958f0a1c13d8d90957b1ac41ba4925924a248c2a2891c92872b5455e8acd158e) (q (ReplayFast.packedGroup 6 0x8a447a86bb0d2e038c038856507de1acc35a83790af622644218ebc8af701d4039807100de3af47ba8f451b4e3bcc26b817510b221dc42343ef91c2561442e43a991ea59dc1d483ef0af6185448e892310ba12647d395e91032061c3df90192a02235230ac61507522dbcb3b461589aa59da2bdc8f52cee1a0c2bd45d580e601c47a883411d9115ee07180df07de15ac345857b0a6e59dc35d8027003649b40a38507098d15ee1f783a911ea59dc2bd86970dfd15ee34b891d1222125499d885c87df1a3407180df07de15942bd8ffb0a361b5a2bdc3ef0dca23d434b967709aa1b0441187eb075215ec0ff83e30baa189c31194428bab23d434680e100520e2415382bb249d174e2e983991121174e31588c5294e234226ac68311e90fbe35983a92cee1a5c34688f501be009cae983b52946061c1f7819f09aa174c29f890b1212492c48345d381c6038436b86150ca6503425b44d589de1b0440d87d125ee23c21f7d5d30752174c47a96770d2e1a2c2ea926d0a6e148448586c11036208c3dc87eb0af221b4a0b801b01a202d49559003027a21ac22684471c390ea62e988f52cee0ea426a83ee8bab1a2c2ea44d589aa1a0e274854989ea215226ac6b509aa505c3428159073620f226ac6b50a8613542a488c90a8a23322a4c5430d2e1b0440d84d50ff2152442a89132a32241c1da94a30a7e1b5c148861512323edc48145498a8a056442b44d58d1649b21f7c4d5124a150c2e9868b07dd135647a854b124a150c2e9868b0a910ea62a185d311ea1a2c1d4892509aa152c2a4c39b24da21d226ac5d3075224942a188f50d1659e493688f501be03440388027003659bc43843efa4da505a1d4c5d32cee1a5c35986b50752232448b832f110e4f5c2fc8825068d0ea635a86b30db2150c2e988f52cee1a5c274854d0a8a152426a88cf123e0cbca0d932f10321ddc1a383a9092a1a0c48643a9879a0b7c3df84df0dde0fbc20c87990f0a0ea226ac8f52cee13a42e9869709aa1b0440c87770f7e137c431832f068e21de2e8926e90c71ad446046858736218a26ac8f50a8a1ad4359854300ea01cc038849509aa3a9c342868311091a1603a807100e63a9c35a88cd04ba2222341c68b0a6e175629586d727e2535a2e9c8a911ea1a1445e967709d21a5c360882110321fbc3bb85d52d061ad444c86b311661a5c1a3868310ee174a2eac6970d6622cc35a889909b25a0427486c110421fbc2ea88778bf221da342c8bd0d6a2264454807500e601c4b4186851d4e210e0ac88428d0b23d4b3b88bd2d061ad444c88a909d21a5c36088190eee5a1434284d7068d5a1645486972cee23d427488bd0d6a226436088190f7e406442156838d6a226435988b32d03097443b48bd91ea22f4b3b567f82ea15ea45ec8a9117a59f62a584e916dd4d56416834126aa506ab3dc0f70416428e851807c924b23d4492854b0a8e244ab3cc85d0a962152b3bc8f511fa23dcb3ac6ad2ce723ac2a58900ace30cfc1bd566f828e088c10281371c4959b627790b4acd74bbc35f56699e7a13647a2566782e205bc6bf56659c4e01c40378e33050a351ab31c33124ad22be03a807300e21adc457869106e1318e2d1807500e6318ab30c2f507bd509e31694270b9152fe2fd94beacbb17bc95c53a3808a4e8a8f7c16f23dd3e2e2a18f8aac8b14e4b224fe583fa3f92a10c0f3284148ae078922a832f14e40cb41c98c5a072294fc537253d596609094b6a89f01a4a2753e780d64f9a83dc06920f548960ed9224a2eb0b6c8ba540581ee5012a00c06928014f8e13e93e2a3df0764ad84eef8eb61c1c03d800704c5204e0ba8eef0bb2204c00a800523dd595e317843eac9f01548175639aca212daaecc319062603aa96bc53525ad575603090010291572617994d2ab7740046454c098b2e14ec29e814a96ff2dfc604557f80c21042ab0c1132159557e1769627071a04bc0cf421b8c7a086aaa4c3df29df0b9c97f43bb87760b9c858538f843e0f8a96bc5590b313c6e7318da502e23aea706c0af29dd368e02e8061039534be06a80d70ca934ae07280e70ca9346e04d809f0a6134361a9869499f31a2c346813299cb040c05b4b878b4e10342e14b458b9617142d38410966305ec0b78d62959b1cf43814aad8bda1a524a1c21d243d22be35b85f08a3b2ff429f8b45007107262d482530b8900aeac38b870c521474aa4825304aa168c2ff957519ca072493e862f0dae3fe41bf900108220fc4b288509005600c4a9a8943059a3d7c33d829901a6590c089827102da259c4574943863a0adc40485f10d1a18e4b2c946e8a3b14749a446a783a6073c09192e08a3b14f42848ce50a720dfc5c382a9039218a40d0828f0a3a343435382551ff22cc41669593264a17cc4a18aad159a55824a1c50919f2250a556c50906fe42e440d87b91eae3dec70a955f1ede112c6978a7715562ab44378aa896632e1c35382551ff2094c686828f19ca14f4ae4866f0a7a18a42e186910b4e51bcadd81bf0376593a353cd0d170e14f4284853919ca0dfc15481c90c520b3c16885cb0b924c9418e85f30cf21a448938b310d4e2b34b2b46a78efe0e7c1c581bf032a1a9a686cb87051e14f42848ce506fe07243148d0d04aa16fc7fc84112b260fc498f89671e8636947c28f73050a173c54f4d0da002) (ReplayFast.packedGroup 6 0x109a721c5950226165a71bcddb1c6e069472150c3acd6199a85ad34d01d538161408e049adb01046b6508d851a020a841c04100f941961408eaaa0974f440c081751d75406691e81469ddf0a047774fa78066051a7c8c03d01493d9e08f815c9def047c0c54ebd83f63a5609081669d0f1ed423d423788d608da73bc7490e7a43522e0c5c10dad39ae235938a9c8b07640ba967a9c6309042f082729c533a1c26c8e789c3b43a41844d7d85b241926b6c28700f531fe08a848a966300f403e4aeb81a6039c2454a4f88c2556a50fd115256a0dea4c1c1fb02d50fbe1f78b311a9d25460ec90c502b5252e0b78dce9253025416a82ab2095249616a830e92471e4438b491f8c5a170a48ec10b03da08a248dca331452151c513491981fe464248bc5a30c021712489c24105d209c2488c16b02d2034c8ed490da4821064485c011002e413a484c90918fe260c1028a1e9213242452782031375242610482071271240ea29931f0b9123de31582ca91c314d42ac852c91bb04840b448db85e209da46bc1f902d523563dc949891a714b4298846b07e6470c7c948d185ea199a467c45508f92336136825691931a3c29685310802491a462c8c512a213bc4a548c589ea13cc59e47db8aa6062c39e87da917f1dfcad5839f2cc122f60f48459244522e69ee83e305ea56aa459c0631c1122ae2878ed291370b5ca41489983d6026c08990829123019c87d488da07a09d2444c5e50acd221e01f811d034603dc43bc18b159a01f2027c447009d21d60f384d12b6121c622f91b890db115c26991b890d7043c03781fd2255218e085859c90bb027417480ea90b7116c1f6841690b304740eb818a90af15cc0ee915090ab04a4a5c4727807e1c9a424c1e722fd211e1f484ab080d20b608786ff8b0e4baa342c61d2989174e0848461016a008c21e43ef82f605d471443a98a6e51a211ac8eb046a0ea447a807500e2174c41686ff11ee502c7ec85430dd220f4342883d11ee23d41f78575108e0564425484780e24d3c763483d81be03449f946ff91ea1bfc41e88470ba605649e9484791ea174c37f883d105a08d403983b52ce2210e7a183411ecd1bfe27486fe907b20b42e9833f00e20dec75d482d8ba608d4283889f109605641d488f70a861ba41cf88f50a8a1aac19783450ef21ee49d288e511e25704a4f885e8d0703e403f45d38d06150c47b80df01c6159411a88f5276a226442388d309d63e9c40d88230f721fac9d288c70a6e174c36b4683846a0ea4ae082350d064ed445f4683846a0e4c34146f78d923a5a341d3b511310fbe03a80711d26136477b4235846a0fbc2eac6bb0a0d135e3c7840887df0fbc47544d580e235f426a8e4502ea38c226ac17102f63a521f7c8f52ce60fbc07180df0ad60ea447b88b909ae59c446980df00e6009cad784d48af71a8c37b903689af01c426b935111a5135e0398071279913561c988dc87df175447a423581c6037c2b583a911ea01c403783ef046a135426b857b0bab216cb3c88f68af713ac78d44d78d9e246a26ac07100de135442a84f51e351356038806f09d23c6cb3c8f82846b0fbc07180df0ad623d403a807300e224042bd869909aa40c440c8fa90d06152c81b8d6d1f223d447648e770baa0b7c26b94df023607940b8815b046a463a341c57b12021354818881b0f720fbc07180df0ad60344038806f11522dbc4929287120e2154a8f813b044612bc0d084930d05135626a857b91ea24042bd882d0a9613aca1f482d8af623d41f7891b11ee2494943890709e2212a2bdc90107de038c06f856b00e201bc2bd88a9123623dc4929287120e215409d8e2f2a3e037c068807310aa08a409d83d706e639aca1d8e568af723d403a80710a9623dc6b68ec91cee05c442d43ef81c6037c2b5802700360fbc48e93c90af621740a3882d125223dca4f8924905b247407180df0ad623d4038941b1046527c3f589251ada59fc764457b8af623d2342c4d1099e15cc748457b89d621722a4c1992a610fbe013801b029a038c06f856b075223d41f7892511ee15ec48d8685105a23242a485d4905b01cc03893c10d0b1524416457b87de249407180df0ad615ec07180df0ad635b447b88f501a201cc038868510b613ac7a88ec902ea3bf411483db111a3d8a342c07500e23af47c184d31ee915ee35188f509d201cc7a880711d9201d47c884d726aa35b4342817501ee076442b84e90d4620b416f857a8d0b23d427486a321690fbe07180df0ad61274013801b24da051a1d4c8f507520fbc41e86bb11ee1ab4342967909d64f6241ec8f507de23f427a83a9109223d41f788fd09ea4eda37fc4eb10b50fbe1d483ef0d0a1bfc47b839311712096346868b0332493493646ff87de23d4b3a88fc8dcb3e147b985cf1e851a1647a88dd11ee1ab4470854b11b50fbe1d488d707260fba341d26d10e10fbe1f7854311ea0ea434588a90a8a22ac936885e8af71b0441187eb10321efc40d87d1093257a47ce857909ba024c22a908c8937046c24d84dc87df2dbc1d493db07520fbc35a93c487df0fbc1d480d101be08a435d88f501c60de42bd88e10ad621741048ef28af723d41d480d101be08a42bd93d28c2b14e4575457b8d661aec1bc868d004e006c86181470c2a15ec372961c8c2b01c444d961911310fbe1d480d101be))))) (q (q (q (ReplayFast.packedGroup 6 0x10403f870120da26ec6e482d7045e098419f847308da37746eb930b217f079c0f1946d1b8126ee6e68101050e010403f87010f26114ca2f85cd08e611b46ee8dd7012e216c26c8dc113764e741b08dc31ba2078485f56938556372aa2fd10108da375a8e2c10b25d234d4143826b80825a22122c26b0486090411c82c9059e0e24122811107b250ba122c24104720b24135826d00e609146ec811508ce42d2122c24304820e3c0198239059e1b540e9819f1b8a03fc12082390592371c13685cd04860914a2f85ed1bbe47149258d351bae5a36145804124694716120823905924714b46969187aa373ab47c16d1b815a3612082430711471612082390592043417191c4aa7746fca9d567388be59cc6ee545b83de516ab45c3db1b9d021e0f68086ad1303ec03f56878202197423f558185da11b430e9479087e110401b85212b015a16155827b06155a0e1aa8dcead0311ac9ca567f869e373aa09c095282559e68538d34acef293c6e956759bbe19b4245567388b6115c6eb8dd9013e21aab38c095012659be6e5966b870a370ab30d0891a69416e6ec85cd05ae416c38c8457245f45646ea505b8006003c82d4fd78b9a07c423780750bde177c6e48ddf05ae0a0c0128fd7245e03ac6ec810b1a6a583cb0ec09708aa1c627ebc5df1bbe17bc6e4828305ae1734176863b1b960254119904f1fae376422a960fa2b2375a884cdc125da4422aa5cdc106c205b2a7ed3251b9551b69608dc2a7fb07540b54fbd80463ef29ddc2c126b1175e2ee85d6a65718b49fe4f2b851a0a1c7954e8f9de235d40bc8e8e9c4b05e40bf81811c49428607b90a0a3ef25044d141938a72064a873c4990a2139be9798e6e9cf7439c73d844b1bb1439e22684471bad42fe16c88909db305d40af4ecf88e259742f780370851397e22b946c9c830254b0e4e3781de4caa71ac059029d382e030814e919f111c4674e0583be17643a0874d02ba47dc0c54e01a18211f26c7d325263e0b3a6c6c7972802361600a841684ff09fc7908f4704fa36a213fcd8d050a09fc6c24d8d9e0a0a2c6c84d83871e07d41c44a39926a28e409d89f89a8b35146c18d3d050634ea6c1c285051a38026a2ce0b1c0a35126c0c517217d35fe76c93bb1afd2506a7e954b140124ae4a0892a95231a4430d838e92832504104820513952506548820313a124ae4a0893d040e24aa46fce5f11be356c1408e5891bf583c1418d4c916f36346c088df116e36346c088df1b0536066c68289051609fc6c748b785063602456c6230dae22b4365868d0c6618c445b85351bdf36842b648b7915a1b2c34686330c6222d66d0856a915b188ca2686230c62158c9f68500911f314c1c98ba691071464735487981b6033c04c809d06520b32422c4790afd20fe24a84e5095d009601288b710f2220c8738883116e0094456885310c220fc422889d26620e744474845acc2211435d83cd040638f48e48378915b22dc441802d003a53bc0a388a3915a218445188b5086237ba6f8cdf11c6d37be04f80990136390471a8ecf035e37ba71ac09f0132026c7208e34916f22dc1cd8868916f439c441d66b11f600942fd888290f322dc2fd8878acd70364067966b0452088c9988f552bc212dc1da86910c5e4d1ab35c5f30c5259acaf083d91f8e19eab35c0d9019e421c110566190a600b400e814ca4d710c44824511886249ac288561d85ba41eab0cd34504ad583e142828d1c9d580e15782ad1c99009601280dd00621082781c03d0bfa43ec3c4c7890e15237e142828d05163c0a012d1c90be6237c06e80db01b2009406790b52c31237e46f95e1076a583a46fc8df2c0617cc85948df91760e4c46f5619813a026ca46838eac1f036ca7780dd0cb15236346948cac0f15ac29a8530a393027404d91c8ac071a347aa534781ba036c04f809d268d56160d2820ca23b424c20c481f903e4474a5d4e93893210c4b0387fb0c151bde74986f71d1d556eaa4829d17d1552601c819d1f255296a5282ccaa6300d4150833923420e3c236819d087953be04e809f2341539e316840f29cd537e150945729070b3c08380b4a8d30e1c34a493192b625cc09e893097672ecc5eb54538a4e3f7aa22c39b1445510e3c987c6a87f0664a80543babb2583aa0bd11f10b54fce08493f188c2122a9eec21d0b2d4f6e15092b4a7b315bc246478b8f261e2a9e9c1e52b6131c65e8839318e14f4607d90e4a79b08ec4594a3d947a04ec4ff49bb82da00cc13c49b5ac062eb2423c04d108d269e4d389b513754f2635b8370a78b07ac83f53c183e207acae953a5876a4d2c9d294d2a76f0e1c908901aa74b5524ae7539587fe148c222535586d20db40fc947102cd3cde1da83de9e330d740b64f0d8c5a1712703c47329dd36860fb8e069b1b3c346d08d8c9e1b3c34140827d1e313c3678682871e6d249607c828d0cba24929a8c575041d4d3e03380f905aa03329a6cd6d050e3872806c69d0a8a40320a0c11b03b2050299dc5350a7a067a997c3eb086a4bde9ca840899cb0144672526f80b6453a7fac0611fe9493e03084c4a49b1264453524ba88a0e3a911c69f267d476e31382a1071a0e24348812f297218828c8c66f28f1463e09181270a5945fe29f84caa2570274176956084cf0b7c13350fb81de01fa874c64f0ca611cc37450c588c6) (ReplayFast.packedGroup 6 0x7d46e296ef1b81057e0af80e5236a373a121c5e504e5057e6e080d301ca090c138815f2cba0cfc6ea91271a6a05d46e28dcf03d607c40f792cd1bba374438e88488487034c0108fd304860a5c6e0471d8e5e1cdc84b879d0e3a08b411c82411b8e372c14982a905564c3c6e6471d84e659742e68dd508be3b62121cdc503de07ac121824107210a5e69a96e301ee05d40af82390482371c6e5804100f61c04384872d0ee21d446e88297229a1c723a8c1d503ea1d44966815cadc75bb46e080d301ca5b8c69a8fd300425a0c13856e3adda37040728dcf2dc60d54a4e56ed81ca5bd419f808d1a6a5bb40ba8dc52dc607ac0f88239262e4b346ee965d0b9a375442484d908be1cdc3ce841cadeb034c0728271004208e47e996e31a695bb60728d352dda4c5cb7156edadda5bce2f08ddeade31cdc3ce8ed8addb34d40ea80d301ca5bc4145828d1bba371c6e78dcd293a4c5c1aa834f06960cfc1ab8dc1052e37140f583db1b864b34194906f0c5e1cbc39e94bb031e375c285933882bf039413985e11bbe59746ea8271067e17340ea80d32dda5bc46ee845f2d06370426c8ed90bc6057ab78c1fb03fa07c46e082971b895bb67e9939900aa571aa3ed47d1ba55b8e6e3828b050e1c766ef871d1b995b3e0468d34a647376c976818103da3712968c53b099546d61aa96ce9db3136420e471d81ce034c072866f0bc24754329932523690a5e69a80f71ba2075407280df01b25bb414b828b1b8e373c11c949d263e5b8c1ab834b067e17342f48dd50d2a1c746ee81f71b864b3484793230e6e17646e9879d0e0e4b2c03e84a50012202c20c8dd908b64b4214bd6ed1a6a03dc6e881d501ce03940338ed9067e20246e3804111b609c4489807b0b9a17b42f7822d1b961c04382903d1baa0b74b538763246a117c6eb8ddd272a182414b4ed99a6a03dc0ea96f11b8e010487e807b1b861c040fb872d1bba3b6426c8ecf1ba95bc669a80f71ba25b8c6ea871d0106377438081f70e5a5bbe8478dc2addb34d407b8dd103aa03946e6828d2dd20cfc84596eb8f0e48a2b74cd35051a37441e882d901ee52746e38041269a0aa41558dcb04823ecc7cf82a71baa173430e92351bad5b9e6b68dc6adcb244c04a8dcaa28303dc1e8828d22820eaab71c0e52dc317bc98b471d81ee075406980e509b2117c38e881305b20b746ec8dcd1b9619c4b6fc2b706495b7619f8270aa7703ec448510f9b8201dc3a8c2411b9608e46e3802f0052443c2f787512a763752887c2411b9608e46e38037005e00a42128dd509b2134c6ee8ddb08e646fc37381fd221e4c4cb518116adb709046e582391b8e00dc01780292dae46fc6ee84d91baa5b662f78424adaf0b546e68751221d5a36b4685cd11b55a3605f96d71b9a2024b468dc6adaf0b54b6956d585b2373408a84672221099614285cf04c95b4e4898dcaada316fc6e956cf84e200cc0b456cdad120a2c6e38dcf06aa2022b65c11122695b2622a83eb08695b1e0108272ad8b00340ad56c3a14a3762b60cfd31a695afeb5a8210ad7b1c843c3833f24515ae60ec81db105f37041b08dd08ea302542f78dd500da17846ef80ed01ae034c06a80cf0ea234d4087810b2d5637646e28dcd08ae197416a82ab05125a5c8244751846217846ef80ed00820a2c03f87010e0620bc3a88dcd05560942417c1151bb220bc22b92318bde3752417c1111b8a04546ec80ed01ae034c39687930082173404a96b91baa48c44059689002a1c1c3a6882f018e0b746e885e90bda5aec6e0817509b2056c6ee833f0dce45942b583cd0ade0842b5dc36102da4dde0959376905f019c41787ed1b82075c0ed8dc31ba20d8496056b9822a376402096890b9a1c0483696b90bde3722b5cc23105b609f4131510f822a3764b5d80ed021a34d408a8dd902223714b5c8dc901aa443c6ea96bd04e5443e0888dc5021a34d40ba81d900ce04546ec80ed01ae034c40984d92106377438587050f6a5a9c6e891970dce196c887856aad7b00dc06b8428ad77115422b8dd725323752b5cc09502ea076416d827d23ea20bc9fd833f08b2373c6e88ddd2d6f0f548b256b582ea5a3a973c2d525cd5ace26c968eac0f1e4cb3f8fb31f3e37542e6841c9f9b11647e6507383fa1b9c30e96070ad93efe6e790731b8d3ef67de8fbead6342246e356af8b9a173c32b96ad8cde377ab55c06f021a03aab54c1db05b21fb2b53c09505ba4252b52c0c10192115c22a84591baa375c6ee809f2532381c7eb8dcca2330b5c16d8dcd2232372ab51c4670dce161c2b556a187f23ee2965c3f725955a7e0398d6d00f6371c01d8239008600e41fb8dd2ad3b373cb4dc3551b815a66080806d08aa025c3d79095119e38c432e8ddea8db04a40b3544b81fe01b422a809722523734718944b2d2e4252a25c45507da424c20c85cd10b603fc03680971c62512c6ee81dd0aea13643f680cd1b821eac3ef875d28da4e7432d80d501ae370c32b850f0db21552a25d44b2d2f07640eb8dc1273a370aa25ce3100da025c22a80ff0e361e843f696970ade4e648938dd301a6035ca259464ad2f11543d5939925e611ea718c2d305aa0b5c6e58e311b915a5616b845700da040406b847308da37746eb809728c237140ee85750fda1eaca36c45728bf11ec04792f2937701b46e68101050e)) (q (ReplayFast.packedGroup 6 0xd8601980c305a643ac13c812906c24e7a875c0c508e237542368dd707da11cc6ee80c30196046401a801f004e00b42e684190f2a1cf45fe94bb103e04c46e14acda45a3702062c02d05a6009c0618035003e00cc5fe80c5155b09cc40fc5e91559031601a802d004e007c5fe80c305a60464019808d025a12940988dc1088a370c6eb80c50b9a17bc6ea838b103e45cc6ee40c584f2566432c40c3817e0b4c08c8035003e009c0168033011a372416f82d705b637446e68dcb01864c0c07596ab1b8a34d45fe83851b860314153946f2226371c96286550ca6010413e8ddd0dc6446409684a51b8211140ba8dd721d62b34a5d51198b9a02fc34a85e71baa48d49ba8dd6818b372416d8dcb05be37441c280c3011a0314839cddd086f1b9c83984a50ad903166e482db1b9618746eb860905be37441c28dc30196046401a850f29761d143d2843707da569c6ea40c39b9211b46eb84711baa0fb42398ddd004e44646ec82db1b960b5c6e682df1ba2032c06280c3023200d400f802d17fa0e146e1850f29761cfc3a287a5086e51943048dd328de371c11780190082483c69a5119811a119c88c53238dc6186c34a52f38c3210fa906c08d02cd46d60b38dc0a33b00dc2124fcd83ba3f328c8c2e7043603ac194914188e64da21d5c6d91b8a076419f80ed019e3734178808d00ee05d408b8dcf069e3744b6a83d122820eac6ef87830bc21c1498b96e6a15f07943828069052e5a9c6e587010f26003400a87ed05be0b646e48dcd225234d485793249d9f0794034829702ea436c89b87010e0a1e4c396815b002a3b3c6ea845710165a9c2e694fca26f0a5c03e50db83ca0024002804102b6371c39b931f0f3a42be2e6880b24611d5e6e881e51b824ff41a683888d070a04341408988e2023417396ab003a0222027c2d701fa08bc131875720aa1e340278ddd08b24e0c04b960e809f11c48ac920b0842375c6e983e7009d412614b806b28c237142e685cf1bbe1b24303865b091e37744408fcc9f2b0bcc037808d021a0f548578329079618f40754e0585ce42b2413c0f7030201f23b2d1371b9d1cce2e687331b920b8c192862d1b1d1cce3998d350b9a115c14b806d011a11cc17386531f96465c30486d91ba21d4488a80eb1b96026c11987651b851d4616f80711b8207941a08dcf21b636d46e283cd02ea0eac3c187850e625b140664733811a51846e290af2896375c235871985ce5aaa247c48f0cde3732247c5cd0492429c6e3827b1b92449c7fc80d52d8d0926a308dc52d2e069c71882f50cb61734a308dc52896375c22b829700da01bc1268719091e372c06a846b0cd2187469393950dc2092416882a68e3311ac04f8457052e01b404680eb237e0bb46e88dcb07a224a2247c0950556412212fd401082d069e8538dc682bf518c6ef408d891e37640af84551bae0234917415fad9e1ccc6e2848f1bb20a5c0af8dc9034e024c001800d1b8607cc0fa8dc11ba205d4a40920c834f1ccc6e2848f1bb20a5c12f815f1b9207543a88ddf050a46d438c8ddd05be37440fc81f5290e37046e192cd01061c1c0d38e048ea31ccc6e2848f1bb20a5c0468dd502be372407385df0ace374c3a882df05b60b5c6e88dcb1b9a07f4a4391911bba439473d857523391d46073808d1baa177c2b38dd3091e376414b825f02be372403581d5212a1c64382828121ca37346e793230cde41f2399c48f1bb20a5c12f815f1b920754a3081eb03de34d46e18dd101260b7c38c8281050a373c6e690db1bbd0a5e07d80ff0ea1097e2e6825f1a6a02346ea80e701a65544214425f8b9a02346ea848f1bb2057c6e4806b03aa039c12f842925320f9c1f88dd71ba6025c979804309ae425212fc15f1b920b7c12f825b1ba2521c9c28296811b057c6e487331b8207e46e882df03aa07cc6e18093091e37640f68dc501fe01ac0468d3508ae425484988270dd6106413e828507d2371cb688dde904f123c6ec87331b8207b46e280ff03e6370c04981d502be372403581f91ba20b7c0fd8ddd1f9a196c07380e50b9a173c32b8ddf29a6181a399c48f1bb2115c0af8dc903aa1ccc6e280ff104e13646ee81fd03ee37446e192cd05be0d04049907b02ea5b3a413c48f1bb21ccc6e2845701fe204cb674733891e376422b815f1b9251840f581f103de34d46e18ddd1ba203ec26c88268e5f117c3978dd4891f123cb67472f88ba375c38ec3f928c5123e2478ddf0cda2baa247c15f1b920a1439780f71b8a07b40f581ef1b82370c6e88341091e1c7439985d9000e1c1c040448f8e5e03dc6e280f91b9a039c06993230b2619c4247472fa86e057c6e4828503aa3e546ea85cf121a0b7c6e894870e5e4e1682e80829f2b057c6e48285286e07548ac8dd7012e4e14a438dd12cae3704ad380351f2a373ab2bc2df068241dc2e692faa90f07bc0fc8dc502ea37029c2d1591bae057c6e48285236a3774a1b80e7270a439491d8dd2a70b025c0af8dc903aa1c04382873b260e37440fc81f51b82370c9669384a86f057c6e4828501ce034c06091b51bba117c22e8dd51bae0fe4987d2992cae122a8dac15f1b9207540fd81fd03e237046e894871b8941be94c8dd69db303f407c87519b8a518469a472f83aa07e40fa81fd1b824b34a1b8ddc8e3b07b40f58dc120de370a14bc1ef03f2) (q (ReplayFast.packedGroup 6 0x3146e081e70bce375426c80c302321e5c84f817512960cfc1a08d351f2a3742149c01f15223b640628dc103ce179c6ea84d9002e370c06180350502063c2e78ddf05260ba604a80971b96375c236861d033a1112149c0c51b82030c0f38dcf0bce375426c81190f2e427c0ba92ed067e0d046e28dd107ae43c20c7d2411216107a00bc5e71baa03146e080690186024c0ef82e91b92123c6e683611db217340c78ddd09b2117c391879d083e005c1f4904f1ba60a049cc8d34831f0eb46e8802d091e37340138ed9086e0d8417480c5030e33e42f38dd5006a007c373818f08b6115c6eb8dd926ea17c433686851721063e1d68dd10dce00b42478dcd0526009c0468ed9086e03ac0628dc103be024c03480c302321c6c39e818f0a1654721d6c48f1b9a0ba46e480c51b820d041d6448f85d237240628dc103be024c2f38dd501860464013802d011a0b9c8b9843701d65aac08881151a6a37146ec817508ae373c7f6907b1bba0cfc1a096b71ba110de0628dc103be024c2f38dd500d2030c229846d08e61c8c6eb8ddd0f3a10da1b0c0c51b82077c04985e71baa01a40618dcd1db241dc391879d06c211b42398dd71bba10de1f684d9082d0d860c38035003e009c0168b910bce37540628dc1011a061c6e68293091e0ba46e483411ba210dc6ee84d9005a009c0758ed903be030c049806920ee1c8c3f0871b0e7a046401a83610db2155c285850f1bae187422243619a4e18741b04437805a009c0758035003e4e345fe8437071d41de0628dc105d2372424783411ba2373414981870bce375401a801f004e00b4046845308be116c0758ddd1bae4e3430e8b9197fa0e3a247cdcd05260ba46e485e71baa03146e08027005a02341d68dd1091e114c22b967301d64ba469a880f1b89123e6e683ad1ba23b641748dc9018a37040ef8093030e179c6ea806901860464013802d011a1c8484f905509b2134c6ee8ddb08e646fc8cb86e7271a5a8c3119313086e376408b8dcb0cf6123c9be43ad85263b641748dc91722179c6ea80c51b82009c016808d08a6115c0758dd9021e4ba469a94251b890a4e76c82e91b9203146e081df0bce37540618119006a023407482f305da37446e5834105260eb40c7845f08b6142c6ee8dd7088a19242b6431da202375a134d1a704d10bfe2f38dd5018a370408c8027005a0234076829701d6376423284611bba48b46eb42e980660c741748ed928a23732174c187063a41dc019911905d20bbc1718dcb1ba2373417f83aca2330c7488c50eb88ca161c2b250778bce37540628dc1004e00b4019808d08a6117c22b8ddd1bb20bc4ab0912d04f203ac19a810f026634d425283ab2a390c76019831d05de41ceb3f8270a03f1b9ca8e431d863a5bca5c8c5e71baa03146e0809303be0464061909f09a6376c26c8ddd00d21c843c3871b0e7a48941d381891b8a0f340d09144875b179c6ea80c51b82024c0ef81190186427c2698ddb09b2377403487210f0e1c6c39e91cd22ba068491283cd228a371218ecdd10bce37540628dc1004e00b404682f122e60c74229845701d6376497490eb022a043c6e287011b9a34d4396908f02ea0cfcb74431d818a179c17891730bd237040ef80931baa01a40618119006a007c013802d0066023439080cd0f0e176418e88491bba11cc1d686d90ada1294a67827095233fe469a476d870a372a3a1c1751b89179e23891ae8847108c03f45e385021a0c211c00704c10c7601996dc85ff0cfc13a42938e861e1c3b4873f0eb208cc1a0829304c20bfc8ae40c5818a0bb409482f306390e4614096c0863b04ac1c840c5825204b40958b91018a2a4434a40c588464e1406286570cb60234094812b0bc637445c890771bae0c74016802701d603b46e180c302320d8c1c783cb079a407c6e6830f0eda1cf4a5d9072818b04a4095812d172241dc6eb85cd0bce03146ea50778c3a0e3a5c8c423270a178c6e8812d025600d49d485cd0bce3754062843f1bad031618e802d004e02349c280eb01da178c6e880c51b9204a46e180c308b62e440eb8dc528c21bac69a4b91812641dc19f88d6884700b4013808d270a03ac07685e31ba203146e4806b0252370c049812d0256030c08c80350dc61b9c34a8ddd03c64bcc6eb845d27290c760169385018a3724096812b006a4b146ef831d0846375218ec02d018a37249c292c51bbe009c04680eb0bc63744096812b0bae2e446e5831d0cae1964337866d0c3a37346ec8dd7050234d4a30944b1b890c76095812d0bae00cc37193230d2a0a9c329831d0c5616d41684b91825204ac5c85385a2e64e129cac0cd0e8252ea877c2851b9e43bc6ef53858bc637449c28dcf06a24ff29c2c453018a372403581291b86024c06180cd0e820464239846d06c23772962c08d05060a146e696ab1a6945ce013802d011a03b414b80eb08ce37622f1c129073e04ac1c540c5ad06178a061c2d30066030c0628270a1d737649748115021e37146e68d3502ea4232062d0eb1baa031406180cb0232023419f833522e617343208643103e04b42528dc10ada3774b788848a2e7030c1699119806609ca875c0c3006a5b622f1c03304e10d86a5d8dd682c3178c0b040c581860b4c08c8033018a11c4239846d1baa37746eb90eb04f20cfc1b08dc109b221242f1c5e310b5) (ReplayFast.packedGroup 6 0x512c2ba96871bbd108e6ea8dc9084620bc6e3442385ae01b414b845301ae005c046846d08e6375c6ee809707da217439087ed212a41543809093082e5acc19f84232cc121760f384151b8120be17a80e9011a5a544dd8d34902b11cc6ee822d00da0a5c22982390482371c6e582ab263242fc3c3c1e703d220ba3c0c4710f011e0e8ce82428f032544046936e86ab02344a891108527373c3c08dcd05c60b7404a8a912d7203dc19f8073011a0d5442e8dc11bb20a4c8408e41259a026c89d88152a790a4e08a808d08a60a4c888478185ba0a4404a8a912d7203dc19f806705ea0d9414682871bbe371cb5e82390f0201f42298073002e00ec0218dd31c1222246eb845b1ba91e06380878124510d966e6967f1ba20d9404d938086cb2a44b5c833f1db2005c19892290f061e1c382908b2d3e0d946e04a9182ea5a724a8d4950222371408a8dd91217373c42ec33f06aa0d3c6e08ecf1ba11cbe00b808d09a6552a391d0511b9d1bb623a828105ae3b642e6961d20b6375a2abcdc103ca4422247cfc11ba511162d285c88757155c0878d35088a37346ef84670cda373c24783ab1b920a0416b8ed90dda17342ef8dd50dd6005c3978ddd018a43746e046ed8aae043c69a84451b9a377c233866d1b9e123c1d58dc90502371483e8ddb030224fa2f3c3d315150eae06a85e104ee195c1aa83ab1b81155e233967485d3076c174448f88ce0234a3081131a6a123c1408dc905e217849b7448f8e46376c0898ed90cda119c2ab86ed1b961c043b185e71b920bc42474723822619b4233914a8ddb518469a8017011a1384041816725d9179e00b906d20f241342e6833f02ca37041a08dd105e6194c30491748aaf518469a81130cda119c046809d05da44ac89a80751b8237549d88ddb25da134c041911f10b6375ca3c861d0b9a293ca3e448f811a01cc2f0885d262e194c6e58dc70c124b0a246c3f128c511166ef866d08ce31fa134c4451b82009476c8dcd052e37640468269102a375407b8dc501da12348f28ddd09b22622246ced91b9a03dcb458dc4888b03dc6e28ed91b9a0a5c6ec808d25da5a2c84e4415802e48321c8c2e320e50bfe0ee930a85d30f441084249822a3812062cdc51a6a05d406080c90196092403980c51b9237343388dcf05d2374487796b7067e004a174c0c1019601cc6e480e101a2114c1a091f51b8e0c941618fc509190926149808d04920b9c8964293802e00bc00e8031013e00946eb8ddf08b637542ef9392818b05d406080c9002e02340398dc9101e5094140833f1ba2020c8b28707079a1d34b5f856f018909266e28d351b9a030c0ba80c10192114c04680eb049237241498dd107a20ba419f83ab05fe15bc2c389510422376c00283618e961c1441342ff88a602342b542e99ba20f4469a80c302ea030406596e9293a377c6e385e1269a3e7cb4942939b8a34d41248dc908a6023406186e70ad6371469a8175011a161c9228ddb232e17bc6ea84d3131109260618175018203240658017011a203ca12833f1ba245941e680c50ade4914b5f91970e9a173477740c58dce114c2b540c385e20bcc6e494251ba1005e01a85e71baa005c6e180c308a6117c22d83611bb9030e00b8dc3018a37040618119004e00b404682931bba09241c882e908e603ac17f8dd925d244ec0878dc51b9a34d40ba944685ff0bfc20a8dc485ff123c1c882e90526377417f8249088a37242f38dd5018a370403480c3004e00b4a308e071a6a37348c185570f361e7482a870b0bc6055404145578bce37541498ddd049211cc00b8dc3006a216c1b0c3611bad123e2228dc905263774013802d082a3714a308e071a6a0a046e6441587220a4c6ee82ff0492179c6ea80c51b82007c4098a90872309a412484451b9203146e080c302320bcc1768dd11b9607941a0912084d33b641344249852637741248ed905fe09a61738dcc8493179c6ea80c51b82134c6ed82931bba09240ec81e51b8a10dc6e8424985d203146e084451b9209a46e78159067e1bb46e885e71baa134c6ed82931bba01a406190950e0a09241c884152d6e373220ad3a10502155a1c8c4451b92005c6e180c328261db2124c33f011a173412e85cf0106377cb5196b7232e34d46ec82491b9909a63768dd10bce37540628dc109a6376c2228dc90526377403480c30232009c016808d07220ba423996a3086e1b9c8df871b20f609a46ec8dc52d5e10544a58117091e4122376c5e71baa03146e084451b9201a4061811906820ba484a871b20f61c143ac8269082a123ca3584230aaf59e46e3448f888a37240628dc100d2046400f82590dda01e45484269818a37040618069212a1d6484984451b92179c1348dd487230e4404a82ed1b950e461738dcd01aa11146e480c51b8201a4061801f212a1d641768dcb07224132222c2f1002e370c098812f00662ab221bc4730dce4c4a20fc46b28a50eb623583618a4e10f217fc027005a0234076829701d611946ec4293852637240198361075a3b646e682e305fe173413943ad8bce375408c80c51b820d840f384d901860ba484f43618526372419f80332be50a4e1498dcd018a37040f385e71baa136400b8dc30186046404682e722e60ba484f8361068237146e883d90222065411042e9802e370c01a82e886c30a4c6e682e722e6)))) (q (q (ReplayFast.packedGroup 6 0x371c13e8dc91b9e3f441ea8dc51ba20a4ca4a8245217909a603582511baa377c0278d3504d237648ea846d1bae44043ce870b2d1201048e88dc684d301ac1d5405580aa3742128c06b1bbe094412f4265ad6a371212fc66f0ca109460358ddf0cde01ac6ef91d500d6097c6e483130756376415485cd1bbe013c69a860704ca375439982511b8e0adcb4894d31f96193c23691a084a309f411780412d1209443a9870884cb1734046847100ea03ac018842884bf17340358ddf011a0b8c9b780dd292a01cc33791d52322363c313864e80d7013c69a8017011a009403585cd04ca097c6e48355263e0a246e3804104d2375403f846d08e61c046eb8ddd0f26216c6e784d92d365aca134c2e3009e1e0469a425f80d6009404685cf1baa0b9c8b4406b809e34d403580731b920a14445804f1a6a01ac03a80731b920a1403885f3291a09a435b836d00e23704070804f1a6a023412f884084d3373c035826901c202341ea83cb0c6e0ca2134c04f1a6a01cc6e4828500ea375403882691b8217cc00b808d1ba222bc16f855703ca1bac9fd84572d6a373c6ec8dc507b64272155c79d0e165a22144c04f1a6a005c07b82690eca3712044d03d04e501ae012804f1a6a023412482e71bb203ac14b845308e211b42398dd51bae377488080970f36424c3ce90550e16022413292350082371c98f8dc9260e41e40358dd11b96191c1c2838128dd09960278d35050a0a2c6e4931f1b8d02260468025049237640278d3508da375c2388dd522021e74385879b20aa424c04b84731bba114c14b82e70c9601ac6e485ed01125b3403e8dc11b9e097ea3f87428113013c69a8017000a010c0208dd31b8e202411c92cb067e0d7c566406b809e34d400b808d050a4c1c13280831ba20cfcb5a83cb00ab0f646e2404f80d6173402a804f01123732027d6c300aa01ac2e6804f1baa097c6ef802500de023422b865d0e460bc4075846d0e42375c3d783ed2239015603585cd009e375412f8ddf004a51846e2806f002e0354086810f1b9a376422b82ab1b9217b420e82891b8e373c02a949d04720d2cb5c8039103e4b2c1f383ff1ba610646eb90932d31107603582ab1b9217b42f4825f1bbe04346e6810f1bb219740278dd508ae51846e2808d083a37044dd96870f661dc441496bb1ba110761558dc904be377c0868dcd021e376432e804f1baa115c076806b0b9a01b4a308dc500de005c0ec87192d0e1ebc3d987ab21261dc420c885d083a20a400883ed1ba637443f68dd700ae5b6c704471980d6043c6ec810d1b9a03b406b85cd009e375412f8ddf28c23714046856f0aea377438c82d91ba21b9c2b5471983b2115c03687190f261fb400884188e3319743b583d3061d0aae0278dd504be377c0878dd908ae04346e680ed01ae035403585cd004a51846e292c505ae1c64417406b809e375412f8ddf004a51846e2806b1b92173c15580d501ae03b4086810f258a37346ec882f05ae115c38cc9bb27f22432155c04f1baa097c6ef806b1b92173c01294611b8a01bc04682ab0e46373412482e70e3237640758dd708ae11cc1f68ddd08323f3c3ae47239b92013c12f8ddf004a01bc04682830e4603ac23384231bb11c8e12f8ddf0506013c6ea85cf28c2371417682f31b96374483c8ff310510aae0278dd504be377c0358dc90b9e02246e6865d2d8502260278dd504be377c01294611b8a01bc046824905ce1c646ec80eb1bae0a5c22b847307da377420c857521261ebca2f406ba8c2371417888db264a4ae498b96b91b9600846e38fd3012a013c6ea806d04be377c076810d021e37346ec82d505560a2422b9466809f4bec12f8ddf01123734035810f1bb2197476c802500de005c2e685ef1b920b5c141804f0ede1dcc3ac87b504c608b41178dc700aa00e40d3c3f107f2374c4678dd6809f069c6e580891b9a097c6ef85ef1b920a0c16b85cd00d6043c6ec865d1db251846e28723061637041548881009e371a440c05521ad069e0448dcd04be377c2f78dc905060b5c2e6806b021e376432e8ed920f21d643b79685034d01ae0448dcd08e2097c6ef802528c23714037808d01d60b4c17882ed05e637246e58dd1050608cc03585cd04c61d643b7914d2d6101aea308dc505e637440ed82ed1b9602540448dcd04be377c1788dc9050601ac1698ed91f7a376432e88290ed61fb422a906e8e4751846e2801710521c8c6e8482f85ae115c2e796870f5e424c3ac91a884bf097c6ea946300463fe212fd1291b9a38c48528dd9052e51846e284151b82076403484571112376c12f894b2732429c6e98dc711024254849882f10ba372413d9048910302544408dcb04f637242f0932484bf42946ec94611b8a512c6eb846d082a370400b808d04be13646ee8a910126370ca5c8527243e1592548d4611b8a10546e090a51bb20a5c8948dcd1c62115c0ec8069212a424c49f882f214e372413d8dc684bf51846e284151b8242946ec829722523734718845703b236348948dcd1c6210546e090a51bb2115ca308dc503b20a5c008825e9113115c0ec817709a622240088d8c911305dc444471988da1c624ddd4611b8a005c2ba8951a1ba3772444c1d909a6097a42ec45722d920be22b912727323fe406a8dd300420fa413985cd08311c86a308dc508ae11b42398dd71bba) (q (ReplayFast.packedGroup 6 0xa1c133c05501da01fa0adc15b20ba35b2121c251001a000c19f84151b82079402a80ed009e34d41218dcd022237140ba932100f9090e12880931b86025c6eb80951b96003419f84151b82079402a804f1a6a090c9748dc502ea056cb75873484870bd402a80ed01ae013c69a8475022e099c3c98dcf06960d5c14487090e161dc43da82431bbe0a3432e9687061e0c2c2b783cd0552089478a86150c3e3b5434a42438482015406a9325048609a2144c05501aa013c69a825f244e0a1c6ef93251b8e4e441344267809e34d402a80d70e02489c6ef93251b9e176c35b834b0d2a14a476a4251867e10546e081e500aa03b406a804f1a6a019c3f690950e02424c133823304a237346e9825f244e0a1c6ef8dc727224c5c134cdd50b9a2172133c05501da013c69a80671bb24ba408a8dc5244a3732128c4151b8207940278d3500aa03b406880cf002e08cc6e68dcf06960d5c1228dc700820a1c448424584724b2a119c055009e34d4088828881870cfc20a8dc11ba2079402a80ed009e34d403380c3031f4fec8fa82851b8e377c0c787ed20f61c04002807c831f015420a8dc101da013c69a800d02b616fc2ec8dd30e0e4392061c33f082a37046e881e500aa03b406b804f1a6a05d46e292e90222373414080c31ba648ec6ea82690006003c8f986828187010c12f88910e02003c836826080d70154076804f1a6a019c0c782671bb2460c001968880ab08cc6ea8055082a37040f28dd103be370c04d807503ce46fc6ee4055848a376406182331baa01d402a806b1b920b5c0278d3505023b6400b808d0556372c1618dd30086097c4488701012e003c8368dd704c211a419f92d304a10b0e1198dd507e208cc6ea8421046611c46ea42ab848a376406182331baa01540358dc905ae013c69a82811db2019c04a9413212a1734382825f2c7e374a12fc0432d11091606182331baa01d402a806b1b920b5c0278d3505023b64033808d08c60eac01280eb05da372c04a8245212a504c38285cd244e123a122c2331baa01d4231808d0756009407582f3048a3742061c0c304be3772061c05500d6372416b8ed9009e34d414084150186155c6e882331baa01d4046845908ba37646eb82f32109030e20a8dc108a608cc6ea807500aa013c69a808d04be377422c845d1bb2375c8429299018618ec8a58dc484bf10546e080c90466375402a8ed9009e097c6ec80c51fae4bea12fc04f1a6a03241198dd500aa01ac6e484551bae1bb494c4233802e023411980c904bd055619f8017011a0554b474233846637640278d3500aa3b640358dc905ae0a0413386ea852f005c04681572369097e0b3825e84cf173c1d5425f8466376402a806b1b920b5c0278d3505023b646e08dcf04be17341d580250dd61bc422f8dd71bba03142c5829704ce374441e91be84cf0a041a082670eb641b42ec870126f600143414297846637642c584d31fc2107c6ed851903a2451a12fcdc10466376402a806b1b92013c69a82810756119c2e788f91136417c6ee92d5018908ce209805500d6372416b804f1a6a0a0476c808d0846115c37585cd0b9e377c1198dcb013a0bb407580711b82097c41d826980ce1fb484a889123061c043ac800701060564130425f83ca09a46e8423380d637240278d3500aa0a0416b84571db21bac2e78ddf0b9a104c211801704be3744179823304d237048f3809b1b86078c4a84269802e02340ef81e703b2370c6ee8dc5232e19a436b81bb0a36067a119c06b1b9208cc04a8457009e34d402a82d705023b640338017011a1fb484a91830e021d64041826102b246d212fc06b1b9208cc04a8457009e34d402a82d705023b640338017011a091484a8759083a0982122c017011a07948da406b85e201ac6ec80730756023401290ac80d701cc02a804f1a6a02340358ddf004a0a34075824508e2375440a847308da09e46ee8dd7067e1e1cb4e84d902c2216c00282aa848b377c91885cd08a6013c69a80550cba0a3476c808d08e611b43218ddd1bae44043cd90930ee21ebcb43875d0ade371411483cd124a0c446e582a9202901ae2f0806b1baa01540468273102a4dba035c5e50f0501561228dcf1b9a015403a806b1bbe0234173825f01d60f54af0425187fe3742122cdcd08e201560358ddf048a50541228dd504a201ac6ef808d1bb209a46eb82971b96027488a91111b920154337835480ab01c46e0804f1a6a015437982df058501560ec81e500a90a5e6ea8251009e34d46ec82691bae44043cd9055052e10a46e482db26fa0c74379833f27fa3702214c29705220914046807305c64ad485a429780d6097c6ef42699bb201ac6ef8269052e097a20ec33f07ff0d04b474355811a36d488a4297848a023404f91111b92375422b829704a201ac6ef804f1a6a019c17380eb00e2370418e8dcb0d0a1b641da87511ba10c7622b804f1a6a0a5c03382911b9e0f546e8875706825a9c3ac937c85270b84b6f426980d65ab2122cdd500d6377c122825f08a60944035804f1a6a09a46e4968b1b8a03dc239846d052637746eb9093012e4c1c161d6911ba10a4e0278d35075611b418e8dd884d309a436a806b1bbe17846c7428992163712134c06b23aa377a122c06b1baa03a46ef826924e601ac0748ddf009e34d404686d70cea50bc15d82c31b96) (ReplayFast.packedGroup 6 0x372420a8dc1000a015400688091b8e5b5cb69400d80260cfc00b8dc9082a37040278d35001e37140ba8005019601540768dcd022e0b540068dcb1baa0eac7cf968d0b9a375c799861d2ced004e20a8dc1009e34d40078dc502ea001402a80ed0026373408b82d505b2372c6e883ab211a0e1438091611b85004e00b8dc9000a10546e0805500d637440098dcb2dae371c11c8390802701ac6e880171b92004c20a8dc1009e34d40078dc502ea01540768241070a370c87e803b0082371c15b825680d7015408a8dd9002e372400984151b82013c69a800f1b8a05d400280cb018e03b486d807b0e0242bc9fb40179b9e10546e0804f1a6a003c6e2817500aa03b400b8dc70082001416f8dd105ae37341ea82db1b96004c1ba833f21fa59aa00bc00505be374416b8dcd07aa0b6c6e58055002610546e0804f1a6a003c6e2817501da035404682b704760e1419182a71b8618c41e5833f010641748474013800a015406b80d5019e013c69a80131b920b5c16f82db258a09f46e68dd11b96377c6e38dcf07aa19bc15b83228027003c6e2800501960154067804f1a6a02340098dd105b25b546e68dd91216030a009c0050196005a007c00500aa04446e682d91ba20b546e582d71b92032c20a8dc1001a375400787012c0e1cbc26c8ddb086e3772007c0550222373400282d91ba20b5c6e491c51f7d003600282d91ba20b546e582d71b9259fc7d9400580aa0344002800d2d4a4ba2006c005009e004c02a8117001a375c007922e801b10546e0804f08ba0032009c013000a003c6ea80c9082a370402a80ed01ae0354067804f1a6a04540888dd91b8a116422a80c502ea37746eb8dc907f2373cb5b8dd102be4fea009c005001e375406484151b82015407680d701aa033c0278d35067e01ac6e4815508aa375c1fc815b022237140ba801302bf4b140af415b800a0cfc0358dc902aa11d402a80d1009e5a9408b4155882a370402a804f1a6a376497481151b8a203c6e6406b801e375402a804f1a6a01ac6e380c51bb24ba408a8dc51b9a0a1c1b282412cb903160078dd508b237742f791a280d7015406a800f2dc23752007c4151b820154027845708be3764974800d818a3772002c00d001e37240028017acfe10546e0805501da03540278d3504e209dc8228dc7050e0a2c6e68ddf022a04442f28dd91b8a37548878812800b003c6e4800d082a37040278d35000a05d46e78dc5069e45aa002c00504a21c043b184151b82077c6e1800d001e3724b3882331b9a0e146e58fbf04624b9a002c00d001e3724b3884151b820154076804f1a6a019c83a8005008241ec6e3833f02b5003e0278d35002e371c117805501da0034007806b0e0241b413081550ec6090c6e692e71b96098c20a8dc12ce20e149f381df1b85055600b8dc7045e003c035870120da0984006805501da013c69a806702aa59c43f6406b802e371c0278d350082003c1334017801e10546e0805501a2013c69a8017031e05d46e292e904ca1c0412f8dd300d61d7c3ac90550f3a069c04a80971b964f346eb41a7809e34d402a84151b8205d46e292e904be374c0768067212a4e0c14b8ddd241637548c0968880d7003c02a84151b82013c69a818f02ea371497482650e0209a43d581111b9a00346e783d725da03b413182610b9a0cfc0aa815921e201ac6ef8dd50cba069c2124269809e34d4003968884cb00340278d35082a37040c7800f00aa03b4033906d2ce21fb40aa81df209a59ba0c7c00f001a10546e0805501da013c69a82431b9a063c1e682690e0e1c24132874d0ee2371418481d9073a4282134c00f04a109961eb8dce831f003c00684151b8259c40c781df03ce370c6ee82510e0241b48b2833f209a1db2128c05501da013c0418d34831f003c0c780548487003c0069671046710546e08055022237140ec818f81da013c69a80670fda1c04041400f801a10546e0805501da035c0278d3500ce0a046e68115022237646e2817503b259c43f690950e02424c872818f1ba60024002907b04ba202c007418f80aa03b4027807d1a69003e91d8dd4801b10546e0805501da013c69a80671ba207940078dcd022237140ba800d1b920d040c7400d801e37340068dd10187013c69a88091b8e010402a84151b8204446e28175022a37640f280ed00ce244c6e596a70e0a44da007c05501da013c69a8067082a37046e881e5001e42543ac87ed0e02030c6e483410bc5030e006804f1a6a030c0208dc702b708e402a80d504e1030e00684151b8237440f2804f1a6a019c02a80ed001e1fb438080d5293a09a46e3400f801a374420a8dc100aa03540688017012a025c001800f1b96375c0618dc7047622cc6e9823302b61c048368243293a3722121c34104c108ce02a80d5009e34d414082711b91056e02a80ed009e34d400b808d04be01ec97482648187003420a8dc11ba2013c69a8287018637241a0887c81875b94006c4151b8237440f2805501da03440278d35002e0cfc0618dc904a2025404b800d1b96375c12082431ba622cc6e382331bb24ba408a8dc51b9a05d40ad4233802e02546e58241012e375c02a80d11166371c0498dc3001a000c19f84151b82079407680d7009e34d423a82331b9a045c0ad92ed04d21c04396923b1baa21246ee82898b12107a134c04f1a6a))) (q (ReplayFast.packedGroup 6 0x3672718c09321fd2fb6268896497a32fb42a78bd09c0b151c2a28cae9bbf0ed41c44ddda6da4944af649e1a1ba0dc24bbc1dd03ce3a5a4bac39b13c125ce4b98ddd12ee13944ba4ddd89ce13cc61b497392e630b42768c329bb7580c0024d0da6a634326ecc09505aa42526ebd4a9198213ac4ca4dd599f2445c42d4dd3a95232b26e8c6b50ab21ba26e7c6072915371e6e38ba69b9b1a6c2fc86be9b9728ac2fc89cc9b9328bc2fd89cc947b03d451e4dc78bf229d26e2cb8f05a1370e0bb8d46928325048fb8a3f026e2f325e5c0350046053a51ec44908aa1bd24d0c7b9205525ae4b58a3d027204dc5e5496b934224dc09e896a9b830ca41644db59c8e599c74b4dad8736284216fc2df05ba3cba3a9c37f0ea536ae50782091451363609590d089b71a7424c85450d7a584426d4d2987262ea24ddcd091a510cd60eb89ba80ab044c02a4309866a0c2233fc1d70cfd0d8602183609af707f4b514d6d81fe397a6a8c095269d34d607c908c960700cc5814d3185024c2267cc45b27dd33be22396c8915f14ec4574c9588ae46e200bc115002d2cc60778b3091ef0c6c47b4c7f807a43ea43ac17310e921c6267887090b3068c42c46658d7619925e2c62b2a5d2ece29b9266884706dc2114b918c4a47625c7c10924712dae1e1955e96c701bcb274b61866a51c2504c62914112c0e00f8b8e95f705cc6bd46658d3219923c3c7872c912b361999588957b0fc41fd84ca955b328c65d854b19612a46082923894970414a0e42518a4e094251cc05f205d26ee0789584935b051c0a58061253d25960ef8f6692a30ab47c84569824215a24a5c2ed0c3a495220fc6890d22107a248c4f5092240e2492c539252d248e31592008a4b1a4c34595c10a4a3fea486c273263e16a42e2490ba176506a484d36906f5137635793a727fe0bc6178949c8937125434e84ef0d8259b440d881910461ee43df87eb107e400c26e849b0af201340ec816f027e03fc3949152910322049d348f986621a52440c2f11101080610086f4849709b412548d181164e6426648af89fa131a44ac4fd02ce04840968d32912705ac9ce9500911b14f48e092789117542c1c54889a5e21afa443c53d20492206239865490fb125c815851310af04d4b0248498a7a4f72420c6d3157a1b2a41ec6af0c021b2a41dc62d2ca120de46883e480ab119c02a482f89da58f240ac6bb0a09204e29d9348901f18046dd47358e6a1fa67cf83888f9327342fb8a2a8f8f1f3c0b647b399de13cc4d6479b8c420bb432b47878f0e13b42798c948f0f261c27289888f07292c3f48c988f03164c8674773822208a22d8c5b114bd1dbe12e8159068d1db656d839b13b91dae489875f84ee0bbc1c447578bee4d8a390c2a5049516c656d875715e604d41cd89dd0b621d643af876d0ed61de43be85f30c021ee43f78b2326c62c9431286d72ca2480429c8b2116362c7c390902a8b632c64579868f0d221a242d185a5263622345918b25037e066412e86d726922c7c18e85b1164e10c42fb8f4a8edb2b6c3ab8af3065e1d643af876b0c022c8c12e86a9068e1d5c579894902b22c723b5d40b29161b2c357864e8ebf2b6c3ab8af3073627745768b030ebe1d942e3475f912a224c36286c90ebe1c8c595476580c21304800814c8ebf1a942f986010d922c8c12e9455073e49e495b875b8c4a12da3acc6050ea11d5e5768b0304830dcc19883af048254023a9c36b06da0bbc04447518c5217123a1cedb1d4605d46c8473585de09e2399c4fd0da51cbe21893730c151c9e1c989448e470ed4334c6692b81111631284448e432d8c58d471988f22c62378c049080e248c05346a383fa1b9c35181cf08e61bb60cc856c8db7076410646a38a7214f4a3b466b8cd61b5a342c17d12311a0e0be91788cff05ec44346758bc2236a334c3e11c0e0f7a328cdad089236aa321cde71d7d188e07a803d1d3244021fec3fd0841187e0ec94228c2b28e430a8139027a259230ac99f026e2f122f7c1050171030627b87c70f921e4c3a584170192030410645ed88be15cc2678417288613da2f4c6b30dd10d861b088568bcb047439345e388ba4b8a2edc1cf00b207322abc05f00b60742247c2a12a620a3ca94444fa2664ea41c444298246067a211c12303d6067a20fc3fd084910761cd8bae882b24241128ef088272ecc5e84401ac5618821ffcd091a610eae627839187262e8a1b2c04901e2069496f818a86af1a8ca6486db256220dc0b793e886ab49a42e3434f8c4e0a841674341a6761b5a18ec40108850c3e302862324b2018c8ec430b876a4d2a184d501256a0ebc094932506e10b6e315831b0cf50b0e31a91b6855719fc2574297a02a4f22134c0350046051a133cb6b16c211e459a4265813e11ac97e426380d201b47164261844604441ef425f9a0e152c68b425183ee4d0a122cf1b048a38ac0bf8d64848b05e40b98d5084870c6c1ef42418d6208ce9ce836a845f18ac24541a78862113c926418f80e609120afd04b1d1d056e31685c882ab14fc94b40cb95f60e645be40c583fa15aa061c62705421882046c6910d120da2035c45903d21fb202ac2f32601013e22c80f50892143c0c587450e821e9438984330012029a00bc2e70ce20c9a009c0ff23d5003e02e8e08801b193c32b846d0c410016009833f002e) (q (ReplayFast.packedGroup 6 0x448c55048c18a8a242a454c885113f28ec507488587260e5c4f6487f98920e4c5ce487b974e0e6c51548678ab223845ca852e90a338a471947d3a9d21f4a425d00f193120fe01990208cef0a84abc80c28ce7103c9bc84ca8ca302ec9ae805b088915262a496448c3306641c644d58a6a156434786190a5508d61cd8a24829b375c6e940dfab821a2c1da85e92946574c29a95810a5503462ac859680eb006c5e3926d053a1292039c1eb036e0882038c3d928b501be0888a1280534ddc0b340278ca234fa00dc84b046a4eac00d802700de051cb288073005214ec26a821d0ce61672037c8eb09aa01d49d580d106e601bc06f887f120e2302037c07527be01bc9d580d106e64eba037cc6301a100a601488eb09ce2392014c01b2756034403a8027029a13541b98235005201c4037951f01be08744288e2f1a9e21ea039c4d52756034403a8373046a009c00d86cb0d5e19dc0a6888500e622a49eb813b209519de06884d527561b2c3458235004e006c29d8d33028e594410e94110b3901ce26a93ab01a201d41b98235005201cc038806f004e006c25484e7029a547c06f821d116e214443d8e2e89ab01d49d580d106e608d40398071004e006c27e86c91096239444f887f11d623040a6813b02b25992014c235003600a412b883b201901d603a93ab01a2009c00d82351e961b3c26a868b043a051c699407580ea212a26ac07100de057c42540e387d2101a070c53b0a09037e9d5807100de09141ed951e81a321fc47e80e111ea037c06893ab004e006c44f837b029a0e6c7c8821d10cd038642580df01a201c40378027003615bc284837b029a091206fd30d0c5a480480640d1a76a212c41f8235120223ac07180df00e601c4826836701a215b4a04900c81a314ec9d58e4d113e009c00d904f11e2153c0688867028e04dc26a83db1a9d03469d580e301c2034410e936b0dae0f8c1178676a09f14ec5d993c70dad41361d793aa907f239427993ab0a0a23aca0d881b0f7220fc433904d043a08d2826c07100de009c00d814d2a3d40462a18848a01b530c44f4e8b89d24032727c25d0bee4aea483c159120d393600d8029252e095a715d29b096d353e039806f1c5639346a6827b1a9d393613e82871c9d38ae039806f1c92352c1408e4c9ad7393c6a7827d1c99241e038806f202235aa463c1391c4d01d647288eb2756034403a807100de009c00d814d113e08d47c88245027608748a38e2a910b22144838e8b118d412e03993df1cad3a2e9d5807300e2009c00d81591d564f7c825807300e201bc0ac8e8b1ac1412e10e8146a0930ee41b8503d8a6a4a6a81cc537250940beafb8e5ca04b358413d8d5ea02301cc03890651d713a8613e8ea09fe7404427e868b1a6535166bf81af1a893fb608f8fd09d2f17d474b4fd78a1610f27e8c50b03153f3e26c8eaa9f8318b47e34fbf89d2242a7dec0bd00f93ece0ee820c9c5738ac73084d91cc9210e4218eba9f2b13046454f9180e201bc8c9884a9ecf1abc3674f4b89fa08d21d0c3a125593c6e29d85949e2b0a1c6ca480d843220325f5c06117d53bbe24e8fa49db304a496081f32b5d1c8e1da95e10e452b7e348868d0d262b7c2f84ed7a64a526a3f1c7570fc61982761c6cb0d12171a41fc139107d08e62d482390b893afe22488009d1f026ca714bd1979e2f445ee4e179c3206bc77a4de9963a567458c485d814600123c5c44d00920fa442e878b0811379e62b8b7b87262eaa291c52308d63b5255fcef31c2e069476b49fd83b248820b0c4d902c127e622a844908f6430405449eb8a761332430cfa10995217e24c8c68881712ac026840a8efb1a54252c4a5094600e2321cde70c8637a42268ec28ef713942778abe8d5316740f885948c8b3b4470585c885571ee4155432d865a18c4320877c865b275c4f582a1298e3a3c4f483a10d4a1b74419877b0c8a360c19686a90c5e27e45bd89c68d53275c15086451b060cdc19c8ebf0186189c42f8c770d5222ccabb464593ae3afc3228e8f1d32030c150886110be0f2c0758389071a0ce419b819f087655240568255069d191632286350efb1df44fe4ebf9d1e275c15086910712360c8b14e9988da030a747c9d705420cc41c4839f298e169474795030d321b74419881d1d3227f499f89c69d3318bc4fc8dcd138d1df64fc865b1d3216943be4e998bee271a3bec9d701861aa64eb89eb054227f42d289c7060a198440186a91f521904a63951513d20cc4a9586b724f64b1c9258fa48d5327ac4fe89d718ee271c182846d0b4a027c42f89f90efa10ec35495031d2f1a6c4444c77a8ae0d3c222810724711df62d282a104aa094c5fe8be9007249ec8bd813118ed1aa64eb8e97065a0e5c1c98e8f13d2030c15086271d320e341cf8ebf0c8218c44fc89fd0d523b641f98eef138e097418283430cc21be43be4eef8be62e4276cc9d71d9f56fc0614ebf872e0e4c4fa89e90856531ca8a88310fa23afc4fb8f9d13e53afe1cb839313ea10ac36b853b13f6125ca8389f29d330e5c1c989f50672061c1c194b929a6531c85b89f29d2f3a3c06182a10c4e49ec1c48d8305e61b5c1e585210d5a3e9434a4e8f81860a84ab686b1066254ac9258fa524f536b6aa383931b59397e260814a9b7f4afc6df4e4780fe31fc01f80049c830a848a14d9d813a) (ReplayFast.packedGroup 6 0x9bc80a8325263a059c6ff8245129147462f995c7239b0fc4ad35189951617ec62b4321a0820c8232ac5a3081e454a190c5a30d6e56a4137865482c305844098320a2f717e464649a38be62e1c01285c30d1e1a244d14fad8a0a0912788c34d23f537166e285ca8643058419086bb005645ec78895e3115217cc8ce84f31f5a41ea8bdc6290be649f42d1953522f50c8631485f3239a17cc0b086bb005647148bd83210b524ae42d286890d22275c76c82ea864318a42d492b90b4a1a24348835b06e20c848c4929486430f54172832118f6121487051cd806e008c12b8b44a38b492482085f30b4645ea8e1c633271502362d482730119470617182caa37f035405a51b38ac609144d38f82a2f718a49d691b30b8945d625a8694a06b46a4090814700be46d23e1d2472ab105860b086bb0829175682c903486b3274c1664351a7962a2a0b0c1611e221aec01586290be617541ac87c3232245ec1a8925b238245d28bdd19d237e1a4434485a929523eb48bd51bf8be618a48d393ad0b8a103ca548fad2a3e496c80c47c38d7600ac0b0919d0baa0d643e18b6f0be646fc8bac629275a1714207923d028e4a1c0b380e723864e2c9b247c38c5217cc8d3824522ea46dc9d643598baa17cc31491a702c2467478886bb005649f44b387c31f5a052c8c8951f24b60d641a68695238316a42d291c12569470e073905921c1470615382e101aa3d7a8c8c3db1fde433c94a47c396de4704afd87c3238257ec2f981610c5217143488689232147062f981610c52170c8dfc6910d1246fa8c1c0250be646049d680631f22460c1b851818d2246027d6c39f1f5946fe2d49191875e46428dbc4c30dad45d63489174a36b00942f985cb0b8a46be207904aa2e71a448b951a99b4a398c0bd8ef0a34f429c9cc85caa33b24fc2fc898ea3230da4139831707bd460e3148239257146062d4917ba5720dc28bac68906b545ce53185c496df36c401285f300ab0b6c02a824286b70db41ad836a882b00ac454435b8472545a0b0c629004a17cc35b95752492168c03191730d7618a40159575249252a4283835b00c6168c35b833f0be64a3c208927d20020fc40a493a7258e0d2c1af84151ee63dec7318ebb02c22dba1add5752492018c2d186b70c5200942f9835b22e72e1c8b6d5a904da454a1add5752492018c35b86290be6104493e83f1274e4b1c1ad834b0486298a850c6b52b2a405489b43c98d6a0f24850516b872655aa8b4c4a50a65459601285f30c56318c33d516386620ebca8092b5202a4e749e44b4181a62d028b0d4b12b510a5e19883af2a024ad4a858296a2bb127434a51539216413255ac4ad13f52ace55984e915690ef61de83bf01d508ce1988232a29b03ac99d9262a297493c26351458d32151c4a749a39472132a4b0cb9f09cb139427989608f671ecc27284ed1345450e2158bb28937152c24d513b875e0f82445c88b06e108ce119838aa25b0cc4896838aa26f0cc4acc83c1225b4e741b8512b88e64152891c2d900d54486090836ca23f3e4434a4bfb97f644761c98b729097212c643511994be0e744e6511787362ea288ac5071f09444e23c8c8ca2230dec7c2414182de0502887c39916e5404655685470a9e3292446c21d267a2234424461fa022503a020c0410c3d44261da86312b8241dc7ef81f724b62c5287fc9cd073629d287ec33103ee0e2a87dc3310c56248c1c4838b27da4c94a858370a1e30ed435a9369276e4ad2877d5711246289a86dcba721a30e645914e2b924614fc71548c189d22302860c507250d42fe59490bb87322eb285ac399163942be1cd895ea15b28141cd8b729ef30e6c5d54f6da31e26b27b5c1ed02d5384606b80e70441383e02e832a8c33064480642198432084c7ef8d9d0c3137562878dd49a873db46a18449088e383a6a1cf6b089a3842013c0271a86111c2268d409edb384c7bc844b1ed942862ae86e8a13f576c374509d975a257c2768ba082c3079c08d8160a1330e6c502508f873628a2846c8f52879422e1cd89cca10b0e64593508194460e6c5cf507d863e086a83dc62b24b63f1c16d5079876a57841f195b30426086a6fbcdf7146141deae295c0a0eb1494a6b852aa0e70e6c510506fa0de0e6c1ce8adaa0df27b4836c39913b9406e908819f0672406a06fc55901bd218625b89d68037006c4304d9d80363672747c01b1d1d1df600d877c894b006c252472380361c8a51cc01b1471343600d8d0ca0cb006c9d2405580360152446c01b111919a600d866886ab006c1aa42658036099210ac01b042916b600d85ac8587006c161505f80364212007c01b001d417600d92ca9167006c45942498036092282dc01b2321415600d943aa09f006caad504d8036533a825c01b24d1287e00d8a1ea043006c8954be980362fa2806c01b2bb13f9e00d956091a7006c46948998036226210dc01b0435381e00d8e068a3b006c28e4e09803638227d0c01b23853e4e00d90989f23006c9a94f4b803658825fec01b17f9393600d8f929c53006c9b34dd780364bfa6e9c01b25a5353e00d92f49a7f006c9814c638036444a5cac01b247d28ee00d91be9427006c7f340eb803603aa01cc01b0071242e00d8fa0920f28c41cd8bac92031fe43f848fd8ab2592a47ac13d0272257a478c1992b3123ae1c98ba491cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c83c426f82c609ba6f8c359059534ae0b18d2a9bd30b440588b449b97058c3bd906f1b93421c25b4d2b9b8e09be1cd8dca834f023454485f91831058e13781a702aa058a0d3c8a9004a09bc0b1862d0be607242d18b8729ce242c95285c317fa1a5469586b3034d34ae4d5839b1b91069e202831b05b650347af863908ea433c08484bd098652940d3839b2bbe37c20d3d57121de28b4510891b034e28923a9c10505990d6e6958f5e82c72fbc04686bb0ea637140b186b306f61c8a0b1c26f0d760d6c8378de909c24274424839902c6150c595883127e937a6137835b20de1a7c360881b1356058e3e88775043a0cbc1cc816316562c946f493bf163d3d5e9fa860f0a86450a3a9c08d06b61d4a6e2c4b720dd340e29d9296867b1564ae84163843a14ec2f98135028a0cf412695c702c610344438597248e2bac2328cf70ad92dbe35983b5162a037c4d1d5c103ee406a266c10913a50d6e31b86bb06b609bc35d863700564924aba840f0be618a45c380251a064fb47fe863b24aa0e241d9923d033d09be1378b6f0b4609bc4d185f313563c34126808d1b8a17ec544869f099a24fa6e2c5a31e1a093460e869f099a264a5b7cc9f0bf62a5a540c05d1285268e1378a808ea757ac60e44cba18e2f8a20ac6bb1ead09be13786bb0c6e10521adc02b13ad09be8e28b6f011a434a093c21d096d02ee3538a74811b049c35a808d01761894318826f0ef50c8607295c282c700942f984c102860d5205dc08d024e1ad435d80250be602ec190862d039209545c3826f1f2200e4485877b0d2a248c95c85b90ea6048426590390a76058a190c1270d6a0c843bd80bb0be6168c82095a9202a5652137c5a304dd0c8605d808d2b0e049c35a808d0c5248f42f98a6313464a940b1c1270c6e467404685f30c522e1c85386b50d76141ca54816306fe089481a835a82c718f431b86b507724da47f891828177023409386bb004a17cc190877b0c521d448da868f0d2216a431e92b90176248c3a9816322ca318c6e240bb811a0c843bd8629254a0234190877b0c5246d435d81270be61d44348868f0b524ae43a9816302424e7431e8bf3081e2e1c012850729524a1c7c985650176372c9b4837f264d401e25c93489c1f16e48ba49a38a6e45742dc89a293c34e749d94989a342191c21e4351a64a2622046c127078202341a8877a86d340349c743518b460d4409386b50d7600942f98e0f13c2170c803837f06d2072419892c720ba04b41b5436984ae298c1368368a00f17cc2d1802513c2170c35a866923f60d2c6ff49e18d6a18b4374923d2082095c7c8826d13c1383e09385f304aa018c5c8864d24aa56520e9c05b00be074a1a8c08d06a21dea6ffc5a3274e0fc4ad443518be6571cafd85a31e1a522c093864d054e5652046c1270d6a02341a8806312b30cc48fd408d824e0d4404683c112b134ae08482cc92b3049c31b85f3275a18fc35d8958811b18fc31b86290d6a17cc8a083b926d249f411f92b911f200942f98691011a46044f081fb247a415492d907b23210d46093863706a2371a4acc37f01190d460938959024e18dc1c9835092b317cc31b87510b524ae43488bf30d6a0ee49b4900113c117d64ac85f48ea71ad482487528cab103432a44cd827613cc1db416186624af2093c1610ef6058409384cd0c5a2a064d586a70bf64212353c39914bd13362d186b704df00942f98b870b8656a41368654824f05843bd81270bf60584137862d175617ec0b08c9f1326334c59384f302761a6412783b684df058409385fb175617cc2d18161024e17ec64f899319a613cc09d869904dd049e0b081270ef50ede360881b0f721dd4a84833c84df1b0440d87b90b8610142594127899a09bc0b086bb1356049c1bf83b70daa422c10e86a721b24ad21dbc4cd0b4617cc2e1806324fa54d4208412782c226ac26685a304de17cc09385c30c5a422c1c9923d23124b8493c821d076e250a093c93f099a429c2d186bb024e063e1fa9534824f00940318f910d6e17cc82681271502063c0968fac95031adcad44127824e322a266c6bb15020dfc2f995c70d6e09bc0b089ab2b76422c2d18f0d2b8e250c10e935909992a062f995c715024ffa266d3ff0daa571ca4584cd0b312a061378161135656ec1c991892116250c70790908beb2a042fa8a8284df0584137877a95d3171c2e5868f200d2ace07280d306490ede1db8ae907c926268e082729103035486f477b8d7651cc55185f9198d0d7e3bd8ab284df168c01285f304de18b40e485c306be2e1c32a435f8be6168c137862d0b861adc0b086bb09fe469c440951307e20fdc9d3834b06be09144c48997130a26344c984792b6d220635d84ff12ce17cc137862d234e168c786825503921adc01280391f224134642877d025a04c48d9950106fd1336905888084df1aec28385a30d6e00942f9826f06424104ad4826d215219542e186d509990c862d186b7004a17ccae3840f081a45b2137c1610d76168c35b85f304de429c91e904125c256a4136825700c62e44190901501ce059c69592b506fd34ae0b089ab0d760e4c80a8507048a0e6495a894684df52a435d85070d6e05842f995c704de0dfc69583f107ee0d2c9d34d2b8be6168ca4586b722c109be2f995c720021adcadd9399291647449d38d2f1a56) (ReplayFast.packedGroup 6 0x378262dd0c719b10fbe1f78e3b1ae605c47464b2f9bb6392a56cc3f72881293656c838a9303316c4c08209149928768638b2e9303260462d8a1c98fb03941538d828c87333c6488431197107e60fc838a804f2e4c01381710c8509e6074827897ab11cc2b649b9937224da578cbd515e2356a63ad0891faa121433d4c6fa582260c1d444a3833214e4251843b0a6131b6074952488071a2c34484029377035406b8656864f0b9c193425f84be26ea635d483059531a6aa7853298b708141018c7c98171a3c9a3890a937326e41038980980f03940698326980751d4296425f84be34842a28d109377097c69643ff9a120ffc4dd85451a29238628488e0980316742cb811523a62ffe232848a94bb3a1452e8dbc85c70b8c9c34bd59b6a05ec0ba8e329737351446f4b97a7161e6a5c9ce7b1cde39b25bfcd4b04f63532589c4c50daa1722584ccd1192211e46604af1acce35ba576c993130a11e44c64ad9a73a0d9a02ac0551b612ab67a181791d452a36a9d889101de384a52bcf811ee2113470c4a1ba17a4b3c1f149d993b24f946c582811e2d276679a8f151e1525fe4bf8281205d25fe72b81711d5525f67e3912e80ab4cc402a42af9e0a380c1578f2e92df147c34a4963993a333a404c809208a0f7a4aec0d501ca088a48ec2b72bdd23ae11180e50649227e8088aad1c0a330a44ec03f007a0012442c0f70421219e232859690bf0454865484591ae260c374482f956210c456248158a6a219a333d32d0ccd1ef613693548e4f0b9c329436daa2e0db22d6c3c11ba10aae24e82ab07e614c2281d2c90b5a413200dc01b284d034629a80d089eb172434784c88037095400d44e99f5e36421dbc9d9178213a45e1437d98de217a155c49d19e60ea20a2c1450556140c1be4145828a13b415586bb163a0e6484e42ab9152051415583b710760e4c6008962876f0514155862d2ca213d447542ab828a05544be4145828a2dfc0a282ab1a5225fa155c3b70556051488b8a1a876f051469442ab828a2ea41c9814514ae05145d4862d0d3e05546369519277231d20a2c145055625bc1c9895a85570aac0a2832397aa2bc45b842ab86460aac0a28c6886470aac0a294f716e10aae155814522390aae0a28b7102c60c8c31686c310361ee435d815517fe04ec15583b7096609342028c070df7437c9ff4323828a058cac38b7117fe1b0c09d881b05561ef4acd8c02828b0514442889f028b0514ab283228a070e543934413936e11e44cd437d928e0e644ae432392f605160a286bb06fa227428186fb08260c8c4178305102a3d72417c41314b51bee0a2841326e1140e44e81450d760df4209832329b2140c37d86bb15b20c042828f5c8df722742098a730a070e6458386fb1611104e3169651113a2a3448e8163028a2eac34f86bd10461fac42295f50d76140c4178412908b211453f4a8d8726247644e86bb0a0620bc626489d913a0554576489d828a1aec1be893d123a14fc0b1869f0d7a20843f78a8d0eae2c4c44e8b93252e0c8c56c9555297e0c045c684751736056469989831d612c4e0aa8896951b4a5c52d491d923a2e5a49ec15510c124761cc815516252116104884514ed051645490871239050e0a281432095247643086bb06fa055448e8a8d072600ac284893d0c6e52447a1825d174d2a3648e86bb06fa05549248f0f04ea142478e8f43127a09f413d8da522523d7249ec39314e9247635d837d02aa1a7c48e93490a7200ac28486372922302c49e8a8c98173d0c12e8c52923b492435d816306fa055434f86bd10361ee43148f0f04ea24749a485392bca302c49e85091e3a398c7a1833b151f09745c9493d927a29cca8c8a8e98172a346358c5b04ba3cfa48ec155026a544c3e193490a1214e47bd8c5b2056313a417c6bb06fa20bc87792c111ba24748ff4c07980e302c9b68ddd10420a4437c935b059531a61cb839313d1316e62d843118d1423647a908d13d93bfe7428dbd02f63bfa877c82f02d623740f691a89bd70efc87e40759bd601d226dc4e909b525460778950a09f03fc8274ecb81fe3b2a19ec68d0679363629c9282960700d45814d1b86ba36320e2c1c5097e052a469cd1b11a514561c38514a1bf55d49954b6b81ca2daa3edc1e30fb5422e07a944e89bb180426e490d85c62432311c4490c4517960bf85e4a0f703f4b54401383ba004a027c1e3009d416631394dea09f115c8dd4ecb83ba4d426a7c62526c9319eaf0904e97d357845f44af187322bc2470c9671f090cf6349833d11c112ee34a83f7097655fa52ec1711d950f0e1e283c31a9d217e42f8c6694b7297452d5055876a43a2587d16b161e55aa699c64b0c9a0852250c16911ba1284699504982d6235c0f683e0a06b0ed42f44c2d982e13bc2748c2ca03730fc2778c3093bf0e6c4ef4ae7873a2b9a7fec42b0c1d2766277955284df0e6c13789d8935b048c4d64fe7aa1a0e6ca704de9833645a21acc62b06b223da6e5cc63056e360a685c5a11d2525e609d897884bf097c2a38d0a914f125c45349c587360e644e24dc7988613bc61a426f8732536a0d3d0591fcd058e0b1877b02c6371c0d3958704dd069e0b181a70ef534ae3168de8834f372c0b18d2b210e371caf181630d7600ac9a485391ffa596c2fc8163034e2a8454d85a12c293ff61c98c531fe3)) (q (ReplayFast.packedGroup 6 0x20442d1862d10d621f40d589b32ca2125c4fb8a1d19c230cc66f4a1d8d3e100413786bc93ef34646198d168f4f26cc0d5861f0c5a100434f86bd2ca2206c3d3892f13ee101443584010d3e1af440d87b92006431c66d840508021a7c35e881b0f72431c4d9886b0356187c316965110421be4afe8cb093ef321c4258ddc936706ac43e81450c3e18b4272886b2ca224bc200869f0d7a206c19789b3080a056c2cf86910d12168c408925308021a7c35e88210fde287424b8d0513ee336250ecd2326c634724d9c4010d3e1af440d87d10f7228744d98d0119ea33c42188f9d19d526ce76f90c71365287662d8ce293ef33d4678900f228921f60d5828f0c3d21ae30f8837924a06aa30fc4e5073227dc0d584b7028a20dc270888708ea2cec42495d70a861aec49794d5267a139434f84010d7e206c40c87d10eee21f450e90c305ea42c41cf83b124ee187c4358d89166e10c45b4487d96ca2ccc59f88a716a920de35d81ab125e27dc0a284b729aa2cec10e853d09ca1a7c20086bd0732206c41087b90fa21be453c8a1d14e206ac0a2821d0a7a100435d887d0a864dac23a883694f32d945998b3f10ae2d52538c4b1168528762588b5893ef06ac49789f1088a101431284e5080228749dc89f6943b0e6446249f78d3e1af41cc881b0f7227dc538826f143a2cb2538cb3f218e2d524fbcb51167927c63129650925f06ac35d892f051e05144f7c31b20f200aa497c1ab0d761bee2288dc88aff421c0d544e58356139429f9297125d13962728ba90afe06ac34f8401125e20ec49283b70d7a206c3dc89ef0c5a1aec5dd8bb1176a30cc8638bb9080a1bea4f7c4010d7a206c3dc87a70c5a1aeca908ba5080a3814265c4cb179124be27281ab096e15fc27281ab028a100449781ab13a31aeca6a492f828a087449749cf979222e45e64857abfe215c81549c997c622e45f3492f975623de45c8bae8aff18a40d584e5028a1aec2bf8bc5096700ac88384b2917f119c899457f89ca37240d544e58c4a1a7c0d584010d765944272845124022f245d88bc304de4cfa272c6250356594435d84a921921aec0d584a908a21894b288445080a1a7c20086bd10361ee486393b917c62b5c1378bdc88a318c4015426fa5de57f20d5c1ab11ee09bc7878cfb0afe2f1490b8451249233ec27289ce88a30e6c22844e5863613922bfc8f704de24ba228c1ab11ee09bc7878cfb14f215fc497426f917e23dc22881ab24923c3c13a8cfb0d7609bc18d8bc5242e0e6c68189c884df22fc228826e917f11440d58a7111ee3c3c67d89f10aff2f1490b857e89670ed492d445195c6114425989ec8aff0c6c92484e584ea1aec68144b388a229d42008cfb0356114447b8f0f09ca492413a86bb09660c6c5e292171a0512ce34f86bd10421fbc5d4936315cd114667d88f703560e6c9248f0f04ea1aec836831b178a3ebc68189cc835711441cd81ab1755114651781aba15a06ac1cd88f708a2288a258c6bb06f622fa228c1ab0d3e0e641cd845113ba18b4aa28a272a3224ca228c1ab07362884200869f0d7e208437c84512bfa2742228c1ab0d3e0e6c83784010d7e206c3d3862d1bba11e451441ab88021a7c35f88210df206ac22889ef2bfa27da228cae31752100434f86bf1ba206ac2588c3308021afc47b839d0d7643245d385a308a210140ad8ada88a3208c3f5881b0f721e9c25981b1036a11445db8b470afd114651f84508963208437c89d12bfa29da0d5c1ab13da0e7435d95210c5a2b6a0d5cdd10d3e27b42028ae3173a100435f839d10362ea43e887b915b618b4aa28ba3092e57fc0d584b09ba323dc5cf4ae3888a30bc8374ad79762431c5da49f595c60e744fa49f1a9b62b5a4e8c9d114fd13d6548836f09e923de35d8cfb20de27c447b8913178a3ebc87f831b1a0527c66e890991ba241cc200869f0d7e206c3d3906f0c5a374487f89f1211e0e6c5178e0588f2377635d8ddc9ba32dcc4f890ff19f641bc20086bb0d3e1afc40d87a71ba22e7431684010d762eac51f8ddda1860bd46ee4de1888a12f494d4ddd85a20b2c0508faf12261144aae88b69ba32f1447b831b1f5e244c681c37b158d27461cd89d0947f2d1c5d2483786f620da500c21f058527c6681906e93bf189495249458c5a1b5c5488217043e0f5c0ad921b297913ce49684f3125f277c4f8492d925e0e6c1cc892c925f25141ce892e927324e45008edf147d37062ae80ea99f7051422289d7185f416402e834e955707dc0754721866e1c82554caa9218e2aaa55bc60d185e33ec9ab8ab69b7b264c2798c9e8e43522c33a872097174c945c54db58a0a1e1c6de8f2b1ec936962e394290b91366eae583d5071110062f9948b02c50a7e14f84009b2718942d28d089b17412c3be40db813a026406780db1b8135cea778d4a9ab7034c76049fd9e0e364c13d8d9a85af3d747b98ef11ede3dec7a18e151d760b5c036845b13f9155e2ab96009a97192432380ea9a8b1ee469bc8052bf934ce2188901a6be24043ab4c33a44652bc3ab42398c4a09d433a8238929b25345904abb89c630ca1afc35f15962b042718aba9a5b04542444d2192ba0f8a68ac5f31722058a688c0e501ce194a463c25d02b2231a684cad90b9133ceae4865286d71ad41b590dd0dd126264c483f3234132760028d3702e2) (q (ReplayFast.packedGroup 6 0x1a240ad8d272471019635d821500ca18b469582d10c5a12cc303406580ca0a7c25b821486ab008401995fb06a9085603281010d760854316835105a11146303952100ba2d121a8c3af015a1a240ad8f0d1522496c30342158202085436f434597f243741b342158d76019414f810106620ebc95a950117164e741b886891b4a57ec69082a6815b4ad414e862d061247241d7833106a2222c1b88d8b00ba02b4a908fdd24b5019603294070201019635d8101068a08540a5862d0c520ebc8e483e30bde087c3038da5224e1a24032830906a908561a281010d761724344830904290d160809001068a4244858834906a6322c54091fa868b400408086bb068a18b410a434588021aec1a285bb273236d488c4345853e0404afd900106621b5ca808c7d267508561d786d707c6164410a429f868a52a422286bd081a53bc080840f0b4a189414f904d09721b5a14fd48b0d76181c337948b0d76111435e860708a204043188721081e10342d294ef0c4a1244168829f0c3e2a446058d0d24b51246a4586bb088a181c2d286250e4258ac3109325088a1c8435d8451020218c435e840f068a10041d78de107c63f6c4ec89c512762f4453f8491138d1c8622286bd081a53bc080840f1f221274963853729161aec9a486068d7b1aec1a289670d791b7e1d783de8d7b1af41478c770d7b189436b81010d7a522c2ff8445068a101420087a70a720ebca8081bb07c60bd432086c310421b7c37c86610e411e9e35b85a50f0b1504198896f2a011af61a286bb2916181c22884452bf64ae49cc85090cde276488c434593be0d1230fc2d115220f922bfc6d72a0244ec10b933a89630ee435a8668868b1894aa28101068a1aec19884452916181c80086b71b250d16080844529161aec800929b0cda0856a80933b03ee07ac282859a8357573c39181bb2a8104060d5810102aa0d140d584b703560d140a281010d76561c10a840129aa051410e86bc868b06ac08086252401040610a81ab096215fc41b87a702020514492862d0dae100435d83b5068a0bd4189860f21d24ffc86f8c2d080a1b0c978861e8c1f1a2435983a78c0e3c32080c2150afe1aec5888215096215fc41b81ab028a1e9c43588570c5a0f3420086c31036208440c87f90df23ea443e88c52b564fd482182f505b207a4932865f05960e9c080845905221e1430780cd118610c446548c5988657f4615487d984a57f461e4857986231146138c3f188e57c461c4837835612c40a286bb13de1e9e25881ab096e15fe0d5853d252e06ac25881450d765354258857f0356051410e821508021af641b86bd073222e45c246bd91722c02258c1ab051e12c230fcc312036506461c44b1896206ac35d84511f56522a258c2150c3e1aec0d58451106e100435e8401042a1114202861f09621aec0d58451106e42e435d87a7073226ca41bcb8107322bf235ecdc7188630ac13786c2842b06ac35e862d240206ac35e8857028a18b434f8401118a085436b834505ea22221a2c87d05a1085610a834510ae20dc54b8aa7153a539454d48c588021a7c0d582150d7a215c0a288370d7e206c3e888c51fe22ae45678aaf1586125c80548c5835608541a28857106e1aec0158ab9159e2b4c5578ac32be22b2243ec1c7114920de41b86bc90d718b429c8e0d033223240ad8beb055610441fa88d290af06ac14786bd868a06ac35e84b68f4f432436f4721873221f236fc81b0f724f3c56b826f09951af625884010d3e1aec0d58451068a1afc22284050b4a53bc10a87210dbe1af44628399150629dc1378a7e8dbf14fc207840d1f2600e426081951f451af640d87b915521af4535839904de299a35ec81b0f724f3c1378a82896306ac31293b8868b06ac2bf834509c212c431686bd028a383443546bd8d7a12c60d586bb0c3e0514a6a861f0afe085420081450dbe29ac2588a6e8dbf2a1c2588a82868b06ac29e929706891af6b2981aa868b06ac30f814513a206ac30f8145043a08541a2892f14de187c0d58145043a0d1420088b8868b0d1430f857f0d7a57e42bf861f068a1af41cc8b3312aa2d545b2901716951af65f18bbb17ee2ea44b4901717ad0d160d587a70c3e0514b28821d08021a7c35e821510ae272419788190eee3ea40cc949f19ee4cdc2a194b307320e341cf83450dbe55324e4c1ab028a0874497c40111722a1a42bc1ab028a594410e857f042a10045418199293e33dc99b854329660e641c694f916d91e9e0d5861f028a08742bf84010d3e1af440d87d10f7214f410a87a7125e27241cc821d0a7a29a445c8b59166e215c5a149c99752273c4e488b910ae2efa497ca7907322f8c5dd8bc910ae2ea23d3c1ab0c3e2cec0a2461f8c4a59440d542158c3e06ac3d3821509cb055425b421583561e9c0a2861f125e1394197869f08021aec10e933d06f60f84848888d073e0b9427086bd0732055440c95cd10be1ddc10a83450a86503ca6a954c8f4f187c272869f035610044f887a7267e0e64b2689b3964209bc58c487d96be2ccc5aa9333228a2db23d3c1ab125e187c272839902aa2c9a30fc1ab0c3e18b4b2892030f4d21ae4248bff110d1e9e30f87a702b6168c2cf89b308021a7c35e88210fde206c3fc887d0c5a21ac55b8291142e2222435c4010d3e1af440d84e5065e187c3d3815b0b3e) (ReplayFast.packedGroup 6 0x255c4ce814b12d602e442e893691871684288489b8b4a003243ec6b72aea17fc9248dff00c62332435c49d2ade5682433cf911c1d1a862a586a090cb107cb1f85c28d4315e495486a0815b46bc056483f84e620fc044439795260e5c4ea4857800a376c1598e5a86d709a455e433380660ccc1b54837a73a300a3dec68f0d264d52152c331054a1ece19883c124ad105635a84148f4f039407386588f0b0ed4b14962722565702167c2cf1c811c86126951a8dbf0e6c50646bd8f3e459a332c37b0485187e4fa839b13c627d230cc217140116be01a819e865b0e5c19645ab9c12030a2c8c5ab2099092e1258aee8aff2b841ce89f2855714dc1554439850210e210ac5af042913d604d914c843311cc10c4369819e0da2265c5350b3912ee07f8fcc86b30c6c1ac44b981b237a2259d0f12a0101c617280708873115c44d436583ae0d92200c5371eda4a1a1a7c3b90d6a0cc4a808b8b13c10d069b486b507724f6c95a83312a020a6490890e9103e44b218fc2a123b6528a177c5a121cd0b3e1508677071a11b430c424b87320e6c4f3410186f60f7a06dc27705de0f7a058c4392ab101be35d810100ca02c412585a302b6492406d806f29ce10347c886b70b460dfc3de8654831f0174168406f8162168c125815b0c5a400420281010d6e492403284010d760cc496391fb0976124c02e834f059e0b4414c82f500de0ca4069818f2b320d042598967063d12ce19886b70b46342218fc6c310361ee44788ab4831f124c35b833123f6063c02e8405096636346d1921f030e0c7a259c6c310361ee455a4415878208ca1d3c853093a4a7c566865486ab214c24e904c849701945f740b1820202c403286bb02c30dfc12541439ab63672058c16100ca050c1aa893d00ca0d5420a80650d760d540a1802b02c2218431695210d760d5403281430056058443080b10d120e9a058c6bb06aa019420086c310421be440d87b902020cc40a1802b10c22494316840523f602c416882f50cc2132c228c39318ad0d9e909936a86ab1144080835506ce0c22228c1430a7a4a5c200806506aa040433286bf0662114458b449181ea27e2228c8191f52206c3fc8a51257a2c3a1b3d08702850d564f8814286a305c474842cb90ce16720b0c1430d7600ac6e7414382c204040a182cb06131ad419882a5878248cc87441438202058435a814329de11142d2840f081a3e4434a915d12160a944c442cb8202050c0b080650d6a275c1e090fa853f169431291c30c41092e35a83c11dae56520a1c16102860404125829f0d6a0f04aca829921d10a7e080814302c23c3c31f82730d6a0cc41e095992a72503428d888a82c3199403281010802092c35f881b10321fe47d48865298e05847f3424b888a30bc0a1c06513ad02b6347814322fd0196080806509c202b41dc829f295242c4843824a853f0404056914100ca0a7c35d82cb0612259c1a887270b460d5418c815b247211421aad14122c61c9a1a8c6bb0202019405683b90596259c270906f0c5a0b4427a83e286130b2c08086bb20de49241a88bc48597019435d906f0c5a4a943c340ad80ca138435d80ad059600ac125830902aa259a184c06509c202b416586bb00561244125c88704962122165c065295241bc31692a500ca02b4837831b05ea10040c7cdbd2b561eca056c0ad00ca0404a0394a8815b063c14f81010d7641bc31682cb015a4ffc04e85a306ce437a0c7c06508021aec184818f00ca040435d89670c5a0b441d783df128a0f8a0c7c06508021aec0c7830992ce13848588849073e150ca0787b2831f13cc032c10100ca0c240c786bb06aa0c648a086b52a02064450f872286ab040414f90a10613063c1848155031e0d54248c29f096d0d560c783090a7e4a5c080818f00ca1aec01595cd10be5284a808191287e15b2184c6bb031e00ac080829f00ca0c2431695211076101417a840106625404a1f81870c9e4b1c249831f8d86206c3dc87d1095a0c7c4259484863f340466c8fb519e10c2608083090d6e0a7c1d792b52a0240544f043098d76063c015829f00ca0404994860706aa572c95a418f80ca04040c785a3061218b418c815b24720b3c04e8451063e4da46f5905a88a318b4167809d0b46056c1b3d4e709210c7e184862d031e168c0ad8065080a040435b924908024004198869509260c7c3c286d6863f0bd42bf83db0d86206c3dc84ad193e273c1cd963712710c260c7829f22c60402125c11517fd063e03281010d76063c125862d06360c64a9086072472103c78682cf0d120274184904a84970a7c080824b06620ebc95a90151499092e03291290802092c35d81010c0e01941ed829f066254046cd939d004200cc0a38af11259092e0328629031e0a7c080824b0c524fb436b83db063e449c18b92b52a0253aca8584bd0986547c496424b875e4ad4a8093ed202a542c1b3418f80ca040435d818f0c5a0c6c22886071b1e3c343488689075e540476c8370831f019414f81010d764ad4ae595fb0b523692032c10100ca168c125862d05960b440ad934500ba063c248c40d053a454a0c7c18f0821092e080829f22c6019210ac33304950196032821502aa0a7c10a8101280e12da10ac065053e040435d906f0c5a0b2c16880ad07724da48a083e305da07c45ca40ad8c5a4a9431682d1015a)))) (q (q (ReplayFast.packedGroup 6 0x1b3c30081590d16331c55188631aca22bc951825d0732057c55685bf164e0dbc16446878d0e0dcc6f34687846a2eac8428c1d1326056445e8cc70626334c3528bab065e1a1c1a3825d15451a1e3168993117a331c1898cd3183a1a945d5832f0ef21bf446a88390736327c517853f252633342d095050d0e32fc24c9545196d22f65d585a3117a278c84248bd975622f4474c62d21090bc62d186010d5e0bc4ad448bd8d5e18042d1941f09ba0fc450095a886272eac189839318ae42143adc6ad06165704316875b283e482c26e475b876a0c7c31695c10cfa1c9c06a82ed07c60b348838fc28cfb0c7c874433f82aa1d6a189c4510d5a0dcc391430786e612c211acba10726313411a831318261ad43918235072631341898c13060e0d3a189c393189a08d418383b5067e0e6458e9297063e0c4c1f1867d195a1ab4a6990e90b0a08644ae467d846a0e4c62683b507322c7418f8ca9067e32ac1838ca718662a62189ccab0726313411a8307194e0bd418990e91d2e1ab4656431f851e0c7a19fd0b50cfa181411a8393189a0ed419f86648cfb08d41c98c4d076a23bc85a925b05b64f04089821a846b42d411a883b046a24946518caf194a3224829828f195118ee1988b8b2259183630281c90d624ae489643078c76285c2f98a990c0232b42ff8cab060e201440387f9103a4cfc85c867d195e190465495970c190c1e31d8a170be62a643008cad0bfe32ac4e285e10d6e0cfc2d188ed11d2198432f830505f60c1c50e8caf1f6222f49214a1d8c76285c54c85ff19560c1462685e10d6e0ee48964a178b4658bc58e862d1e1a07242e182550c7623bc4acc6b70caa256231dd6310c7632ac609862d153228742f98601195a488c41086f9142e2e8250eca990c5a18ec6558c130b46170c0e48ba1143a32b435795f31bfd287631692230bf6208437c8a1787362894b288ca52bfa322231dc6370c7617fcaba8a1703922e841388dff0d5e00ac11a4a178c5e2c743149639073a289203ac075113d2806a4e80e9247521760b195aa8fdf34e469e827b1a75110e4ad8605088601bc50b8bac888714644ad8605005617fc2f9809f0b7e110c5d68baf14ea2e9c85c88210fde41bc12a8253053e09cc500833117fa21745b9843b26c62ea250cc25518cd110e4ad86050886285e28c802b0d730e6c518444392b61464302802b0d7241bc14fc95b0b7e1464302802b0bfe18a412982732a8a110c9cf829e8d7314644ad85f30bfe1ae441087ef0b7e1814015809f073628ac4e6906f04aa094c500827306622ff442e8a0508764d8c5164a018716495ca2e955890bb0a7c4ad85190c0a00ac221939e8d731afc85c869b19950a7e28c895b0c0a00ac14f906e86b300ac837429f92b618141bd835912b60a7c28c86050056090c0a286b913a6283235cc359048605144ad86050a3200ac06a80d301ae10f401a83a1854254b21acc95b0a3218141ac80d7087a28641bd8605048600aca81435992b61464302802b1bee256c28c85ff0c0a0d641bb8c1f19aa2a9462c83a119910d6628c895b0c0a00acaa1861d06b10a7e28c895b0c0a00ac31495e5088a30bc31495e5088a14644ad860500564e2c06b808f01ce0fcc037829f1c9a007c030840f02da0dec7d6885c853f181401585ff0c52110caf285a5088a4e2c14f80e71f4a1ae4a3444438b6a28042218035033e034c4e98a0d29725562506c629054219bc16644439d9e110a500d041247a55ec21e495b813e18a4a88895b088610f406b80e7058527f612a8253007127e644e807c92b7256c290934892b718a44ad85c513f2256e31495110d1e16949238c6886af2df45bb8b7906ae256a4fcc6292a224eb40318e4c93ef18a49ba846d275a55149c549f59e921344753423f8d2a08fc09788b293e754fc5279590810703dc04145198c625564aeb8519269127be08289d293cf01b404b845b2129278e3008f0c93c3347c61d825d15890b3e1da82cf063d27461cd8a0a939f49ec34880c286af138c2a5849506ad272657f83991705271e4ce963328c90b1e93782c71f8927162ef92fa936703cc6ec499d88aa111c41549898f3e51924b7c72d0f26136422f8d85287125a6021807d27a203dc76e4557a2e2155a1f7c3ef12d225bc13d89fd09a635824b7cd8709a6357a4b4cf07050e0a0490e41ef83de07c4a69417982fe4f8c0bc8e2682fb547c712896915f605f46ae49699c4a370c6a4495592aa3ad475b8de524e23aca4abcf291ec609ec7a8495582ee25521f7c3ef09a63a6c7508d6292ab3bac6f98ee724e23ba2194c0e9220903963b980e50651251646f894512aa05cc0bf8d63050635824aac97f1b2a0a0c6cf494594ba05cc0bf8d6e8593244ca4a82c8927b296421e432982220ca2431d127021e218a146c93f17360a3449942eb98fa067c17548c781aa473a1f7c9fd1e250a361f78af111be35fc146828302de3582013c027181e2a545108c87191a231c644420584ba056471342039b5608141018c5092771ac4367493984d2051c7c89120926f1ad41dc834526d124be29c8c028f7b1a2c3de49038a76166214ecf3d08be3d1210ac29d042909ce316932504e6240c06a8df084c309841f048d3811a0ffa466c62d0b52094c2e448cb8d1e539c48547538ea637c2288c5450a212316358949690bb) (q (ReplayFast.packedGroup 6 0x2b0c79881111db62804728817b035e2b168cd8b3095870fe453fc2d5285a3cba500c1131e82116407680d714021c2c3da8a7e957b06947694a0180ee034c5618b308e3b044c7a0845901a61c743d787ad0e0a1e843878abd1e62041c088810d1c063b6c6c88449285628045984ac39d2a1d0a55ec1131e820b6416a8f391e5e2af455c8f3a957b51942878a669573035c91d4aaf9a6231fa38ec1131e8203b423d8449088e380c79d8107155e3cc2246c1131e823d1422c800b1c06040c08381051b223cc455c96870e3a3d1c79f848d133a3cea55ccd9100ce3b6c0898f4108b203b43d58ab5957238c455a87429573019c3d787ab0e0a004c001807c8e3b044c7a096870e3a3d1a005c1131e823d1422c80ed01ae02440058ea300d2079c3f687ab14ff11ec03fc44d14fd002e0898f411e8a116407680d701aa033c0058edb02165b2c6c88f3100ce01fc55bce31156b4e747694aafad0e12347a34aa982fe394203fc03d02263d0407687010f5601fc23d8d31089a123479d406b9b2200f40338f310122044c7a0845901da1124248847b055a1eac7978e3100d63b4c1c28f38801702440898f411e8a116406a8aa90f3e004c0338001001636440868f3122b23cfc2248491086a0aa415982ad0c123c1492a8f2e9553044c7a080ed0f5611ec2248aa3a2b23cfa54cd23b1e792a1e0348ea295073944540c3d31e7d29fe91d8f3a94f306bc83391ee94ef4e6479d4a718c3a0e04b4085d7271929be1f9942d087e3cbc30485bf25863c12512c05714d6112479f83f3144a10442608e5094d750848538f04944b4e8c2df8f04822703b4084810f1c06364401e8a25022601f208ac4c107e255fa089c1131db6264c08a4a69a1aa3b4a1e9c1a1034a3b4c0919448822b04540848e03021e36441e98f430e0e1d340898edb14d636045344a6b8cda121c2b781b322a129a6512893e94bb38dca1082a914a30ab47828a4d92963cba1e9c10f02263b6c0848e03022a3cc45288a5d1ca229345348f3f07a63d149058f3b138a112c6c08a9494d3045479881091c06044c76d8a5114ba39448ac8a4c87a7044c76d8a5101da045479881091c06043c6c88a250e0e1d34380806705fe0b6416a8f391e5e0f4c10581a514cf0e1476943d3822a3cc408983d31db52976381870f056a48aa528c1dd03b63d146bd8f38949b3cf4383874d144a043c6c8806702263b6c0848e03022a3cc407680d3149a116c14e8f3f0b0e35ec1288f391da60f448f64a4d8e02024483d8f391af63d144b78a2f9d2a3a8a512c10f1b22044c76d80d31439288e3a1817b1d7a394250fcb31143b1d0c0bd89b4942f4dfc79f4a018e8626d674a8e509327075c0ec890f9da64e7475149059db636443a1817b20c2394247dc7ab0e8e03e42bb8211060a50c247ad5fb119911c62f88471298923be3588605295509861bd826091db2a14474c39b13a9231632b8d730ca522f6302802a91770b9c6f8489d85223ff2439c3b506360b6c2338fa127520424720485785320b3233bc627054219dc8ed94d708da26ec7e58df08e6712dc92d81bb28191bf607b917c8d0f0e6c51345918b2a14f42cd859100de27bc34386fd10ae00143998e711d02113441c48578b2a14f478d814a907341cc5ce479b86fe398a399c5910d763c6c3c346fd8d0e166c2ca853d0b2201bc4f791310d7614d478d856f2baa018cb1584110b7e0fc43c380051d063a046ab8e851cfa3e2c44e8163089245bc317917a8d0f3c6c2ca853d0d0e14f4a22853d21191a06340868793da23d45cf4681a11a288c09b89868b2316442cd85950daa14f445486050cf60f6c36943ef87de27622c8c5950a7a241a0a7c01d005a21cc48288bb121e053c09e8b928a3f152c87995048a2b0fac22585e32c26029a099c68f0d2204ca288c4990a21142642b8b2e894b00847d343599fca1a8a189c4b7033b067431893db04820d620e9d0af126506760ce9260837f074c12b419da7b606fca1f84b32a0214840ce851f0daa0ebc19885a5258e1e6c4dd95cd15c906fe1d7950127b61b5412083132ca248040df81bb07c60bd4ae69311094a02344b386c325e20192252cb0912ce142474089b519410c4ea8093db075e0c4c0cf801f06623d547d280350b2248f41208dce86272acca78406580ca0c4c66881631ef228bc37e8baa80cb379c2528cd306262eac7bc8a2f19a2323c0328681183a1a7c1da86bf10360e643e88b27051e24940808ccd123a32dc6ef838d08621452340c4a519a60c4c6688f79145e019447d86118d6a5664aca83312c4e065411d905d0f0a49547d58b90894b2eac7bc8a2f094a23a4b2844a597563de451786fd197e323c5bd8c570626334485c881b0eea1a1c7bc8a2f199a12dc12982550c2232dc29c84a48c2342e440d87f90fa2151c218940f26c249d41cf8681030e18441c644a5975609347bc8a2f11f60664252943f24da59144068c1d08d6546c7d08135071a43640e846fd851e4212343c31300de3342189c313132511461478c7686272eac189824108a10c4e3438313073628bc19fc33f24010c4e60e831319a61a1c65f8c9f116208d2343c6fd193e1a1c11a831319a61ccc60e82411bcd1cce273813b065e056446a87390ef2060c814928103fe0e7c1f08c568dfb1a1c11a88c509fa14ec39984a1183a) (ReplayFast.packedGroup 6 0x21b40718847014e3a8c2548e51034208aa006c01100d63cf425a8e03001a0ac479d806d02263d0422b844d06ca3ce40a4901e86cb042c76d810d1e62024483d870d14d5052602481131e8211341f4845700da142c0a48ed30a4e3cfc97b9464829301240898f41089a042c76d810d1e6203b40d2875506ca1bc416c8119023a12a479c8e5106b2014c0a442b1a732003625a8e0302263d040358f3d08ae004406b80d5019e36440c68edb1bae3cc4006843507fa0ac476d803d07d2175c26bc4d70e21175e06780d701aa375c2c4803d01da029c0d082251e6e4c4a1fecf311e0a09ac8669420801b033c06b801101aa01ac79e84b5031a3b6c6eb8f311b22380c0898f41089a3cec0068705155e16fc135400d802212d470181131e82112479f844d1e762f6c06780d701aa01ac79e818d1db6375c79887af001a11e498981b38c620192006c4b51c06044c7a0844d1e7600442248f3f17b6148c0358f3d08ae03b406a968708fe3d1c32d93750de6175c30986950dc200320c6ce031b2200f40898f4108ae03b40ff861b07fa1c4439f874b0f461ebc0d98f3b031a11ec19a84490bcf3b4c11bc2371e7d06360898f410ade356c28585dd08923cfc2938ed3034a075c0c645dd81da034ca1580a719f22a0a0d9c1b323c512d6035801102263d040818107020a364479883fd00fe3cec25a826b1a6a16fc7a344b582263d04008806b1e7a040c0828edb07fa01fc79d81071e62115c07680d70e021c2438587710f6a12d423f856f0bba36044148f390dce03122eec107020601942df806f0c0a543a25ac793002201ac081810507fa01fc79d8edb020e3cc46c881131e823cf422b806d0cb619747a3854d1e72465c2e685d7220212d49488f3e8a9b0e7c1e8907b07ba236203fc1051db6040c6c881131e823cf422b806d01da035c06a804300fe3ccc03e85cd0e021c2c382879f0f6a153432d91970ca63ce430481db2d4e33bc797861d1e7d15360898f41020a3b6c0838f3108ae01b407688cf08fe3cfc2b782511da6024c0eb907b1bb23ce45388f2e87fb3b6c5118d9080ff040c0828edb020e3cc40898f4101ae034c0678f471b0219740328f4b0bcd01ae00880d7234617ac1fe401182263d0406b80d301aa3d1422c80110aea3b6c0858b95022236447018f3100d63cf403f89c5086b044c7a080ed1e8e2abc32e92d880ff00440358f3d01a6035406b81131e823d142ba8edb172a01fc701406b81a6035406b81131e823d142ba8edb172a380c0358f3f0bba10d2246c5bf158d10d60358f3f01a6035406b81131e8215d476d8b951c060444798843505520acc528443581a6035406b81131e8215d476d8b951c06042c6c8803d00ce0444798845901da2004388871721261c143da8aaf18fe09ac23e82fb0dea153464a82b18b7e3cea035c1131e8215d476d81111e62034c06a80d7172a380c0858d9108b20fb4224806b1d7e1c4438690930f3e216c2a2843280d7044c7a0844901da035415482b3055a3c1479792550c1210d43d1879f0e0a1eac63f830108f900460898f411e8a11642468f3d0022380c1588edb021604446c88f31007a1c7479f844900d6124417b916e8e3b042c6c8803d02223cc40898f4108b203b42ee847b22de1eb4563870f10020aa41568a4c8bbb0444798810b1b22024403681131e82116407680d701a611343798f3b1e5e0fcc16a843f0c12177484b87690e364e0c0f18ea328da3b4a2eec2ad05aa01b414a92c3045a3c1445985dd1366078c0f38ed302523a8a2eec7050b7e2aba158c09100da044c7a0845901da035c0ee82b10976004c84a871b0f56186c84b847b1b221124226810d1e7e3cec798865d14de3d1a158c1131e8211641588d91021a3cc416c82d51e723cbc2ee87ad0f421c3c38e8f3f07da11242f18a668e3b044c7a080ed01aa187437994211e0a49541548385157a02aa379c44d285a0fcc79d45dd82263d04076847b08fe5a1c224865b1e8e177479f42b182263d0422c80ed007a186c38887af08f611242268f3f1e760fcca168f2f056206cc052461b80ee07fc0698705143d00462468f3d1e8a004479f83ed020636440898f411e8a1bcc30d8f3a8de7010c4ce844709ae1eba30dcf3f012e041476d81dd020e3cc40818d9100da044c7a080d701aa186c79782d50de612ec2e6865b2342194a30dcf3f020a3b6c0838f31020636440898f4101aa186c13582bd24aa16fc6a7426b9b222b1c1358f048c370fb404b806d02263d0422c80ed01ae034c06a87010e161e4c83d87b52202105c79c847f0b9a136432d89bb0ca63a8c371861b005100460828edb03ba041c798806d02263d0422c80ed0e3a11fcb43865b1e8e177479782d51bb2004484987de8bbb50b4a3c85dd14b100460838f3100da03b406b801107d21c6c79d909714dd1f7e0898f41020e3cc422c80ed26ea11fc32d81051db607740818d9101ae034c20b880b09b21734751947913763cbc36c8d510fbe15542858ed5087a1a5401a86b502d91c760828edb0206364403681131e82116407687af0f56424c55a81071e62040c6c881131e82035c16c82d51e723cbc30e843f07ce296440586e30b9a113a246cf45091a1c7479f83f91402380c0838a7e94033d14246871d1e7e0fe45008d91021a29fe53f8f3094031c7479f80c701da))) (q (ReplayFast.packedGroup 6 0x3e0038f3b00123b6c0898f41001e04340818f311c0611341ac8f3907ba0f44624400f801e3b4c0d080071e76000c0048edb05d2044c7a080ed1b2206044b4804323c61c04383967b1c061cec3a68107041a3cc42b783d11ab63ce42858d1b0316047c751400f8342001c79d800300123b6c17486910d1a1a4c0898f4101da003c6c8818100ce25a48f187051c06041c03f8f3128d24dfc7978f3f08aa3762007c1a1000e3cec00180091db60ba4348868d02263d0407680d3021a040c7988e03009211347ff80110e261c543a6877106b23ce41e882d9041e0c3423b8029150e1bd2003c0091db6044c7a080ed001e3644086810300ae3cc470180071e86482c79e806d08ae05dc0d6808b1ca2072c0228011014a1c342a686a31e7106b60048edb001e364402b81031c06001c7a181772416043479880030d221a340898f41035a346c1c18ea31da6457c5128f470be227343e48a2b0bf2019451888ad271906b67988edb1e720f748864177834206940d78ed31ca21304a684007801e36440818e03021a3cc400180091db60ba40898f4101da034c2bb8177034a05247698f3f0022115424883870002001c98c8f2e82ef05dc0078d910206380c00180091db60ba40898f4112321d3c3da81ad048e0fc41f98f3d1e7e112482741ad82263d040bb80091db6000c17489190e921c3c2bb800f1b22040c701810d1e6203b48d580a7035a11241f98f3e85d3076c0ec8f39056b346c75142478206380c001868d0d26033c02380451e0a39440928b6282ef002476d80030d221a34069817700523a8a0a4c1af0291063633f8ed2801f002476d82b51d46076403b818100ce000c0898f4101da482c79e8457031a041c79882e90e0a3764797824705fa025c0498f3f1da604bc00742fd800601dc0048edb24163cf40c681071e62019c15a8ea303b2044c7a0845701da060417487051bb23cbc17e83811e710ba603b811305d23d0217ec07700123b6c9058f3d031a041c79881131e82115c0c0806720f61c04174c26b0b7e003215ac003025643720c0c00900061a4434680d300521d0a004c0030d221a34069810b1b22002479d818100523a8c55681710b1243e4728418180123cec06780d701aa375c79880d3172a380c0858d9100061a3434981131e822cc438087630302112479f83f3075a491c7698609035a205c0d48e51024a018401c8a39048e3c149618f2e835b000c06782b31e0a018c5fe418196621c0c387803d000603b40678e372842029c0088f0503423b4c03181a917fa10345e58e508013033c06b80d51bae3cc40698b951c06042c6c880030d1a1a4c0898f4101da11340048ed30302478c71b81a905663944782812514720f9c91b418180123b4c06980d501ae2e54701810b1b22033c6eb8f3100061a44346869300523a8c556817103be16247288d5b024a10dc79c82d903020aa41598f051472456c25184b68303044c7a0844d00ce000c34680d30d2200a4751803d1002422c51e87111e7a3cfc38292990bbe2aba004c0d301aa035c5ca8e0302263d0422680cf1bae3cc40858d91000600444008e370e1a00243cf85891ab60944035c50b00d500260048aac8023000c348868d0d260ab4008406ba8ca3cfa008d4691e5d00366c88b310106380c0838d8080130cc4960400382263d040358f3d08ae06b4701800d1e8600246c881051db606040838f3100220ba4413808300060bf415a8f3885fb060403381db20f623ea174c1131e8206b4701800d1e8600246c881051db606042bb81071e62004407687070e9a0ad41748f38856b035c373901f0996031211bc70b0f6a267455141ad801236440068f4301a60ad417e8f3b035a033c06b801101aa08dc76d8dd71e6200246c881131e822cc471b870105520acc156879f1e0a3cbc92a86090c3a33bc79f42fd835a033c06b801101aa08dc76d8dd71e6200246c881131e820bf471b82a905660ab47828f2f24aa16fc30e843508aa3cfa15acaad02fe26d20d6c0cf01ae004406a82371db6375c79880091b22044c7a08449089a3cfc79d83f3075a3b4c17e82b5035a205a17ec0091b2200347a18aad02fe39440698e94846f00246c8803d001a3d0c00881131e8215dc41381810e061c1c385870f0e9a1ed419a8ed305fa3cec1b28449046d0d960898f4101da034ca1580a708f6394422a8a8085fb00246c8800d1e8600f4413870b0f6a1c0c38781131e8215dc00880d3089a3ffc4ce942b150505261e98e50801300347a1801102263d0407680d30206042c7018edb0aee052479d844d001206840d781a51ca23b4c1e984291e7e142c22a86bd28c900260818e0302263d040a48f3b089a002479e800d1e86042c76d8577021a3cc40768fff0e2e1ed4240865d138a3d1a0a4c00915723cf2004c1031c0602440858edb021a3cc40068f430022044c7a080ed02923cec00484491e7e0fcc73583ad0a163b4c0d281d705fa062c08c811f21ba3a8a17ec45700da15dc3a287410e761ed406687471ada0bf4107400982263d0422b810b1db6040c701800d1e860044069904f0f5e1eb484987a10e1e50ac72883650012105c2698a2e86cb040c701810b1db650ac72880ed01a6029c2ee81a1034a142c158c4291da505260858edb0206380c0898f4101da1134024904f0f5e1eb4849878f0e1e) (q (ReplayFast.packedGroup 6 0x403403f82df05761b5c95b8e0708da06ec7288f451e7e4e24769407f9e7203d404887ed03ca07847518ed302521f1a03bc0031db601c479c80131b22019c22680f50122000403b81a11ffe1c3438b87b508fa196c19282d305c21fb40f281e11d463b4c95992c080ef000c76d80131b22113407a800100ee1eb43878fff00fe020c04ac2e70649020e23a8e070cd6163c2c8407f80063b6c6c8907f278a07b45598ed3155a06a472881c50cd501de415847d0ade196c475406b801236447018f3100ee1e3c0048d911e62380c0358077889a1c443d1880128420aa41568f051e5e08ec4a582ed054e3cfc30496c880d73cc46c8844d00921c14557806b138a3cf2035c3e90811011ea5b8ea2802711647038f44802300047e94003800600360048d9080173ebc70140098002449a001c00300ee07fc3a1800903f201dc0ff8a1c801301dc0ff939d0e85000e03b81ff02f639443a1833111b9000606780d300061a340068edb0002380c0818d9100120684005817b120a394402c89388017000470181031b22041c79880071e8a003476d81131e8203b4008800b1e5d004603381dd0aea116404a82d51aa2376425d874d0e0a084418280828017000470181031b22019c0838f31000e3d140068edb03ba044c7a0857508b2000c348868d0d2603b4a3483811da63ce404983d11af9002600080091c0500060038f45001a3b6c0898f410aea11640768091002211ec3d687ab0f621c3c3a6800b1d96029c0008047007a004c7828d911faa3cc417c80aa801701ac728800d1db6002c06981a1034a0ac2008c1131e8211340088f3a80d7044c7a080071e8a003476d857508b203b402281af001e3cec0089617014d004600581131e82035c224807e801b001c7a280d701a603545ca81111c063cc40068e5100d61cfc05480111da6078c0d4811d031102a6035871101a6035406b8b951c06042c6c8800b02263d049048ebf1e7601fe9c58f3e80d7003472880d301aa035c5ca8e03021636440018705166205c40148ea2801b034c06a80d7172a380c0858d91007a044400580071e8a000c346869302263d04067812508463b4c0f1800d00d608f451c83e700fe360412b85bf05523cec22684d7241101fe00180d301aa035c5ca8e030122042c6c8803d02223cc40898f41000e3d1422c8a8d05b20b5479c83811e5d01ae06980d501ae2e5470180910216364401e81111e62044c7a080071e8a11640768ac71e0a31fc54682b30e060b543878f2f1d7e02a43798f3e801b044479880d301aa035c5ca8e03021636440898f4100be01845638f051e7631fc15990cd2411002e00380030d26044c7a0850b00160034769852d0daa01ac70181a503523b6c728810b02223cc403f805f00c22b1c78282d11e760acc2268a6080ff000c285800b001a3b4c0358e03035239440928007075245da035c0070006142c00683a91da6002c0d081051db6068c72881251c6900360898f41000e3d1422c800301a60e0c79c8387066207a4797800d1c06040c08381051b223cc476d8d510aea0f443a689051109003600183831e720e1c79780071e8a07a40898f4108b203b40068f310222043476d8d9100ce186cb53400d8006002c0d083871e5e02541c18f3905be001c7a281e905ea0ab40068d91021601fc76d400d82263d040038f4508b2000c348868d0d2603b403b8067007a54ec51e86f5158e3cfc226823f1e75002e0898f41000e3d1422c800301da0024701809100163b6c08581111b223cc4033803d001a00a475180cd1dee3b4c008806b014a3ce4891870c819b00f403380910e7e1d043828713019a31fc17b80a480d70e0c0014029825652da006c0071e8a000c0f181e703d23b4c7518f3906ba4b02005c0091c06044c7a080071e8a116400180ed01a607fc2ba81dd00163ce40068ea3001e3cec01485530fba1f84398874f23de0834728808b0e8500a60038f4501ae136454c400f889a585c7ff400b800e3d140ee81131e8215d40ff80091c06000c07680d30016083476583d11e6204343a1812b02cd002e0038f4503ba044c7a085750122116407687470e9e1f643da85550eba11ec36c865b089234bc79f861d05be002c3f6806d1e7900260898f41000e3d1422c800301da034c0818107020a36447988edb00ce00240068f3907a20b647658ab70e8d00360958f188013044c7a080071e8a041476d85750206364407680d71d461d0c36d874b0e8e1c144b78969001a3cf479d85df0acd001e00181131e8203b40048edb05d2001c79d80291b2206044b480430e021c0c383873b0e1e1d340358ed3001e3ffcb3d820d1c0615bc0838d5b1e62142c1e8818b1e72047c15a400f8292380c0048edb00d63b4c0d18e5100b2000c092800f028d01ae0038f3b0226002401481811b2225a4380879f001e000c7a080d3025e067ca5c806a8293001c79d8113001200a40c08d9112d21c043cf800f1db6000c7a080d3034a05247698f3f025e067c28594648053003c0048edb0006040c701802900ff06bc72880531fed00a60038f3b02263d040818e030006002476d82e91ffe1c3439d80291a360e0c80f8ea31fda3b4a014c1131e82040c70180071e763ffc389874d021a3cc4007800300123b6c17486910d1a03b40698f3907ba0f4450a820b00520d1475181591405) (ReplayFast.packedGroup 6 0x29e02481a1006615bc001815109a6134479e8f4502ee06dc76d86db0e921c3c053844b142d05de7698049034205dc89f80a682ff1cec96e417788962a8a0a8c03309c2223402481a102ee1e6438981511ffe029c79e8f4108963cfca998fc908c600cc000903d091505de0d080330ade000c2ec874d12ca1b6c76981b71db505461f480490ade000c43688710836105c42d8f411e8a17340648f3f0b163b6c36d91ab0e960aa4398801712ca3cc476982ad2b023cba059cb3101de4782040cd91000602045988d8104fe02cc701414988e603aa097c4491c0500563c9872d082e00540ae412581fe000c59887030e0e1c3c3a692e5066a179a08fca3b1e71040e000844d01cb48147014033806614047a180330f0503363148605115a4ef42398c8321c100ce00180331319031e26880e48067040c79e80c707e200cc7a080cd1e8615c4072d1991e89031e0638d9100663d040668f4302063cf479d929f01ca044e0018107846e4f42082c0611fa5040e06680e39e86038c11a40e58aee15c476d8f4508de3f7a071c4cf09a63d1475e8ea2819b00cc7a0800301c6033457640e380663d042608f3b0952000c00090f71b22010c9e887030f1a038c2038f3d07d62a8a067d0f71b2103362608f3b000600042268e0306de016405b8db12af9031e00090f681533d1479e8f43099e08d2047c9991349020e0018563134e3d1203bd44309f101ce0478d90809f134c014d4171661000e0018edb0012364404180031db600a47a08593009d01c684d8eda809f00a47a080338002472a014c03309d201c4027803300063b6c00080290446163c7a19205155101c6027803300063b6c2f78001009e000c76d8029044201c405e80c7079a00cc90b82a90dae45c41628f31158e3874135402980523cf40018edb03da3a8c0f88f4509b208d2038c04f0066000c76d85ef0066013c90b8d9101f60f340148f3d08ae01b48b886d71e0a0afc1628072809f00cc0018edb0002070c0e38e51009e36440b88ea303da01c411480771e8a071c03b81ed02d6059c49b8197113d01de0f690dd130604b449b88370ac501ce7988ac712523cba038c03300063b6c0e18e51009e36440bf8f4301f606e476981c700523cf422b806d000216247a286d703c601c479d805d22060cac05b826b1e620afc3828dd91e5d01c601980031db606e476981c31ca2013c6c8817f1e8616247a281e30ade05c475181ed007e00a40498f3d00e601c479f850f138d01c60018edb0066071c36b804f1b2203ec0e18e5103723b4c08e81a100523cf422b806d296a155c7978ac720d601c479c407381f6115c448916f05a6111c5ca806b88da3cfa027cfaf006500a60198faf0066000c76d802906de3942014cd9100063b6c0b88ea303da00a4a5b803502d61ef49638424806701ac79d803301ce48ec0358f3b00ee01cc6c88aad1d4605c472884c100063b6c01981eb1da607c47a28e031e7a13640278f3f07e655fa039c06b14ed01a6000808e809f11246ea403380ee3a8c0018edb00663d0c55681731b22426c728403380d63cec01980771d46380c0018edb00024e646c881711ca20184038806904421dcc03981a10b123b4c7a2811f009e3cfc1f98e4c80d3000c76d806b1e7600cc03b8ea3273236440b88e5100e21304030806924f20542034c03300063b6c03b8ea3000201ac79d93991b2205c472880711e7201a470180f5044606840db92b71da6047c0548f4508b2013c8358f3f1e5e185c15d84b6815303d4000920b1e7a115c8358d9d1e5d01de019806b1e76000c76d800103da59640b58167273a394409580cf1b2205fc7a1807701521414283853b019a0d8c1c540cd97f20f640e88220815307b40b3816b0d8a16cc5b040778066033c6c880cd1e7a000c76d96591ca2380c9ce8ed3035207b40b3802d002601140008f4700ee02a479f40cf80063b6c0f68167003e004203bc4490c4601dc2fb807e819b000c76d96591ca2380c9ce8ed3035207b40b3811900d63cec90591591e8a013c79f40ab9fa63642054c2e708da44d2041cf43155a05fcb2c8e50806700cc0d08e03000201ac79d808f1b2200f479880831e0a2b1c89e90cd2d11020e01981a11c0600040358f3b011e364401e8f3101ea018c2df8aaf0e061c3c4a880a51e5e0aa486b4033800201ac79d808f1b223cc4041865b0cba3d1c05480331d4605c472f8e508067000c76d800103da088c0558e510d0222540b594b70c0e00cc0168654815704847ca40a98002023c0548d90810700040358f3b011e364404180a99e862ab40bf8ff51ca1020e0418f47000201ac79d808f091a000c76d8001228e3d1422c806b1e76023c6c88f311c0600f407a9689139a1c2438587710f6a11f4054847e810700040358f3b011e36447988e0301ea000c76d85f30a2e2abc4e680650e121c2c3b887b50106451c7a284592d0e11f4054c56f014608941e68310810700942f98aad0da607b455282c302c501fe07a8e01014d01de01e96890e061c3c07a80a722de06842b7822280d7380c0018edb001201ac03b80712bc101de0018edb00263644033844d01ea02440388f3900ee0aa490487170e1e1ed4415847d0ade196c072807f20fe07540f6871b1d462ab416f8171057639440e286d680ff000c76d82a924121c3479c80130426))))) (q (q (q (ReplayFast.packedGroup 6 0x422409f833b1e0905de0088e5102bb046c08e890e80ff115c226807e820f164c0838eda82a3118404287811db504560088e510352047438087030e761c3c08a818a825f00447288ed30352364407780031e76478c2f28f411e8604962308780822b004472881a90002078c0f08f451e7211ac7148d3f02a10416381905723e102ae000918d25d659a2042cf3d08c2000404281051b2220b424584891e8a02ac7018051016e516490b4105810a3cf423080111ca2000c00080f7020a1c04383874d022a06840d78e03016a174ca3d80230a4e10fc7a2896f1d4607cc960905f054255ca08ac46100021224083c0030ade161c10681dd1e89041607b80111ca200fc001807c810b3cf40ff80111ca2000c0428d91007e03dc85181ff1e7a02146c880f70022394476981d7034611840018001041a15bc24440859da611840088001105a12247a2858d010a380c02881cd0169038e0088e51034604740018f4301c645e46c880e51e75040e0088e510e7e435207ec00305ce0bcc79880b31e7103961f980572869038e0088e5103ae1a147a080f70bca3cec7dd850b0cfd033e2858fba818f5a8479e40b381fa4492055c4610ade027c00080ab1db6164c0f58e8f05a602cc0f481e71e723a8c09483bd02c902ce7a18091013e02cc07982491e6102ce267845f00da4254b0690930a1621c47dd8f3a8157024422f806d00223944001800103ba03c40d7917d041a0b4c3a5905f0e6207cc75184d92b6102160088e510ade000c0d480731e86164c76d8e77066901ce0088e51023a117c00184cf0fb6142c7dd8f3b10e253ec8bc4053a39a014a038c0111ca2000c0fd81f103ee3a8c76d8ed303461b6a029cf3b0ade3d040018009020e3642009d3d121ea2672008c033002201c40398f3b00a63a8c09080851e82040c059822b1b22004c05540b38a7659642ce408581663cf423180850166108479e408581663cf40398071002200cc1fd92a31795014e02980b3240e3cf2029c011010a3b4c06380cf1b22014c0a340cf9db601cc79d80711e860044019856f0006010c383874d066a452470140c780e63cec00880330002031c7a2858b1e82040c84d8d9100260392063c0851da601c47a180330ade000c00084d117da1cdc2ec87cd0e0e13dc25480cf0022000c59880ab9c6a380a042c07300e200440428423253e052a042c0851e8a01c47a184d100e63cec00880330ade000c0008edb21ee364402187070f9613dc254814a810b01cc038801100664844951814a8087010c4134073806602ac29a80731e7a0214b158f3e80e702ac261801100e6382a042c001019e116c0088001015648e470180711e8600cc0018b3100521c2c26787b51e8a02142c18f40815702ac0634085806615bc07d8085025e11ea063cf3d016701c407140ab80c2000405580c71e82118c00080b2818f0214701807307e2004c2248feb1e7d004e0018b310e161ed4383874d0e061c3c0778011006615bc23d845908aa3d1479f94b9013e29747698f31066a004c76d407380e60214701407387e2048475181231da6077c08c80711e8600cc2b78003018e057439885d90e961c1c19a8edb21362cc46c8407180e601c408a8f3a80e30414000803321ee36440428e03007a03bc2b7800300e23d042c9858d0b0e3b6c7a281dd024a3cfc22e83eb089605dc7698189110a067c0c087a2833f0f3479f80110866142c21481f51e720f4479891d3180d062607780030e96060638290e482ef069428a407180e6000487b8d9100e211545514105820a3cfc092d15900e504160828f410552000401990f71b220214701803d0ade1242082c001006601cc231822f1f1902160008011240901ce00090f71b223cf40398f4108ae01c479d84c100e23cec07d8011006615bc0018001247255fc70183f316623cfc38584491d0d01ce0398f3b0022397a039c0330b263b6c2c38f4503ba000487b8d9101ee0a7479e806d0ade000c021807d0e021c1c382896f0e9a3a8c442812111ba059c2b4884d07923ce484a83a3132d01c600880330ade000c08193d121ea20aa008c0330ade000c0d080711c0601640e181bd1db63b4c0eb80731e7605dc7a080ff041a1d2c38293d100223642039c0711c06070c76d81bd1da6075c0d08033000201cc0828085014f40fc6c840858ade000c07b820d0e961d34382808521063c12042d35927760af41638f311e5e0a746a84073800201cc0388e0303863b6c0de8ed303ae00cc2b7800303423d0407f820d0e961c1400090831e0a440cb284071806606842b780711e7602146c880a71db605dc7a080ef00062cc409287071e8a1d347d94177806614f4000934908ce122a0a8cf2f12a23cc2082c53d08c602ce9a4848a814f02140d081b71da6029cb2c8ea2814f05fc6c880030e022cc2042c0711e7600040824071810a03bc07880711b2102160198001014e3d0c0428ea321ee06842b780031b22478c7a085931db602cc36d4085814e3d0c01981a10ade000c000812121ba3d140428d9123c63d042c98edb03ba2b12059c74b0e0a2cc2053c001014e3a8c05981511da600cc2b7800316621c1c3a683352cb23b6a059c0a71d46068400081f3036e3b6c059844d08963d0479f905f010a36441b08f450a4e558c151957320c102ce0248003000202cc0a8c0851b21) (ReplayFast.packedGroup 6 0x575a03bc0451b22485c0d080771e82115c036807b00e63b6c07f80111ca2094476981cd023a14e42b2844103fa3ce4835861d1e5d011603b8f41008a3cec03d80731db60044728800327a21c0439d80930ade09445344093800601dc7a080451e764f44383874d08ae01b403d80731db603fc04f80111ca2000403880eb05a6024c76985270ada352c22040938126075c0d186fc80f701cc76d80771e8203fc0088e5100063d140ee85752272000c0228f3b0e961c149e8800c80ef01cc76d80190002118404283f91f924fcc089918c80e700640928f41027e000c0228f3b00e636449e8870501f6019c00c800100ee3a8c03581ed02d63b4c049807b03c607847a28f3908d609941e3931280f7115c04f8001212a0b4c23680ea80ef115c00c80470006011479d80731b224f44380872d0e0a03ec033800128723d142c4825104ca3b4c169809303be4252023c0111ca2046408d804680e7002c00880451ca201cc76981a9020a42940974073812200640088e51000601ac751811b05123d140f3807311320b4c8ac8f3d053a13643cb80ef01e636448948f3080e700640358ea305123d140088e510236011479d80031e8204fc22b8051a872136439b879d2371011600c80111ca2000c0228e0322b23cf40288f41020a03d40d781a91db63b4c8ab8d9113f21c040358ea312de0a247a2406b825252da028c01922b20542022c05d000202d498e83f302aa104200cc011008a380c039805100ee00640bb8f3a803301ec0d0807707f211a40358ed300323d140f180111ca204747a1800322f21c9439d8fd7031501ee0228e0300e6014400080b480ef0064054407380323d140358ed3008a380c7a1842b0002364403d80cf01f203dc7a08f311db611840c091df1e7a01dc0d081c700e6474c9ec4077899e00447288003171e01bc79d84ab00ee21c200cc46b002239440358ed3023a01147018f43000600040508f3b003202e405b8ce50342008c6c891790bca10f439280bd0a16465200cc0111ca2028479d804d08d601ac769811d01260114701800300020aa4060802300a2016c21e92471b223c14285860900ce19fc76d826505a60a6c7978231052a1d9c382801927a20fa47a081811e7903060508f3b0a4611ac0088e5100d63b4c08e80451c063d0c0018001016a06848bc87250e76030476d81c72526110458188c90a16062c0ef81e11d463ce48d28164818300447288f4300d63b4c08e800322f21ca408140a1808a380c000931d11064a4c5ed406b808a380c000806b1e8a02840d09219297102860508f411e8601ac7a2846b0a4e4e2c79d80111ca2000c0608ea3023645e4392879310da3f2479e40c180d63d140fb846b013e000409491dd077a1f3a035c0a11e8201147018f430856004472880030ae2033c08a80e503723b6c0ee80c101fe08343a5873110ea3a8c0f9812900d6027c00080eb01c610fa072c0451c0610ac05080e51e8104560508f41008a380c0d0842b01cb485c067cd9101f601ea050c0451c06000423080cf0a4202840d081148143033c2948001008a380c0508f451e8603940c981eb242e2e3c76d8d9106c23cea072c0cf0a4200040228e0308c2417c0728115816a51ec0119293087d03960678001008a380c0508f4508c23d0c04f842b0372065c76d81dd018210fc0718d9101ee01ea071c60905a60144672803905520a6c1168f2f052a25b407e40c18ae60044728800307ce0fcc1fc8f3b1e7a12ac26780c0819f00040228e0301423d142308f430022394400185d327163f2421e81b91e763cf41f38edb095617b2050c09f0a4e07dc1d69563004602dc3138fc51a9642aa022cf430022394400080a1008a033c76d80f1035e03940828f4501c63b4c29381f71f76417c79d84ab022a3a8c0a0856f04a10456293846110aa110490f945d0c622202071c0cf1db6004472881af020a3d0c08e81d702061ca434180e31e761d247dd873d1fa1033e7a1809f0022394400180091b2203bc59881891da606a42f28115020a033c79d4189801210ac0c68f450a4e3f840088e51036a0412072c42b031a00447288f430006000407881dd035e15cc082820d01ca1d2c79d909310e2062479e418d9b2203bc03d418987f211a4987418180023f241fc846927e61224089d3d52a8901ee7a18f3f002239446c8803f000601ec7a0857100fa1c043c9806b03023cec43881131e7906067a1807b1e8215c46c8845900060044728803f00fa1c0439688751d461c1c3e5809f00ce00049c5850b250e031c07582d31c623b4c09495fb22b222cc79e806f099e13ea063c0111ca207b40f9818d1db501ee7a180111ca2364401f8003030201ec38087930312031c79d418988c200441f98fbb149e4a1c0c4866d27aa1694947418980024fc20c0c4611b22004400081891f764a1c0c093f083133d0c0088e51007e000c79d807d0e021e4c063c871018d06061f9866d27aa4a3c2dc827e82bb04140538025020a000c00080ef1662205c38382a90e9a05747988467049219c4193931103aa0f3410b820b1db505761548063030104160088e5102ba04120c0c2ad21ae3cba0bbc3f328663f2209fd1591e79041609f8d911e8203d40088e51008a028400189f9020a205a09fd3991e82004472880450006000479d91e31ffe3644388872902ee)) (q (ReplayFast.packedGroup 6 0x24ecb128786802f24dc4978082802b002c76d8087001b3cf40058edb00023a8c006801509b2134c7a28f43228e06847d78e03214a041200acf3d00323cfc751885b0022394408d800300021e642ec943912ca4f4c7a28ed31e72026c51d400d9d463cf400c8f3f002239440018d91007e003400b885a801b36440068ea31e7a13642698f451e86002c76d858903e20044728803f00323cfc79e8003002a3d0407d807d0e021e7c67c850b2b8900560058edb000200a2006c0111ca23a8c08d80191e7e3cf422d800b1db6000c000800d1e82005479d805100523d1200bc7990f3a17643858fbd2b610056751800d1e823cf400a80171c0500a62c592ea802f002c76d801700323cfc0018029009e3d0a014c0191e7e002c76d80030b2602ac01440159d4600347a080191e7e3cf422d800b1db600447288003171e06e40e38ed303be010c798903f1b2200fc07c80151e86164c9a48486802b134c03e80150e01010e5c7805d23f2441a006c0191e7e002c76d8449088e380c79d805d1522292c0d08ed3001a03ec00bd1571b2100360088e5100163b6c00191571b2200fc03e817f0e01002e0058705001a3d0407f80111ca2000c00494cd1b21002e00680771c06005c79d800b1e8215d407f81dd000600043a5820d034248e200bc00d00ee380c0058f410aea006479f8003002613a2006c0171e76002c0ee80191e7e0044728800300a601cc0068e03089650ac02287110e1e1514398806923de3cf4751846303e646c2006c0851e7a010c0088e51002e3cec026800b03ba006479f8003001901ce02180191e7e005c79d80111ca20134005845d03ba000c0498e03010a3cf4006c07313ce1c1403e800c810b0004042409387d6112ca159613086502167dc802300f7118c038918d2ca202d2038c22f229d01a602180191e7e002c22e81dd012e01b4039871a80a7006479f80171e760fac00580111ca23b4c28788590e8a1e942f1844b1c0619fc2744045889646b2021c00d002e011405f80111ca23cec026800b0006000403e87070e9a010c79e84631f720fec244810725a20684340404380060044728804d017e01f438082d300323cfc22e80011e6625bc2e68ea300863cc402984670ce22312029c0191e7e07cc45580c6808b3cec00580111ca2000c7a18573095626344f589868087000416c82d51e723cbc04e9154802f005c769809b008607cc05380191e7e002c0088e5100060004033803f01ee01f438082ff05a6119c07540438016004472880031d4640fc6c8803f01ee01f4380896f0125005e00580191e7e0044728850f0cfe029a005c0191e7e3d1400b845b1e7a002c9058f3a80173d1402280191e7e005c22a8f411e860044728800b1b2200fc41387070e9a1c0c3c687010ec60324229800109560fac203844b085e10b4701867f01323b4c0fb8d9d01d6092479780fd1e62068496189d31e09002e7a2804500323cfc00b845b1e7a11547a08f430022394481f8f3b0956002c0fd91a31f7227143688035272e3d1c650808d02d9002e0088e511e8612ac00c8f3f00063a8c08d800a802f010c79c81db008a3d0c7a280191e7e025c0088e510002014c6c8803f01ee209c03d87030e0e0b6416f870f0e9a3cc46ce801700e207dc70185771da60ae47a081a30bca4d6479d405380863ce40228f431e8a006479f80111ca2000403480a1010a0b7c6ce81f71da604740d18053207e3cec1f5868308161e4439540a1808a3d14029806d1e7a3d0c0088e5124163ee479d93970956238a042c0431e72076c00c8f3f012e000438d87ed0e1e1d1c00b90711c05005e0ed80111ca2000c0d78077245602cc10582a91e620f3400b407b80ce411c413400b8016112c8cf406981e2002a021c0451e863d1400c8f3f0022394400080691e76013425583eb010a364402187030f1a101c225807a810b004472880451e8601a479d84ab1e8a006479f800300023f9451d8e030136112c8cf811d1da501a60428069014d024e8f48f3c80d303dc0088e51007e3d140fe8001010a11946e98f2f008a3d0c41387030e1e01a470181af014a254415482af1e62057417290e31e8d01a60008068810b3d14000807700f7380c034c0991475014e03b800a808b3d1400086ff000600447288f4500a6364401f80f700fa1c0439d80451e7a01dc701807b1d46076403481f714d101ee7a280771c0602640228f3d0006004472880531b2200fc07b807d0e0200040fd806903b6047a034c09900323cfc22d806d012e00043f682d30291014e034805280ef004472881af020901ce07880f709d2380a029c00100a6119403b848880a7006479f80451e7a116c1f68f3b00ee014c3d68073083201b404b8f4101fe111c467807b13261c6a03dc65b0b9a0044728804d00323cfc16984730ca6182499740779e76006479f80451e7a116c0088e51000615bc2c38f4101fe111c009847b1b221eb4387942b001501ce00c8f3f008a3cf41f6845b0f2a424c3d780530ade161c7a080ff088e11ea029c0111ca2013400c8f3f0002014c9758f4080a71e342238408808b00040228053234600040228f410a0e000c35786cd0c062bb2022c46f280500668ac80451c0601cc76d80111ca206bc082808500310116236813f00f601cc00c8011008a364490b8ce500ee16040e692930a4e) (q (ReplayFast.packedGroup 6 0x55fc348868923f600ec02e86cb09c2010402580670b9e023c0b792b91ae1023e95c8d6080cf00f480985a30c52594430a404b93162644218898480832bc40478dbf10a2010407b80ef1bf101060208f011c463b3479681af03b2501495c8f52808325dc03384d90236386c77c8f25035e083402091ab0e961ca402540679bda1bdc74f81af280a4ae47574057807a1a24366804520261a448fd805d2002169cabf85a3083e16e42d480352b1e1aec0068007010615bc6fa809300ce39fc7cb8efb1f1e387c5788ec512ee015a049c16720a2534c3d340679bea196c0338093050a0a2c95c8f088127391c3c485fc80cf37d46bc8db71aaa36bc6a08d6903ba05bc02bc4d914f1011601e86290b861a243658f8d007a18a42e19013006a0c742e58007010619ec9b591df02961a045c98838807b0114041800726d600f44834045a10e00f402b8035008a019c66784311921019e1cd8be480af18a401a89f3007a204c4b587870296141473e404594aa291c2188a36807b00340038083006a18a42b7806f02c6011415494592caa0dfc6d48ef51f0e019c0ee805713ee3da47be8093099a00f473392a5029500f670c803d1dea385c0bd91aa81273e1c0418ef503ba00d431485990cf63e0429d891d23be052c7ac8e1925f20b7451e4057808a00d4041816328b259541bf8057000e0e7c04985990a76052c3bf89411ccd024e338806f006a0114a2c84cd0906020cb2a814500ae09549d495750d6e18a495282cd070247ea02bc045006a001c041805f121236c2022c035000e011402b805faa72051202bc06f006a0114003808129e90116037802b008a00ac006803502c6020c02b88130a0a13cc77f4057805624b2022c05f203100c6b2f85c4805b295452189ff148e28dc7498a0a801333240048000801b001c04180350c523ebc0168605214a44a48938ff9214e4e64045859926d6550c06a802100de14ec16882a7001900b600380830c5231d42e28bf30b4e015c81f89030821001e01880070aba00d42ff87a6800f2f54049802d0ab6318c10d86e706d218a401a80830126011401885ff000e1b9c370863f28b24a9441f80998662222a003c6e70a8605141bb88db1992001c04c89e10dae4a942c089db135e258c4618c908063024c0168629013a00c42ad8c630cf6121410d409d808a024c01a80830c52039c0fe855d24b6516404e809f21c255d436b92a50b025754053409d8c523f1433d4045812600b43148605008a156c2ae940b18c643ac33d40458c0a024c01680350c5200c407387a70c0a18a49249575204e1abc641804504aa37fc27e834b23f502666408c7918e60bbc6324031aa3a442c509402d814a0074017802d04ae028a016c0a528b200c404c802d003a027401a95d7010618a49528fc518d63b4420888a3029e08d4434903b11cd029606e80d90ada18a4302944d2815028e03788fe813f160c8e940938c525944837408788623952041c08701064d22043c6291f8d00d601a830f0c6200ac8378035010e16943148255031e172201acff9013e024c30280870c5e169431486310056194401a84430c424c9486b806f154a32445948bad1462028c12787ef1bf60a046fe4035813e024c3028087014a18c401586510c52169431994ef13be00d432280a90a0a1642054c6311476045c9898619014f1a043c3879a814b19b4049409f812619b4049903d013e021ca77861924b60e7c31894590c0a17cc31980850ada164427080a12086241a050c41d1465027e81e8451010e18c4a2c85a501863904247829f016a0cc4b21409b81c24d2204bd04121ae523a049c0870c52522c33d848501264d24844858d010e18a4a77867b090a1864a459651099a169431a85c30c5e14ec1f195d5262e45540be828c812718a42d285c3269214f429a962b0186275a043c66f010e169431492a5251d021e337948b0c52169431082b71a9d02161d983e2806b007c01a923d1411020e2c785850b21020611d82ed054d01f60a2950280f7087c10b864d0c9603aa03bc4b703564982039c7a9293101c671985cf1c4d01ae09c813716ed01a60e785db021201c202cc1fd0dd9014e1da831e80731694061825304aa54c421d803880a30a641d8838c809f016409181bd028d011e12e8000808b168c2e1923b09b9010ea0f891709ba018c8c2403f8a724a4a014c3050fc5006674a8167025a132200bc303060229ca00ac55905e61ba2009c2770d664e1a008ca6d07322a12006c96b1726142459a400b804a027c1bb81451efa248493589268013350c558825d1851000e06c81f7026600e2000c0171e82003400984210046004472880091b2200fc0058edb0006000400a8b311c0647f403891072316020200ac0191e7e00a400a8f3b07d6004472880091b2200fc7564029802e3d0400680130842008c00a8f3b00323cfc000844b00f6380a00bc0191e7e005479d83eb0012364400180fb088e48da009c0151e7600246c8800d00323cfc001846308de3d047a293d1002608d43808545131100568e6800d802a00340058edb03da00044498220802b002c76d800d03da006479f80111ca2000c0d080151b2200fc01494b7008e01ac096816b1da6005c2c485931e8a3d040f1850f01f621da00bc00b1db6000400b822880533d0c0058edb001a07b4008816b0f7a) (ReplayFast.packedGroup 6 0x25c4352895f065e18b40798065127e039457a86d7019e263c2d0890104ba446c286898b073614e449940cf8182033a079c0f300af015c4a440f381ca1814abe8dbb0127024c078c605000e02a2077c5a3014503964af8995073225241c9897b03a618240b1884f0c5a59440378985131a03944cb802b217209bc03240e59fe24a5c308837b0355038618280e080c301840a385b31909017631b805c81c718c425b409ba9de026a070c60910b9037ea4882c8816311ac05840db8eb200aa068c19d2515019e0958066819f168c4f140c9843a0862063c34b1715006e466801a8173034c1b4407f833a0a5a039c04900fd01c649f90ff046a29d403180cf15120344b288a9500e601c4063862515362a7c6858aa080e708d40678a890d56056453a832f154e02e454b813b092a526427388d500e61edc39c87790f8215443778183030a40a41a384df01ee0e942e886ea8173018c87f80d114ea02e406440d194ea033c544823521fe2a7427580d1154e22c454b8e2b00ca2a5423c851e81a32a7406880cf151208d453a90ff00c6534c2a19023067e2a5a068c235019e2a240ac8a75065e0e7c2bd8aa7076a0322067ca7500c60904064406394ea018c06440bb866200e42474063954a29d454a8063154e033c0b180bb0c5a0e6c4e692012ca2249454b8a9d1536239424b84ef0fa62be2067c063154e29d402986a680c72a9403780cf02c634542d2806301a227341ce8a5f04a654c42d540d1954a033c0b18a75051e1a9a067caa50db229d454a90b910421be41cc839b14be2734316802b2ca20194afe8a9c81930e4c54540c78c0203042d18f0d0175030630082f1208218b45c38042817f18b483740938c0218a4aba8093081a010a05ecc0f1842443c1cd8af3140a0a3c492883b183630548298c16817313f4424888708ca14f410e86d700d206640c8910a816f0adc45f867a816716940619531116502ae4e18c4081530b6c2339331219e21cc92d40a7873e0402052c6ad0549028e35786011bfe171a04fc31510ad02765cc912c813700e4228409385e24ffa047c31b06b60b6a040d49501b5017e94e84fd135900562ac80150c82037c02f808100e2037ca81408786ea320a038c0150c0201c2040c0150c96190447e4071811e4ef200ad3410ab2020496b8467002a534c0388485043607d4043408f81be16b41ba4071802a02042ac92d70a6a119c9308cf2802b16b446d808125ae00543368606802b020496b807101a2156400a80d30a0a2ecc81c8a4f0c624fc200ac0df06f2020496b846700e203449a08249002a03ac282810f18de464c6c0893e802b01c404092d701a2156429a80150c921a2c2958a4f25a21412038c08f00e212740a540718126135419e80710d5a1a52038c535012615642958613011e020426a918f00e219cc0a34093811e14d42ac918f01024b5c04d84670126205204dd2d70ab214d4345852b04d254fa049c0810ab21ba400a81f509ea194a047c8250332020496b8467002a156429a852f010e0d9c3099650810f40f440a40818ab254e4040408386fe0db2007c0f5001d020600380df0ab214d4040852f0a561a2c3748015070a06648d08e110ca50206003853508da497c29a92970ab2572432480df028a5692038c50501a10176998834f0961015e1cc895e80973f641eb94d2808b02046ef404191b6011a01ec93706664ae201ac37f082900be10e88b8804b3dac46b83e2800f18a4aa28006803b00bc00e9618801b07048b84007801a001c04180250cda166a012c00d0c0a026a006c007010618a401e8045008200c402b800d0a7613f42cb400d8c5200f402080452bf64ae404e80352b1e00c40478093004a101400680070106017411a804b00e22a7c6628cb3191a0a1404340719ab213646a3404b8b9e01c471c8d4d02ea012a04ec03d008a18a402080312bf61d64340853d281a095a025c04b131e262c4c38991130a1684873860b099e49fa049c0250c5201040188035008a563c01e800d000e020c02e8ff3011e2bc411a804b1f2e1364762408fa00205a49e186b11e21019e1a68168804b18a40208031006a0114ac7803d001a020c012805725f601747c78ef91b66019c73c40578c52320c81386af09fa37fc8fd834b008500963148041006200f4022802500ae320c81386af09fa37fc93e804320020d2c2814057807a18a402e80571fe65944340406782f6012a02ec045000e020c3b28c0880af003401e862925f6010401a80452b1e020c7f98e731aa638fc730927d200257ec02b8169011d015e0418e3f01ee1ac495c86951ca60d341a482851c5a52247344041808a00f434490130d9a4004020939d20a24e7c0b4404180ae011401e90130d221a248fd805d00761b2c27085a72afe168c20f85b90b521aec0068007010600d42b7804100ce0014049809d1ab2351c26c80a30b9e027a051cd0f1a0e10c466e409fa572353204ec65b1e060a2c14292b91c91024e6a98e3f011f38b40ba804a80cf00d4041800d0b46107c02b804b00ce023c6bb816f1acd023e0bd835080cf15bc01a8083000e003401e86bb0b52168c02285b92026107c2d3957f0d221a248fd803b00ba015c36584e10082012c32d806702f605c464e8e8905163c0a033c0570ade00d40418007001a00f42d485a3008a16e4809841f0b4e)))) (q (q (ReplayFast.packedGroup 6 0x12e0129033292248f40b492e100c100de01286050c521b2c946868900624eb4afd80f104ad0096012804b006e009c22284e48097009402585bb2401012e01280370d961a24357940b01b6522c3274037804a14fc01b85c1098900de012868b0d9616f4900402580be429c02f80370b7e00dc02f86cb009640cc3579491004a48f40b4806100ad009636586af2816009c81980a900ae01840b5802501ce3f2a030c071006605f41ed89448097130c2e04037806e1b2c3458689201100de02f80330d8e16d401b8c8521d900de30280272066015c41e803709924fac0be895d1fde012c32b405f80be018441e844515d218143274061a06600cc05a80d52732018406f93eb098e1b5494686c700cd0186030805f09861b5c2db86250eb2193a06fc071024a00ca030d033006602d406a939900be00dc200802700e21abc81386cb090e019c0308085134e2bb47938db904fa3d3a06ac83d292902d605a883d023d02d6019939900e222dc36382352066019c1f7883d2c7d019e9f580670b661a5202fc03716b901664ab8e9d09b23c8a01bc0370daa009c29b8d5b1f86158c4528027006e14dc7f486cb0066356c2b183d523aa19bc190883d0cf900de013803700b21a4c24e8ffb0ac5016601b84c500b20aac92e853080b3131c26280271fd201843654037a422452ca9184c6804f009c29d8059016a017c06a8037242210a426340d580b200cc013853b00e208d481980d4816b016401980270a7608d48198071016a03562ca8e430b2e1b5c1ed853b11a2128441e80071f82431424580e904ee037a05ac0590066009c29d88d1046a40cc2508071016a0f5c1ed86d7107a4a5c8d180d501bf0fbc91e90ed0b7a3fca06ad493071502d6013853b252e009c29d859d0596001c24580d5046a40cc25088d100b204646008071107a09dc1f7923d21da3fcc2df89ea806f009c29d86a9000e2baa013c0592066009c0b58f6b1306034c073859b000e122a013c83d2066037c48a9159084e00dcb1f8425218a035c01180b500ae052c01340df90f6015c01980df214a052c038903302fa0f6c7e380f70b7a524409540f78066052c06f90a500e240cc07b4125810a015a06fc033029601c481981251f5e015c340817d07b627bc06f85ee824b052c81981252bf609d402b8033273201c40be808507b616fc4a241258066052c038903300ae0494099886301ed0496019814b00e208d481990a7292205f4097820507b630442738124826700cc0a5805700e240cc09980f781ee0212099d461224e44a429a859b07c60ed4a8e412f80d6185412e81591d563a9c7528de324e23aa2096ce831d9205bc77e412b8d02237a092c0570d0225fc6ab410589ce13ac64c408582fa0f6c04240df820a09d413b80df004246fa035c93100d6281c09d89e8823f00cc81980f6820732f42788c9a810b040c4ec40699566021202cc53d043a212444382cb0dae300403483e3076a016208ecd370276268207bcf9f29261d7a019c6d30c0a03dc8198b7320663f647b386cf0d1a00cc07b8065175e01c47278047073e1fa207bc0f71fb240cc05e411b87be0adc1c440f7a0663d9c08e8032806f1094213803704f100ce7b3811f197a40cc7ec86d31ece03dc08d80330c0a332c36786890d1a1a2c60c8235024a40dc953883119361dd43908b12824b0e7c1c483df07c20b8408883250526056a019c03302363d9c868403382561b4c09290331ece020408f80f71fb218142df8a9f0066400424381690f0609145768e80806704b42b1825f006504b649295d482573d9c08f80f71fb204ac94b403380663c7c13e8da6825714dc261856304be399208fc88d1ece21ea08dcf67174d03de7b380f7023e2e9a07bc0f7023e3d9c08d8cd70276266a08dc0f7023e3d9c30a888d02561b4c7ec8605025a267c4e089bf136e104c271854b023504b609d8cff19fa326423c854b09d6046e7bf93151f0503de3698605023e3d9c7ec81350d9e1a2c4579287098e1b5426496250d1203dc5f88ba517be2ee48298ba9172e3a64a6040f7826a1b3c34584c9023e3d9c7ec88af250e097c26386d52c4a04ac08d868901ee04dc4d889c1136e266c82989bd073a2e5c74c895281ef292451a8a4514a624d423c849901ed04ae08f86cf026a1a2c7b38bd3025633a4b12839b148104ae7b3811f17a604ec4d44125a41e455c1f2411f82363d9c819811d8102000412e8070823740cc08d8fd90179046e092811f0d9e04d436985f30d2e1a2c7ec90331702046c4579287174a2dd45e892ae8237046c08e41258c0a1b4a08fcfd920662e1436f8fd90d9e04d48198b850d1658944bc8c34823b3f6481989e9170a22341ab411ba06601ac857411986d6108208bc57f073225d208ad5992b2a54e40fb81428227015c2768234820f163c94b4103820a05e40818173204904166b58b7f050e0a04724410382f24f8207fceaf1dc605d46cb40fd92aa3bb475c816f1cb903ee44d89bb117503e61da9055114a0354064822281ef13ac3f240f3811a1afa072c5a30c02193440780c10b8e028cafd8270805317dc014405792be588c4af805713220e6c147893280af015c072957d048203dc07280f300ca24fc2fb80f881ef03ecabe80e501e603dc3ad899681f725c40798065127e039441987f30eae03e6067898e81ef) (q (ReplayFast.packedGroup 6 0x21441086f9011a2d1c32f402f810a00741db8ba5175e00bc0329575080a168c35b967d010a206c3dc8bc1095a124c47c402f90461fac40c8fa910361ee411a903729da152ca5383cf1762126c0d892aa803b00740178961073e02348218bae805f0074037810b005e092c0398b16805f042c037801d005e001c2d186b72812275caa283310712067406885bd173211c2017c00700ca021440c8fa9011a0434ad68117005e56d2086c00700ca555c017861e8217021400e80e1175e20647d482352b5a2e8a070c535252d01ee3b080e10a9e01ec53d40e194fa01ee0709663175100760038065010a208437c8641011a0f0433082f52a6e150c5d4801510361f44037810b01da0f8c00e807a81db0054076410b907642c4ac19557114e532a079c25500dd005e1ca8017011a4bc4079869d1719041e2369041087d04168c9899481fb1adc0688bee81f7057c4ca808d02263e12071cb47175501de003934900ee0452062c05d0cc9018e531838880bf31b406240418082019465d804100be018c1d540a7800e2182031c007197218dc356863101e20ed407189a31629017e35d805f00ca2e8c31b8cb30d36591c18d80631b9a20643bb805d182a0cbc12e80a70685017e03280070c6204540a2404199762e8c02f80fb00821f52076c1450d6a0f241e083312b3202647d2881f061101060208ba3252e14f434340418cb60ed4af0802702c62e8c0208cb51962018c07e95c10a861a1c076815502022fd464b82f509de199a07ec6b50d6630546198cb281f732ec0208cb881ef1f9c402857d03fe198c17a88a481db1ad41988784819f0a443a94027876a009c320867680bf59045858cbb0082017c65d407393e242c410e853d123a4c140df405f80b2187c1bd805e80db17dcacf405981520c4c25940418722010201ec3b906e600f2020cc4f11e60c1c5d1804119660e640678b1e8083313c002898b00821b2460a8ba300da325c09d80710b9a17dc1cc825d11b6396458f814b0116237494b81a11b2e3abc0e280591c8a3b8a020cc1500e2320c0208cb280db2e8c1cd8a2702aa56f201dc0c1122d003e48a912702163bd40868f61021e3e040768faf1c323ddc03684571ff2429c045939900763c847338f7114ae0acc70b807300ae01c400782fb040103d635986ad19921ad434683770ed6011a06fc6ad1bed025635a86ad06f60206af0868b07c20f7c0888011012a0c5c28c80810a6618f4747409587c20f7c088868d01ea1a3408d86ad0c1d02062af8dd680230f7c00886b30d6a57841f0821720fa087404081110d5a1a3404a8cc901be01ac07ac32505c20e2206fc04711d9025600883df0d661ad4af083e1042e41f47b580810d5a0254083806b0226210a04ac111012901ae10e8107252e14ec4b9814b00d6398a008c0df0d6a1acc040801107c2090c35a86b30d5a0004065877b252e1ad47b582430d5a1acc34486070c5a3c342e188e12262130c25e824500ad037e35a86b30d5a0204000801101960f7c17383e102224754192863101b7044c0b19114819733244f080ab0a8a037a008c6ad01b6032c00886b30d6a1ab4040800101960f840ff80db01ea03dc12e89c881970f840ff86b30d6a036c07a8fbf07c207fc35986b50102036c07a80f701f6000412e80ca81f71ad435983e103fe036c07a8fbf174a0f8435986b501b607fc07a8fbf2c3d03de35686b3199203dc5d288c117bd03de35986ad19922d6c4608b5281eb020407a8b4907322f4a07ac00101ea29941cc8a7a81eb097457b839916f1037e61b80471581036e35686b30d121a3406d811b1e19036e121860681ab3e1c2e78f74816b57046d09076815f119455540a987920ee49b49141256a06746ce80b92141009e1da82cf0542528c057838d03ee352a012c37f0296089401280268123026c2474085811a044c361405d800e54040ce83af0e6618a4198831b24b607ac7f7897d0cf617fc02e844e80f30a8407d4077ab32146ca9c406784124a22030c06115b900fe01f8c5f2bd23e740c3842b139d018601f8bb480bf01dc10e95ce80b301e4038404b82be015a024cbe90b5e0e3201bc62b06361d4c6d8400986ee0022019ca9313aa081c565402792d638f2012c981137100860f88148800b20f4019808b046a00cc48a90a5273240cc46d8027004a015c08289111f5e01c4010812f000a38bc7408e571ce239d4131809102ae05640a980f5089a012422b83e91846096412d9068804300cc0108027006e51843568faf2736072c0fb9076806f2d74010c235004e009402b8105206600cc03889111f5e4e647fc808b224e429c89490a528c224540108b4101fa04b413a805904f63f3c4fa4033804a009c0388235006640cc01b804b0d8e017c0308c9900ae52643db8777182e32f4355832f0edd018601b806500c240cc019823500e2009c012803700961b1c02f878300ae0cbc355848702b2019c12e8399068e1de446a884b16363d3447a92b880cf444c64d8ec7027623747404061a06600cc11a8027004a00dc02585f30d8e017c02b8065046a00948198c0f18223514a4c405f8f06121c5d28ba716e6257c0ac8065168e1a847638845175d012e3658689004a40cc02b805f2922012c31685c32002322c0b4806080bf00cc02b802500e240cc76190012bf6322c0b482750109) (ReplayFast.packedGroup 6 0x8d42a58cd4803b1a4400c838b1eaa1a240058009000e065405694ab005500660058037000e0064636801d1c5623bc015401daab2002c01b801918da007400380e701ae08a4a0680e90b461a24348868f001207243168089005a0dfc0418d992a16007c1c78fd3016e09fc4958ef311a63bd2016c6890012001c36588ef097a2fcc12a80d71fa61a2400485a30d1e03a4044800701ce00dc1148071113e015c1018ee0803b1a442d186890d1e00240e48037000e18b49f68533273a23bc04140198b46002c348844e801700240e48037000e18b4154863f00ee50340a280190016167c34886890b4e168c7aa87350c7a1f0c00e86e9078a0f0c6318425252a069c08482d1059a16e44fe83850066248cb04802d06ee2afc06580008067001c2a0805b03960484053837f0a0e0b5a00ec0071b421592005c03700ee051400c801d078a18b40048031123e072431b86e3001648549a2821b02120b341c08695119647ea005c0090c5a00dc03b81450032007431e83c50cf6318cb04800a803b002448f862d0b8a18fc01b80070c6e00cc374863d0ace0072019d5e10c5a00242e280071ab600cc1c682b71ebd00ce05781f7142500660048077124a00dcb04807c8013181404d800900ee023c2ff9491006e0ddc0a280928013026c04785bf0b6a094c12a8007003200248e483310efa012c019835318ce27142014033800e023c04d801900120cc402585ff117a00dc2df887f0cda00ca025c0b1116a5562019cd2713a6350a004c5ff011e16fc12988bd04e6026c302803700661c7c7d790890012590c22140338c0a023c04d8037028a17fc2df8253117a09cc1bb8001000e00cc00c82550c5a012c04f8055079607f4aac84b880970b044f78ee5009635d202ac6050bfe001c06285d500a9031630281450bfe0ddc0008007006635d40258ee50cf20156221800880970a041cb40198bfe023c2df88bd0136181401b80070f4e349c80e9089044e150402a85070032012a04dc08f006e0a3c04d8a0d2a6218c431a89d301a60e82039c07314e502ae8448227020900ce0558032811f1814062808f00ee00aa062c605006e0ddc06240ab999202ac12e8c0d040e282a062c67500de18142ff809380e20004664825d183d023e037860500bb00dca814055806e18141bf403780ba024c02a80370bfe4c9430285f3018a01c405e808f048600041cf825d19921dfc665408f8c0a0dea01bc0c5011e181445e8036817b02f45b9408f8c5a001c04740c58c6e03c41da80c4806f0dec01b405586f60152061c62d0b4a0a8494791a0817701dc052404f8b4a013a05ac1452b060a3c4fd40038c0a000a053c605277a000c078837480e72a3c5b8405b89c2502c1bb835f00e60002001c003000e4a8402d4073999202ac12e8abb186d016e00180450c62001c4b384ff2222058c85f4045800e18c425b84b3008900260a280088007000c022c631014d007635986ad19921ad41bb949100021b8406580d4800718a402d80030d121714318868d0089000e31493ed076a0074003862900b6401c206840f0dd218f42b281fb2b421d442d491b70005016e3149201003a18142df806f1bed007631493ed0c52001c318863f29d618f46ef868d2211006e820923d094d005e2d186b706621a5400b801b2392016c465401b8d6e007435d837f01f9005e35b800d003a005c08985a306621a54249808510361ee400d8b072ad2251a00ec01d01a100362d186b706621a54316800d0bfe49f202dc2530429003635b85a30662472402780f30c5a044c34a8493002e173435d806f23f6094c3be800d056e436411a805b09fe121c1c980730db202d4acc80412c363142039c235113e158c7c48f991c421e2c3e2405b810a206c3e880731152016c0c383931892313c62a95ff189501ee29e88a880e7540436b81312676085ca52405b8a7a0744a898fe2801b1adc2d183312392013c079806f04a61df499c862d0d2a4ad41c78d831f4a016c194800d0599016eab995952379013e1508e990186492c49e401d866206741d7809c80370e4c00bc05b2bce005c5d78adb00362ea4a7780bb00dd006e34c8107003a03b429d807300ca016c037808510323ea440d87f9011a4fd436e95ab0a860e7c17a8adb04a601ec429849d1eae14b432a801b0522013c166410780e6019402d8017003a01bc04288191f520234312862d0226041c56d8baf27ea58dc2a1830317661d82076c01d01da127ca9a40edabbe2e940398065002e0074037808510461fac085956f01d9042e2d1808510461fac00e801700e60194aef8ba506aa03b65e7807f974a2d1c2bc4073802e168c00e806f0d6e023400386290bfe55d45d295df170e00c46ff8355179e158c7cd8f870696383a02dc01d0b46016c03286290bfe21f40e48b8700624cc48a9405b803a01cc29d9297003a01bc039853b230e168c00e806f247a410499a807f00e61adcad4826d2152095c32a92d100b62e44349894305d501fe35b886a80e72e945a395df010a208c3f58579003a2e9400b86bb179e141c1d34017810a208437c808d002e18dc032865f147e18dc04288210df20194046866105ea0ee400e853b002a4a5c858807e802f005c31b8064802f01cc00b864101da20ec56d40ed8cb603b2017d0a72732172200ec02f0c6e019400e8073974a))) (q (ReplayFast.packedGroup 6 0x9c015802d0a2640b424b8cea805b5664a9c8543002a021440d87d1030e009c01580072b4500ae0c3808510421be440d87d1011a005400783950cc20df428995dc804f1b640208b390a2500860108025801e1aec01a4021801e008c32082390042003c011864104721aec1bb8001065a01ca010c3930d760ddca7b839b1fce011c4e54011804200443129651004a003c010868d0122275a012c0110042189434696510122037a010c6b50042008e007814480430084008800700c9008601080110d5a008c5d48b67107653fa011c6ad0022005401089db0d66332435a869700462e0c5f28bbd1a662a12011c5a1002a00b457f883b13a1008600880150d5a276c3598cc90d1a0aa41cc8be5175216845de872f030e3fecad240118046004401086b50169008634b80210046004401386c110361f443dc86b5028a1824346802b218e40ac202804d1a2a009409e802f0066559c7ce84db08b64cba019c8190f7e05141cc804b072600cc02940258d2e0044360881b0f72431c2028d15174a09bc012402b8d2e1acc01080230022009c36086b5005600fc5d240258d6a05145c48395004a2b7201fc145007e09bc5c48dad072a018201fc65b0be900ae01186970042004401386c110361f443dc86b5028a1a3401584ad095e101409e8d15005e0e4c1cc803f04de014e0488b0c807f3184508803f1609012e1c9826f180900be638839304de3172015c4950469009e01186b5002206cc0a240258d1a009200cc0192b9d008e01186ad17590096371925680471ab435a80251882008c5654025804a1ab4010802707362794356882516ae569432d86ad169a1a347fd81870732099c5f040278d5a1ad401380250d5a1acc66480210d6a1a5c3468091104a276c0158d1315a2339c69285f708f215145f08667030e0c147fd8c8080571684015802d865e1fdc40887fb0fe24d7c3ab882e805730dc61d85111851009e4e8802311d1009603280270c6212dc01686ad0049009e318800a804700b407a40218d5a259a00cc3b52bc2006400a821d043e008cae08b6b0041008e00c8013076a02a4013401980260ed400c9369004e570200cc3b52782006401186b504660cc4aca912d013a032481080c70bc20b6c1a0402380260ed40648022804f00ac0804023876a4f0413040138d5a570400282410e4616241ed83b5061607bc00c802320ee0324292853712ba046400980030d5a0014ae087230d924e9c07c4023800a1ab439186c92541006632094ef003200142d2862500a641941da86c9291600c486b80628033008c31886070c8e014c2d286250062170ca458019012e095c20893b9094a4302011c217043e35ca007c04b005e00440378255107600dc00783b52bc2009c01183e31a220c641498048809700bc00892970b0a4da403786bb06f620242c78113209201ac1da884280672304af48bd9238e3a2a008c033001e1aec1da804b06f60042025c02f006e0ed400795c1213e41dc6ad83e303ee0e34149806e8067003c08a402f805a1c8c02c90d2805b0ed404a402b87b60202011c64b0c9a0ed481a95e10172370200ec5610336574a007c3b52bc2149435d8095001e0dec198863b103e44da007c0950cd1000e00180230c52001c302801d001245cc00283170a02256c36b8d4f001d007600283d50d9a2d3c34486d7097a170a007c4bd29d60e22001c02b004600243028629000621f448640038056002443e860500561ac436580090c5245cc011906318f6000c016923d2082059c1b892db1a4e00742d28b91061e003c6a7924b15b100b63028023001231ec00180070c52496469690e08057021c011800920c61814001963b23ae353c302895a8047181401180051081008e00480030c0a18a433d8467000e00649a48023005612f4463804308220c3c32c402b8012000c3028629000e55d45c8959280471ac4004887d0c0a18a433d8007118e002400c91730006119c32c948b17220c3c00791fa803b44cc30e8d4e8033008c8208b871689002600c80090186002a00cc0090c5a2e1c00593ed0b4a3b3a007d4ef10cd002e00380090016003c00c862d168200746d087bb1425007600780070016158c5a080370012072400c862d0d220cc419c85c5123e051402f8375116627f42a492eb170e0334012401981b203742b5400f8016002401b80070c5a00642e2891f003a00ac6ff868d0d5e1adc8e68377000205147aa85cd2ab218e46e5800f200a36041419131207e3d6c660400f80023e1c0078f611eee0ffc6c08da908722ecc1af8acb15aa147c560402b80320074004862d0b8a002c01b800710ca00ac0a2802d005e2e1c01980b72c6a0e22019c37709fe259c3728cc8805f18b400480310b8a02dc5f4402d806e00ac0058c6d275100ae0048019123e18b40058037000e0cc4016804b170e0fd41fb956d234a0d4c01584ff005e00ca025c3bf0662472431680090062171401b800713fa012c1c78195026204a4091956d1a1a349c06d80aa8097002431680b70b8900ce11280fa805b0cc4004862d0032171400580b70711007600481c9257218b40048031123e072400e92cf12260e245f483f115bd0076004862d0062247c0e491c912b1006600e869100320e2414c85a30b4e1a243478009006e0224016805d0c1a42ca016c037028a026450c806e803f) (q (ReplayFast.packedGroup 6 0x1427e800300120034120804310f5003600380092ca1002e003807b0019001e00580092402001a005c00f0016000c0008011197a2e9c64d8cb300ae040c43787b907321f9c59180bb0482332c0338c5280230004280883c801f003c0d080079152001c005400f8012003c9dc89ec801f002c0038393001e283a006c0090dad002e001800b111e0004043800b801a0004002800900164804280400d8002002401d400b90f6000e00685cd0016000c327400f80124ee2001c00d0006002c2e68009051e01e2001c00f15b6002c5d780010012000c032807100da41bc40193b92ca23ea45d1958d1749003e5f78001000a003c11a84fd09c2002c001806507322cac59087190d41003e1cc8001000a002428096510ed9002e000800f0006002c2e680a517dd003e0058bef0016000400180650db201c4007892500820a3c5fd8011189234cc62a40118002000c03280291a51003e454800b8002000c03285cd0012001403885f7001e13f4b28803d0d02052c46d800b2159003e000800300ca1ab403885f7000a1734004800f2402015c01e884500321b248d38011001200048d38057000a004c5788e5f094a1ff42e54011800a4a5c25f801315e1003e00085cd001e00f400486d9277201042e6800111b6004c001806500e217dc002800900ae005412e804700221b248d38ee302f6365a00ac001000a1384001806516e6305c608811d181d00462e688db04ba011c00586c90116237407f400f800241bc00185cd007a1d6a005c25d008e1b2472c40098daa002494b8bee801318b4004800b0c4a56e2005c0090c4a2ea2004c00b00e2003c004862d21b5002636a85f70011003e00585f30c12001c00080050daa4a5c2d180bf1b8a13f410e80c10146286cafd95c6801b000c000400b8002002c00180648017182400386d50002196c0059297001a004c007830b114a01a43938b6f0d5a2c541da80052c16140477782e310d603ba007c6d5252e182425b80010d5a196c304800509fa0eec0729054801b1b5494b962c801701c436c8007017a1a9436a92970cb618240058adb2b3e200c7d48af50dba150c1cf906f0daa4a5c09384b70b32217c1f1400b8daa4a5c36c8007017a1824000800b0eea0e6458c800d073609344ee85b1024e07349df8187163e42dc11a400d87321824000800509c2546c09a906f024e4efcac5400b8db2001c05e86a50daa4a5c30488051062198436e82f5073e0f8c093906e80134d2403240078482000600086250012001c1478000801300340048699000e000437d89f100ca002c1cc8b21001e2c7c2a380110e32253a008c007000200344f8894c801f4ee4003400b800e4ee400480070002003437d89f12bbe40c441187eb174a01945d1854700fd0026003800100120a3c5f74009800e0004006800f175e0e641478b2a800f00344548007001e0282003c007001a1a64000906f1142189c150800908a2019407989ab00721dfc444839f05ea01240698df0800f003434c86d900020e6c454906f10d2189c15080090b4a11440328e9900e200e42fd877f248622241cf891b05ea02e46f84001801a0004454800f014200340038dc5000222a401b806502c642e441086f90cbe002c1cd8014801700dc0328a292bfa2882000c00d000e3714316800b003a051443c808510421be4000801700350006037825504a618b415480010022169c28e401d801a001c6e2800b00ca01c400780170036201c40e8085244602f200dc00d000e371400580651986324c23c81630cbd005e00680071b8a01bc12a81632486150c03a401581c62e92003c00d02c6001c032801700362fbc837800f0029006e3169651001a22a44f6800f2a8a2ebc5d192a50d324204a798056802f001c032800d02c60e6c1cc8017003a18b400d8023028a02f4aa2869f0d7e206c3fc96511466288451395ab11723edc17a80ce803b0e640068163112e41bc007821d11722caa00dc00d010a206c3fc839b0732005c316883b1152551495a8a21144e0a447db4017945a20ec5924015843a23da008c0f300021ad4037801704a6181c4858b87223d00365d694dd175a1ae45d6800d199e0a3ca93400d802a330400880650c1212dc3168c91161200740068cb90c86006c829935f0fa2335466483b50bd2150c07b400d802a182425b800d178e2274a56401d802a182425b8cc100221ffc3fa87d7106a006c006943f0a7241d460f8cd5003e2bd200dc015198232443048cb90c86414c66a920119da2be200ad0bb10762ca2008c0090df641ba006c037046a003434988ff01c2330448381990a7259140a68051101a11ac075801d1612147c66a400d81c2368448381990a723fec601862d08e61a4c45a95451bdd000600a800f0002218400880010036008c00682a48037008c00580448003006c000800f00220cdc02789d68037003c00085a50c4a006ca4585c30166275a00dc6bb0c62181c006c641002a003c011800d10c10006007801b00421aec1bb80230022009433a80010c820c8c587825d14b5009631285a51722522c01891731a9e435c925864727150086147802280370084aca88f10f66566400885a528d2006c0374021802a003c430800f0d7600340b04015804a008400a853d2526008a00ac015004627c40104015800e0054042881b0fa254e4acc8543030e) (ReplayFast.packedGroup 0 0x380010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39719 : (runProg 6 (evenMask 217) (s39719,get4 s39719 0) p39719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h90 h93 h100 h102 h107 h114 h119 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z765,(R Z4951 u90 90),Z765,Z765⟩,⟨(R u65 Z1704 65),(R Z5434 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2694 114),Z6960,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z165 u36 36),(R (R (R Z4143 u36 36) u84 84) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z976,(R (R Z5083 u84 84) u90 90),Z976,Z976⟩,⟨(R Z2056 u36 36),Z5648,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2945 57),Z7163,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4510 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,Z5221,Z1195,Z1195⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5783,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3351,Z7486,Z3351,Z3351⟩⟩,⟨⟨Z564,(R Z4836 u76 76),Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5324 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2481,Z6793,Z2481,Z2481⟩,⟨Z3606,(R Z7761 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z805 u76 76),(R (R (R Z4991 u36 36) u100 100) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5453 u36 36) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2770 u125 125),Z7031,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z247,(R (R (R Z4268 u36 36) u90 90) u100 100),Z247,Z247⟩,⟨(R u93 Z1058 93),(R (R (R Z5134 u36 36) u84 84) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2119 121),(R (R Z5670 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z7216,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R Z5251 u36 36) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2330,Z5831,Z2330,Z2330⟩,⟨Z3388,(R Z7529 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z652,(R Z4866 u76 76),Z652,Z652⟩,⟨Z1560,(R (R (R (R Z5354 u36 36) u90 90) u100 100) u107 107),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6837,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z5024 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u102 102),Z5492,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u119 Z2862 119),Z7076,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4322 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5163 u84 84) u107 107),Z1114,Z1114⟩,⟨Z2177,(R (R Z5691 u36 36) u100 100),Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7267,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4761 u76 76) u84 84),Z462,Z462⟩,⟨Z1358,Z5275,Z1358,Z1358⟩,⟨(R Z2396 u102 102),Z6725,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3446,(R Z7592 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z687,(R Z4897 u76 76),Z687,Z687⟩,⟨(R u93 Z1592 93),(R (R Z5373 u90 90) u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u114 Z2605 114),Z6884,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R (R Z5062 u84 84) u102 102),Z938,Z938⟩,⟨(R u71 Z2007 71),(R Z5601 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),(R Z7130 u28 28),(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4466,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z5728 u102 102),Z2242,Z2242⟩,⟨(R u119 Z3254 119),Z7420,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z519,(R (R (R Z4790 u76 76) u90 90) u107 107),Z519,Z519⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨Z2443,Z6751,Z2443,Z2443⟩,⟨Z3510,(R Z7695 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z719 7),(R Z4928 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5393 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u119 Z2646 119),Z6902,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z777,Z4962,Z777,Z777⟩,⟨(R (R Z1735 u36 36) u50 50),Z5439,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2719,Z6988,Z2719,Z2719⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4158 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z983,(R (R (R Z5090 u36 36) u84 84) u100 100),Z983,Z983⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R (R Z5654 u36 36) u100 100) u102 102) u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),Z7188,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4558,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,(R Z5238 u107 107),Z1203,Z1203⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5794 u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R (R Z4840 u36 36) u76 76) u100 100) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5341 u90 90) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2487,Z6800,Z2487,Z2487⟩,⟨Z3613,Z7812,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z809 u76 76),(R (R Z4995 u36 36) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1817 u107 107),(R Z5462 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7042,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z270,(R (R Z4278 u90 90) u107 107),Z270,Z270⟩,⟨Z1076,(R (R Z5138 u84 84) u102 102),Z1076,Z1076⟩,⟨Z2136,(R (R (R Z5676 u36 36) u100 100) u107 107),Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7222,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R (R Z5256 u36 36) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨Z3415,Z7561,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z4871 u76 76) u107 107),Z657,Z657⟩,⟨(R Z1577 u29 29),(R (R (R Z5359 u36 36) u90 90) u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6846 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3998 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z5037,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R (R (R Z5587 u36 36) u100 100) u102 102),Z1928,Z1928⟩,⟨(R u119 Z2866 119),Z7082,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R Z5175 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2186 u122 122),(R (R Z5700 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3117,Z7287,Z3117,Z3117⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4772 u36 36) u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1368,(R Z5280 u107 107),Z1368,Z1368⟩,⟨Z2406,Z6733,Z2406,Z2406⟩,⟨Z3470,Z7614,Z3470,Z3470⟩⟩,⟨⟨Z696,(R Z4906 u84 84),Z696,Z696⟩,⟨Z1598,(R Z5379 u90 90),Z1598,Z1598⟩,⟨(R (R u114 Z2611 114) u122 122),Z6888,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4076 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5069 u84 84),Z943,Z943⟩,⟨(R u71 Z2016 71),Z5609,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2905 119),Z7138,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4477 u36 36) u100 100) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5204 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,(R Z5756 u107 107),Z2248,Z2248⟩,⟨(R (R Z3260 u125 125) u128 128),Z7437,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4796 u76 76) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,Z5309,Z1389,Z1389⟩,⟨Z2451,Z6758,Z2451,Z2451⟩,⟨Z3524,(R Z7739 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R Z4937 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5399 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2652 119),Z6911,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z783,(R Z4980 u102 102),Z783,Z783⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5444 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6995 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4194,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5120 u84 84),Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z5661 u36 36) u100 100) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),Z7195,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4586,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1208,Z5243,Z1208,Z1208⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5810 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4845 u36 36) u76 76) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5345 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2495,(R Z6808 u28 28),Z2495,Z2495⟩,⟨Z3641,Z7827,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z5000 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5470,Z1879,Z1879⟩,⟨(R u119 Z2853 119),Z7050,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z290,(R Z4288 u90 90),Z290,Z290⟩,⟨(R u30 Z1084 30),(R (R Z5146 u84 84) u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5680 u36 36) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7238 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4736 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5261 u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2346 u125 125),Z5852,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u30 Z664 30),(R Z4878 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1581 93),(R (R Z5363 u90 90) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u114 Z2587 114),Z6866,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4010 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u50 50),Z5047,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5591 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2873 119),(R Z7097 u28 28),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u71 Z319 71),Z4358,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R Z5188 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,(R (R Z5705 u36 36) u100 100),Z2196,Z2196⟩,⟨(R Z3121 u122 122),Z7303,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4777 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1373,Z5285,Z1373,Z1373⟩,⟨Z2418,(R Z6738 u28 28),Z2418,Z2418⟩,⟨Z3489,Z7627,Z3489,Z3489⟩⟩,⟨⟨(R Z703 u94 94),(R Z4914 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1614,(R (R Z5383 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2629,Z6892,Z2629,Z2629⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5073 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5618 u107 107),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2914 119),Z7148,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4482 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5209,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2255,Z5765,Z2255,Z2255⟩,⟨Z3322,(R Z7449 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z548,(R (R (R Z4801 u36 36) u76 76) u100 100),Z548,Z548⟩,⟨Z1393,(R Z5314 u90 90),Z1393,Z1393⟩,⟨Z2459,Z6780,Z2459,Z2459⟩,⟨Z3550,(R Z7746 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),(R Z4942 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5411 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z6928,Z2663,Z2663⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z4986,Z798,Z798⟩,⟨(R Z1788 u36 36),(R (R Z5449 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u119 Z2757 119),(R Z6999 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1051 93),(R (R (R (R Z5129 u36 36) u84 84) u100 100) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2095 57),(R (R Z5665 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z7202,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4606 u107 107),Z387,Z387⟩,⟨Z1222,(R (R (R Z5247 u36 36) u100 100) u102 102),Z1222,Z1222⟩,⟨Z2323,Z5819,Z2323,Z2323⟩,⟨Z3382,Z7520,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5350 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2504 u128 128),(R Z6829 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3647,Z7843,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,Z5485,Z1911,Z1911⟩,⟨(R u119 Z2857 119),Z7069,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4306 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1105,(R Z5154 u84 84),Z1105,Z1105⟩,⟨Z2167,(R (R Z5685 u36 36) u100 100),Z2167,Z2167⟩,⟨(R Z3069 u107 107),Z7244,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z453,(R Z4750 u76 76),Z453,Z453⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5268 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2384 126),Z6717,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3433,(R Z7588 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z680,(R Z4887 u76 76),Z680,Z680⟩,⟨Z1586,(R (R Z5368 u90 90) u102 102),Z1586,Z1586⟩,⟨(R u114 Z2596 114),Z6875,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,Z5056,Z921,Z921⟩,⟨(R u7 Z1986 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2877 119),Z7105,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4423 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5195 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,(R Z5714 u102 102),Z2207,Z2207⟩,⟨Z3211,Z7412,Z3211,Z3211⟩⟩,⟨⟨Z503,(R Z4783 u76 76),Z503,Z503⟩,⟨Z1377,Z5291,Z1377,Z1377⟩,⟨Z2430,Z6745,Z2430,Z2430⟩,⟨Z3501,(R Z7650 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),Z4922,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R (R Z5388 u90 90) u107 107),Z1640,Z1640⟩,⟨Z2642,Z6896,Z2642,Z2642⟩,Z3750⟩⟩,⟨⟨⟨Z155,(R (R Z4128 u84 84) u90 90),Z155,Z155⟩,⟨Z969,(R (R Z5078 u84 84) u90 90),Z969,Z969⟩,⟨Z2044,Z5630,Z2044,Z2044⟩,⟨Z2923,Z7156,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4495 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,Z5214,Z1184,Z1184⟩,⟨(R Z2266 u36 36),Z5773,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3335,Z7472,Z3335,Z3335⟩⟩,⟨⟨Z555,(R Z4812 u76 76),Z555,Z555⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6787,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3574,(R Z7754 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z4947 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5417 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z6944,Z2675,Z2675⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,Z4953,Z770,Z770⟩,⟨Z1706,Z5435,Z1706,Z1706⟩,⟨Z2697,(R Z6961 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R Z166 u36 36),(R (R (R Z4144 u36 36) u84 84) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z977,(R (R Z5085 u84 84) u90 90),Z977,Z977⟩,⟨Z2064,Z5651,Z2064,Z2064⟩,⟨(R u57 Z2946 57),Z7167,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4518 u102 102) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R (R Z5235 u36 36) u100 100),Z1197,Z1197⟩,⟨(R (R Z2291 u76 76) u107 107),Z5786,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3352,Z7490,Z3352,Z3352⟩⟩,⟨⟨(R Z569 u28 28),(R Z4837 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1485 93),(R Z5325 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2482,Z6795,Z2482,Z2482⟩,⟨Z3609,(R Z7763 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R (R Z4992 u36 36) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1814 u100 100),(R Z5459 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2800 126),Z7034,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z267,(R (R Z4272 u90 90) u102 102),Z267,Z267⟩,⟨(R u93 Z1064 93),(R (R (R Z5135 u36 36) u84 84) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2126 121),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z7217 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4646,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u84 84),(R (R Z5253 u36 36) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2332,Z5832,Z2332,Z2332⟩,⟨Z3390,Z7548,Z3390,Z3390⟩⟩,⟨⟨Z653,(R Z4867 u76 76),Z653,Z653⟩,⟨Z1562,(R (R (R Z5355 u36 36) u90 90) u100 100),Z1562,Z1562⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6839 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3986 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z5027 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u102 102),Z5493,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u119 Z2863 119),Z7078,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4325 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R Z5169 u84 84),Z1115,Z1115⟩,⟨Z2180,(R (R Z5692 u36 36) u100 100),Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7278,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4767 u76 76) u84 84),Z473,Z473⟩,⟨(R Z1363 u28 28),Z5276,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6726,Z2401,Z2401⟩,⟨Z3447,(R Z7593 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z689,(R Z4901 u76 76),Z689,Z689⟩,⟨(R u93 Z1594 93),(R Z5375 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6885,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,(R Z5063 u84 84),Z940,Z940⟩,⟨(R u71 Z2010 71),(R Z5605 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z7133 u28 28),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4473 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5200 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R Z5729 u102 102),Z2243,Z2243⟩,⟨(R u119 Z3255 119),Z7421,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z531,(R (R Z4792 u76 76) u90 90),Z531,Z531⟩,⟨Z1386,Z5297,Z1386,Z1386⟩,⟨(R Z2448 u107 107),Z6753,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3517,Z7727,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),Z4929,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5394 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2647,Z6904,Z2647,Z2647⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z779,Z4964,Z779,Z779⟩,⟨(R (R Z1736 u36 36) u50 50),Z5440,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6990,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4170 u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z986,(R (R (R Z5115 u36 36) u84 84) u100 100),Z986,Z986⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5655 u36 36) u100 100) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z7189,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4562,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z5239,Z1205,Z1205⟩,⟨Z2295,(R Z5797 u107 107),Z2295,Z2295⟩,⟨Z3359,Z7497,Z3359,Z3359⟩⟩,⟨⟨Z621,(R (R (R Z4841 u36 36) u76 76) u100 100),Z621,Z621⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5342 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2489,Z6802,Z2489,Z2489⟩,⟨Z3632,Z7818,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u76 76),(R (R Z4997 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,(R Z5463 u102 102),Z1871,Z1871⟩,⟨(R u126 Z2813 126),(R Z7043 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z271,(R Z4282 u90 90),Z271,Z271⟩,⟨Z1077,(R (R Z5140 u84 84) u102 102),Z1077,Z1077⟩,⟨Z2151,(R (R (R Z5677 u36 36) u100 100) u107 107),Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z7223,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4733 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1234 u84 84),(R (R Z5257 u36 36) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2342 u125 125),Z5845,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3420,Z7562,Z3420,Z3420⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4872 u76 76) u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1578,(R (R (R Z5360 u36 36) u90 90) u100 100),Z1578,Z1578⟩,⟨(R u121 Z2544 121),Z6857,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4002 u36 36) u76 76) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z5038,Z859,Z859⟩,⟨Z1931,(R (R Z5588 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u119 Z2868 119),Z7083,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u7 Z316 7),Z4337,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R Z5176 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2187 u122 122),(R (R Z5701 u36 36) u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7288,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4774 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1369,(R Z5282 u107 107),Z1369,Z1369⟩,⟨Z2407,Z6734,Z2407,Z2407⟩,⟨Z3471,Z7621,Z3471,Z3471⟩⟩,⟨⟨(R Z699 u94 94),(R Z4908 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1604,(R Z5380 u90 90),Z1604,Z1604⟩,⟨(R (R u114 Z2612 114) u122 122),Z6889,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4078 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,(R Z5070 u84 84),Z956,Z956⟩,⟨(R u71 Z2018 71),Z5612,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2908 119),Z7141,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5205 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,(R Z5758 u107 107),Z2249,Z2249⟩,⟨Z3318,Z7439,Z3318,Z3318⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4797 u76 76) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,Z5310,Z1390,Z1390⟩,⟨(R Z2452 u107 107),Z6760,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3545,(R Z7742 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R Z4939 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5401 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u119 Z2656 119),Z6912,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z4981,Z787,Z787⟩,⟨Z1765,(R (R (R Z5445 u36 36) u100 100) u107 107),Z1765,Z1765⟩,⟨(R u119 Z2748 119),(R Z6996 u28 28),(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4206 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5125 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2083,(R (R (R Z5662 u36 36) u100 100) u102 102),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z7198,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4590 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,Z5244,Z1210,Z1210⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5812 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,Z7515,Z3376,Z3376⟩⟩,⟨⟨Z629,(R (R (R Z4846 u36 36) u76 76) u100 100),Z629,Z629⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5347 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2498,Z6811,Z2498,Z2498⟩,⟨Z3642,Z7833,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z5001 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5471,Z1893,Z1893⟩,⟨(R u119 Z2854 119),Z7051,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z294,(R Z4294 u90 90),Z294,Z294⟩,⟨Z1088,(R (R Z5148 u84 84) u107 107),Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5682 u36 36) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7240,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z436,(R (R (R Z4739 u36 36) u76 76) u100 100),Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5265 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),Z5868,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,Z7581,Z3427,Z3427⟩⟩,⟨⟨(R u30 Z666 30),(R Z4880 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u93 Z1582 93),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u114 Z2589 114),Z6867,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z897 114),Z5048,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1977,(R (R Z5593 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u119 Z2874 119),Z7100,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5191 u84 84),Z1129,Z1129⟩,⟨Z2198,(R (R Z5706 u36 36) u100 100),Z2198,Z2198⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7322 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z497,(R Z4779 u76 76),Z497,Z497⟩,⟨Z1374,Z5287,Z1374,Z1374⟩,⟨Z2423,Z6741,Z2423,Z2423⟩,⟨Z3495,Z7630,Z3495,Z3495⟩⟩,⟨⟨(R Z704 u94 94),(R Z4917 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u30 Z1620 30),(R (R Z5385 u90 90) u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2635 u55 55),Z6893,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5075 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5623 u107 107),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z2916,Z7152,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4484 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5210 u36 36) u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2258,Z5766,Z2258,Z2258⟩,⟨Z3326,(R Z7450 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z4803 u76 76),Z550,Z550⟩,⟨Z1427,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1427,Z1427⟩,⟨Z2461,Z6782,Z2461,Z2461⟩,⟨Z3551,(R Z7750 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4943 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5414 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6935,Z2666,Z2666⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z4987,Z799,Z799⟩,⟨(R Z1789 u36 36),(R (R Z5450 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u119 Z2758 119),Z7020,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,(R (R (R Z5130 u36 36) u84 84) u100 100),Z1053,Z1053⟩,⟨(R u57 Z2099 57),(R (R Z5667 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z7204,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R (R Z5248 u36 36) u100 100),Z1223,Z1223⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨Z3384,(R Z7522 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4854 u76 76) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5351 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2505 u128 128),Z6832,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3649,Z7849,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R Z3903 u84 84),Z35,Z35⟩,⟨(R u65 Z843 65),Z5017,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5486,Z1914,Z1914⟩,⟨(R u119 Z2858 119),Z7071,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4308 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1106,(R Z5155 u84 84),Z1106,Z1106⟩,⟨Z2171,(R (R Z5686 u36 36) u100 100),Z2171,Z2171⟩,⟨Z3071,(R Z7253 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z456,(R (R (R Z4752 u76 76) u84 84) u90 90),Z456,Z456⟩,⟨(R u30 Z1305 30),Z5269,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2386 126),Z6718,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z682,(R Z4888 u76 76),Z682,Z682⟩,⟨Z1588,(R (R Z5370 u90 90) u102 102),Z1588,Z1588⟩,⟨(R u114 Z2598 114),Z6878,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R (R Z5057 u84 84) u90 90),Z924,Z924⟩,⟨(R u7 Z1990 7),(R Z5598 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z7107,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z325 71),(R Z4434 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5196 u36 36) u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R (R Z5717 u102 102) u107 107),Z2210,Z2210⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z7413 u28 28),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4784 u76 76) u90 90),Z514,Z514⟩,⟨Z1378,Z5293,Z1378,Z1378⟩,⟨Z2435,Z6746,Z2435,Z2435⟩,⟨Z3503,(R Z7692 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),Z4924,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,(R (R Z5389 u90 90) u107 107),Z1649,Z1649⟩,⟨Z2643,Z6897,Z2643,Z2643⟩,Z3752⟩⟩,⟨⟨⟨Z162,(R Z4130 u84 84),Z162,Z162⟩,⟨Z971,(R (R (R Z5079 u84 84) u90 90) u107 107),Z971,Z971⟩,⟨(R Z2052 u36 36),Z5631,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2930 u128 128),Z7158,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4504 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1189,Z5215,Z1189,Z1189⟩,⟨(R Z2267 u36 36),Z5779,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3337,Z7477,Z3337,Z3337⟩⟩,⟨⟨Z557,(R (R (R Z4826 u36 36) u76 76) u100 100),Z557,Z557⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5319 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6789,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3575,(R Z7755 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R Z4948 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R Z5431 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,Z6946,Z2684,Z2684⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,(R (R Z4954 u36 36) u100 100),Z771,Z771⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u114 Z2703 114),Z6969,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4150 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z980,(R (R Z5086 u84 84) u90 90),Z980,Z980⟩,⟨Z2076,Z5652,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z7168,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4548 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1200,(R Z5236 u102 102),Z1200,Z1200⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5787,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3353,(R Z7491 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R (R Z4838 u36 36) u76 76) u100 100) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u93 Z1487 93),(R Z5326 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2484,(R Z6796 u28 28),Z2484,Z2484⟩,⟨Z3610,(R Z7764 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z807 u76 76),(R (R (R Z4993 u36 36) u100 100) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5460 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7038,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z268,(R Z4274 u90 90),Z268,Z268⟩,⟨(R u93 Z1067 93),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2128 121),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z7219,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4670,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R (R Z5254 u36 36) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,⟨Z3412,Z7550,Z3412,Z3412⟩⟩,⟨⟨Z654,(R (R Z4868 u76 76) u107 107),Z654,Z654⟩,⟨Z1571,(R (R (R Z5356 u36 36) u90 90) u100 100),Z1571,Z1571⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6844 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3988 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5031,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z5503,Z1923,Z1923⟩,⟨(R u119 Z2864 119),Z7079,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4326 u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1118,(R Z5170 u84 84),Z1118,Z1118⟩,⟨(R Z2183 u122 122),(R (R Z5698 u36 36) u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3105,Z7281,Z3105,Z3105⟩⟩,⟨⟨Z484,(R (R Z4768 u76 76) u90 90),Z484,Z484⟩,⟨(R Z1364 u28 28),(R Z5277 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6729,Z2402,Z2402⟩,⟨Z3449,(R Z7594 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z691,(R Z4904 u84 84),Z691,Z691⟩,⟨(R u93 Z1595 93),(R Z5377 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6886,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3722⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,⟨Z941,(R (R Z5064 u84 84) u107 107),Z941,Z941⟩,⟨(R u71 Z2012 71),(R Z5606 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2903 u55 55) u64 64),(R Z7134 u28 28),(R (R Z2903 u55 55) u64 64),(R (R Z2903 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4474 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5201 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,(R Z5730 u102 102),Z2245,Z2245⟩,⟨Z3256,(R Z7434 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4794 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,Z5307,Z1387,Z1387⟩,⟨(R Z2449 u107 107),(R Z6754 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3519,Z7728,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5395 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2649,Z6906,Z2649,Z2649⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,Z4965,Z780,Z780⟩,⟨(R u114 Z1746 114),Z5441,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6992 u28 28),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4182 u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z989,(R Z5117 u84 84),Z989,Z989⟩,⟨(R Z2080 u102 102),(R (R (R Z5658 u36 36) u100 100) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2957 121),Z7191,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4570,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,Z5240,Z1206,Z1206⟩,⟨Z2306,(R Z5800 u107 107),Z2306,Z2306⟩,⟨Z3372,Z7499,Z3372,Z3372⟩⟩,⟨⟨(R Z623 u29 29),(R (R (R Z4842 u36 36) u76 76) u100 100),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5343 u90 90) u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2491,Z6804,Z2491,Z2491⟩,⟨Z3633,Z7820,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z4998 u36 36) u100 100),Z811,Z811⟩,⟨Z1873,(R Z5464 u107 107),Z1873,Z1873⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7046,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z285,(R Z4284 u90 90),Z285,Z285⟩,⟨Z1079,(R (R Z5141 u84 84) u102 102),Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5678 u36 36) u100 100) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z7224,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4734 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5258 u102 102),Z1235,Z1235⟩,⟨(R Z2344 u125 125),Z5846,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,Z7564,Z3422,Z3422⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4875 u76 76) u107 107),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1579 u29 29),(R (R (R Z5361 u36 36) u90 90) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2547 121),Z6858,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4003 u36 36) u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z5040,Z864,Z864⟩,⟨Z1937,(R (R (R Z5589 u36 36) u100 100) u107 107),Z1937,Z1937⟩,⟨(R u119 Z2869 119),Z7084,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u7 Z317 7),Z4338,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z5186 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2188 u122 122),(R (R Z5702 u36 36) u100 100),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7290,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4775 u76 76) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1370,(R Z5283 u107 107),Z1370,Z1370⟩,⟨Z2408,Z6735,Z2408,Z2408⟩,⟨Z3472,Z7623,Z3472,Z3472⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4909 u36 36) u84 84) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1606,(R Z5381 u90 90),Z1606,Z1606⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4082,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5071 u84 84),Z958,Z958⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5613,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2910 119),Z7146,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z334,(R (R (R Z4479 u36 36) u100 100) u107 107),Z334,Z334⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5206 u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2252,(R Z5759 u107 107),Z2252,Z2252⟩,⟨Z3319,Z7440,Z3319,Z3319⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4798 u76 76) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5311,Z1391,Z1391⟩,⟨(R Z2453 u107 107),Z6761,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3546,(R Z7743 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5402 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2657 119),Z6915,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,(R Z4982 u107 107),Z788,Z788⟩,⟨Z1779,(R (R Z5446 u36 36) u100 100),Z1779,Z1779⟩,⟨(R u119 Z2749 119),(R Z6997 u28 28),(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4208 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7199,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4594 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z5245,Z1212,Z1212⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5816 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,Z7516,Z3378,Z3378⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5348 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2501 u128 128),Z6814,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3644,Z7834,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z5007 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,Z5472,Z1894,Z1894⟩,⟨(R u119 Z2855 119),Z7062,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4300 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u30 Z1090 30),(R Z5150 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2164,(R (R Z5683 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u121 Z3057 121),Z7241,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z440,(R Z4746 u76 76),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5266 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z6713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩,⟨⟨(R u30 Z669 30),(R Z4882 u76 76),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1583 93),(R (R Z5365 u90 90) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u114 Z2590 114),Z6869,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4014 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z909 114),Z5052,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1981 7),(R (R Z5594 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2875 119),Z7101,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u71 Z321 71),Z4366,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5192 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2200,(R (R Z5707 u36 36) u100 100),Z2200,Z2200⟩,⟨(R u126 Z3207 126),(R Z7358 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z499,(R Z4781 u76 76),Z499,Z499⟩,⟨Z1375,Z5289,Z1375,Z1375⟩,⟨Z2425,Z6742,Z2425,Z2425⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4919 u84 84),Z705,Z705⟩,⟨Z1637,(R (R Z5386 u90 90) u107 107),Z1637,Z1637⟩,⟨(R Z2638 u55 55),Z6894,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4118,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,Z5628,Z2030,Z2030⟩,⟨Z2917,Z7154,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4486 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5211 u102 102),Z1182,Z1182⟩,⟨Z2261,Z5771,Z2261,Z2261⟩,⟨Z3328,(R Z7451 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z551,(R (R Z4804 u76 76) u107 107),Z551,Z551⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5316 u90 90) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R Z6783 u28 28),Z2463,Z2463⟩,⟨Z3564,(R Z7751 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R Z4944 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5415 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,Z4989,Z800,Z800⟩,⟨(R Z1790 u36 36),(R (R Z5451 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u119 Z2761 119),Z7024,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1054 93),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),(R (R Z5668 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7211,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4618 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R (R Z5249 u36 36) u100 100) u107 107),Z1224,Z1224⟩,⟨Z2326,Z5829,Z2326,Z2326⟩,⟨Z3385,(R Z7527 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4857 u76 76) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R (R Z5352 u36 36) u90 90) u100 100) u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2506 u128 128),Z6833,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3974 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u102 102),Z5490,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u119 Z2859 119),(R Z7072 u28 28),(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4310 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z5156 u84 84),Z1108,Z1108⟩,⟨Z2173,(R (R Z5688 u36 36) u100 100),Z2173,Z2173⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7254 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4755 u76 76) u84 84),Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),Z5270,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2390 126),Z6720,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4894 u76 76),Z683,Z683⟩,⟨(R u93 Z1590 93),(R (R Z5371 u90 90) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u114 Z2599 114),Z6879,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z5060 u84 84),Z926,Z926⟩,⟨(R u7 Z1992 7),(R (R Z5599 u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2897,Z7124,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z326 71),Z4462,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5197 u90 90) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,(R (R Z5720 u102 102) u107 107),Z2212,Z2212⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z7418,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4786 u76 76) u90 90),Z515,Z515⟩,⟨Z1379,Z5294,Z1379,Z1379⟩,⟨Z2437,Z6749,Z2437,Z2437⟩,⟨Z3505,(R Z7693 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4925 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u94 94),(R Z5390 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u119 Z2644 119),Z6898,(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3753⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4131 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,(R (R Z5080 u84 84) u90 90),Z973,Z973⟩,⟨(R Z2053 u36 36),Z5636,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2939 57),Z7159,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4506 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5219,Z1191,Z1191⟩,⟨Z2280,Z5780,Z2280,Z2280⟩,⟨Z3339,Z7483,Z3339,Z3339⟩⟩,⟨⟨Z559,(R (R Z4829 u76 76) u107 107),Z559,Z559⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5320 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6790,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3577,(R Z7757 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z751 71),(R Z4949 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5432 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2692 u36 36) u50 50),Z6948,(R (R Z2692 u36 36) u50 50),(R (R Z2692 u36 36) u50 50)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,Z4956,Z774,Z774⟩,⟨(R Z1734 u36 36),Z5438,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6978,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4154 u84 84) u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z982,(R (R Z5087 u84 84) u90 90),Z982,Z982⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z5653 u36 36) u100 100) u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7170,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4554 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1201,Z5237,Z1201,Z1201⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5791 u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3355,Z7494,Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R (R Z4839 u36 36) u76 76) u100 100),Z599,Z599⟩,⟨(R u93 Z1490 93),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2485,Z6799,Z2485,Z2485⟩,⟨Z3611,(R Z7766 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R (R Z4994 u36 36) u100 100),Z808,Z808⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5461 u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2807 126),Z7040,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z269,(R Z4276 u90 90),Z269,Z269⟩,⟨Z1072,(R (R (R Z5137 u36 36) u84 84) u100 100),Z1072,Z1072⟩,⟨(R Z2131 u107 107),(R (R (R Z5675 u36 36) u100 100) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),Z7220,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4716,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,(R (R Z5255 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2336,Z5835,Z2336,Z2336⟩,⟨Z3413,Z7558,Z3413,Z3413⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4869 u76 76) u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1574 u29 29),(R (R (R Z5358 u36 36) u90 90) u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6845 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3990 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z5507,Z1925,Z1925⟩,⟨(R u119 Z2865 119),Z7080,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u7 Z314 7),Z4330,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z5171 u84 84),Z1121,Z1121⟩,⟨(R Z2185 u122 122),(R (R Z5699 u36 36) u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3106,Z7283,Z3106,Z3106⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4771 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1365 u28 28),(R Z5278 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z6731,Z2404,Z2404⟩,⟨Z3469,(R Z7595 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z693,(R (R Z4905 u84 84) u90 90),Z693,Z693⟩,⟨Z1597,(R Z5378 u90 90),Z1597,Z1597⟩,⟨(R (R u114 Z2610 114) u122 122),Z6887,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4074 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z5066 u84 84),Z942,Z942⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5608 u107 107),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7135 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4476 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5203 u90 90),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2246,(R Z5748 u102 102),Z2246,Z2246⟩,⟨(R u119 Z3257 119),Z7436,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4795 u76 76) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,Z5308,Z1388,Z1388⟩,⟨(R Z2450 u107 107),Z6757,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3521,(R Z7737 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),Z4936,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5396 u90 90),Z1659,Z1659⟩,⟨(R u119 Z2651 119),Z6909,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z782,(R (R Z4979 u36 36) u100 100),Z782,Z782⟩,⟨(R u114 Z1758 114),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6993 u28 28),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4192 u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z992 u28 28),(R Z5119 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2081 u100 100),(R (R (R Z5660 u36 36) u100 100) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7192 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1207,Z5242,Z1207,Z1207⟩,⟨Z2310,(R Z5807 u107 107),Z2310,Z2310⟩,⟨Z3373,Z7508,Z3373,Z3373⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4844 u36 36) u76 76) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5344 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2493,Z6807,Z2493,Z2493⟩,⟨Z3635,Z7821,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z4999 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z5469,Z1874,Z1874⟩,⟨(R u119 Z2852 119),Z7049,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z287,(R Z4286 u90 90),Z287,Z287⟩,⟨Z1082,(R (R Z5145 u84 84) u102 102),Z1082,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5679 u36 36) u100 100) u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7225,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4735 u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5260 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2345 u125 125),Z5850,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,(R Z7568 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z663,(R Z4876 u76 76),Z663,Z663⟩,⟨(R u93 Z1580 93),(R (R (R Z5362 u36 36) u90 90) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2548 121),Z6863,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4004 u36 36) u76 76) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,Z5041,Z875,Z875⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5590 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u119 Z2872 119),Z7096,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u71 Z318 71),Z4350,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z5187 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R (R Z5703 u36 36) u100 100),Z2194,Z2194⟩,⟨(R (R Z3120 u122 122) u128 128),Z7301,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4776 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1372,(R Z5284 u107 107),Z1372,Z1372⟩,⟨Z2413,Z6737,Z2413,Z2413⟩,⟨Z3475,Z7624,Z3475,Z3475⟩⟩,⟨⟨(R Z702 u94 94),(R Z4911 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u30 Z1609 30),(R (R Z5382 u90 90) u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z5072 u84 84),Z961,Z961⟩,⟨(R u71 Z2021 71),(R Z5617 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2911 119),Z7147,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4480 u36 36) u100 100) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5207 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R Z5760 u107 107),Z2254,Z2254⟩,⟨Z3321,Z7442,Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4800 u76 76),Z547,Z547⟩,⟨Z1392,Z5312,Z1392,Z1392⟩,⟨Z2454,Z6762,Z2454,Z2454⟩,⟨Z3547,(R Z7744 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4941 u90 90) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R Z5409 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u119 Z2658 119),Z6926,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,Z4984,Z794,Z794⟩,⟨(R Z1787 u36 36),(R (R Z5447 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,(R Z6998 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4228,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),(R (R (R Z5128 u36 36) u84 84) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2089 57),(R (R Z5664 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7200,Z3018,Z3018⟩⟩,⟨⟨Z386,(R Z4602 u107 107),Z386,Z386⟩,⟨Z1217,Z5246,Z1217,Z1217⟩,⟨(R (R Z2320 u46 46) u61 61),Z5818,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,Z7518,Z3380,Z3380⟩⟩,⟨⟨Z632,(R (R (R Z4848 u36 36) u76 76) u100 100),Z632,Z632⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5349 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2503 u128 128),Z6816,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3645,Z7840,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z5010 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1897,(R Z5479 u107 107),Z1897,Z1897⟩,⟨(R u119 Z2856 119),Z7064,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4304 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1103,(R Z5153 u84 84),Z1103,Z1103⟩,⟨Z2166,(R (R Z5684 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u121 Z3059 121),Z7243,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,(R Z4749 u76 76),Z452,Z452⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5267 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2380 126),Z6716,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z7586,Z3430,Z3430⟩⟩,⟨⟨Z679,(R Z4884 u76 76),Z679,Z679⟩,⟨Z1584,(R (R Z5366 u90 90) u102 102),Z1584,Z1584⟩,⟨(R u114 Z2592 114),Z6871,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4018 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5053,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2876 119),Z7103,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4422 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5193 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,(R Z5712 u102 102),Z2204,Z2204⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7359 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z500,(R Z4782 u76 76),Z500,Z500⟩,⟨Z1376,Z5290,Z1376,Z1376⟩,⟨Z2427,Z6744,Z2427,Z2427⟩,⟨Z3500,(R Z7647 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R (R Z5387 u90 90) u107 107),Z1638,Z1638⟩,⟨(R u119 Z2640 119),Z6895,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4126 u84 84) u90 90),Z141,Z141⟩,⟨(R Z968 u84 84),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2038,Z5629,Z2038,Z2038⟩,⟨Z2920,Z7155,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4494 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1183,(R Z5213 u107 107),Z1183,Z1183⟩,⟨(R Z2264 u36 36),Z5772,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3333,Z7470,Z3333,Z3333⟩⟩,⟨⟨Z553,(R Z4811 u76 76),Z553,Z553⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5317 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2472,Z6786,Z2472,Z2472⟩,⟨Z3572,(R Z7752 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R Z4945 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5416 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2673,Z6942,Z2673,Z2673⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z4990,Z804,Z804⟩,⟨Z1791,(R (R Z5452 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2764,Z7025,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4266 u36 36) u90 90) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,(R (R (R Z5133 u36 36) u84 84) u100 100),Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R (R Z5669 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z7213,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4630,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R (R Z5250 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2328,Z5830,Z2328,Z2328⟩,⟨Z3386,(R Z7528 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z4863 u76 76),Z647,Z647⟩,⟨Z1553,(R (R (R Z5353 u36 36) u90 90) u100 100),Z1553,Z1553⟩,⟨Z2507,Z6835,Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3976 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z5020,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u102 102),Z5491,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u119 Z2860 119),Z7075,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u7 Z305 7),Z4318,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1112,(R (R Z5158 u84 84) u107 107),Z1112,Z1112⟩,⟨Z2175,(R (R Z5690 u36 36) u100 100),Z2175,Z2175⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7266,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),Z461,Z461⟩,⟨Z1341,Z5274,Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z6723,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z685,(R Z4895 u76 76),Z685,Z685⟩,⟨(R u93 Z1591 93),(R (R Z5372 u90 90) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u114 Z2602 114),Z6881,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4058 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R (R (R Z5061 u36 36) u84 84) u100 100),Z935,Z935⟩,⟨(R u7 Z1995 7),(R Z5600 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z7126,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4464,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5198 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,(R Z5727 u102 102),Z2213,Z2213⟩,⟨(R (R Z3234 u61 61) u64 64),Z7419,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),Z518,Z518⟩,⟨Z1381,Z5295,Z1381,Z1381⟩,⟨Z2441,Z6750,Z2441,Z2441⟩,⟨Z3506,(R Z7694 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5392 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u119 Z2645 119),Z6899,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3754⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4142 u36 36) u84 84) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z974,(R (R Z5081 u84 84) u90 90),Z974,Z974⟩,⟨(R Z2055 u36 36),Z5637,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2940 57),Z7161,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4508 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5220,Z1193,Z1193⟩,⟨(R (R Z2289 u100 100) u107 107),Z5782,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3341,Z7484,Z3341,Z3341⟩⟩,⟨⟨Z561,(R Z4834 u76 76),Z561,Z561⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5323 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6791,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3579,(R Z7759 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z758,(R Z4950 u90 90),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2693 114),Z6955,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39719 ok39719)
