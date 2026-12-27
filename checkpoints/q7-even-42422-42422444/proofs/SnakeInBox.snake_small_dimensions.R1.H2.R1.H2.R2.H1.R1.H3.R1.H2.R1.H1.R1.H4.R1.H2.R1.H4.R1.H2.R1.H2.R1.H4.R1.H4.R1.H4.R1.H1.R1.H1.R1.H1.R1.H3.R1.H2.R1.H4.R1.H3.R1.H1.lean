import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s23105 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126452897726516) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 1117010363385823272) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 134704671424600) (lf 123709085556881) (lf 123709085556881)) (lf 16175194289)) (node (node (lf 918813498284261508) (lf 139646432772120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416606359) (lf 963875879145439284) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348821) (lf 972891877848842320) (lf 53332287348821) (lf 53332287348821)) (lf 1148553160883421374)) (node (node (lf 14228299908) (lf 1035951066443415576) (lf 14228299908) (lf 14228299908)) (node (lf 106115691323553) (lf 8486484160886587736122) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862863) (lf 6494001593950499291158) (lf 140202833862863) (lf 140202833862863)) (lf 3391821)) (node (node (lf 87046200935750735069642768) (lf 1080969471201902620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175256455500754599946) (lf 8486529217773582450784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040911047) (lf 9059926040))) (node (node (node (lf 1335435) (lf 1116998269764829248) (lf 1335435) (lf 1335435)) (node (lf 7449468971) (lf 981879282806980652) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 747678911131074580) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 1433735) (lf 119852807651352) (lf 1433735) (lf 1433735)) (node (lf 1107989973884518550) (lf 981901273039798324) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711885015) (lf 7305577262904345001996) (lf 16711885015) (lf 16711885015)) (lf 3326223)) (node (node (lf 1269787) (lf 117653515862044) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 8486484164185122619456) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 7305703376888051138596) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440987)) (node (node (lf 15235063971) (lf 1144031961552699420) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 134701986676784) (lf 114912724082885) (lf 114912724082885)) (lf 15906463915) (lf 131950455947288))) (node (node (node (lf 10000375941) (lf 1080987064931844192) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 9150449846254446313516) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 936833394015862810) (lf 117112149942421) (lf 117112149942421)) (lf 16712130775)) (node (node (lf 14026940557) (lf 918839882200645656) (lf 14026940557) (lf 14026940557)) (node (lf 483357) (lf 1035947767908483124) (lf 483357) (lf 483357)) (node (lf 122610245066955) (lf 6051225691885624573972) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 18143888187405) (lf 1116987273641295900) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543813) (lf 9150548947436481200212) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 8191327243009885143088) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 125355869642914) (lf 1116987273641295912) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 1103478675661520916) (lf 7449747535) (lf 7449747535)) (lf 16175177901) (lf 116557561364508))) (node (node (node (lf 221195) (lf 119852807454744) (lf 221195) (lf 221195)) (node (lf 1080969475564880044) (lf 9150611975841031946284) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311441748119) (lf 999889286357303332) (lf 119311441748119) (lf 119311441748119)) (lf 2007277)) (node (node (lf 10403111059) (lf 1035944469373550616) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 1117024657037197364) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034775) (lf 7674638249566820237332) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 14966595743) (lf 954865381221548060) (lf 14966595743) (lf 14966595743)) (node (lf 1630405) (lf 9150593984532266614870) (lf 1630405) (lf 1630405)) (lf 195719848296484) (lf 3375481)) (node (node (lf 1333091880732508196) (lf 1116994970222805032) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040845519) (lf 1103500666699710496) (lf 16040845519) (lf 16040845519)) (lf 140203907735727) (lf 1008900883591462956)))) (node (node (node (node (lf 548883) (lf 864793392096739386) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 1026943867054456872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948497) (lf 1103500669115629636) (lf 16174948497) (lf 16174948497)) (lf 974931)) (node (node (lf 647185) (lf 954857684640038936) (lf 647185) (lf 647185)) (node (lf 12416508055) (lf 1035933474257109044) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348761) (lf 1071975467697684568) (lf 53332287348761) (lf 53332287348761)) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 1035953265466703896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115624206496) (lf 9150620990736868098106) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612319) (lf 828750302701420570) (lf 140202699612319) (lf 140202699612319)) (lf 3293521)) (node (node (lf 105563922088080) (lf 963886874261880860) (lf 105563922088080) (lf 105563922088080)) (node (lf 13758980291) (lf 9372063005305799114848) (lf 13758980291) (lf 13758980291)) (lf 131407143526567) (lf 9328558104))) (node (node (node (lf 1597603) (lf 1144030862645379156) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 1080958476085526572) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 972858892500008980) (lf 14698569875) (lf 14698569875)) (lf 1108019663920054450)) (node (node (lf 1695919) (lf 131948911951896) (lf 1695919) (lf 1695919)) (node (lf 4228341787) (lf 1080980466318344244) (lf 4228341787) (lf 4228341787)) (node (lf 1117015867454570708) (lf 8191020978444014092300) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277079)) (node (node (lf 85232590957989897410068490) (lf 139646432772124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 8855446067257749012544) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 8191210142822503530532) (lf 123710025212121) (lf 123710025212121)) (lf 3375457)) (node (node (lf 12013887651) (lf 1035951066443415580) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 134703463071814) (lf 112713566560397) (lf 112713566560397)) (lf 15235375275) (lf 9060024348))) (node (node (node (lf 13221666949) (lf 1117018060974129252) (lf 13221666949) (lf 13221666949)) (node (lf 62125695639569) (lf 8412670155297269645356) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 792721504474628128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089207)) (node (node (lf 11879587985) (lf 1008911876090232856) (lf 11879587985) (lf 11879587985)) (node (lf 434221) (lf 1026943867054456884) (lf 434221) (lf 434221)) (node (lf 999920078253867210) (lf 7674566191972782178324) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 2214846487) (lf 112155286732828) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 7969930296323065118788) (lf 1876195) (lf 1876195)) (lf 3285391)) (node (node (lf 125355869642884) (lf 112155286732840) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 1103492969312894996) (lf 6375989319) (lf 6375989319)) (lf 1957999) (lf 136348502523932))) (node (node (node (lf 1269899) (lf 131948911755288) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 918836583665713204) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 972868788104658982) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 14161240211) (lf 981902372551442456) (lf 14161240211) (lf 14161240211)) (node (lf 140200551866543) (lf 8043645209526441345082) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 999900282278887444) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 12819095703) (lf 1026922976333217820) (lf 12819095703) (lf 12819095703)) (node (lf 1630345) (lf 9150611998930776129622) (lf 1630345) (lf 1630345)) (lf 15906676901) (lf 3473785)) (node (node (lf 10994520702000933650442) (lf 1080969471201902632) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192721) (lf 1103489671851704356) (lf 62128917192721) (lf 62128917192721)) (lf 17114718415) (lf 102258474123275)))) (node (node (node (node (lf 1138821) (lf 981886982408585274) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 1117018059967332392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 1103503968992739416) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 1187975) (lf 1035922479140667416) (lf 1187975) (lf 1187975)) (node (lf 12819161239) (lf 954875276826345524) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865689) (lf 5903624713299868942348) (lf 66526426865689) (lf 66526426865689)) (lf 3195149)) (node (node (lf 14429642899) (lf 1117024657037197336) (lf 14429642899) (lf 14429642899)) (node (lf 5033746499) (lf 9150539929242110165056) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 8781388857392947822624) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424597)) (node (node (lf 123158188531856) (lf 1080980466318344220) (lf 123158188531856) (lf 123158188531856)) (node (lf 8043708269824413548682) (lf 134699570757644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9076870067985174806694) (lf 116557561364504))) (node (node (node (lf 2483134469) (lf 1026938371845161046) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 7822257251347178405932) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 738672811387944982) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 3288473613) (lf 918836583665713176) (lf 3288473613) (lf 3288473613)) (node (lf 104466155454634) (lf 1008923970718318644) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224275482) (lf 828750301761896460) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195163)) (node (node (lf 837756402512576650) (lf 918828887084204060) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13758931139) (lf 8855464081656258527296) (lf 13758931139) (lf 13758931139)) (node (lf 123710025113761) (lf 8781650068370359042084) (lf 123710025113761) (lf 123710025113761)) (lf 3514795)) (node (node (lf 29140078370853) (lf 94561490010152) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707800064226900869260) (lf 134705073684574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 129757540335786) (lf 9328558108))) (node (node (node (lf 319495) (lf 2684583960) (lf 319495) (lf 319495)) (node (lf 106114751783085) (lf 8855401020266358947884) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 999887087334047776) (lf 52232775720983) (lf 52232775720983)) (lf 2039929)) (node (node (lf 1204243) (lf 1144019866924613656) (lf 1204243) (lf 1204243)) (node (lf 69823350956091) (lf 1144037459110920244) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 7231862348601457147924) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 4228112411) (lf 123151745187868) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 9150611997831264501844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15504007331) (lf 3408241)) (node (node (lf 88859811084653856798556166) (lf 123151745187880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 1103512760522489876) (lf 14027448519) (lf 14027448519)) (lf 13503521126143398363182) (lf 116557292929064))) (node (node (node (lf 42334217805837) (lf 3489988632) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 1008908577555300404) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 936845488643768368) (lf 135804116066455) (lf 135804116066455)) (lf 1720444884563509310)) (node (node (lf 29139004497941) (lf 1080981565829988376) (lf 29139004497941) (lf 29139004497941)) (node (lf 9371810785588751483038) (lf 8265096210403906191418) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658228184424395685918) (lf 7674755343157132083220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211591)) (node (node (lf 53328528793625) (lf 1144016568389681180) (lf 53328528793625) (lf 53328528793625)) (node (lf 1777873) (lf 9372062999808240975958) (lf 1777873) (lf 1777873)) (lf 61029808365639) (lf 3416479)) (node (node (lf 11611234467) (lf 963886874261880872) (lf 11611234467) (lf 11611234467)) (node (lf 14027448525) (lf 1103503965503078436) (lf 14027448525) (lf 14027448525)) (lf 9372026984762097385646) (lf 105562444922932)))) (node (node (node (node (lf 1204359) (lf 1116994971229945914) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 864785690750517292) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 675621317093015572) (lf 14430150867) (lf 14430150867)) (lf 2007251)) (node (node (lf 1302667) (lf 105557411659800) (lf 1302667) (lf 1302667)) (node (lf 1107989974287270054) (lf 1035940071326974004) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622509781) (lf 6493920523659648335884) (lf 123709622509781) (lf 123709622509781)) (lf 3211535)) (node (node (lf 48929945346069) (lf 3489988636) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624729795) (lf 8412679173491640680512) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 7674737335355692335136) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 2886000675) (lf 1008923970718318620) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 134700912934944) (lf 42336231399437) (lf 42336231399437)) (lf 1974501) (lf 119855827861528))) (node (node (node (lf 9463472261) (lf 1080983766665396314) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 7896071249239915102252) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 936831194992607254) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523800679)) (node (node (lf 5436219409) (lf 1008908577555300376) (lf 5436219409) (lf 5436219409)) (node (lf 855786745484361882) (lf 1117010363385823284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 7969930265536739541004) (lf 122610379350171) (lf 122610379350171)) (lf 3326235)) (node (node (lf 18143888236565) (lf 1008900880973791260) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609413) (lf 9371972922318135263308) (lf 15369609413) (lf 15369609413)) (node (lf 1013431976714698912) (lf 8191246172719034187814) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457381)) (node (node (lf 88253503491431971867082756) (lf 963864884028997672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 134702523580428) (lf 1695823) (lf 1695823)) (lf 1941709) (lf 102263909990428))) (node (node (node (lf 1368199) (lf 105557411463192) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 8412724198492798189612) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 101166076723236) (lf 52232641372183) (lf 52232641372183)) (lf 25233924184)) (node (node (lf 10134659219) (lf 1144026463994478616) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 1144039658134208564) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 8191093040436098662420) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 6375858207) (lf 136347495333916) (lf 6375858207) (lf 6375858207)) (node (lf 14430036163) (lf 8486484176279750525014) (lf 14430036163) (lf 14430036163)) (lf 195719848542276) (lf 3506545)) (node (node (lf 15503515811) (lf 139646432870440) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 1103500666028621846) (lf 14966972619) (lf 14966972619)) (lf 17114734831) (lf 136348502523944))) (node (node (node (lf 112709673787525) (lf 117653515862040) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 1116994970222805044) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 122058139828318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204243271902)) (node (node (lf 10000416900) (lf 1035947767908483096) (lf 10000416900) (lf 10000416900)) (node (lf 35738356162593) (lf 8043744288718243676218) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 7674566193072293806102) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)) (node (node (lf 53330676293661) (lf 981890277923356700) (lf 53330676293661) (lf 53330676293661)) (node (lf 972891882010476680) (lf 9371954915616207143002) (lf 972891882010476680) (lf 972891882010476680)) (lf 13208400242012121219110) (lf 3441023)) (node (node (lf 6862972516324592599178) (lf 1117009263874179112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206733) (lf 134702926594110) (lf 15101206733) (lf 15101206733)) (lf 202317723713584) (lf 119856096297012))))) (node (node (node (node (node (lf 286731) (lf 131950724382772) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1144031961552699432) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 134705074077790) (lf 132505178579089) (lf 132505178579089)) (lf 16174948529)) (node (node (lf 918828891447050372) (lf 94561490010136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819308711) (lf 981890277923356724) (lf 12819308711) (lf 12819308711)) (node (lf 66526426882133) (lf 999913475613114448) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 1237015) (lf 1080987063388209176) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 8855419042361449857082) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862815) (lf 8191102048734865047574) (lf 140202833862815) (lf 140202833862815)) (lf 3178833)) (node (node (lf 87046201075363972919787536) (lf 1116998268757737500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410416455883) (lf 8855464099248444571744) (lf 120410416455883) (lf 120410416455883)) (lf 16040911015) (lf 9328361496))) (node (node (node (lf 1597579) (lf 1026932874287022156) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 1008900880973856812) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 792714907404861460) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 1695879) (lf 123151745187864) (lf 1695879) (lf 1695879)) (node (lf 16711688377) (lf 1008922871206674484) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 7453151215494289850380) (lf 15101272277) (lf 15101272277)) (lf 3162391)) (node (node (lf 50031738724379) (lf 123151745089564) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 8855419045659984740416) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315872) (lf 855785095276511268) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277151)) (node (node (lf 11476983971) (lf 1008926169741606940) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 16443179144) (lf 121510062301387) (lf 121510062301387)) (lf 16040878283) (lf 136348502523928))) (node (node (node (lf 11074117765) (lf 1117015861950873696) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672361) (lf 9150503889449974857772) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406084) (lf 972862191034892314) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2040055)) (node (node (lf 10805715081) (lf 954868679756480536) (lf 10805715081) (lf 10805715081)) (node (lf 532533) (lf 1080983764853276724) (lf 532533) (lf 532533)) (node (lf 122610245066907) (lf 828747003763834900) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 2214830093) (lf 1144008871808172060) (lf 2214830093) (lf 2214830093)) (node (lf 125908377247941) (lf 9371909876321398472788) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806339) (lf 936856486981271620) (lf 6778806339) (lf 6778806339)) (lf 3424615)) (node (node (lf 1026915284114751620) (lf 1144008871808172072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 134702523645972) (lf 5302214727) (lf 5302214727)) (lf 15906676941) (lf 117656804573212))) (node (node (node (lf 352267) (lf 123151744991256) (lf 352267) (lf 352267)) (node (lf 1080961229026328720) (lf 9371972904725949218860) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 101166210940966) (lf 122610110881943) (lf 122610110881943)) (lf 2007261)) (node (node (lf 12013723795) (lf 1080980466318344216) (lf 12013723795) (lf 12013723795)) (node (lf 12819325103) (lf 1144046255204073524) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 882806691967041556) (lf 69825498701915) (lf 69825498701915)) (lf 3277119)) (node (node (lf 10671579287) (lf 963872580610506780) (lf 10671579287) (lf 10671579287)) (node (lf 14564335815) (lf 9371954913417183887446) (lf 14564335815) (lf 14564335815)) (lf 15369789637) (lf 3408249)) (node (node (lf 162730942472230) (lf 963875879145439272) (lf 162730942472230) (lf 162730942472230)) (node (lf 1712209) (lf 1103503965234642976) (lf 1712209) (lf 1712209)) (lf 17114718439) (lf 1026915279751708679)))) (node (node (node (node (lf 548899) (lf 864793392365174842) (lf 548899) (lf 548899)) (node (lf 1062946280693907620) (lf 1117015860944044072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 1103500669249847366) (lf 132506252353681) (lf 132506252353681)) (lf 974899)) (node (node (lf 647215) (lf 963864884028997656) (lf 647215) (lf 647215)) (node (lf 16577405095) (lf 1080969471201902644) (lf 16577405095) (lf 16577405095)) (node (lf 66526426882073) (lf 1071978766232567902) (lf 66526426882073) (lf 66526426882073)) (lf 3514795)) (node (node (lf 10256777031044749778950) (lf 1080989262411497496) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115221553312) (lf 7896125303430559924288) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699579599) (lf 7969714100451206758426) (lf 140202699579599) (lf 140202699579599)) (lf 3342673)) (node (node (lf 123156108132496) (lf 1008922871206674460) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698520779) (lf 9371981942711529554020) (lf 14698520779) (lf 14698520779)) (lf 135805726941383) (lf 102263641554968))) (node (node (node (lf 7158066364012550996100) (lf 981902375571374166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 1116987273641361452) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 999880490264281108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 7600842271574581133446) (lf 136347495333912) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 1117009263874179124) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 8781316788803793485836) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 120407194820755) (lf 94561490010140) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042021381) (lf 9150593972437638709312) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025212065) (lf 8191246171619522560036) (lf 123710025212065) (lf 123710025212065)) (lf 3408225)) (node (node (lf 15235113123) (lf 1080987063388209180) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 134703731507274) (lf 121509793849485) (lf 121509793849485)) (lf 130857723248842) (lf 94567060045852))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 91880723694654925561987088) (lf 9150539918246993887276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 101165808287776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781975)) (node (node (lf 14027071633) (lf 1026926274868150296) (lf 14027071633) (lf 14027071633)) (node (lf 434205) (lf 1035951066443415604) (lf 434205) (lf 434205)) (node (lf 999920078253867162) (lf 7969714097152671875092) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863)) (node (node (lf 4228128799) (lf 116553870114844) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 9371954912317672259668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 7969930297422576746566) (lf 15369789603) (lf 15369789603)) (lf 3309935)) (node (node (lf 1368103) (lf 116553870114856) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1103496267847827476) (lf 7449731143) (lf 7449731143)) (lf 69826572574823) (lf 139647037456412))) (node (node (node (lf 1400971) (lf 136347495137304) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 954865381221548084) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 999890385868931110) (lf 118211661586583) (lf 118211661586583)) (lf 69826438225983)) (node (node (lf 7748434236364146507923) (lf 1008923970718318616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866527) (lf 8855301948771138011194) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364418639) (lf 7674701299961603538964) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 14966579351) (lf 1035930175722176540) (lf 14966579351) (lf 14966579351)) (node (lf 1712325) (lf 9371972927815693402198) (lf 1712325) (lf 1712325)) (lf 15369543845) (lf 3506553)) (node (node (lf 102816082665643) (lf 1144019866924613672) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502292496) (lf 1103490771363348516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114718383) (lf 102263909990452)))) (node (node (node (node (lf 1204357) (lf 1008908580172857402) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1144039658134208552) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1103512765085892696) (lf 6107603027) (lf 6107603027)) (lf 1666396739890462770)) (node (node (lf 1302673) (lf 1116987273641295896) (lf 1302673) (lf 1302673)) (node (lf 16577454247) (lf 963882476215304244) (lf 16577454247) (lf 16577454247)) (node (lf 66526963769369) (lf 6051198665889813790732) (lf 66526963769369) (lf 66526963769369)) (lf 3244301)) (node (node (lf 14429708439) (lf 1144046255204073496) (lf 14429708439) (lf 14429708439)) (node (lf 13356277955) (lf 9371900858127027437632) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918370892693662) (lf 936849888300892192) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490133)) (node (node (lf 1335331) (lf 1117009263874179100) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 134700107628564) (lf 1679437) (lf 1679437)) (lf 1892581) (lf 117653515730951))) (node (node (node (lf 4630618117) (lf 1117010364392734806) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 8043618180232095678508) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 747680010642702358) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8523817079)) (node (node (lf 5435957261) (lf 954865381221548056) (lf 5435957261) (lf 5435957261)) (node (lf 104466155454618) (lf 1026938369496236084) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224209946) (lf 7674566187574735667212) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244315)) (node (node (lf 981871590588432522) (lf 954857684640038940) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295802051) (lf 9371972915721065496640) (lf 14295802051) (lf 14295802051)) (node (lf 123709890961569) (lf 7305703377987562766374) (lf 123709890961569) (lf 123709890961569)) (lf 3375461)) (node (node (lf 55528357437477) (lf 837764092583575592) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854109071898132620) (lf 134706147426414) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857051963562) (lf 102258473926663))) (node (node (node (lf 581639) (lf 94560953008152) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 9150548925446248644652) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426915254343) (lf 1071944681372106784) (lf 65426915254343) (lf 65426915254343)) (lf 206716307161176)) (node (node (lf 1543675923) (lf 963882476215304216) (lf 1543675923) (lf 1543675923)) (node (lf 11732417495893935505438) (lf 1035953265466703924) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853205) (lf 7305649324896429572116) (lf 14832853205) (lf 14832853205)) (lf 3309867)) (node (node (lf 6375596059) (lf 125351036878876) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504384708614) (lf 9371981933915436531796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1859779) (lf 3441009)) (node (node (lf 10847144907794660253702) (lf 125351036878888) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14966989007) (lf 1103469879702585366) (lf 14966989007) (lf 14966989007)) (lf 13503584177088541343790) (lf 117656804573224))) (node (node (node (lf 81000833945388945089052676) (lf 102258474024984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 1026922976333217844) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571270) (lf 972874285662797872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720444884026638398)) (node (node (lf 46731190542357) (lf 1117010363385823256) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 8486457139288823463994) (lf 1581121) (lf 1581121)) (node (lf 105785658223678075989245982) (lf 7969930269934786052116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227975)) (node (node (lf 35736342732825) (lf 918839882200645660) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564335753) (lf 8412724223781565628506) (lf 14564335753) (lf 14564335753)) (lf 65428391780423) (lf 3359103)) (node (node (lf 12550774955) (lf 1008922871206674472) (lf 12550774955) (lf 12550774955)) (node (lf 123709085573325) (lf 1103512761596231716) (lf 123709085573325) (lf 123709085573325)) (lf 1974385) (lf 116557292929076)))) (node (node (node (node (lf 1335431) (lf 1144016568994218042) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 918828887084269612) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 693635715602530324) (lf 14698586323) (lf 14698586323)) (lf 2007219)) (node (node (lf 1433739) (lf 112155286732824) (lf 1433739) (lf 1433739)) (node (lf 1107989974287270038) (lf 1080976068271767604) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14564384981) (lf 828743704692031500) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 48930482233367) (lf 102258474024988) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 8486466149786613104704) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 7674755349754201849888) (lf 53332690018337) (lf 53332690018337)) (lf 3490135)) (node (node (lf 11208532131) (lf 1026938369496236060) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 134701181370404) (lf 44535388872717) (lf 44535388872717)) (lf 2040037) (lf 123154362794008))) (node (node (node (lf 10000343173) (lf 1144034161180262490) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 8043645201829859950636) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 972859992011636758) (lf 119311307530389) (lf 119311307530389)) (lf 8523800663)) (node (node (lf 9731940489) (lf 1035930175722176536) (lf 9731940489) (lf 9731940489)) (node (lf 532539) (lf 1144031961552699444) (lf 532539) (lf 532539)) (node (lf 121510733439179) (lf 8191327223218675843084) (lf 121510733439179) (lf 121510733439179)) (lf 3178785)) (node (node (lf 18143888236557) (lf 1026915279751708700) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931077) (lf 8265105231896812109908) (lf 13758931077) (lf 13758931077)) (node (lf 1013431976446263456) (lf 1071957878195994672) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506533)) (node (node (lf 125905692565667) (lf 1008900880973791272) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1103464382010146836) (lf 5436465227) (lf 5436465227)) (lf 1941677) (lf 105562176487452))) (node (node (node (lf 1630343) (lf 112155286536216) (lf 1630343) (lf 1630343)) (node (lf 132503030833297) (lf 9150593961442522431532) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 891802895300214820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130745)) (node (node (lf 10403094675) (lf 963886874261880856) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117051) (lf 1080990361923141684) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 8781388850795878055956) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 10805829787) (lf 139646432870428) (lf 10805829787) (lf 10805829787)) (node (lf 15503909063) (lf 9150566962934502342742) (lf 15503909063) (lf 15503909063)) (lf 195719848542244) (lf 3359091)) (node (node (lf 15503581351) (lf 918836583665713192) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 1103472079396962336) (lf 16040714443) (lf 16040714443)) (lf 16175194319) (lf 94567060111404))) (node (node (node (lf 112711552868493) (lf 123151745089560) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557072917) (lf 1144016568389681204) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 936857583271673926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204243271870)) (node (node (lf 116558232961156) (lf 1117012562409111576) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362477601) (lf 8265105217603160948794) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162959) (lf 7010501420816051503126) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 53328528744465) (lf 1008911876090232860) (lf 53328528744465) (lf 53328528744465)) (node (lf 1663051) (lf 9371972930014716657754) (lf 1663051) (lf 1663051)) (lf 16040911075) (lf 3473791)) (node (node (lf 1417261) (lf 1144030862041055272) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 134703329247300) (lf 16174948557) (lf 16174948557)) (lf 202317723467824) (lf 123154362794036))))) (node (node (node (node (node (lf 548875) (lf 136348502523956) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 1117012562409111592) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 134706147819630) (lf 16175079633) (lf 16175079633)) (lf 1085498367919390896)) (node (node (lf 253969) (lf 837764092583575576) (lf 253969) (lf 253969)) (node (lf 12819308695) (lf 1008911876090232884) (lf 12819308695) (lf 12819308695)) (node (lf 48934106603545) (lf 1071971069651173456) (lf 48934106603545) (lf 48934106603545)) (lf 3318163)) (node (node (lf 47830433718291) (lf 1117015860944044056) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115624272048) (lf 9371927876426256826426) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202699612375) (lf 8781442895090918227990) (lf 140202699612375) (lf 140202699612375)) (lf 3211601)) (node (node (lf 123708011454623) (lf 1144019866924613660) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893214411) (lf 9150612004428334268512) (lf 13893214411) (lf 13893214411)) (lf 15503777959) (lf 9060024344))) (node (node (node (lf 1335443) (lf 963886877550231636) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1026915279751774252) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 101165002981396) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 1433759) (lf 125351036878872) (lf 1433759) (lf 1433759)) (node (lf 16644571321) (lf 1026937269984591924) (lf 16644571321) (lf 16644571321)) (node (lf 16711885013) (lf 7674512144379207122956) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 125351036780572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 9371927879724791709760) (lf 1613893) (lf 1613893)) (node (lf 12986944728738332016672) (lf 936849888569327652) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293535)) (node (node (lf 12013854883) (lf 1144034160575987740) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 134702926200894) (lf 114912724082829) (lf 114912724082829)) (lf 16040878251) (lf 139646432641031))) (node (node (node (lf 13221601413) (lf 1144037459715145824) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 7896161321232462676012) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 738678308946083872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783975)) (node (node (lf 11879456905) (lf 963875879145439256) (lf 11879456905) (lf 11879456905)) (node (lf 532525) (lf 1117012562409111604) (lf 532525) (lf 532525)) (node (lf 122610245001371) (lf 7969687075554907602964) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 1302559) (lf 102258474123292) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9371927890719907987540) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 972891881070067792) (lf 6778806307) (lf 6778806307)) (lf 3457383)) (node (node (lf 125355399856260) (lf 102258474123304) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1103486372243030036) (lf 6375989323) (lf 6375989323)) (lf 15906676909) (lf 119855827861532))) (node (node (node (lf 614411) (lf 125351036682264) (lf 614411) (lf 614411)) (node (lf 1080969475564880016) (lf 9371981911925203976236) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441649815) (lf 891803994811842598) (lf 119311441649815) (lf 119311441649815)) (lf 1941725)) (node (node (lf 14161207443) (lf 1117009263874179096) (lf 14161207443) (lf 14161207443)) (node (lf 12819325087) (lf 7527136375461634375738) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701911) (lf 891813891221798932) (lf 69825498701911) (lf 69825498701911)) (lf 3309887)) (node (node (lf 12819095707) (lf 981886979388424220) (lf 12819095707) (lf 12819095707)) (node (lf 1712327) (lf 8486529212276024311894) (lf 1712327) (lf 1712327)) (lf 15369789605) (lf 3424633)) (node (node (lf 90067113590792198824411146) (lf 1008911876090232872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 134702523777060) (lf 62128917192783) (lf 62128917192783)) (lf 16040911055) (lf 1026915282100977708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865384644313146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 1035953265466703912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8855446076609906966672) (lf 1103500669920936016) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811091)) (node (node (lf 81605370723245044590002182) (lf 1008900880973791256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16577405079) (lf 1116998268757737524) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (lf 3383707)) (node (node (lf 10256777031044682629126) (lf 1144039658134208536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4765294659) (lf 9371864829330008408128) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 7010501426313609642016) (lf 140202699579551) (lf 140202699579551)) (lf 3375445)) (node (node (lf 123158188531870) (lf 1026937269984591900) (lf 123158188531870) (lf 123158188531870)) (node (lf 14698537163) (lf 9372026978707803340900) (lf 14698537163) (lf 14698537163)) (lf 135805726941351) (lf 105562176487448))) (node (node (node (lf 1089541) (lf 1008923973335646294) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 1144008871808237612) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 693636815114158102) (lf 1744981) (lf 1744981)) (lf 2007269)) (node (node (lf 1187857) (lf 139646432870424) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 1144030862041055284) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 828747003226963980) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 120409073901723) (lf 837764092583575580) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953868503918561476612) (lf 9371954901322555981888) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025179345) (lf 8191291207615796346916) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 1144037459110920220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132676) (lf 134704134160464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130857723248810) (lf 9060122652))) (node (node (node (lf 1105927) (lf 1117024658043895920) (lf 1105927) (lf 1105927)) (node (lf 91882494582086001678942224) (lf 8412679162496524402732) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 936836692550746144) (lf 1761367) (lf 1761367)) (lf 2023655)) (node (node (lf 14027202705) (lf 1035933474257109016) (lf 14027202705) (lf 14027202705)) (node (lf 368669) (lf 1080987063388209204) (lf 368669) (lf 368669)) (node (lf 999920078253801626) (lf 6125057704176870785044) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247)) (node (node (lf 6375612447) (lf 117653515960348) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 8486529211176512684116) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892579) (lf 7969930299621600002122) (lf 1892579) (lf 1892579)) (lf 3342703)) (node (node (lf 56627600613411) (lf 117653515960360) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449862223) (lf 1103500665894404116) (lf 7449862223) (lf 7449862223)) (lf 69826572574799) (lf 9060122664))) (node (node (node (lf 1663115) (lf 139646432673816) (lf 1663115) (lf 1663115)) (node (lf 3557187603) (lf 963872580610506804) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 101166882029616) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884563640414)) (node (node (lf 1220629) (lf 1026938369496236056) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 9150449853951027707962) (lf 17114325167) (lf 17114325167)) (node (lf 105784551419033653416149022) (lf 7674728321559367811092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195205)) (node (node (lf 14966841503) (lf 1080966172666970140) (lf 14966841503) (lf 14966841503)) (node (lf 1777861) (lf 9371981935014948159574) (lf 1777861) (lf 1777861)) (lf 9003074083391570215076) (lf 3187075)) (node (node (lf 11745468587) (lf 963882476215304232) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226540220432) (lf 1103496268921569316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140203773452495) (lf 105562176487476)))) (node (node (node (node (lf 1335429) (lf 1035930177937129530) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 1144050653250650152) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 666609719791747084) (lf 5704933395) (lf 5704933395)) (lf 2023669)) (node (node (lf 1433745) (lf 1144008871808172056) (lf 1433745) (lf 1433745)) (node (lf 16577454231) (lf 981896874993221684) (lf 16577454231) (lf 16577454231)) (node (lf 12691900407449987498068) (lf 6124985642184786214924) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3326221)) (node (node (lf 963857191810515078) (lf 1144050653250650136) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624713411) (lf 8043744292016778559552) (lf 13624713411) (lf 13624713411)) (node (lf 9371950412022486253726) (lf 1071957877122252832) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3539285)) (node (node (lf 2617548835) (lf 1144030862041055260) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 134700241846294) (lf 44535388921925) (lf 44535388921925)) (lf 1974503) (lf 117656804573208))) (node (node (node (lf 2483200005) (lf 1144031962157006934) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 792716006916489238) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147495)) (node (node (lf 3288604689) (lf 963872580610506776) (lf 3288604689) (lf 3288604689)) (node (lf 104466155389082) (lf 1035945568885194804) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610379350227) (lf 7969714092754625363980) (lf 122610379350227) (lf 122610379350227)) (lf 3277083)) (node (node (lf 981886983952621706) (lf 963864884028997660) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15369543875) (lf 9150620994035402981440) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714764496) (lf 7969786164642314584102) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391845)) (node (node (lf 55528894308389) (lf 864785690750451752) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854107422429315212) (lf 1103463281961631756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974509) (lf 102263641554972))) (node (node (node (lf 1122439) (lf 3489890328) (lf 1122439) (lf 1122439)) (node (lf 132504104607919) (lf 9371909854331165917228) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 747687707224096804) (lf 48934106488855) (lf 48934106488855)) (lf 25233924214)) (node (node (lf 1812111379) (lf 981896874993221656) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719620923834398) (lf 1080989262411497524) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832853197) (lf 7453223277486374420500) (lf 14832853197) (lf 14832853197)) (lf 3178801)) (node (node (lf 4228112407) (lf 126450682724380) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504854511622) (lf 9150666041026793046100) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1859747) (lf 3457393)) (node (node (lf 10847144907794593103878) (lf 131948911951912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 1103472078725873686) (lf 16040730831) (lf 16040730831)) (lf 13503584176538181550126) (lf 123154362794024))) (node (node (node (lf 81000834017446539126980612) (lf 105557411561496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 1035930175722176564) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 114361558433872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310388959)) (node (node (lf 46732801155093) (lf 1144031961552699416) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592305) (lf 8855392020763685584954) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 8191291198819703324692) (lf 123710025195735) (lf 123710025195735)) (lf 3260743)) (node (node (lf 53328528777241) (lf 954868679756480540) (lf 53328528777241) (lf 53328528777241)) (node (lf 1712265) (lf 8486511200076538052698) (lf 1712265) (lf 1712265)) (lf 61029808136231) (lf 3383707)) (node (node (lf 12550791339) (lf 1026937269984591912) (lf 12550791339) (lf 12550791339)) (node (lf 132505178595533) (lf 1103478676869480486) (lf 132505178595533) (lf 132505178595533)) (lf 62129856716849) (lf 116557561364532)))) (node (node (node (node (lf 1597575) (lf 963875882433953856) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 954857684640104492) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 720657313366802452) (lf 14295916739) (lf 14295916739)) (lf 2023651)) (node (node (lf 1695883) (lf 116553870114840) (lf 1695883) (lf 1695883)) (node (lf 1107986675349635222) (lf 1144026463994478644) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762043093) (lf 7010429357724455305228) (lf 136903762043093) (lf 136903762043093)) (lf 3260687)) (node (node (lf 48930482233365) (lf 105557411561500) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235342531) (lf 8855401031261475225664) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 7969930276531855818784) (lf 53332689952801) (lf 53332689952801)) (lf 3178841)) (node (node (lf 11476967587) (lf 1080981565829988380) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920104516) (lf 134701315588134) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2040049) (lf 125353386082328))) (node (node (node (lf 11074084997) (lf 1026943869403299936) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 999881589775908886) (lf 121510330785989) (lf 121510330785989)) (lf 7986798679)) (node (node (lf 10805715085) (lf 1080966172666970136) (lf 10805715085) (lf 10805715085)) (node (lf 483381) (lf 1008926169741606964) (lf 483381) (lf 483381)) (node (lf 121510733439131) (lf 6051207677487115059220) (lf 121510733439131) (lf 121510733439131)) (lf 3244321)) (node (node (lf 2214830107) (lf 1035922479140667420) (lf 2214830107) (lf 2214830107)) (node (lf 15369674949) (lf 8412679184486756958292) (lf 15369674949) (lf 15369674949)) (node (lf 1013430876934635680) (lf 8781541988576371720240) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3539301)) (node (node (lf 125905692565637) (lf 1026915279751708712) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1103469879568367636) (lf 5436465223) (lf 5436465223)) (lf 16175177957) (lf 105557411463179))) (node (node (node (lf 79174032212100) (lf 116553869918232) (lf 79174032212100) (lf 79174032212100)) (node (lf 132504104607889) (lf 9371954890327439704108) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 936838891574001700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16711884985)) (node (node (lf 12013707411) (lf 1008922871206674456) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 1117019159478976564) (lf 17114341567) (lf 17114341567)) (node (lf 1008927827197329612) (lf 7674593213570546450452) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3473717)) (node (node (lf 10805829783) (lf 864793387331960860) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489704943750) (lf 9371927891819419615318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1603336999258325028) (lf 3391859)) (node (node (lf 1035923583015338118) (lf 1008908577555300392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 134702523744288) (lf 14966972615) (lf 14966972615)) (lf 16175194287) (lf 94567328546860))) (node (node (node (lf 112711552835717) (lf 125351036780568) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 918839882200645684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 999907978054975558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204243140798)) (node (node (lf 14228299922) (lf 1144034160575987736) (lf 14228299922) (lf 14228299922)) (node (lf 106115691389105) (lf 8412679170193105797178) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862871) (lf 8191093041535610290198) (lf 140202833862871) (lf 140202833862871)) (lf 3244363)) (node (node (lf 53330676293657) (lf 1026926274868150300) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 9371981937213971415130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15504007335) (lf 3506559)) (node (node (lf 26941055131685) (lf 1008923970718318632) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 134703463465030) (lf 14027432081) (lf 14027432081)) (lf 16175194349) (lf 125353386082356))))) (node (node (node (node (node (lf 286739) (lf 139647037456436) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 1144034160575987752) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206673) (lf 1103500668712976446) (lf 15101206673) (lf 15101206673)) (lf 974947)) (node (node (lf 385041) (lf 864785690750451736) (lf 385041) (lf 385041)) (node (lf 16577454265) (lf 1026926274868150324) (lf 16577454265) (lf 16577454265)) (node (lf 66526963769431) (lf 999917873659625560) (lf 66526963769431) (lf 66526963769431)) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 1144037459110920216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115624272032) (lf 9371972912422530613306) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612367) (lf 936849887629803542) (lf 140202699612367) (lf 140202699612367)) (lf 3244369)) (node (node (lf 123708011454609) (lf 1144026463994478620) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410282221763) (lf 9371972933313251541088) (lf 120410282221763) (lf 120410282221763)) (lf 131407143526599) (lf 9060122648))) (node (node (node (lf 1597587) (lf 1026937272333533268) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 1035922479140732972) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 936830095480979476) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 1695903) (lf 126450682724376) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 1035944469373550644) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 7969660049559096819724) (lf 16711950553) (lf 16711950553)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 136347495235612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 8486511185782886891584) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401054597152) (lf 7674701308757696561188) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3318163)) (node (node (lf 15235080355) (lf 1026943867054456860) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 134703328854084) (lf 121509793849541) (lf 121509793849541)) (lf 16040681643) (lf 139647037456408))) (node (node (node (lf 11074183301) (lf 1080989263955099748) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446953) (lf 8265096202707324796972) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 747685508200841248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783959)) (node (node (lf 14026940553) (lf 981890277923356696) (lf 14026940553) (lf 14026940553)) (node (lf 532509) (lf 1144034160575987764) (lf 532509) (lf 532509)) (node (lf 120410684874907) (lf 828750302298767380) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 2214846491) (lf 105557411659804) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 8412724220483030745172) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 7969930293024530235454) (lf 15504023779) (lf 15504023779)) (lf 3260783)) (node (node (lf 1026915284114751620) (lf 105557411659816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1103489670777962516) (lf 7449731147) (lf 7449731147)) (lf 15906480301) (lf 123151744991239))) (node (node (node (lf 1155211) (lf 126450682527768) (lf 1155211) (lf 1155211)) (node (lf 1080969475564863632) (lf 864793387331960884) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631495) (lf 936839991085629478) (lf 122609976631495) (lf 122609976631495)) (lf 16376496348)) (node (node (lf 12013756563) (lf 1144030862041055256) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 7896071256936496496698) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 936849887495585812) (lf 69825498701903) (lf 69825498701903)) (lf 3326271)) (node (node (lf 14966579355) (lf 1008908577555300380) (lf 14966579355) (lf 14966579355)) (node (lf 1777863) (lf 8855464093750886432854) (lf 1777863) (lf 1777863)) (lf 15906676933) (lf 3449251)) (node (node (lf 10994466657705893576714) (lf 1026926274868150312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 1103486373316771876) (lf 62128917192781) (lf 62128917192781)) (lf 16040911023) (lf 102263641554996)))) (node (node (node (node (lf 1106053) (lf 963872583899070522) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 1080989262411497512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1103503968455868496) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 1187979) (lf 1026915279751708696) (lf 1187979) (lf 1187979)) (node (lf 12819259543) (lf 1144019866924613684) (lf 12819259543) (lf 12819259543)) (node (lf 53332287332377) (lf 5682263784414951669772) (lf 53332287332377) (lf 53332287332377)) (lf 3178765)) (node (node (lf 10671546515) (lf 1144040757645852696) (lf 10671546515) (lf 10671546515)) (node (lf 5033730115) (lf 8265096213702441074752) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 8191093047033168429088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391829)) (node (node (lf 1008911880453079184) (lf 1035944469373550620) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14698504387) (lf 9372063008604333998182) (lf 14698504387) (lf 14698504387)) (lf 131407143297191) (lf 116557292929048))) (node (node (node (lf 1409392645) (lf 1008923970718318603) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 7084387488397454164012) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 720658412878430230) (lf 48933972369429) (lf 48933972369429)) (lf 2007253)) (node (node (lf 2214731789) (lf 864793387331960856) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 981902372551442484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 7969687071156861091852) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522841)) (node (node (lf 120409073868947) (lf 864785690750451740) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953940561512599404548) (lf 8486529200181396406336) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025179297) (lf 8191327236412815376420) (lf 123710025179297) (lf 123710025179297)) (lf 3490145)) (node (node (lf 1351717) (lf 1144039658134208540) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 134704671031384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130857723052202) (lf 3489890315))) (node (node (node (lf 188423) (lf 1144050653854679160) (lf 188423) (lf 188423)) (node (lf 91882494649641645491191824) (lf 8486466138791496826924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775721031) (lf 972865489569775648) (lf 52232775721031) (lf 52232775721031)) (lf 2023639)) (node (node (lf 7674638256168252833928) (lf 1080969471201902616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 1117015860944044084) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 7010501419716539875348) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457321)) (node (node (lf 2080595991) (lf 119852807651356) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512300269574) (lf 8855464092651374805076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007363) (lf 8191327260602071187536) (lf 15504007363) (lf 15504007363)) (lf 3375473)) (node (node (lf 10846892702916925472774) (lf 119852807651368) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027448523) (lf 1103503964429336596) (lf 14027448523) (lf 14027448523)) (lf 69826572574767) (lf 105562176487464))) (node (node (node (lf 1155085) (lf 94560953106456) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 981886979388424244) (lf 1532083) (lf 1532083)) (node (lf 135804653068439) (lf 891809492369981488) (lf 135804653068439) (lf 135804653068439)) (lf 1720444884563640382)) (node (node (lf 29138736029715) (lf 1035945568885194776) (lf 29138736029715) (lf 29138736029715)) (node (lf 17114325151) (lf 7896161328929044070458) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424664121374) (lf 7674737328758622568468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227973)) (node (node (lf 1318945) (lf 1116994970222805020) (lf 1318945) (lf 1318945)) (node (lf 1613961) (lf 9150666042126304673878) (lf 1613961) (lf 1613961)) (lf 1892455) (lf 3219847)) (node (node (lf 102815948431523) (lf 1117004865827602472) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716473473078771728) (lf 1103500666968145956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140203773452463) (lf 105557411659787)))) (node (node (node (node (lf 1597573) (lf 1080966174210916410) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 837764092583641132) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 936825697434468364) (lf 6107619411) (lf 6107619411)) (lf 2007267)) (node (node (lf 1695889) (lf 102258474123288) (lf 1695889) (lf 1695889)) (node (lf 855785096216887446) (lf 1026932871938015284) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691900403601495457816) (lf 6272559594774731063308) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3162383)) (node (node (lf 18143619768341) (lf 94560953106460) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 8265105220901695832128) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7674728328156437577760) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 2885984291) (lf 981902372551442460) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 134700510281754) (lf 44535388921869) (lf 44535388921869)) (lf 2040039) (lf 117653515730955))) (node (node (node (lf 4630683653) (lf 1144031961552699403) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 9371783753541599313964) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 101165137199126) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147479)) (node (node (lf 5436088337) (lf 981886979388424216) (lf 5436088337) (lf 5436088337)) (node (lf 102816283967642) (lf 1080981565829988404) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350219) (lf 8781388846397831544844) (lf 122610379350219) (lf 122610379350219)) (lf 3293467)) (node (node (lf 8043618172539877081226) (lf 981879282806915100) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14295867589) (lf 8043744298613848326220) (lf 14295867589) (lf 14295867589)) (node (lf 1013431976714764448) (lf 8781442903887011250214) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424613)) (node (node (lf 55528894341157) (lf 954857684640038952) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898083468) (lf 1103472078054785036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941733) (lf 102258473926667))) (node (node (node (lf 1237127) (lf 102258473926680) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 8855419034664868462636) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 792723703497883684) (lf 47834326425623) (lf 47834326425623)) (lf 206716307161176)) (node (node (lf 1812127763) (lf 1035940071326973976) (lf 1812127763) (lf 1812127763)) (node (lf 11732696719070832476190) (lf 1117018059967332404) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305045) (lf 7674584206371291693076) (lf 15101305045) (lf 15101305045)) (lf 3244337)) (node (node (lf 6375596055) (lf 131948911951900) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 8412697199984778100822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1876069) (lf 3482023)) (node (node (lf 11745419427) (lf 136347495333928) (lf 11745419427) (lf 11745419427)) (node (lf 13893198023) (lf 134702523662358) (lf 13893198023) (lf 13893198023)) (lf 16175194343) (lf 125353386082344))) (node (node (node (lf 95117487743109) (lf 116553870016536) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550824083) (lf 1080966172666970164) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 118759604944984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140203773386943)) (node (node (lf 46732801187861) (lf 1008926169741606936) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592289) (lf 9371900854828492554298) (lf 4362592289) (lf 4362592289)) (node (lf 140202833862875) (lf 8781587009179482718228) (lf 140202833862875) (lf 140202833862875)) (lf 3293511)) (node (node (lf 53328528777233) (lf 963875879145439260) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777801) (lf 9150593986731289870426) (lf 1777801) (lf 1777801)) (lf 13208400242012121219142) (lf 3408255)) (node (node (lf 12550758563) (lf 1035944469373550632) (lf 12550758563) (lf 12550758563)) (node (lf 15101206735) (lf 1103500667773452336) (lf 15101206735) (lf 15101206735)) (lf 202317723713616) (lf 117656804573236)))) (node (node (node (node (lf 1204363) (lf 1008911878707740736) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 963864884029063212) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 738671711876317204) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 1302663) (lf 117653515960344) (lf 1302663) (lf 1302663)) (node (lf 1107989974287171734) (lf 963886874261880884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272279) (lf 7231790286609372577804) (lf 15101272279) (lf 15101272279)) (lf 3293455)) (node (node (lf 10330573015638421454868) (lf 116553870016540) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161633475) (lf 8265123235300205346880) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 8191102056431446442020) (lf 53332287299617) (lf 53332287299617)) (lf 3391835)) (node (node (lf 12013838499) (lf 1117010363385823260) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104460) (lf 134701584023594) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 136355549855972) (lf 126452897726488))) (node (node (node (lf 13221568645) (lf 1035951068658057312) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688745) (lf 8855301941074556616748) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 1071939183813967894) (lf 121510330785941) (lf 121510330785941)) (lf 17114800375)) (node (node (lf 11879456909) (lf 1144016568389681176) (lf 11879456909) (lf 11879456909)) (node (lf 483373) (lf 1026940568519524404) (lf 483373) (lf 483373)) (node (lf 121510733373595) (lf 7674521155976508391444) (lf 121510733373595) (lf 121510733373595)) (lf 3277089)) (node (node (lf 15944730714125) (lf 1080958476085461020) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295801989) (lf 8855401042256591503444) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 7969930285327948841008) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 94569074278532) (lf 1080958476085461032) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 1103472078591655956) (lf 6376005711) (lf 6376005711)) (lf 16175177933) (lf 116557292929052))) (node (node (node (lf 106507) (lf 117653515763736) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 8855464070661142249516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110882003) (lf 972867688593031204) (lf 122610110882003) (lf 122610110882003)) (lf 1121531563521802424)) (node (node (lf 14161191059) (lf 1026937269984591896) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 1144040757645852724) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 7674611227969055965204) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 12819112095) (lf 918836583665713180) (lf 12819112095) (lf 12819112095)) (node (lf 14027382981) (lf 8412724221582542372950) (lf 14027382981) (lf 14027382981)) (lf 1603336999258325028) (lf 3252619)) (node (node (lf 26940786663461) (lf 1080966172666970152) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 1103496268653133856) (lf 16040714439) (lf 16040714439)) (lf 140203907735759) (lf 837764098019508268))) (node (node (node (lf 774698310208405636) (lf 136347495235608) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416606375) (lf 954868679756480564) (lf 12416606375) (lf 12416606375)) (node (lf 1777753) (lf 936859782294929482) (lf 1777753) (lf 1777753)) (lf 140203706269886)) (node (node (lf 116558232961156) (lf 1026943867054456856) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389089) (lf 8486466146488078221370) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025162911) (lf 8781388851895389683734) (lf 123710025162911) (lf 123710025162911)) (lf 3342667)) (node (node (lf 87045020344130017658339344) (lf 1035933474257109020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175202411205714526218) (lf 9372063002007264231514) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16577847527) (lf 117656804573195)) (node (node (lf 26941055082509) (lf 1080981565829988392) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 134704134553680) (lf 132506252353741) (lf 132506252353741)) (lf 16175194321) (lf 125353654517812))))))
set_option maxRecDepth 524288 in
private def p23105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7923a5c3bf1bb11d260328e3089e70f34279424b8446092a3a2c0531be51d0e1e28de08dab011c36a40d38292034a0e7c051039d01d602f807483cf018c0f3412780c2049a094c06102510d4e029835286a3014c1a8437f80ca0dfa1a7c053069d0d5e029835686ab014c1aa41d580a207520e8c05103a10436027810c8213013c084410b809e042a083c04f020d0df6032837c80e7017c039439d87ce0e721c0c0650701017602b805c8e6f1d9c3a147198ece1c62398c7670e6d1c063b887008dd71db471046e18dd61b82357c6eb0d5d1cbe398872e8e271cc4389473f8eae1d1239cc7570e71184e3ba86128e4f1dd439f46e98dd21d32385c6e90e151c8e393874a8ddb1d2439146bf8e921afa006c76f00191b063b786ec8d071dbc36046138eb6184a006c683001939761558151043e0b4a0d3c641034d367e0358d9e9b1f011c6c7439180da0e42041c0670105077602c81dc83f301ac0fc4d6d80d635b2222c62f08890206033808080ff019c03f411580ae04522b6c62d0ad9112e317844a888f18bc22344438c5e110a224c62f0891197e315865e9aaf01a46ab413380d204ca098c0690261396e2a9802a9cb3170c3334e578b8e082a364c03900ae1b2272ac5c70759394e297818c86bb016c1ae4e5182c21452727c5110a2610842674e4d8b760832372c7270dc91bfe37486fe9c970fec1d640d381a6045c0834e49804e0d2a723c1b51ad539160ae80aa8da3066c0e241e98da207a234ec3dd0b21023634e808c9c8700e402a86c89c8300f46be4e3f807a364271ec0cd1c770f4c0554b3788b22cda6f4cde900e938e6202853c9b8f015c08a80131b8d38de2fa83ec82ff0be40bf4e358a5e11e2719c0631be11d762bb875d0e81381e70381829c630c441c041d383a60232717c0cd1c5538b637886fb8ede1bea715c06b045202aa714c25b015513ce33584f29bb702346ed81089c4b016411580aa849705440308e24837306e4161824a9c4f0f4c28a4e2581ae37c21fec3fd0155388e04b82648d2f023434b876d0e060fb2350c6a101190b5e33582d69c2714747094e218d2e02320e4c1c903a11d763b8875d0c25387e30182649c3b011c07c4dd98a3a0fba0e9cdd903a5375e33582d48dc71d24371475f801a02346eb86828da71c9c369412582a2018409246ef8ebe1bba70dc19d041938663008d748df31ba437c412585a6049437287270d6d37a66f4808c9c2f010c1028e15833a06fa34cc699011935ce0468d7307d5384e04683ef1ae735cc34b4e1185fa0a82707c8bd057a22a20f2c2ab03c9383620b84e10961382e2708b869c13104c2194e078d4e1af2702c0550076371a367c7570d9d380e049809f00b91a2e20984910d15380631986549bff1ddc38fc7710e3d1d963b387648d3f1a7c046471b8e361cc43be470f8ee21c3a6fec63b09ca19c23b9c7750ee636fa6fdc3d5015537e61f08510925b0af449646d1811a375c3684df7857a28b26fac52d08f137ce0cc857503a91b1e3af86c69be3013c0468ddb02191a463b786909bdf356c3994ded8d8a37ae3b786d09bb337643634de380a2378a6f4c6970eda1a3a343c6f9011a1a1c350469b8d3602326f3c30d1bcb02341a8869b0de71d7c37946cb8d961c9c37b4de3833207426f0c31108b20d5a36cc0d70db1017601d805c9bbf01b46eec3cf01551b6636c808c8d4f1d7c3534ddb8d4e37663af869a8db31a746c481068d0b1a1436c46a38eda1a8a35ac7490d691ac63b786b09baf1dbc34c4dcf86020bc235dc0b502fe02346e786ba826b01a409a4dd58126097a364c0bb00b91aa635487490d91374e34286ca9ba302dc0bf41c98d960234342869e8383070400a81c8826f01a407081369b9f1db434b4dcd80b208dc0cd81dc8eab1dec2fc86898d121d526e5c6330d1a19ba6e4c017005206fa6e3c0c300b9371603481369abb18cc6ae4dc38c5e0cdc26d8442834f18bc24e865e834b06940d386288d1710d438986570d161daa346c68d0ee537060ba85229b7f18cc3384dbd8ec61b6e3b886da8d1b1a343b086569b7702a42894db98c8618ac151865e9b6f18cc32b4db59b0e00aa6d9c52308221cb46d8c711086936be1238a5e9b5b1c3c3b8872a9b57105c2584da9858628926d3c4130869369626a86668e231d9c3884da38c7e19ea38bc7750e2d368612e82550155367e11981f88687136c2e18343075936762dc84d507160eb26cdc66d0bee1dcc3ba874e9b33194c6cbc5211b2b1d943b3872c9b271044219419f833e067415b446788da119c0754d9180aa031402e4d8f81ba03e223dc31908f51b5607c802503891b0e361876d0da9363604b80a70315362e37a8d898e921aa26c3c19f034218a26c2c3e10155360e06f842a9b0313641d94d7f82c2143a6bec0c31af7015402e4d7981b203ea0c8c4d9076d06360c88093031935de2e386669aeb032418182649ae71db43814d71845e17c223dc06d07ae0e4223ac47b0c3e11d2295c161031614ac33343a180da0c541d04d6f82c214c41e9851087430e841e783909adb068c0fc4d6b8caa156c6b4c7630e6b1dc439a4d678c3235962e38d6389b2199a6b0c3f7080e02aa6afc6330b2217246aec6550cde1d846adc7750ee5356631b848b0cad355e07481329aab107420f802a9aa713846a8c417095d) (q (ReplayFast.packedGroup 6 0x3ecc15180571f3a016c23a881d05861fda7d9cf9d1f63190c32f4faf884211e27d6c63f0a253ea67d48c2500ae01547d5c117186d3ea602a8c4a98a30754354810c9857015c02a8c3d1856314277ec2a3031d30ae08b8c2a8f9f1f540be87ce8e533bf4394475b8ce21d6c3be4f9d8cba3e727b8c7870f170af43c5480d8ffa3dc23f2c2bd10191f5e3eb87db036206d43f24fa790263e9615e87fa9f470b0c3c34809857a20227d0c05900ae0b9c7cfc26f05413e761b8805518e93e6e02c805705ba0a5a7ccc0f51ded3a460a58e909f2f085c0e44f958c46189c0d64f93832a3e4611281d09f1f005c00e80230052355422345b38a9a16ca7c6c0a7012e063a7c5c3a91f130c541c84f878c9219ea7c2c21b01621a6a7c1c4ad02510b5e0ac822705ad3e060a780d702193dfe05e807e86430c843144f7d898a11ea7bdc21d03a93de61618a769eef127c29a8f111ac10d7e27e84990a6a10641af84729eeb178c33d4f73822a0a824c6cf731eea219407a898c9eeb03c407b88de9ee722944a980f315493dc63c0878f01ee1e1a3fec7fd0f5a03d43df47fd81e603c43f947d79ee21f5c0d887fc9ee306dc0d987cc9edf1d8c39a85589edb18d43294f6b88323b127b4c60f04f93d9e32482dd0cf936f67b387390ab6181c30786551b7a09f27b3c6dd0ed209f430586549ecb0e2c1da4f638a9207b42d64f618c9e11ca7afc4e3095d3d7619a8341005539260098e489eb701140414e6d80da01ac7364f59860a1fd611e85f88fbf06bc2ad47538e621d4a3eec7dd0fea1f7a7abc71708b93d560798f469ea706cc2b04f3789423cda3eec2bf0fb910ce38984328b7b16f43334f518b9219ba661ccc7198604ec64d478989a21e223eec2bd0fb93d3e033801100d600840e2820e9e9b019c035820d0412171479e4f4b8946110a7a0c06700d609647a04f498cca08323fac2c90fd51f0626b84991d951e46268818a8f1301b403484f709991e0e3c187c10f1203dc3c847c181e603c43fa47838f061ec407a87c09e8f104424284348af715ec3144f4580ce004403580210cce3d0e747820e9e8317041064f3f841e3cf6008802103893cee27e85369e73138c2584f378c82197a79ac5d90c0932d609f8cb4835708c40d181dc835306a40d586289e67066c0ee4e2d87860c441ab8e2d07013cc629785129e5f0324181825e9e5b0f1c188857506ad3cae2ba83549e53088c0ac869a9e4f14642784f258c7219ba791c15f01553c860648f1f82c202aa78ec229040206740fc47738ee61d8278dc35900553c4602b8f109e333c340558069056d3c5e1cb8395193d3c562fc8f138d121da26ffcdff09613c4602d84749e1f011c07f4f0d80d608cc0554f0b8b7216b26edc04f1bb53c262a78f078c9a18a2133c2570b8e01ec1064197842a065c0fe81e684c3099c04a82609e0b0b6413782b09e07172c2fc4f019dee139477fc70d1dfb356c3364a3794f60b2451b4efb890236ca388c7110902139477b82cf0e1e0c1c395816f0a453be62a0855a9def104424084349deb113c21a471188221c42779c72f0ef91c462408dfd086a1c443bc4ef189ae199a080c4d7088503f6080801301f93bbe20d8dc29ddb106c2214eeb8b6a199a774c3e10be13b9e060840c9dcb16ec3334ee389c6148a770c4d308361112743c38b1d0d3b7e38787350ab218342194edd88221c3c2194ed98b6e3b6276dc41b08913b6631686669daf193c23e4ed58c9e0a6a769c33d1da310642234ecf89ca121c2914ecd867a112a765c41908893b260f982b69d8f15242d54eb389aa3aca762c64f0c513b0e27184b29b6336c43904ec18d821c1275fc7630cad3af626a8ebb8c5a3962396c72b0e5a1c3c3b284350c12195a75cc3250ab138a620d84c884a7094c7144eb78bc202aa75ac5b70ccd3ace1c584c89d63128c29a435f86be110a757c25906113ab60f985ac9d5707cc1584ea984b21812753c06500be3a961f3839e9d4738343908ea18eca195a74fc0510dee1bcc6e9869b0006074274ec067017a02aa74dc013037d3a6626a84ce9d2f01140404e95808e0712348c6910de13a4e0b080cb1c751d0e02784590e86362c086468f8d461a3a748c21905f20b4a747c62d03893a362a685aa9d17086417c869f0dca0b4a01cc0390101130e2618d569d13191c33d4e878842134427a84c880eb02cc019839b00e9397e2db8e5e9cb704c409a80e9099114ce29986668b17155472d45878b0e162c3144e8589b63a0e31786669d0313f429a4e7f82be062218ec4a705490c6e18e831b0c5107a6031821f055607a273ec5df0cf1387e0668e1e9cf70f741ae4e798c8e13f433e4e778b7216c273ac5b50bb216ba34bc3c10d2d391602b8e449ce716fc3334e7184de0ada6c2c16d1b0939be2f88e6d8a9a16c2735c49b0832370a734c51f07d5399e186834e9ccb176c0554e6380160d42718c3e11c61398614a828f0c51361611d8d849cbf15242d84e378b6a16c2718c6771bc1060628f81809c4316041ae4df38c56199a6f4c4590219378611d85f086270c4c1ae4dd9807a35ea3bac30d06a11dc62dd820a8edf16e4333476d8c8e13f433c4767807635ea3adc72f0a410a7e0138114852f0a5c310829e8d971b2c1a8475780be37a20e4c0510391074e02881d28e9b02e471b41e580c6) (ReplayFast.packedGroup 6 0xb1c546503da07a405a823c7630ca940e63b18658a02b40e480a5045859e048415950438c72172c33650419df217e40ef8578a07f0334132503b859640ea81ec2cb0586260281dc2c312f140e616582c3130940de1658994a06b03dc07a886ca067109431450319dbe1d8a817c0f701ea2162816c4e31f3940ae02581c4a0530b2c4be502781e61a2a812c0170389408e0ad8308a0430f6c302501f891a10e26dec1b51b794076052818ea037149c6cacd950cb11dce3b98656a0330ce42b6501792ae0b1c545501592b60b1c5474347868e404e0de856c979f1d947004bc5979e2f143358bd0a023172c792500f82b606227fac15b015525ee16582c312f53e8e07a80f710c529fe165899e92bb25747fa497594fe0b2c161897494ff252c1638a7e8f771eec7d1500d82fa2152805c5a70cfd40261b285910b3d401e53b82c112ad401631f867ca007121c46d4a71857a215a4b3ca7105960af44b34a7194e20b044a850019ffe3fde15e82cb12c12f8e7fb85190a3e2f8a7ffc94b058229aa3ddc2cb05861eea4aec2c305960af44ae4ffd94e60b044a94ff59ff23fd27fdc48d09022ae27fcc2c7057625127fbcbe10a3a30427fac9470582299a7f9c48d091e22aa7d1c7ad058e1fb20f4c15103d11a1e1e486869e8719847a14f858c723e8a02fc05f1f093ca60288f289e0318ec7804f27877e3c9a3a1c1570e851d361e0874c8f23056c3c84fcb8b763f2a7c1c1531f053d9626a8f649ed718bc7b54f2b87963caa798c1611e61079610f81e48e9702dc3a54fd187861d22279c15909e51d1611087449e97135c7a5430f87760c3a7dcc1671fa101ce0b38fb8805f00bc0394e19845e38627b1c5bb1ec53fc60ae811486bf191c1af40d3809e034a763c5b71d8d3f262be8fc88987059c2614d6d846235b27f7c3e1046a02aa7f6c3e70a413fae31082b09fd3128c29e4fe784de0a627f2c0f51e8d3f8e0da855a9fc3126c2214fdf85ba3e1a7eec1b31df13f6e012801303893f662fd8f130cb13f5e313829c8a4b05bc2924353861a0d4a7eac3e102da19dc2884f7b83323dea685c2bd0576226265ac2cb059a28aa657ccaf196a342a7e9c4d708892e3e31e86370c762e3a6bcc0c504c924c63a985f88177147c1f74039817600e23abc03b1af11a36498893b065224ca265c41b099502ce05983c10ead15462a8802a86fb18cc346430f861e0e541be4fd187b213142884fcf8b72154c1c485aa9f9b3f347e7892b036a24ea7e7c1b10366254a7e6c917124a06dc48c47918f2204ca595c01701f12c465888b0f09062caa588c481090e2c427e5c1f304153f2630e86170c460694760c22b03b90cb6022807e80670e6c01980b3077a0c347608e670de21bcc3608707065a123c1f54ec1873600cc059848509120cb476083ea96931214244848b16911a1e0308053089e054c3438e669edf18d42a08f6f0ca936262a08d890ca91e6e3cd805b00ae120424687950f4611d426f86409f2315d47c84fc78122003c03f4fc589b611227e1c6190c2a11f27e0c5c30c5a358a346c68d0cd93e5e0ca8f969f7f374c0e84fbd8a5a3eee255850e9f7313140994caf828204e46574fb78c821e8a7d9cf1110593ebe30f8627054102be26a83b280e7050405780729f5b193c1504e7389b239ca7d4c195039d3e8e2e585769f4318dc32b47c385961f0a6f1c21d1bc53e763b98e009f2f077c7cb4f9b8032003c31780fe9b8719247d04819857a20626c4c6130ec1315637a86f31b121a6c00081089837188c30e84788f93201416587c8908f18cc3364827871616aa411c4d30ccd1f4e09d8c1a8fa31cbc291478d813e02440c787d08c8319043e98fa30f191906320865d0fa6027c0488019001e063c3e884a501fd1f4e15187d2903b15042ac47f384b20c2a3e9c6410942028c04f805518f23e6c28947d180aa3ea23e7c5750bf11e760e287858b8a199a320c6410142027c048805900aa003c00d8c691b72063c627859d0b36099463981c518be077c3e787848c831e743ea878509121f4432087d28f3b36e440e800f0036190c3f9859d0f3a166c0e28c548fe71e1c3fd8489091e1fdc7da87f28f3b0f8c02d805506f2166c41e884707ce208c19b8827091e1e7262ac1b5013e024402b80551862063c622811b18a9315e0ef8c72903b3ecc40e8c558f0a1e34050809100aa003c00d87870b3a166c13287a1038a1e7412381b518ad20c6051809f00b6015c2898faf0a2120762cd8fb3013e02440c7881d1f5a3e740508055001e006c0e2883118aa370c6408c4f0f9e077c70f8c729b87015462f4c559f5a20c4007801b038a015c02a80190fa231546e180ff183e04646184dc39f5a028c04f809100aa3ed4287841b0b3a370c2068c5c8fa31f543e884891f6a1f4a62ac0a10122015c02a8019001e077c62a80ff0b3a099461a8119184531567d680a30142027c04880551f6a143c20d859d1b8609942068c709063003c00d81c500323ee47db8c5501fe3ed441884890faa1fec0da883c9f73016402a8c689f6f016402b80551866016402a81191841315602c805518a920c6007801b038a016402a87d30fee20c40da8c549f6b016c02b841908f11f463ea848f0fa13eb6051809f0c823eb27d9c2a31f65207640e8f9d187b016c02b8055190e30f422a8c7c903b))) (q (ReplayFast.packedGroup 6 0x463672784cca30f02a48c3518b845208bc2d6518982c604526eac0a51ba9461e04b825e9d37009474d4df7862a00aa61dc2bf1bed30a661d8c28a30b174c37486e6a30709641084c3b9876313e08b8c4e863f0c7c1c85181853a0a640b481148803024c20040d5843e03528bfc23703b9035615580d4a2fb19348b9862898c7318c62c517b95460af45785179853a45de0728628a2eb025404982f0a067193c819517384e245ca636c4610c51318e6318c6ca2e709cc0155171847207725adc4e516b5318e0ef8c62a2df211441d84e1106945b6327842504e618a28a6c627053123de8a688f709d223aa8b5c8fd15db138447a4a8d951a0b0c15d8a78951b2bb45465169857a2ab28b3c1131dad037606e80df0c5136ce07a8db2a2cb09cc14c5163854a0a628b0c2bd10291fb63f382bb0fd9457e15d8a769a8719746a141e9833207a28aec057013e0bc414b5123854a448a5b6c63516d927a616189e8a23318b47724bcf979e211a832d065115942d60f98f0496df003c00e805500b60d2c1bc4b558916238a488cb55122212145b74a45948a120c248888a948b2914245888894a7292c52984851125392e15282969487392c5214a3fa23228fa725c1b313dd2d7e85a8a1c8e3718ec38d866c8803025c28a43f388020fcc0554b3d91fe122c5af48ed890e124c4764551890e2cf206ac0d50249153e2a78550962f16fc19b8e4a96232c4458b515b89d241128acc48b120d1c6e38d845c936b0b0c16489b4a08b1d8c3b0871f1ab6411425847738c661dca750cdfd1d421de27abcf570ec13a8e2438ea2a2af0fec8aac5bf076d454e52d82c9159d438e1648aa2a1870b245554dff8922120c47546718c76105c2748dff0ce128b651682c921c528b68618a2ca2a31204840514f9fc6220288cc2c3223128fe51f8a8a8e531ca4291514d89c61394474514b836621c251fc2c9147d0ff61ec850e87e30fc41fe50ab805210aa6d4cda921562a1a3c8c791061136a61628da8a2930c6c1ae514788ee11e41ee8510a28b010407f4ea38c6e3a8a8a1c5c92283137c8534fd9848e3f6289fc0a7081944f62118359064544ee12185f8a273108c314513787ce090c7ec5135802a009407f513389ca410a3acc72f0eb144c614182b0a25f0f8c26f8520a25b172433c512b891e224a868c4690c513c1e31685471e0d3ce62098f38948329048684b4b9696124c473512984863c52893c27505610e0e1e983830759449688582b0a247045414b512187b20f6c853511f943e0b14540511da23a2b1c2708abaa23b13942718aaea237271c16289b0a23328a41628a8aa22f08a405f8262a22b0acc15a806b2215444e034806b056944461f08d7ea21f1064839510d812e143a885c27504ee00aa884c0a9012e098a883c0a90a1d441615885a50c51440e16d867c8b7b18b42de46d9809e1b627f0c4191fc13dce16c826f1ee5440627488469e2b3c5470050ff8b9617da87ec4e5090e0df287dc26f05ce0aca87cc26f05ce0ac26d9c4811b6543162728dc0a017402c8624b5789c62d5a87bc1b7036a26ea868d0d1151943d60db81b5138143ce27484e316c142fe85f8a26a1e328b4166895aa1df16fc74250ed84de3daa875c0a7026543a62748b5ea1cf3f6c73850e58c4a0ac265accb512b125061658940a1c706cc4ec50e18c9618a2504c1b11411437e13782e305614376269841b21b7012c0238448a1b3138c39087791d8641168228dbea1af18ac13786430c5142660db90c89d5317047544d979b2e36da15cc26f057110ce219873a925f24bc84c50a5836e06d44da5099a1324292497c2c3059624ba49dc2cb127541c6838865294770b0c51d4a418586290286ac2c9126d434e1948ede94830b2452050d1858a28aa867ca83058a2882866c2c3119133366668cdb0aea334a865c0f3115943260d889f4a18f2874166894aa18b0b6c7f550c3836a270a860c4e50cd942fe1668954a17b190c1518298a1770b344a947278e4e1d8285cc5410c6a35aa85bcfdd13ad42d60d989caa16710847b050b1898e18a2857c0a5031142b61618952a1570b2451e43ff87fe14e2854c64b06b611ca853c63f0cf124be164892ea14b24ac1628946a14718d432a50a187c61724302494185922502190c31f0641427e241848d16bd42661639098a13b0b24499493b859224ea84dc26f05b20aca84cc2cd1431425e0218080a12b108476b509385862542848c0c10101423e2ac8d691b6d42361618858a1170b0c4bf508992920b1c53e5021879e4082843c1b51df1421617386490cf9420e0da891c9b6713946d950818652364a738c1331ce13fae7f5867ca0ff120c4cc507d84de41ee17282b0a0f30ac40b28132a0ef08ec302507580fa08323f4c7e90f6f0b2c15e87b68fd31ebc16087e8a0e7191c31450718ec61c7c6a950498c9616424c1c98320912d5e2728b569d4318cc750506f81b603e2836c2bb14dd2bb615e8aeca0d70b0c15e8ae8a0d30af4582506794de0aec541506585862342591c2c316451a2e07a868aa0c70b0c5894b2585862c92830c027002e03fa82fc36d0a694176160894ea0b7192c23950598e261cea82bc955058e2a2282ad043179f2f3c3bc5053853641460b1904f81c204ca826c1af0ad9412e3088434a0170b6c805498385960b0c4c1504992b2) (q (ReplayFast.packedGroup 6 0x1fb2082c1e1024a11fc0bd81051f421dac3978457100e13943c385719b821eb222bc457009a04940bd81050cbe11fc0f08fa10ec2356c328809f00b6016402b8019054a3dcc40d84e51bfa0df416785c9054218942c8916088af0134092817b020a197c0f086510146027c289805900320a947b9881b08fe3e843b08d5b0c6e016402b84e51bfa0df416785c9054209a441f805b00b2015c69c8d030ae2115c309465f88fe197c0f0809f00b200643c68f7310351e367d087611ab6016402b8dfd059e0a5a32fc0a100b2015c32f915c8eff15343e7417b820a07840bd8805100e1394320417b8efe05ec09280a3013e144c02681e10f1a204c3ca8c2b00b2015c3cd82ff0f320a823cac09f0122063c615478d8f2a19743c6479583c2190427282a30f291dfe09281e10032003c07f877f094a204a3bfc04d0c82201440c809f00b200647b9877e8f37201402c8057053a1e6613788188f2b016402b829d04de206a3bfc2c31041197e137829c82f71e540f04125809a078402a812502f6197c3bf87958f46205c320477f891231da32fc65f106505ee02a817b0f2a124c63b417b80aa121c63b41258146027c28981e102f61dfc3cc8125013e024402b80550f2a062c6144799902a07840bd87990f3613942448fb68f371e640f08125106619044158ee1104a123c3cd479982f60494051809f0a26015c02a879910661e54614809f01223bf23ccc1e10eff139461e417b824a201c41a81e1013e024402b80550f4e1224614816f031e0a8c4278fa10ec61dac387872f1f3220a4770882b0a45049600c800f01f104163e187f6809b1eec0f0864f0fb2200432487fb009a20d441d8ea30242426c40d404d907a1fec327882d100207843ec82f30c620134082877f0f2a195c3b9837d0ed6089c39785230a4205c40bd83c1011a1b8c15e82d2820b1e646ac876b0e5e37043b9837d044e0bcc31887c51ab21dac3978dc10ec21c5c20b8ea308ba041415e81248f331e64326879f0c62187432b837d0ec617242e5871f0f42354c2da884586f616aa41ec64f0fb2205641e81e08ff707843ec864f107a193c324882d03c21f643fd88350f4e35643b5872f1b821f2a3fdc845105a20043ec86310c3a193432b837d0ec217246ad87fb0f9e210a3fdc4d3105a1854424881520861fea424c2bd10012116051864f013e1924289882d0fb2194402a84a9190d210e16482cb0f551ed615e82cb0f6921060918e0c907f016c02a8c7d0aea322a416c649105920f624384930f29203e15e880e905b193c41687c3100120b60f084e510020b2c3e5481b857a206a392c6e50e49200632481e10c9e1fdc051809f00b60154289880709ca31f40f0864f0fee201c27287d9090e20040f087f7100e139402c80a3013e144c02a8c6a900320b43268800905b15d41be47d98c9e07843ec88050fee190431f84e5100d20ae0f0916f09ca138c41548178f4e13943ca47d98c861f6432781e10146027c02a800f0036205c2cc8849038a06d432485131026318240bc84d0c9e078405180a1013e015432686491096144c42788130be2172c6454813909e139441947fb9dd6205a3eac64700b6015c21087d48fc3126c7da47d58a0a11f22b9c5f91e2619520f0c7d503c215cc2ce88428ef709bc755457383c2166441e8573107e150431a8e468ae716540f0c7fb0ae6164c420801b001e07143bd884303c217242f1884522523c543f082bd047a3f2c409477b8b2e15ce0f080a3014217c46e18fa683c30784420857310861dec2cd883c8ef7190426f90a7108a165c41f86390b961cdc80882cf00b2015c15182968e6f15043bb87790ef61cd439b8689208115ce0f088410ae620fc4168fdf108920b631a86550ec2356c2e59011059e44a47d287e11026207e3e781f321c91f3e2dd8eac83c307842b9c05900b61534326859083c3210440f80910142099441f81e10ae6210c31a86550ed21a243e74573848e016c02b864109be429c42285cb1a7a34ec68284590cba3eca0f0c83f1082207c12380910142099402c8d370b9621140f08843228219020f0c83f10820244050826500b2207c1238d370b96211402d8d330ae6015c68080a3003a194469a859f0caa11fc22a8ec70a9216dc3b4882d0d9e3c4428281e1072206bc80c4d359082207c41f86350caa1da434486cf01220284132824700b2469441e85490b6e1f3c69a81e106da41323e7c24700b601543e78c6ea34b19447fcc5570b3d391e72387fa9f23163c8b84b1789b62c5a1a3c5c7068d3d961618ff89ddb16e47b24e8b89a63bb21afc4d706bd31560a58e8a8763013c62a43af876219941d746cb8aea1b2c7c84257807a36d2128c25704a202aa8cec4d12339468e3798350a34319142f7867a9e43032c6fd4eb7830e0b7a2efc5df1d6d0b861178f2085bf0b8416f80aaa33f061c184519d89ee14e28cdc1790a45466678282d904020c228cbd18b04c54656033806d0769464e034806d099d44e68b99032850f0a1c31450f38c3e1884075458d8b1a18a280ec41b083e37125bbc09520392d6e8798b5b16ed0c8e2118322971f193c89c4b6d971e2db27d5c2bb142d312e6258fab184937de034806b056d35060368df69a5f05b41594cbb9a5e32ec0ff8d40a32345cc762518f87a6144a12fc08f0136097a762c4211d89) (ReplayFast.packedGroup 6 0x376c1d88009069d39f6433898f01ea2552737c167097204d2723d0352196256a4f2c9e51c8d39b60d78fca9b63104c6d884ae93cb27940be8175123927964f281731245391e43d887502f2214271dc51117d202aa6f7c9c7214a279a3f8c2bb057a1fc26f0c41921c137762e08f4e9b9f01b40358e36995f0f9c293413b995e04ea6c4c4a31c7135a619e8fe097db135c2518ecc97d3027404c806d00d246325edc5bb1cd916ce036806b0b652f4e73785ae8fa71f4c60e42b980d601a417382b88d731ae437f8380976f09bc6fb4835804e109c74c883509912d46015812f222928262a4802703e609dc3e78e5f056e0f6c0978390936f01ac0368e5e869317141a49012933f07cc7e58993841e02fc040492983563f242d648db87b63782456cd691df11f7630d802100d600440338df71e861f72450c4c51afd22365a881b513f120964d781b512511e0e4e88ac90366288a217d0f714122962154c42f0c5a18bc15489b6885f18b43179098855306d4524427988fe198c3158279023204741548491092610bc5ee8bd317320a9414283091c7e2f6c2ae83750a7910be23f82790552124441284930f0618b43178661111a390c72080c3085e15744c6899f1c0e37bc0c480a91142094410848a18c5a18bc7e680f116bd1576316862f168e27cc0da8aa2885f030c217855c911b09e408c8b95174611fc15484910926198c30a862f0c32267c4468473114203c471d8aa29143198c3178e3b131522360ae862b054a18bc446894b154613d4550904f21362e5c0918a6a911b18bc0ae862b054a03c44c584f5209e0af484d89608abb35ec720803f17d110be7218e41176e0dd41b48bed00662faa154cdcf132509e613c862b115618bc47280f710d509e63c1847f0c5618bc13c889d1fe61e1c44f88a3085e15744568e4709ea228426f861b1c023e743b190450e3e225c15484b084f318bc13c82cb10b909e646d848d085e10c473e8ddd1b12241c44682791201362621784311b11377623f8ddd01ee10bc3c1861b0aba391c26f84f510da218415e8e01208a215a73ec62d0c5e2632723c6630c2a18642398e3b86ca14d26c4c6330f3e411a412c62f1bba20922aec6631cf21db47408f3b0476381c79042798a8218d432a8d890ec609e439a855c9bdf198c6f780aa9b9f18ac24880f501e625624cfc62f11b6267c248898901e22a7a607c6f7032a085c7df4bdf832a074610b81d08a3711fc5f18bdf0a36147c60743a987520d2a4cfc62b133d008e0118dce89ff13fc29b499f957218ac3178b4101ee267a285c50b1cf9381e30a861902c2057423b4def89f63dda4c9c62b0c5e2aac47280f1132537a64c980f512b11e0e31787829bbb185430c805700b611e26e7c6630c5a18bc330801100da0ecc1a548db8c5e227c42f80f711b523de47b916b120d370e32682a09a9316ec2a685ac9a8307cc0fb81c289870abc26191049a6f15342f185ac911b228c2f1854d1a8216b4164888d03e634da6a1cd431a91356676f8ebe9a8319142f185bb0cf622346a082bf1171350616d82c5119134f62f18fde9a77030c0c54d39914634de15e88b89a6b44e401542e187c20b82699c6470a1a19f2697c3e107b23a32684c1671a5d34160cd8e94904718bc4114d0389c6211a680c63709c23662665c4d1026533163e084d7093230ae02484428d0742c415b41418b7607cc15a82b10c4a039c03985b0827f050409f8c2a83731b1436386830dae06e2658c5cb0c72366a656c5d71d1931f603582351e4105060a08c2a98e7187c8a64c6b829602dc3504c4385be19f261ec4db089530b629a80cb0a6d04ee6538cc50276332a365c3cb032a0c343654c2b996204e4656413f827e342252dca1113ae06dc4e04a53836206cc56b4a459d3603e24d4cc35023631ca4c2cc5f023630c2145c1dd051606924bfc02501f1042606b8108909f361c74a484d89ae3a0a0b2c165055a396a425c3d91f11068e0d1858303b921262558132907f06a46cf483b9076310a41ec31107860d4241dc11b185920d60b38130820f05240834833829220cc083ce07020d20ce08b8c9a905b26a4433817d12fd20ae451889f09ca22b2414c0c302ba063a0c0c0b703012086070918881ff00ec07f43198186063a0e4c3d706320d72005c0050016072240dc81b02fa05e442f481b918a05d44bb4817902e2cb446881751309205e40b89ad02e6241a40bc17d02f221b240ac22f1c4635c2409c3cd0782148222bc5b708ad17561e685d4901f170410545cd87163a62273c5cd09ce19b2404c70f1fc9201e2708522900b121c750443981e610e23fdc7fb111a12344444801949644ac52d47fb8926124452347f7948a294a3e1c5cb1df21f0c39a82cf0ea23d623f6c5f70ea615623ecd0210bb616aa3e2c42508f11f0e8088def1df11e860258d40874b0e94773479f8e6a1c3c2b0827b086d1e6e0ad8069019637723ccc15f1b9d1e561e48e668f1b0ef422a8e668d1f031c02a816d1c75197e0358231015519061e18311069d15c607080728997055c6f4402f805e1a3c06944578a9216b20bdc5d90b59049626984ca820b04943fb81051b86203a092c12509be041432081e11b863dc4244817b100a35643b5872f0ae105ee6e187b4824b04147b38105024a05ec6e1880882f7041416181259b86)))) (q (q (ReplayFast.packedGroup 6 0x87c6508087011603440a28bb504e6084c2b785890bc61794112903301ca10a464685151952371c2654213810e084c14ac02503b9088611382951939087e043822104e6021c0138bb5044e087c6558c970b1e16948198450852b3b9c04342258b121632043cc95042e32640a2801f0426379c00c8c950c82329410e8c97042e32641118c9d044a32ac043821301a205145da83e119521c1c35c879905e209cc64882f305fa169428e9179052a20cc64646b9844a32ac1ed8ca307be328418883e11952087464b8223193a022c06882a7055a323c25686b91f051c1e11285e9195519061128cab028a0f5432046bd9c6a3272343c145022913b611284590aea3d620cbc51d029a32841de84ed0aea32541bb8ca709e2065c2e5874a89db14740a6816f09be328418683bd049a0f8c0a283510dea1bcc37687070e960ddc653853b089e13c427685cf0cd612ac35e8687193a018c4178c8f192e11d415681369bf7327c650830d077a014c036824d028a0f646fd8cab1c26324460a8055018a35d47128e2b045a325464b8c9d0aea052c8d1868e9c270f8c0a2800701920de42978f3f031d37ee0a283d9045e379e6ba8c148f1b08bc6fd46bd849a014c003836f1922327c0a68de687630ec41a7424d816e3d0a0a2c145194206061b48c1482d3018c032824c828b30547c88ca5077a06046468163191e01840a2878d192a01440ae8c91016e05a464e8223011a1bb434d86f302d632a405380a51c2617cc1bb8ca7089e3c9c1aa8f2b0cd215bc2f88caa83070ddc60a4181982a3c847a18f91194a051405b851f0236042c35386bd03020b1c0c1410b8236042a7c8c37518293dde05a8f43992239160038c148f1b3bf460a8c8d000e324470c878d1919386608d8f208f1b001c648837706de0da41ba8ca7193e3284652810b1b161e326e3c6ad0df2371a278c44f0f2a13c437686f49b8f11641aa4c51800a325c1ab856f03551b0e6bd8c1488a30f7c1ae42219dce32720fec0c91c89065e18680b7077a014c383870b0de60d442b781ab192e018c1108f430d41001e1b48ca1032e32ac0fe8007077a1c22003c36f193e114464a81971956068c6e38e670dee374c0038195039e077c0fecc9b1c323262003ce411925000e0aa804f00021a6c6f886c7000e0752000c0010006314205dc5f50172084c11b8233192a325c05d8ecd1926378c36181fc9ee7084c1158c9503323d660ea86a91f013d0e0a48f429e9f038c8bb4f43991a052c1488c9c9c270efc7094f1786ca3292734c06d19460dd46528e2f86d2051c6504d7580aa031405546fd991e0a9c098468f80c6087c34d4641842e087464c8e2f192d14b61ea86770a5a144a0a3c0b70622014c1dd80650c8232640d1868f0dfa1a6c0a48147191a323c1dd838109564142320cd7519520dbc78b8c9f018a02dc1dd83771af6329c0098e690e0e1bcc320878d089a323479dc16b022935d61b78f17016e0eec28e83eb0e0e1bcc79d86408d1f1bcc320844d0d1e05240a38c8d1042323a347c1a300a601941dd80b70dd61c0c1bb80b70776329c3478e688347084c10a82170436325c64a81a319551a3e1b78f168cbf0f243478ca888a3065c65582390b06077400a8d7c832f11440cb8c9888a30dbc64f83cb1b8e399c37b8dd3018638fc6bd8c93002a114411581dd0b2a35d464d4451992a08942ba819503a9065e0618d7b01860dbc64f8dc70796015401e8c931e8632541bb8ca706ea399c65286f10de617d405c8deb0e0e0fb41f784510a3232a40b083d90cbe065c64b4f4383be2f742ba86f71ba63e4a79fc3031935371e2268f3f191a05746e34f3f88aa3c8279dc44f1e430ddc653424d9946169c64b41fd83fa077c1264efd8512326a773c28319353b360ef8c93182a02ec384c375194902ee1128575079602e42fa8c1506ee39046538c9101763b34384468f87860ef46518ca500da1a3a766c7230ba138d61428c9a9a1705240a38c8d0ae2323a661cdd30e892f762ba830d07960d5a2bfce3508f915ee2bf857a90bb2174431848d10d5299e45782bf058a299a09fc13f198520065d082f917491fee3fd880097af391c4734a2f88e218a2499c64f08ed22264448a2f126603d44954a2f81e203cc50e48899112214c07b8882915f0b0c16482bd145d223668588af0586225a228c45119e20e64652445187360e54651425b84b23a043158259054a096c1bb8c0084b73bf45e18ee717ba01544468279089a3fc47738bdd0c2a186c5eb829b08aa11440af8bfd18060f7412d4bd597de2f545f58ecd177d3bf64468efc9dcf096474083771dcd3c465d3831517553b9e0b7888d04b23b9c31780ff1e213c4e1ef8f128da318b43684f139f22163c014835c9e23198c31582a51c7e3a0c6008e39170a2f92085c14908aa042a77ec62f01fd3b9e12c8e8081770ef405d4ecd88aa09e2382c04b06950ea630085ac86ff0dfc1f64315808a18b4317831486ff1c1437d837e862b0c541d44ead835616b212dc62d04b617041298e2b00ce3cfa750c62f01f93a0e31582a517852e162ae8278911b004c12d82591d411576315862f111a1574240848715551576446862b1d061572446c62d0c5622342ae8483170a06d4505488d8c5a18ac3178481090e2232750cd7b1d013a0e2418ace9d0318ac1528ba28013) (q (ReplayFast.packedGroup 6 0x38c64882f91be2055422685150cd20b52094c0c7191e060465084ab098a3f4465140e382ae08c464b8063010e08ac64c8f77011232340278237193a055435086ff0152000465480c7191e060465080e3089a1154653852f025235fc65184ab1fa1038e0ab822b19323ddc0448c8d046e32740aa8231192e018c04380e282af031c64780e9004e004c00c801f004a2ed40ee857d22f904a61ec88a08117006400f8145015a093405583d3194900060008c95011608dc0448c8d02ae06046508459018e323c07480e7010e03445da81291be2018c0328c97194616a4149862882530094094408b80023254012808b1eee32641158129844215bc0ee408b993a022c0c08ca101a20224646815708b2031c64780e7010e37c40b48cab05363b54324866b106d022e0c08ca101a2022464684cb0d5a1be43538001192a055c22c804f010e022c6f8868f18a1022e0638c8f01d22ed47bb8c9904560a2c2b78220800304a464c81811942022c655857502ee0224646815708b2021c0688221000237c20bbc1811942022464680d10452325c0e784ca811704a464c8089191a055c0c08ca108b2021c068822f011605a46f84129811232340ab81811942116404380d11eee30540038c91025232ac0b48e191bb504a67bb8089191a055c0c08ca108b2021c2ba8ecd0015038e0688df080173a7c0058356818f031c0ea8cab003e0514117808b1bce07546558089191a053c03081811942013c04383b907b60f843508ca319521be41888459069d031e64c8129030232840638c9d01c6197c60a40e39932031c64e8f7703aa32ac0448c8d029e01840c08ca1010e034400c801f028a37c4226845908aa32a465383e11b0a19dc2968f3106ee033a063c1291eee075465580c7192a0224646814f00c20604650804f010e006400f814502ee1a6434f824b03d21bec372844d08b2115464b8ca9194e038c05585a719460c441c084ab0802143c334852f05aa0be464841778302328400c801f028a0ee41de81d282533ddc0ea8cab018e3254044812121e632340a781811942021c0688145015208ec11a8c9d192e0aac0bb81e902520f241de84ab195232942f585151bf210946fa41d583aa32647bb821e83ab075405481811942031c64a8575011232340a780d1028a08a41168c97193a06647b982ab09da113422a8745043e32a465386c5049a1ac46528fbd0251087e0c0821f194107560c08ca10796031c64a8575011232340a78061009e021c110869f0d42374c37c8e6303a908860c08ca1011232340688019003e0514056824d015632941e983cf19521d0c65140c7804a08840638f771d823262063c0c7044a08c411b822b192e32740f48c98844b088414a40c78302328400c801f028a0ee41e583bd1956329411c80c701550886110824d1f223292110c58303023284655821f87960224646814f00c2021c0688df1030711540c18ca683d306046508089191a01840a780d1010e37c422a8ca708b232a4027869f0dca0aac72e8c5505e6394c64841e582923d0a0e7c6a91ef505de35b86e50da61acc363819903ca073c1208e5c8113022400980950d85049e1b48ca08113022435e40e387720f7c1f083db194232a40938ca281133bf464a805101c2323c030808702a2022404580e307720f7c1f083db0d4232846548ca30dfe049e256874881c7022407280e3176a15ec00f8019028a02ac044808b01c2323c77e8c9501ca038c0138177024e087c6514127804e022409382131942022c0708c8f00c2021c0a88efd192a014407180e5003e00640a280ab02ee1a8437f831100a205145da83810956088431485a503d1088633a846f0a29049e044808b01c2323c030808702a23bf464a8051004e038c072801f0032051405581770d421bfc09386b501a22ed46548221194612b47c182ab192e169431483810622328423884508443323c10fc0510b4e07a60f48c9682ef2ed40bb8ca907920f146508ca308a2168c5174177828a2ed41098ca1077a32940bb83c3194505de0bb840b0b461764314846f0a25084e2368450824f022404580e1191e054477e8c9500a2018407280e3010e2ed404681271952084c1de83bb1942328c23685870391084e04480e1191e054403080871dfa3254028808b011a007c00c81450772074e0558ca5018f031c60a41778be2168c33a8628824f0efc1e48f171941022e00c801f028a02b412680ab07aa3292044c0e1191e054477e8c95010e034400c801f028a32ac04580ad049a02ac65283d107a6328465485750cd602243a385d48113093465283d319520f3c65184ad01121ad4376812709de145c0bb8d8d1921022e65580e1191e054477e8c9500a20184043808b0426023434d86ed0de6074c226821f1e56328210fc44d01c2323c0a88019003e051423684651952329c33584f31e4e12ac2568ca519460fc423d41d381c2323c030808702a23bf464a805104261a8437f869f0e46074c654821f0aea32840e4836519460d8465284ad061e327a10fc66b010e17520e9c213004e39ec6508c9b1dfa32542ba805101c2323c030808702a21a7c6e980e501c6004c5da828d1ef607540e98629192e06547668c93193215246a08f1c8427038c07083cd07960f1c6548ca11946119c0e4408b8c9a03940718bb50a9a18a2043c2211956) (ReplayFast.packedGroup 6 0xb52413c63b2181203e3178de0870f0e1c41a47d98b6a1f62403c3bd1ccd0a4e28b82928feb080c88b47ed83f6299a3e8c259101d0e961e783a48f2b113c3ca417b8b6a05ea3e0c49b1da51d2632887488f3317048c1478d89a638a2285c6470a151dd62da8cac8edb1064662402380ce008a09bc163026d095e02a82568eb709cc8bc47559f36199a3a5c119189d1d263198b6c870713541c14745838207140ce8f488e8702f404041d3898a074a394c0471b691c8e07c80fd00923a2a084c14f02111c261138dd68e0f187c7eb46ff865212346ac46fd892636546e046fb8baa084217dc2fb20351bb681886588dcb15048a8905904951b4e272875a855f171c157907522151b162e082590baa460a09ece0d027a201a0c1c161030514967548eaf07c61492361c6390b961cdc82146bd9eae194a35cc4d71fd11ade2e58d5c87ff135c75840d187aa03420dcc329210241642ac41a189b20ffa0cac1a10aca3a52018c1df032a07fc05880310371192e32584788d6b05340a587728743090c1d046b3880a12a2358cb43092223d2356c5b10b5608d42f846ab89b6110a0c7c0c9031d1aa60fb81ac8b1b172c2c646a78a82092a34fc1af21710b86170867c8d1f0b0c441468785b60b84881400b8b6e002a33ac2bd14690fb61de83ec8ce714fc3038f510b59197e06086230b9919061688dfc8bab07040e285c11c35163e2c58e368b1b1d543394589857a277a03fc5490182170c0058eed0086081403f458785be34cc2ef45018c8a14042f686788afb24cc7b081111e350b86183830505c219ea2bdc095215d151e73e854701e603dc453454791c203c4553452d8bb23f7a003c201000d14362e0882289df010484844ed9a360e6465944cb81b6056c0994471817a11be020808088cf138c39444258b62083c1ed8f8a87fb2d6c5c443d18b72209a1e3c38b1ce90f162aa80c08763311462481df188d0e862e589311fb90e0631d90c10e363c043be81170fa10d5e2dd81f3041d0d161f385f6861f1cd436d8f690ab50be62ec867a85ab426c78282d901c206ac15042ab8bae1dfa14ac5dd1cc9092e1948558846f0d147e242318526092c1188fdf046e2c7a149c24b046218dc318876d0cf60b9c16e8af905762c52125c633049508c6319823104972de43198ac70c6a2df431b8b5d140e0a4c14a8b450f8203b41258dbd16f5092e2a3824a852b18cc24888fc852718cc503863516fa18dc5ae86070cb21d8c39a870f1fc62dec2a3824b168a093407a88fc849b182421a424ba1da41a211bc2c3157908ce16e8e78846318dc31a85e316ea2d6427e8f67210a2c8415d8b00844b14348b34221804e2caa10fc0f301ea25420f4c1e901e603d44ab41e9932203c455441d59692075424884931675079603683d91e3d07565a48b611692123c5a041a383462414472848111e5074e0b383fc839f059c6e241a598ee30dc08c8c248347068c6ff88dc83471234801419791360af445841839b1a144a0c0c61f0c4e0a6a0bbd1710b5905a631586431b7242f414d83051f9231b441041578a821fb20a3c3371879051620b915a82530dec2e48ec6824f16ec6a4820b0b921fd2086c16d0a25039e2dd81f30b6103061c58e7680ff01fc0608d9c81c7189430e829881a308ec79140c781fa312a05dc0db0265001605a8004811712b459b40898be20f6c2d84087870a02162dc8e8c8003000460a403f834a0772004c03f1af5001e01e8e14800b086c34d4001824e021c64c81a306ea32941268007192200046468f21077a052408d8455010a0014004408582360212043c007192239a40448087195502261ba8ca5000e32440a28369011232840a38ca2810f0dbc64f8375194a001c64883691942065c0a38ca91bf6328a000c7090002001c6488087029a32a42368ca1028e342c65140878002021c64c836f0176022c654846d1bf502ee0038c911c5e328a045c0871932001c6488e69028a0224655836906de327c0038197192102261ed822f1ae900060008686810f049c043836f193d021e18683bd0346093464d8053000e32440008145022a0a142268c9d069e1bd437986e30d363a4403086fc810b052422a83b0809f0ef43ba400b8a9215b2001c0cd0f1900065da8027030232840638c8f01ce03a400083b907960f241e183bd195632a46518ca5098a0e442d186290cea0fe47dc40019c8a3244001800b195605a40008ca90116038c0448c8d010e03440a48ddb1c323052005c013001632646c88c1480170604650804f192a15d40008ca90006022c0718089191a021c76681e50015000e071804f192a06046508089191a021c094808502ae32ac2ba8003193a08b41198c99192e3b3405d8de3194a1b3437c8f2d17ba328c1d08c9e810b038c0278c95030232840448c8d01a202147bb8c99045e08a40868cab192e330c355415781c60224646808701a208ec11a8c9d192e0554719412981c6000465480c7191e0224646808701a2131465180650252055c655823b193a05546f84157818e323c0008ca9098a328c25580e3009e32540c08ca10aea38b2094c0e3000232a40448c8d01a2021408686a50df604a2071c181194202240c18c8c809f000465481570462325c0318087045632647bb8089191a013c11b8c9d02aa1a8437f81290d3e1b9405480d1028a))) (q (ReplayFast.packedGroup 6 0x16e2438d0080ab077c5ce401d89be0784418847f0f92203400e87bf0dfa1e3a00ec05900ae1cb400e87ad0f961dcc3da82cf1f3d00761658dc10f0d006e02d8057212900662dd85ac801f1eec050801904b21704426800f034a1d544068054801f1eec2cc8091001e136404086c4803302842cc80190a66028420284d909ae2dbc24f852909a23f1c04f8ccb001e00741a5801b0386006407d80a30722016c02b880d0fae32f46698cd119ae3354660800119b20e6c04545338a66028202ac05900aa30dc61081df184514ce007801901f2006c0df84050f76028c04f80910b321f5c61b880d0c5e2dfc2518ee11d960ffc28a852b0bfa3f7a050c5330f0202843d582c90f591e063dd809f0032332c84d878081431eec050805b00b2015c02a81a50b76199c30d86150c2e18b47cd82a1059e0bfc17e82dd0762167c3e987a31abe1e9a3e9c05700aa2e543cec11717251e063da87ac834b003c00d8e8f0f39028605085330f02069442140a18142024402c8055001e006c13181bf18c514ce61687db0a662ed43e987fd187b18bc26b8ee48fa7003c00c80f9012201543e98c3d0102171c5c98666987b003c00c80f90fa616ec3dd805900ae199c108861b0c2a38423e9c7bb013e024402a8019001e199466584d90102084400083030fa52ed600787bb00321f6c04f801b1d1e07142e286671996426c16082cb0fcd14ce3dd805900ae0a5c16c8f7110861f6c0d2c01b001e3a3c02b8055003203e40e28c4b034a17142994843976a015402c87bb00ae0064007829706020b6407c8c4b1ee11f6e42182cd0fb530de02a8c1e985b0b2c3c34c25894e36e260dc4dd0ccd30662688eea982b134c76d4985876226a408d898503be30ca5eec4ab07212dbe2cc8b6e97af12842538104976b016402a8c6297130f443118eb296ff135c6c44a2583ee0ada4d1c93b2176289249fc41b1aad1e0e49f82cb14511a1e16d91130d0d161e2c382df1d1110be21787829333268c4cc84e913592b460348ff4957b44745688abc9463198c29a46d9857a28c2030c0610db1130626083d9063d2df61e583548d83193c23c8c1b0c4e0752352c6a50d820cba5bac4a309ae112a5b0c30d16c107565c78d34834707540d14b6180a60f2c6f244298c52109e214842700552d6601e8d7b012a3ccc0cd859303891ec6241848d13f91d3e06c8e0302291a7e01e81c48bb314f40b0853484a711046c140d18cfa14dc0688534849b1c3c126417b928e3d943d8892f0f7607cc5ac817b0c4a18742a4854d1d9241ec3a790171cea176434f8679224201cc1298fdb1f9505ee5ac892f128e3d940f987cf02f6178c3a7901696b324bc4a38f6503e616ec3d887bb04de41f415882e316b23f2c1ab80bf01562db42a9854d0e9e405c14a8b610b5d2db607383db0f9d2d664a38f65125e07cc13782b1059e40545ac87cf16da17246ae898296b3251c7b2892f03e641f42dd87b10f7615542a4854d0e9e405c5ba85af0bb6094c5ac8b79808607125bac54d0a92251c7b2892f03e609bc764907d0b76168c34f8df3097e439a34fc95513061d3c80b892f128e3d940f985bb0f621eec2d784570f9e254c312855320f61a7c5b0c1f30b763f2c1298385071a267c0098b608e9f255449789471eca07cc2dd87b10f7617cc5ba86250a923b24158907b12a61d3c4c18b790b92172c2d7901505d242e40d78fcb06ae02fc0558385071a267c009813296f3260c4978f650c6a15cc85c823d1cd91d3e4a38f65125e07cc2f9895516ea189415882cf0a92154c30b8919048e2de42fc874f1ab63c9487c901496f324bc0f9907b05623b242dd87bb0b92172c2d7901522420ba48538f190cce12dc03983911fb601ec1ab4b75928e3d9449780e70f9e0f6c2e4895503e6405c5ba895316f217e43a887351df206bc7e590f91ae12de67b2892f047a3f2c0d790b916da260a5bac92f128e3d940f9862d0a922dd4137907d0c9a3b2478386831aad2dd64a39017125e3d9448c8247166e17242a4895516ea260c31a857296eb24bc7b28b6d8c56039c0f990d70c8609bc83e86831aae3b22482d089058624125b0ce71014e0e424acc2c1057a2562205c40b0c0908765c18b6709ca2e320ccc199043a079a5aec5bb0aaa07c42d64b5983e639325aac48316a92d2609780eb885203aa348c8070d2201d25a2c06b1fdd2b4656884e915612d0e8748b86968336748978eb296770c24497492d85960b24496428783d221a407b88a8842b45cc14341099b160422031c063042a1a6a59bc1f308ad0cb61d9832d07592cae32484f70cf92c861c58084963f0dd41db4b1587ce17ea580c48d1b4d2be624d80fc94cf178c74642d189c60b4251ac339001528be1ed8390940f046c60c42f185e208b483b49339c8e2f5c4ca80f11559057629b815d1265277e2f38e8c914f277c453889693bf03c40798a6a92e710640804933985a062429b48e591ca37a407980f115552396472886b01ee22aa46ec8dd14e524c61408478920b0b2c4b94903959223864a98179150d237615d8a86914f229c4b080f510ad229e07b80f11165228648188cf02f221a2168c2d10ee5226e1ba8604906f401c15e82cb12d920d655982bd15f920ce4198a6d05822532419c2cb057a258a417cb5b16fd034606580d08e13056438442d584e6) (q (ReplayFast.packedGroup 6 0xbfc3f347ad8c8a140416f82e10f5a14f2652c4e50d852cae8bf829c8e4f1c9c32a47cd85ce2caa2a7cf090a9e1f32461c8c30926124458748138c1a10da35dc3e7068a32bc7f685fb1026086c0a686ba994701ac033820e92f32a0c165897895cb0af457245038a062a7c2438aa29193135c6b448c39186123446448a3858e424a44ec89d091a228a42cc2c315451a3e53b885882e705cc21942c5858a1a3a528c24114a132861218a38993f0b1c8564a77858629da61dd02f12e92d561618aef858e246242cc8590596226253bc2c710a926ae165908291c742946f781b314310a1e14381e911c526068148a868c8f2a04165897683df181c0f78f94886726040be89aa81a3191c0684317891a10ca129c31704a50e1e26a83868063085c018431d863a38e2212c4250b5905a6151816889e30f2427847cba2261f2a4cfc5bb133d1ed688987b482b7056c3c04989858e40344a849019202123424389889167216416688868f0f1e1c241849111691e1e459848b15dd0bae23f853d03450ba617582e90f0d29ae15f82c914ed26d64da911a8db31b6450e82bf14d51b6616486d8967f233c16188a896332acc1618b18967b0aec7bc48ed91da2cf227ac49f09e9034624f80d08a77127c27e8e7905fe14ea3f3c1870fcd13d621084f5215123c65aa8b3f092223c250bca1712560afc4a24ab18596247a2acc2cb2139140e246848315610fde55b848b11510b7e1fb840705be156428191a10c11149e0ba852696af415c165908a92fb2064856897c96a7126c7684b49866e0eda5a1cb571685154684f8550946f2d4c248890e922f0b2c164891684ef09dc5a449b19362245c164891893630b2c16689b0915f30ec51b47ed915e1fb47d58a18931712444c54a17859a0b0450b4c9d86522c32201c4030415326e05e820c98fb382456147838f0631f41668956923b0b2c48e412b884e04ac74c492593a60b2c4924c99814a441a228c4511cf619e264bc4571cbe17a41c84c458356311264ac07b0765324e128919e9923039414d4c8f82d60a82646c2ed0bc23e1a63ec2c90f05195e32b87630e1e1b6c636d04b04f927a64f489d498ab02940498262851b0a34087804c8b1316244ea4c45988a07724f8c095015210323d8c7b113e1311e7f0849b09a6311c23b4c518c5a15248b64177835605da532ca6505922b7a627c96b057a2552623c16d228d3116115820a988707748b88f6295e32bbc2438af0920341fc4c54179905a05cc0bc89008807425c10643838706144a1fac40307ea02aa3f2c64905de1f92391c7231dc130de268866696e70b9c32482f88303060401f4b4396862dca4d9cc37057a0b244d94c37938a0afc4d84c2d8126025c2884c2b8c5e106c3144b478c5e181c3e649f39dba1dda2a8c551168d27c64f8848713e527ae4ec82c313d52de61058b79041930862728a4c97af096c6ea4bb5985611125b7c63309c6366244fc89f113a122c54f489f8906124444f46b18d62239e241848b11cd2d8e5b78b63092623d25b7c48722b11f5e30487d701552d467b383e11fbd2d1613782d920a6426a360c1110d81034627e80d0960f13d48594ad186620eb24b9c2d9060d210e56c82bd160d037631784a31dc21c8c2a680dc906309bc1598821054117be2a687cc8bdb17bc2f680aa90330b1c1658a86893312644b945e78bca179c05544c385b619247b38fdf09863c12408c665042103460688678901b025c05381888ffb06ac2d847e7a34202aa3f2c5030cf91f8633e91110cf507861c581e08fb7082c1078587817e0992285c50b0b0d1f5e0c3853c801f003c5a247d5801e2b42360c00f0d8110a60078428884f003c2134687801e1a1a068c00f01a1075600781d48e53003c3944215801e0852170c00f05c10abe00782ae8b1f003c2c741e5801e07922a7c00f0a9d15f6007857c852b003c14a4587801e161a3e9c00f1bbd1e8600787a08007003c00147cd801e45f23e5c00f16a11f260078e3a8f7f003c62147bb801e31f23dac00f22490946007825085bf003c16f47ad801e3ada3cdc00f0f35177e00785de8f57003c8c843f3801e0fca3d4c00f22e50fc600783f08f4f003c88547a3801e3d723c7c00f1c551e2e0078f0c8f0f003c78c4781801e3a723acc00f1d251d560078d848e5b003c71e46ff801e3682055c00f015518260078d608057003c0154607801e35522fec6490115162e72d84cc8ab3003c3228501188514ce2e38df28a530ca476f872b0ea23fb48a1834488670ca437f86070c1210cc2ac424da1a63afa0d2c491034907862dc8a668387009485541a5a1a640e20b2c6451ee9055e00785cd025e3acc1c585b5055a163c2d78d85080601e4057410583e64394073408381063d6c021800a81f703ec15685cc81f716e41c580c10b5e153471840a39d66188c26a838b0182059426640a18652055a04fc629001e162a048c5e30efd022e27b8678810313543b740598eb20d1202bc0d9022901367a78114801f01340078db90f7501365eb800f801e1f3416587a8803b3fb41a284df2259006e1ca84ae801f006c007804d0f0e015c3c5401b801e013402b801b0fce0b043d6401b801e0134082801b00ae1f840f087e5091e03d440c82bd10221a2c126903880371f8400787d5003a006a02bc7bb00b2015c13782d90541) (ReplayFast.packedGroup 6 0x26c44a882cd03663f740eb8d6b12aa09bc84d853f0c9a30ac4078121129e3a8c4a6428d885222f434680dd1c021d8c39a8633059a24647e68f531ad60c9430684991e962534313841b129e13a482281d681bb0374700876b0e5e288c0eb909b1106218c434849b025e1c8a06ece010ec6075c137828d0c9a03746cc880f028a287a146cf0509460a34114909b05b21e1c182832506062dd47458b7f0bd51a3645e84291c021d8c39a89b110560b24165868c905738043b188450e6a20aa422c6331436211450e48bd8852268a44fc1b5145121a64958d551441218e4958d41143d1e7e306879e90b70d6c24f864a90a30ca42b048459b120932415cf53059a156419489488d1b3f3434685608f9726bc3d5c2cb15b11e8e16688888f0f1cd440e85611f9a0b341658a268d5309bc3f6400f9316003a2ecc5d90a7918c615d8a7c8a2717244224429801610a46b4808312b910a6041892e873b076415042779e0a426c0d58276860b09bc78281ab1fce193c47d428d89ae0b6484d8309030a24fc7e98bb520dd09de828829683af24b450b413b8a26463c1f08604826b459479d829681d714147b3408380160cf4041813504ed020e09a8083001615244db862d06820cd43d5813b12020b0457840838b6e04d43168c1b00160d044db83350f5218b42a480830b6e22cc0f881d50f46164c0d58d69026a0dbc1b68599064a10a431886490ca61da434481d7110a31dc11e85490b6e18b4333828d060603f40758c29097e39bc7638c870b9220ac15e85f91179075e1ce86528107020c48a800a82770b6478281f70f95020e0058341136e0cd43d485b70b26166409a85490c5a03f40eb918b18ae199c17e826309ba024c3d58083004a10a43e5864916e1020e041800b06de0db42cc83050262045409d8c2910a62144434885b226e218a0ebc13503ae09de26e8ed883af002c1a089b7066a1ea41b785b70b260db42cc85490c5a09dc3d18667060a075c3248f67096a18a20ebc5490b6e075a13bc62d136e1524005833506821eac07e85b70b260094146817704ee1aa20ebc9b3110a35b40eb80888d5334cc4d9430580160d044db83350f52164c2a48d590d5104d66c881350b6e18b42a4800b136e0c146b48c371a1618b43d1916d113e0af43c349178c9e434476a43059b1204d66c889b7060a14ec0058135122b0dbc1b68c768a770b747ef8b510fca324c2f441358b6e18b407e83050b3215240058c371a1635a44db859306820cd43d18c45122a1ea48b6828d012e029c74b8135042243cc70843058a7616642db862d0a9226dc61b830513920b8616e864905c10c1616c897318ae0c1229dc5990b6e18b42a4800b136e30dc48b836b06820cd44e4853b0f52325c16e86490fca01346b682a0939316dc00585930a92245405480891ada371c4d949178b6e18b461b800b0b3227242a4826f2136130c2c98d591b8e245a4e4c5b70c5a30dc19286590ec61c3c6d0439d873a162415e89da873b27544e4839d13a1276e4ee839d13b5374e1b5905e9b8f24541b6836f2212221263ecc7d15510e763b486890ec61c041ce4dc5892222a2345c2cb057a259434588569b7b12446dac897058221526d0c5591c12366651082cd129d248e165892292a30b344a845df830a177a6cac1870529364631685b71de1362e5548da7158536266c284910ab315648634d859b0a0b2c16488529b0b220c16688549b070e2c1e884d501ce1ab41f080a70b1510960f984249b0325746b4c99f008a0d5a6b0c1670155357e1c583d10d5a264c1ea832c873b0e740948344905f123441746a98d521e8a6acc1ab226126564ca849110d9355627186fc9a8312248624d35812644fa087c649021d342e0f8842499a7123c4fc440b881602aa35ec6370d7931ce1f883b698df19246398cd3054131964db85e8821f0bbc08782a094cf0fec1bc4a019c8638fc106498b8126443243fc9f1207d06666f6819890f321e443f8a010912282a42ecc6503be31ba2f5c0bb0996024c68545e98bd617a405547ad8b6a3cd2322c85d0926262a25bc6450b76178c53384b70ccd0b7e16f87ac93fb0fc41d7487b867a002a43cc87b0926121c43c487b93fa122c43d47b18f62282c500848113f134ce005836d06de221268dc2430ae5342e131830880b3016465743f387e63602680c64905363cec33e4cd5864a3d2a669c469050a19f2425c99f00820d5a33fc391109619fa668c53f1d7123ee47d82b2998b0a542d64afb95f6373a33cc02b071e163a25bc4b70cf1330e1b7844296cb18dc31a8b6495f7188c8c94af195e2120c2468afa83230124020819091e323c44884cbd87c21452659c4db0edd32b67c68f309327025404b85f09167264c10542358b7239dc11a85aa83230fe42dc8190858b0b144594cab82f2233233fc5e90cfd32a61ae837896f7382c5bd4ca7814e1ab25b8c1f901112d6e1c48e76905f124448343fd96b60ff441784e116e131a6310862708f9317e16682bf10ad11f623b836708f9270e2dc808893830e2472f49159f121ab2407c54d101d23ee410829691e723cc47d84e9122926ee4e089bb137243f44e14089811216b262bc0c9232d08d611a81f8910b31a462b8c5e8bbf061c2ef418b812a02940c547e7858222122ecc3d30a6d14062e18e8485bf140416f853d0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ce219817502e62ca238dca4921922a922a7cbb70a9d019e033806d07651c664ff8b4316d51a96243907088b713542dc8d831abd0d36764862501cd034e30d82b6806f104431c84e50902209c4e8871b0eee1de43be870f0e321cbc77b845b0a4600dc069834d0d490e0624084e508220e0253ac4a3028d282e6698a0a94e308040e04a1d8ec61d8438f8d5b0a25283e07e8cc693ff2d0c5bd485d93fe283c0ef885d08aa30ca507cc5b08aa30c2503c15f02c24012132c0a504c91d2e6148a070e9604746174a07940e307218dc31b08a127fe50e84551869278e1bc853507ba45224dcc81b11d509960498264930b26144424245941e26e44f1824513fd283e5078ca1163929460548e22831f063c0528a27819209922e1c5c31ac5288e1168da2943b21746904a0f848e29421eac3d50be110ee1bb8cc284a710ec12983788d3b0f8434e49bd850e24cc2e58546848326f41208dae937b26f41228a0e8693152c1a48f4a943712946dc4a17a2fe45c46d142b1835645fc15849fd8f52075245ec8e51b9624ca2b6c4e31179152e2e2854b037615b21a4c6230692181a4f9cc9b080506a66c381a893bf3b8c6d68da693bb324431449279a823bcc8994071924e01c44f749db8a9202224eac4e5137f1484779904282ef066c0bb403f83ba070c01f427784ee19345a2489f9dee36b46a04883848e090451441b7836e227c4df41b7836606dc4ea486fa3023734799829b014a045214bc62704e62ed407c84448303190c3158181052d214e429886e88c31184730486f90de06d4441496f804a09c4680416984de0b640b4909a8a1f2d442878f6692b303e460a467592b229e4165896e857f19d451582bf14f119d6164867493a327cc41349c9966a0b0c56e49b3959e3fec55549978c92265a0d4c1a9116526be13782e71d55214e0db914a8fcf317c3f3885287e30fc41bc454f84de153a471c55711c5269e2da8cc4840b0cc40bc8389040a07b44fe42078b8e081c434499f9fb63c3a4cbc2e71fcd260631381d492e7179c04348c391860b0c44e496987120cc42a9913c905f20bc5a5495188422d024a1c3670b2124de4568728925b1fec164889d913a12442498aa2915b00a4812477f8ed61cbc3b486890ec61c0475386ba8bd307040374383915a3db21abceef09460e0a174c5b903e60d5c03e807b02f2019c3d387b520f60ba42f483850b5d0e1e49785c90b961dfc5ab412b89be2e22042c54d0b72135449b892d07160e1c4ef8085018207c4015812b0bce0fc464a493f81de093249bc4d517d2028a49ac5c709aa0e2c04086190c2e132474c83d102ce177414a83f519290936126895a827b2adc243813c925b01f419d8eec8a27340c2898f5e81470e2c07381050c46028a48dcd99059643546cc4383871616e420d8e6b066e1e342e68167070524564ab8ac315522b34246890196023ce409c8ee291f72cb416389ac917b13944cb4897830a3652434c1eb0852327c037842903d626020bdc2c3058e05ea432c49919a23daa155c329086d07ae037890500de24bc4ae85bb1f9607cc0f5823d12ea0ca47b78b571a6e352415590150b923c5481e48638f0e36d2425c8a5108b0b2c432482b934e0b2c56447d1851a43c23dbc0391d2e0de2391c7231ff904ae009812a821f09cc087479f8c5e443a261c62f196505e62a98b5a82af1064623412b813204aa0a7c2f302f103ee261909a8147055c07d80a280c3053c03046d38c761b4a157c069055d1d7e2dd8bdb1a5e09422f1c6fd11511516246801c8a8707cc0a08fea860b0b0448c423f85960af448d406f885201bc0b8c52d1fbe19442f1859e81bb10143d6406f81ba01bc18280ef85960af44b840dd9c021dac39787611ab61da434487630e6a18cc03784290f3e0374182872305960af44b388370f6e1ecc48d895f162a139c7f181b5047e09242a185450ac20c3c01b878701de1d7c2498171195d07ae0f9899f1ad2212c0098017182a056c31290791d91056e0738b6d072103763cf806f01ba10a43e8879902b620ac391415b83d60b6484d8eaf1b1a056a415c2cb057a246c0da90b90b2a25aa3cfc06f01ba10a41828c3d0e461e7c15e82cb12bd1e7e70087630e6a0b2c15e8ff712363f8c194879e8f0f0b2c5384723857a0b2c4b4406f80de256c1608a7b060b42d406e424d858229ea037c0dd00de0c12093cd0321422dba037c24d1c021da434487630e0216ec0938723216a01ba391ce010ed21a24319894915360b045348fcb03e608f4391406f906e259c1f38345162a43fc2e4823d042201bc752837b1d1a15ce53a82c112a9049e093824d0a1a09647e585bb1c021d846ad89670ae6253c68185c910aa181424983e316dd15ce12c8fcb058229bc27186fd112d049e1268845105638043b486890c663f2c0f9823d0f0e3f2c11e81f31c021da4344863310c615cc0938b150b962b2a431cacd062e2aa2422c2591f9620ae3468fff062e259a126cc3d216a1a343198fff1b7a09323c3ca9b0e47049c2b985cb15311a364a485eb858229a2182c0dd0852254c85a82c114e5037606e828d01ba43c2146c2c90596250a06ec8bd0d1a03744d881b5059238043b187350c6635ac0eb830f0ac214fc165826f21da03b41928935182a051449b40dd8d1a22f421480dd051a38043b187350c66) (q (ReplayFast.packedGroup 6 0x51a1a1c63700b61a941f1837b06850e3626d862f1aee1e0a1c2c04120dd0b66173888c85af123c29442d58c6a1c9c2bc41c7804201ac008806d038e16ec2d842d385a6216458742d3a1c6291c85a917a856b015c08a80e5088d06ce4e681b3143d0ac644788a5036221f2157c4d910d1022e27b808b047619f200fc01f004a1b02153c949057a257a13bc06d052905fe05a817e80cb01941dd83951ae508e628189b28213042440341f582c234ea06fc0fd01f2037c22141eb9e7a24da0d0c5811cf503c648f89cb01e221da0b9c1731141053e0a78caa82c731942f84141a316100a05dc0bb1391041675581f3103e04140a081790c420ad413383db0f7e35c4157412f8b7607cc40f81050282402c1ed89931ae2100a044c5bb1d5607cc312808881f704bc33c40e382ea20c2066c55f0e26204a05dc02716120af456e40ab8b0608e4799409390ba2212041c77b14e5020646c891307ce241a017c01512fd009e84d8f0503ea07dc1378df7216a0b6417980cd0be616d429681e50382009c1bd85a7010602ec049825d0dfe1f540968163015601bc87781a1005e10bc7e680fb1c021d9486c891a805f03f40e0802f010234342198d84805f0e4c5f98d1119fe336c333802f075632da055c0cd01063c140fa909b05b216d401385a7012609bc6fb86ff025a14b405d85a9216a07940e085f303ee05a417980730156020469880e3109a3dac1fe40e381fa239466d40ab97ce348c33384bf20a20c0c68680e31ce60e8c05540e39a520c7c23d83911dae088421988f2812718143cd830881030a9c0498080817737dc6848fb90dfe102a049c227079a0b5c33591848103089c1538bf10cce12fc8288cfd02aa0b4c37386e901020f2c1e08d2b1a5a0e8c23d4081844e09bc2e880810ade07241588fac81073c1401385a70b5242d406681e5038214b42da85f303ee426c16c826f02d20bcc04b80a707721f641eb83d9070a0e346ab80bb00de09dc828813300e60c0c76b8013010635ec0f583fd1a62024c69440ab9a1a34a4693851d22a5024e153822701021d1c37182d30e12052c6874081844e174c2e8866b0ade34ac15885751a3d009e78281f704de03343ba82b1216a07940e085b521360b640b482a7004e185c30e85a501c6199c150861f20a211342558823010212e407e806f00e623946678cdb19b20b5c39284f2804f3c1413780cd216a07940e085b503ea37dc84d82d902d216ac2ed8027025a1bfc055830901961e040578092804f033478281f704de1dd415890b503ca14b40fa8df721360b640b490510542193c01380cd05b2176c78281f521361f54300830883d707044268e7301fa01bc4728073183d024e03787b4804f41442ed85c90eea0704049825d080204cc18480270196225c3c080c306ba07ac1d7806f07fa01cc63041eb83820db416a81eb110a26c20f5c1a321de07ac3da42d58e320b54476887910ba2da216ac885197626ea0f2c599019b01c40b480cd0c5a167a039c3a714b501c616c909b216a21c403880730a9a193413790511aae0a8431486610b063a32038c0731a7a01c478281f504de37dc85a909b05b205a42d085a705aa098c3338871061218b405584cb03ca07044b9806f01050e9e46d8a5321ea28aa16acf051a7a16840398071216a025c0498f050b4e426c16c86670c32414416a840110b6144216ac62d038218bc04980bb05aa2fcc5f88be7177e19ac49942d58c5a18bc7e680fb0f462f1207dca2d0f55020e31681c10c5e239407d40739a7a15343268f0504de42d484d82d902d230ac09780830716169c03984c71e0e18a40e0886911ca03f407dcbbf178a28b446d408381061864066c071216a05a4333876f0b6e0332041d09b025a1934137854d185601c478281f51bee42d416c816909923c1c314866103823a3469785e701fa020c18487f50e5a0ecc43488e5177e2f245e5800111b60e5c521408381fa19843dd878101860ecc43488e5172501c60418663216a01c40408169019b070443487b48107198c85a807101f6426c25f812f097a199416c826f0a923c1c76386ad132644243c8407185b2426c85a88710cc6199478281f504de37dc0b480fb0266355c00980270bde0b5430e864f00e2098c88480c5019a1ab41ae8391098613641d384a906f101c616c909b216a21c4099866304de37dc6ab8013004e17bc0b4859f213642d416c88710266004c1848f7f1afa198c1378df71aae009c2f782d50c9e3a6c05d8169001621ec19c84dd0106170c47289110fee00040388243184521c662a90228b87193478281f704de0ac432490b5213616dc2a4862d0cce30dc2e189b110e2371c00548718b6e152474d8871194e332a46dca1114a629823dac94119690fce05783f318591e9e2a483470c5a028c0f987cf01ce27043da87a711b63b2483d8d570bdd10962e2854903e6002c21280c11ad127460be8db29063123c4ef42e185460b8230fc26f1ab220c2120c24113a10e76313861f0739274659889e7048628f2471c1f31ce121c66e48e9b21d60e42416c7ed104f06f40dd802a8ddf21cc15e88708d2727cc75743ed842e077c7d4432f8d2a1c2c34986ef0de60c3402783ed065e15bc2f98ff88efb238c6f78a87036228f23bcc665041e08441148d788867333c08b8cfa829f20b40a78175164d) (ReplayFast.packedGroup 6 0x2e40588c1687cb091c58a43db874e0b2c42b43d781be112a1e6c9af0f4d03c607880f301ea24621a4c3a7057a21cc161802710e9092e4db824a82ff052c0bf401f8026007a071c0f301c50cf619e8348878f3d0449a43c59b9e269a1e0c07115c1021e2f2808687774654639439f8c4e31ba0abc49902ad0d5e13f8d5886870b0c4d542fb93d2009c2c441339fb604ca097c2a3034d0416082812e85d30ba417bc8a315090ba6013896685b316ec411424b84961092168cce70cba33ca162c4db223105de2e58f14811705dc8ce87890fca1924045860883b30a945954197912628ac07a8a4a82ef17f427b90850fca05dc26881890b16032405e85a71c9a24ba0bbc4f71ecd018603084a5056101860bb802700c101f61c9886880c3018403e8b3e82ef01f40308e0e80fb01f42cc884a82cb0b0c465407d82ca01f48328b7312b901f60b2807d08fe19643b5872f0ec61c7c251849b0cd205dc58b835706f623dc3b982cf032e1dec0ec8d53118e466c43041d990be0b344454197832e22d446282d111d1065e3b08d5b0ec61c7c6a988b70c82231a0bbc1650b6a11fc32c87611ab621a40d7888d04de0b143198eab03e60b3c3398d6a82cb16d403e847f0cb21d846ad80270a5a05943f382590a1a049c45b82c110c1059645f8143858221b2030c06100fb128c1d382bd1172009c8664061894a11fc03e8061028605940cb85b70a9205dc1d3878703ca0a944cb41978cb21d8c39a83a7057a212c77c88bb0586009c4664165828601841d3807d08fe19643b187690d1205941c6884a82cb0af439a8ef90592059445d414388fe19640d7838d109606bc1d381b500c21bbc1d382c90ed21a2401382c3028505964488fcb05d208f458a88d68287221c7e582e9047a2c54460406180fa018423f890f1eda1d8c39a8143121a15048a783a6828711fc030807d121e3db424d88f50f4a17cc2518881074e050c46c80811fb20b2c3bf414386ae0d0c47e407d88fe01f431b86530ed21a242a680610be6128c1d381430592225415e88bf0f9e17242fb84c30101050e0b28d3d05b101f6030849b11ea0e9c1648d3d1116024444640618c6611fc32987611ab6139c3b5872f0ec61c7c33481430946126c030879711a61e4c1ab85b911ee23a41be87732086148c6cb85c90b9e23bc17b80b70d6a3a34462808d06f6009c35f8ec3116a048c6e8406188fe18cc32987611ab619a40a185f322660184334835711ae153433481970c9a230461582bb04de22c2030c47f0c66194c3b08d5b21fa173c2e491330ec61c7c334814303b2018403e88f883b343f42e7806111a901f62d9854d09b63f3c2dc864d128607645a38371169201f46c241438946126c23f83e70c66194c6cb87630ed21dac26f88f709ca1c04344872f0f1a1e5c3c98b15195e0dec17d839f02861aea0cbc02709460bcc1dd81971c1d0eee0138d38832f11fc251849b032e19643b5872f0ec61c047f683e709be23dc3c6837b073e0eec3d288bf05821dfa1ddc6590ed61cbc6578fed09ca1e4c0a1877e877312846dc4061890e016c70684e1082e0f941f480610d790eb60d78868874f36146da8a77216a22621d1c33d09ae2fb4251804701bd0cb68428f6712b90ac643582cb11550ab665e8e270c0907a68468854815f193c8b14079815e01e2096ca2d1426298c0d88ad881f701cc5f240bf90a60ac203cc5bf09aa0e2c57d865f078a0f1c73b85af01f604b431185dd052a0fd4264807907e502be1c585bf09aa199c2df80bf07f602ba05fc3fb017d04f65c98b9b170a2eba05fc6191d3204f415684d50b7e0cb405f80bd167504f626a85bd1bba028a038c837027a2b0c0388aa912ae0e8c571863303d10e8e4d78027147d0e3651a842883d3409c454413d900604f40f48429106e1e0c125c54901ce06ec0de8a09071e00aa0f4c4d51d7604f20c8c4d51cb104f609e8ab700e22aa42418fa10ec61c3c4548f5512ad04f60c88adb214601c45548dc515aa04f456680711552064456d85410ec61cd41258a9b09b20fe438f870f093e3a1c5618c7d08260c942dc83ad06f612bc26f8534832304f4566807115520d6c24f88a9092219643b1870f160e07a209ec13d207a2b540388aa9062e2a6c56d90a30ed61cbc3b1871f0e1e12340c88ae301d607a645481e91b1506460388aa903220c94143901e832301c4554848d0a2e254448a413da07a01c4554848d15aa0c5c32c8a9b027a0c943b5872f00e22aa424685b91a7a1534571814512a22b0a0a2c413143904f60388aa9091a1bb456a4071871a21a40d7813d15aa42e481e8adb00e220da09ec783027a0644561413d828a164c56d90a30ed61cbc3b1871f12ae2b3409e8549071a21a43e083a707462b8a1d3c14512ae2b3427185e28747363c3cf41918b8a208a0a2c14507ee0644407814508fe135c14b4191832223241fb814483232b6c0a28ad51ede0c940c841459b222b540a28ac307462a2c1d38ae30f9a2cf21d3c1451586106c1d3853f0a822b6c3268c2b04de457a1d3ccd5211d0e8e0138836828b135c31783a715c60ee456a8db7028a29ac1d141458ec61cd41378865028a2ada1dcc4d70c5e1e143c143a7a07a0e3426b862f074e3ad456a43a790d206bc32c87630e6a34f477c8ada87473b94514419189320fda0a3c4a30322))) (q (ReplayFast.packedGroup 6 0x38041198a370b26380432a86350466196451b84f5001e0d6c082847f004e265407e8933066e048c0e0812d177e007c66041059c02195431a82330cb228dc27a81051ace216c828909b028504161198e010cb2195431a8a3709ea01bc08291990285041670086590caa18d451b859300de06140828143866e050c2489168868306fc52e433795ee12441ed409d813a1a5a19ac09d16c1001604e80048647027463542df813a3e5a16dc09d1e51003604e800c85570274350408d813a0232149c09d0d3108c604e86ea8267027434d410d8646300206fc3e10cee0432068c9a91891033619481b5019a183c308855f20b20aaa048cb33193a2c4a007c335001e024429680d08123034406f8ac310720b240488a5681bf2b0c15e8b0281a30344835906681a32dcc5918ac2801f0cd406880df2076003a06fc133001e037c212414781ea195a099c5f305b6444c04841058266426a06fc2bd001d024616d80910209034619a80d10592003a068c33501a228ec00740d1866a003c01382bd059228ca007c00f06822b1411883a70ff20b7c14984d90caa03443b18aaf0e1e253c7aa8aa1066e29d4251814701bd0b7e1748f6709be1bf44a74231958a2a541d3823105d2124c32c87690ed61a243978649003908c65628231074e01bc0d787f906be135c2518aaf05be122c560838307462afa118c231074d0d663b5872f0ed21a242a2423195422a5456289cf09222b1432c876b0e5e1da434487f90c923f7c00e85c905d208c468d853b1441003e0078359070a2a0a1acc2f3219e26bc836400f8586003c2538358870b36e4250834c801f003c25083599b7225e2007c00f069b0b7415185970269003e15e800f15d104d631f867d12de285c09a434195060b1c4a74335958e2c9415e802716090cce2d383ae864709e45e142b98b3e15ac1bc41e183c23af42cf428f87a6358211bcc53023630fa0e7c18b0eb104de17f818c813b04dc04e8236826f0b0c11b401f826e007c0e7401983e60f3400c4237846e009c3f44271a1f612e484242378f7a0b2c3f7422581ea0b4a102c16d0f9107e62fa82fa83e303c41a441eb9e82026a0eacea303aa354a0ecc2c315250756090837b069906fe0df81fb038f009c0eb41bf83f624ba0d3cbcb178217d45e8409d858e1eba04dc06b00da026c04e8bd282df04bc0e241638b8209644f987f282af386c108412f805216ec2aa81f1025d03e62e082590d25027e86d81c4811f19940e28ca28017027c005827301f2023a04fce6b001609bc04f849d017b36e44ae409f801609bc0478047013d023e047836116a5023e04780bd00962d4a097c5ad145e16c205ec08f083208dc005826f10d219d43278419093a24c40d3409f90d219d2047c00b04e209cc2dd808f1946027c015408f801609c4312862f011e27f404fc33316a5023e4db81c68017023c7b585490aaa126c768902b011e126c76884190b76193c3178ca300160cfc04f408f811e02f206dc2e9074e26240ba8946811f04bc047864f1ed6152440785bb083218bc0f58ca3013e01043cc859e811f3dac2a48555101e16ec3278111011e02f406d864f05ba055a05ecf6b0aa6193c05e895c81b70a846828c44817b16ec20c862f1bee3b240f980db070a1ca4107400b86da193c088800a811f04443278af900170d843e240038016000c3f882b90fd60b0c1fa400b8006027404d8099011e3f7c2c9859902c5000e19a800b00060b9c16e8335017a152c3f640bd866a000c0b7862d0a9206fc2db859305da3ccc62880bd05de0b9c16e859b0c920a9438381d90cee115c333883f09ba0814413416f8c5a15240df82ef05da0b9c1478e6108c20754235803d07e205ba0ecc2dd0c9231a40ec41bf8c9210842828e6108f905be00b81bd03f2325a05ec00305ba166c324862d0f8210640238d870b26363c07c811103b1000e2a48335000600540de803d008e2d4c05e8fdf1ece137c316816f08be41cc13781d682df166c0d7862d0b2645c41cf907304de0afc1378269125a19643b1876b0db61cbc0df83a705d2148c0b78c7705021d2a0dfc2bd04fa1b6407a83da817b06f400a862d0b36164c15286a90c92458c48b91710d01000e2cd83410052372400185931885000e2cd8341066a0d641918423044a00a432480bd0cfa0cd41ac83231b92108c11285990b3619240df85c50cf644642d38a0106f20e940018f48837f118c72540bd9fbe169c0df8b511ece18b412885c5041a0c2405e852a868318b48b686490f5200ac314819b22c60a842348f66866b15ac2cd8339066a10a44c1433586820cd43d4848901d60cd419c86490c5a164c2b1856708ea18a2244c2e70c5a158c8b6833505ba166c416833908522a3223ac67f0ffa0e7a219cbc30ccd0fa6226899909ca0fa2217c44b00760f5a212c2cb12c90c6e315863f0635105e2cb8e7a819b06d4194827d0dba1b7c39c80cc87e70af457f41b387e606cc55943f3836a0fca209ce431bb208421eac3d50b55073e0e784748817084401e874487fb0b2c490427b874e0b2c433403789ca120482185cb137e1ddc1f38735006e09ec77c43f789121b4a1fac2b910150fce0d88a4c801f192487d82e721f242140b3800f0cf50fa627089a4876308bc51140938762024c4dc4141836a1f0a00cc5490032276c4c981408163) (q (ReplayFast.packedGroup 6 0x1154229855d00da2e541fc84070a6205ac1848b990bda366c400809080bf2ea41b58ba7061a014c5d2856f0c2a18642c1867b17660f2c1a886f3000a2ec4239866b089e280a002c01117420f4c059800500be2e645c8816103b61e02059c3d300fa198c3178661029605540a88b99172a2e5c0658d6f0a620384262840d027a45141da409d974e2ea45cd86cb1739023e316862b0b3d01f61b2807c810f009c431407d8c5a2ea41b88fdb175e01f45ca8087172609e4226844f1e762ec2043c62d0c5e267a03ec62d0c5e115413c899f172500463ee801080bb301c1418c00806b18b4315862f04721ec42ae81b50aa22da2008c0110cc618b430a861b0c5618bc3308035019203f403e805d06060c042198299053623941158e25022a0094047808703b901f606481f5031100d6089862f01fa004411e862d0c2a186c31580b7054a0bcc17e82a11042072c47280eb003e24cc3b48689013a2e645d28b9d172e052c1118051027203545cf81a100fa2e6c7e6803503f6096c101828717223c5405985fa813b198c330809c83970044331862b0c5e2e4c1bb837505d62f32089c62f01fa18ac05b828902260ac44728bbd17262eec1bb811b1799044e0e5862f01fa08f43318661003e1da436781e3069203c404e8b92816f18bc07e86630c5619842198ba311ca02760628e3f1c8600241ba83b710d1017605380a50c2a186c181830103fa0a6a008c09d06b6017405b8615040e044c04e86170c32412482d822f0d3a089c0628d7b002235d2113c44d0c5e2ebc13c81e181fa2e4a02ec1e10c3602dc30a805d05320c0c103809d0ade1134232846306ee2ec45ce8b9917522e941e4805104460dc41aa8bad0df20c8a02ec20703c2113417e8ba3018a01741bb810c840f02dc0f0809d0c2a186c14e82fd1b8502de0f0809d0c3618642c18585045a192c103837717460bf404e86190c960ddc2b78b9517322ecc5d48ba50292089c1b68371174e2eb405b8334845b0a440f08289060e032404e858517fa160c6028bf9022608ac179856f089a16545be82630dea1b8c384875f1805081e18183011da903ee316862b038203ea100c05d021907860f081f597ae09920f0c6150c3618ac0f0822d0456458a0f0c1e104b6461c12f8d751d0107866bc8e80813b18b4315809d0b3d073e3318e0709fd06863168a70813b027406281a104b61134331862d0c2a18ac31786190c060dbc30081c106ee0da423c805d021a1b2415291550bd202ec03988e5199906f60398bbe813b3a0430b825d013a373c285409d8c5618b412d81c1013a01cc5cd409d84b618b40e08b9b04b618b4317812d037a02741548b5e813b096c31680bf03421244316825b0bd20e4c12a85f3013906f612d862d017e17a41c98255034217cc317871b092202765ce8ba300a23cbc17e86030c022e645d28bad176602dc35a8223013906860d586170cc20ea204dc0f3113d006604d80188323000c4ae4171800624ba087cd9f1ada3eba075c003007f00fc497406b80d601b473b409984ea2892030c1bd05862b9201fc9af12b9007672182088007071c0b88003136e14ea001c1c705ba150c0018171038e4464075801d0016137200ec1c702e234f40018429003e1dac39787690d123d9c26f82dd0c92166407586510a1e1f844c58d35061237641008e5f08f60ae423f84a900c2259c41b8dc1003a0a9a001cf6705ba19240b881c70c5a03ac16280030b26143c3f08c9901320c2401f8a350402043c0bc88268007000c0b8408f9fb601ba010c0210022023c7a682071e8903ae296865103c23f7c16e81c71ece1424283850501d6022c3288869115a3cf4128830903ea073c16c8705095206841bc40eb868206440d7808b0c5a3af41a380eb06b2166400f864904e23d9c3b1876b09be12d42b286db0e5e18a44b3886304d2148437e827d106e0f9c4a4435986820d642cc828686bf19243434359868203ac75e808b06b222246c28559059a0b2410f8949226e03c21acc34101d63af4316808b096e092c2a388632002259c7b680f506be19241ac435f874e25240798a9081d7022c32880eb03450d1e0c8862d0ad2199a0c8c62d032210a21a0c3410a0210a21a0d0dd09a644642b58a4518290cde1f489990ada2682199c2cb15790b562ff833285770b2c4b8419983323dea119c23316360b0c55a4233956a0af40138afe82ff09bc0bbc2cf1d5504162e586690a82041416a905502ee42e46ae876907da1cfc34486c71f0a43fc1de80b905b502360a5821902fe1afc04641bd8c6229a20c2c92f03ca075a094c4e9220204a46a8401f837a195431b801f020a18d455a8d3d030906f6082801f0caa18dc16482331a7a0b0c15e81bc84670b24082801f0caa18d431b8a4f135e0fca0deca39135e2b9a0c2ca81223e0aec4d78a6c820b1964700801f0d62380400f865916c6007c70086550c6e2aec1648c3d14a9007e32a86351c02007c005810506be299400f81050eda0d7c00584191c02216c088862f0a9e22ba082c01f001638040828341020a007c00586591c02124c0df8894820b041400f800b000639ac2f44105803e002c497401f8cb2007c461810509fa0cb20a1c1bd068e10a2082ce01003e1964082849120c904167008aad1c02418c00fc01f0cb2194444e82cb0c89007e32c86550c6a) (ReplayFast.packedGroup 6 0x1f6027806500d200d4316862b0c5e13e403e808f0a5e061c1bc80919c92448a047c065000a004433186150c360c2418e829880fb00d403484f9000a004433082770c0901a60368035000a004433086050c2a019430d8045080232f40b587550541011600280110f59003e01a8005002219840b38045098a01f401a804500d200140078409080a0a3c6468fb8801f01140078315006a013c002801106f2127c3d68fb8801f00d402284c507b2001400886630c5a1984047800f0422055c4568fdb07221e848ab408f806a01142628167000a0044330807d83a60374156400f806a011402786150c32003c2b88478801f00d402284c506f6137c315862f08fe127c7dc866901d6003c03e8a4b032e36c203ec62f093e01141bd803509be048426280051f7219a400784b30e421cc431580eb0562165405d847f0c5a430c6d880f5216e2b5a022c07d006a059c034804f000a17cc331862d0c2e18bc3308ba917560f0c18885ab052a02b42048bad06fe0e4c1cb839517222e9c0228e170e860db41a5853d20c204f203ec6170cc216c202fc03509be0044330805e80cb001430b866100ca1654756406580ca17fc0024065806a137c00280110cc218142ca80ab0b9206ac02fc20b173618b4315805e809f00d426f8005002218b431586610b2a0d9430285c9009e02ac0d58b9b0416017e03980eb00bd013e1b38baf06ca2eb400886630c3618ac317808f173214f428f804f061220040578b10809f0d9c5d78365175a023c5cc851f0cc614f40088ba1173a085c028804f000a19843028361174e00d433b816d00fa3f545ca8d9d023605240328bab1efa169c5cb80d301ae0bc41798106811f023c74082ff174501f600280110cc20d94302859500fa00d2047c03502c20014008866106ca18142ca86150c360a8403ec46d053e084a03cc6770476081202fcbcf025900d601a80050c2a186403c807d175e11dc02f407d806a0014315862f0d6601e401a83631f8501e601a807906e22eba03cc01117420014315862f0cc2017c2268279172603648a28f0f172208445cd81ff080a1fea02fc62b0c5e10140d14035974601e402f8b95006a2ebc2328ba900a62eb45d883bf009e11340478ba7100e1bcc142828900fa2e92047c03506da2eba03ec01102b20b6c099821917e901e6002801100be00d42f9862b0c5e2e845d68bb1172a2ebc02783bf06ce2ea402984a910422e8c28b8b97050a0fbc0a98ba50e060864118405f8206185430c847d006a001400886610c0a18b402f81af038201e403e862b14fe2ae203ec5c90c5a186c075807d15662dac15e8dcb02ee2bf203ed0b90bae08ca03cc011000a1984302862d00be22b403a807d176101d61ef8e2080bf00d400280110cc218142e4862d0c56017c03a80550b0606ac789820b00f201cc075812d06fa01f622c8ba880f32fc422c8bea80eb0044315862f0b2a01d403e89f9017615040dc89ef0f5a18ac2ca80bb002218b433086050cc6285403c8c1117e20db40398e550b4e082a03cc63d0c5e18ac4fc841113ae004433086050b921164274875d140a09ac03c89e080fb004433086050b92165403a862f01d61d2432987690e7e01f44fb89fb0a820df422c857680fb004431785950cc21814331886900ce01f429c80fd069203c444b8e8280fb004407587490ca61d8c38786610c0a1724331862b037e26ec6c9820b064a169c72a40758c5a18ac3178a1113ea274c5b286530ec620241a4405f800a165402f83fd1399017e008866100aa06ac1058b9b0c5a06ca027c01101722e8201ac47f0c5e2ec401a81e104f210c42278ba706c22ea201acbaf175a18bc5d88a310a320b4a016c48304f100160088ba1005a1984008862d00be07045bc8193041a01d417d808f0ade00d40028bad173a17d40e88bb30d9a160437c804e80eb00b40478035000a0044316866100aa0704106807d175a2e745cf8217017218b40e081fb0ade3a041798f7b0d9a1b1c37c86d7049e17d45d98581009d00b60088ba1000a024470b80b1033a3a3c025802d0c5a07040fd808f0c562eb45c88ba700ea0e6c34a832f0e162ea43a68581176502460088ba100bf00d402a82fb011e15bc00280110cc22e6c5d68b9d0bea2f7c5d986cd00be160437c8211009f2ea441e804f1e21015603e80551735017e047805f006a004417d8ba10ade17d45cd80b90c5a18ac03980eb025a35745e783bf02b20b7c5ce405f800a2eb201ac62d0c56167c03e80050c5a18ac2c2803503822eb45cd8583176617d41e082fb036e06c452f403583f601f42b780050022185c3158661175a160c5d985f50782024401a805f042102465d685f504362ea405c8ba7009e1bdc34282c3049d01f60088ba080bf0c542d5403580961b42002c3710c5618b4002856f0b3d00161b28ba906d62e9c03e8b9b175e00445d080050c5a185c30a862b006a2e74804823b00be077c607405f86a620f43ca855d17562ec4203816d0fa500d60028283174500161b8807d17360d94047856f0022185430c8baf17422e945d4836b00a62e9c186805f03be2e742c1867b17660f2c1a886f3000a2ec423981590cd600d428b84f080bf0dac5d3808f06ca2ea40088ba1175e15bc03e83e30c5a185c30a862f05f6017c2c88b9d013a2f7c36686f90f2a20f41a98bb11756)))) (q (q (ReplayFast.packedGroup 6 0x21400f87630026009c02f895f059629a202fc02701be16ec39a831710a2259c0d782af00bd0386042801f0ec61cd400980e101e30eb442840e180260af416089488047008c1f540d381d602140098b0d034a2342042d001004e25d2027c01310d1003e2e381f3001e2de2009c4c301be00ac009804f057a0b0c61d802700d1013e009801f0ec60c3c0da89230026007c3b1830f036a2ac400f87630e1e037c2e38b01009d01a603483da80430fe426c838915a1004e042801301be03ac17b901501a60b3c3bd895c802700d404280df0aae0084009895c810b037c01582e90006171c0f58027003e0384038824d020a15cc2a6808500220514261900081c3037c01582e9003e1d846ad85c704b20f1c261801101c2227409340e185d2000c00f87630e1e2ab44998b008173256c53d88411575004e038801f0ed21a243b1873501be07cc13790df20fa0adc05189af02f2238c6ab80130172270c29f855b035e395c11e85f9070e4052069c01f0ec2356c6ae8dbf205a172406940df838e24ba027c04f00210376264801081af049400840d5933e21a2069c12b0021033e412895a8193437c3ed40c1894e0302061cdb9125d03066dc892f094e0302006c00d0de103064d780bc800b00140d440bf800a278a05dc00513b902e600285ee816f001477240b3800a30da058c005183102be0028320809b001402640ad800a0852055c0051dd502760028682813300144274091800a0a2a047c00504ad0236002875a811700145c7407d800a3b1203cc005229101ce0028d8680db00143144069914e258407a894480cf015c08a841f0891019600286231301017e002866680bb0ccc19b405589aa0042027c0051b49012e0b48862808b12043694035800a39ca019cf3b02b900ae0028d64802300cc015801080670af482e402b8056253c013903a80570b2c1638027150500464b282cb14dd003e2aa802503ee09d404c80c120f1002600285c70cce136441540058012004433080050c5e03f400786051c8600cc015847f0c5a185c30a862b0c320da42cf84790b2223c45ac81a717aa084413c80bf091601ca019c0050c2e00241b486150c5618b4008866106ea18142cf859116b200d43318e43076e084449785e9051203ea015c00900221984015889b000900ae0158009000a18b430b86150c560ddc1b4859f0b220a24600402b801200140088661113600240228c1300222fdc10d8bd9000a18b430b86150c560da41b783751816302460680b90b3e15bc2c8833502aa0172011c70b05550026002862d0cc2002401e81c11d1e0674500400980460024315862f11c9008e31780fd0cc200440198211001218b431581bc8013008c002802b01860044331862d0c5619842098e4300120a9458f85e8805718bc07585c90056137c0258bcf1265012e01584df0c5e03ac2e480050cc601147508bcd179e0dd429e882e808b0ddc00240339c860012015c00506ea00141bb802a805b0b4c7d182e880573a84015862f01d61724008802d006601145fb8be11822303405c83bf17c60b4c174821f01ee1f1c4d6808d1b95011631784310a360b4a019cea1179a001430a862b0c5e18640d1836908e500b631780330a360b4c01a802d178d00d61b78004806700141b78c0880570014331853906e614da011c023000a1854315862f0c320da41bb8c010346113423c87570219008e0078bff0b920014331862b06d20ddc1b78bfd0a7a300429a8bfb09be008c15880331c862ee2011c0050186300430a862f0c3203ac5e786b111ce08042bf400f86ea001600886630c5618bc3308005006a013c034844d005605b40078405093e13ec30283790476008c3eb80fd054a0432007c02b00d2013c00280110c2a198430c800f0c0a0dc423c82851745003e01a802b02da003c00286630b920f8403c86770bfe393c2d380d322ea2e8c015801105fe0a14067831500d21134007804f0c5a18bc5d48b95175a2e9c5cb805f173204247ed8f0f0f3900ae0158069000a3a242ff804480570014034804f002218b431786610056101424f81cf0c0a0de40118055038222b4382804b0baa01ec14a405580ca01541a4862f01fa03c45c9402b800a01a4007804f0c2e185403280350022198c316861b0c561984150916302d6118c088806d14ce0fec033833b0662181401583e11c9e0c542d385d5035901b6008830900d200d4231816b000a003c02786630c5a185c3178dcf0fb2393c288838f00da01f4382837908121d640f683c480fb00443308211041607b43c0406d80ca18b4315862f038217a403980550562282c5f74069800a185403682f90c3601b40028069080a00d40328615191e463a036c035000a01a420483d30c2e05b43c583c480d3003c01a80050022198c33086190c0a01a4267806d0cee05b465e406d80da00441848e8080db198c30c800f00d2133c01a80050022198430283e100ca013c316862b0c5e05846bf8e510a5e178433b83790f02008c1d985df012101a6315862f00d201b404581a309522eba036c06d000a004433086050b92003c01a86630c5a18ac31785a701a601f4167816d01be0bc444b82eb011e082c36a8b930c5618bc45e408f8022001433086050b9218b40e0805e80fb003c0348619011e173403e408f806a0014008866100ca185430d8c8f0275) (q (ReplayFast.packedGroup 6 0x9cc05d4019803e009c00c4021804214b449740218b3a008400c40358b821bea010c035004202ac7a082590b32170472687710806010c1d58fdb0b1d0086010803504b2393403b85c102c603e43b880ab1e8216645bc88ad02de3f6c2aa80ad0976163a01ac1f3003d008612c85c1081218142cc826700f60b5419d86c48007000c15f401f800619d200dc003148100660018982802b000c24a40138006125a004c41b0021000e0098599004216ec0048013136e000c19e80eb0032006c49f8ff70c6602cc3454003806a004c00d80210b76002400a800b003e1d8c38f804f04960064008800305860b2c4bd81d512ed013e41b81910036259c077801b003e0af43b08d5b05960024627913312c5005601a8869035e004c00d80210b76002400a80eb0032013c00f87690d120af44b382bb0596123431987b312be25b40a383e50efd013e01085bb0012004c0758019200100d60098549136e006c01085bb001216642618339079a03ac03f8011006a007c15e8967057605142718af320aa2bd201acfc10027004c011c97d004e1c8a00dc0210026007c3b1876b0e1e1cbc075802312a6013c038801b10d200d4559800b0c9e2a9406a805b084202c403982e9038a12340218aa5152e254c1d3898d0a4e10e41cd800080b70084011801312a600d4559800b154a002456986350022409c1d340358026008c010804f00e2254c0758ad9006a004400f876b0e5e02c400982e909ca43f440284871d9e172416785251205006e0098ad90ffe006c55980350022028c1e388dc806b007c3b1871f002613a47ce8dab059e048c041401b80262b643ff800b126a2a9401a801b0021013e00980eb00462b640048ad300421adc167877b0e45008e01080090ca226dc2a48143004616640f283c1071a06ec0278c5100ca209c4b4805b0d1a007c3b08d5b0ed21a242b990430b96137c1a2857d093e0ba202dc02303ca03ac49f404f80460794075893f009e008c01085bb01d616640f2805b01660ba400486510782007c3b5872f0ec2356c41984e52266121c7f68a9880b7007c3b08d5b0ec61c7c008893f025220ca027c6510042008c2cc83c103ca1524075801f0ec61c7c2dd80090986116c0158011157a0ba405c814520aa2a9a011c59901d600842dd80090032257200dc01b05d1008600989a30b321e0c0b8802300421f442f98009002642fc4d18fc120aa1524174845b00b9008e01087d10be60024009893b05920b2c7e08549127a24e422d805d20a900860c2804e80130024137805a8013164c02f804f0b2a130c07585b900be00242a6864d00da007c3b08d5b0ed21a242c980150026022c010806b0b9201bc011884680d715347858b21038610ac07280e900fa043a011c4df01160fe426c85170b2603ac009854d00d6017c004864d00da007c3b48689002a01bc6ae82cf00462d9c274801107163674266833b084e20841ce40239aba05641c9801f0ed21a2400991290fc629342fc85f709d6092410c80228117164c075801300be002400f87611ab61da4344854d002a022c1e885c900de211c10e912918422962045c4c301d6017c004854d0c9a01b4207801f0ec61c7c2c980130022070c38c84af09620dec090823500fb426c497406f94c644ec5c6405f80be022c2a6864d00b601b45b680e7013a0c7a02fc5bb00121534326806d081e007c2c9801300be01bc0758551013e01f404e80d312cd027607381f30139034e00485930026034c272883481a703ac2c98013108501f602f8593003e1534326806d081e00242dd806f01d6004c2a8809f00fa131c0098ec90e4501f63b5872f0ec2356c009807c813f1dac39787611ab61d8c38f801300221c64257837b00fb1dd474685c9108e2e1c59c8fed171901be2a6864d00da004c615841d02b61c8a02fc0090b26004c5ed854d0c9a01b4207801f00be028c391405f802603ac3e585bb00221c64822809e8013017c037854d00fa1934036840f0011027e07587611ab61d8c38f80130f96144c4b340098a9a16e400880eb003e1d846ad87630e3e164c00987cb0a260022045c54d0c9a359c036406f8b26004c4d1405f8a9a01f4045805f02b6016e2c9805a80bf164c027405d89c6004202dc0130e45013e00985e91b51006e2468db70ed61cbc3b1871f0e1e240200ac015009e016c4d880130036274a02dc3051389013e0098925047e26c400a801b8b32000c2e28593003100565aa891d138d004e06f801300be0054311841d0836016c001801f0ec6004c38f805f002a106c0088419083a188c20780df0b76056c61e8967143a03bc05c4015809e006c00f87630e6a017c00980df0aae06bc456855b0ac214fc1928015038a437402dc15b12b9006e06f801300be01bc069801f0ec61cd40d78561064a000c7a58027002a156c306871f0016155c04f896709a6004402e88330036016a00ac015004a2564097409f813e01ba069c0d30026038415e82cb004e257a070c01301a6252401385ea81a703d4009805f01be002c06981d91615034e06f85bb00be213406f85bb00be26bc137877b1d920b3c4118121002219c475188fa80bf004c00f87630e6a0214078805f01a6038407ac01300c1038606f85bb003e1d846ad87630e6a004c3bd81f3059e19cc3ef886881a703ac02f801301a60b1c4c3405f81c2) (ReplayFast.packedGroup 6 0x337a018c01900960004670859d0b2e166c17d803100d220540228cf70b962832018c04b00321674670801d876235e46134001984e006411e80b119ae165c00e8cdd07da390c0188000803b06ac00e40458096024c022834319ad02c602580190b3616741308ce10382335c4da80ad809609040da88830ef902ae02582c31239024e00c84a5000a112c1b78c26809f012c0274045810a00641d3804501fa024c24780ad07ee351c25080aa815b0064049808b015a197405840ab80960e9c28b894d031a02aa059c04b195902c600c804b074e123c28b859d016205f40c68d1c816300640258647151627542cb8a88815b00640258093074e123c07e809f19e603cc2ce894700960e9c247851702fa34740c782f51a7d027e2508018808b022c142804b00320b3c07e80930a2e022c0428045074e04dc05589471312027c250894c815705d40798cc88143012c0c6409f99f2347408c811b1991027662687671991024e174809315de0064025808501fa02742f985970b36024c3348247013e26345698ce10b96205467b409f848e17ec3a88735058e25541d086a7125600ac4a4409d809600642ce903c812700640258975128e24bc0158905013640f42cb859b16ae20642e580a081170064025808b012634942cd83a7069206d40b24093802e024c79b8018812700642cd80190c863f6c045809d10dd022e63a808b1a260ddc6a2811b023a341c67380d90e9e000c07f408b8032022c025801916ee0c64414815f0b2e0602045c4a7010f3ec400c4069809627aa01fc04b007d017e025880d02c2017a02ac04b1209013e2bd8a268073012c1438038809700641518019009605a4034404b8032027c00b808b00aa36e423f804b0822021c6128435057a1c3438a8d5b0d5e013c08f81690b3a259c0ba897112d644cc4b6404f8032013c07e809319ca36e40438c25013e1134045810308b233a40c180a386ee031a049c01906ce36e2025c01900960064612859d0126013c169809f089a03f400b808b09ca33a40c18cc706160c1c0ba823d059e263c2c68990813f015416580190772027c2ce899c813f00641dc808b1342005c119809f00aa166c0a0899a813f006402a83b907f9024e0458055009e40da034c04f00aa0af4034408b80aa0b2c00c835f00aa0af43dc82e080fb172c03e40658c7218ec11940558032015402780651522024c1d38c2505d2022c54e83810b2e167454c85cb1535019600c8065069a006405680a30156166c2cb809f15bd02b600c80930146309417480ab07ce36e423f84e513aa3fb4395870f22a2166c2cb8ad28147006461282e901560f9c049804f1b7211fc0518aac8157013c02380ab01362aa2055c0ab01362b52055c019012610441d38c2505d236e423f90810e1a1c3c38b872b01362b8c31d84e50546117429181170e21028e4ea8597154d027e00c8c2505d20f9c0498db908fe27543728ad88137167400c40938032167400c804f00ca2a7c02a8a9301260ca42cd8ab28127006461282e900ca01545498ab707ce36e400c847f06da0dc46a14055803201542cd8019074e30941748065009e2acc552895301360d3456c40558032167400c8065009e309417483a700aa2adc554895701360d34571405580320e9c02780fd184a0ba40328db908fe024c04f80a3015605d40798cc7059a062c6c6836706da0dc46728ce319ce02b450f86910a66000402a878101c6281c55d40ad81e605d47aa87151df61abc22c811e815700642cb8c2505d201944a68955194a0d344ad40a39232006461282e9074e01944e6809b069a276204fc2a30031024e027894b0032013c0328a9f074e30941748597154e022c4938aac81170e1400c40658772006202dc22505d1013e50d8018807306340b98a0e806b2d3c5b38b3115aa27445c64007800e2bb4483400789d2138c47540058032001426d80390b3a166c3328db901161de420580071401001600c8035087e00140614035803236e426b818d0006024c7c78597009e00d41ae404f8032024c22386231f1e135c2ce8597009e136c00183791a6a019402d832d09b6135c4f8866507a9024e00c8db9087a0014497401b80360d22045c0c3003100d605382b50e961a3a00dc0191b72063404940058032166c00240178b2e0062002c0191b72136c00b801b0cca190c00281c51b01006e00c84430cca04043558447002e36e400d84ef008e00d443f81571d2a084201ac04709de180c01a40478b360062020c60310fd006e00c8443009e005c020859b038a006c045404180321aac22380030b2e011c2378039012e0102023c0190b3a110c2cb86650d56005c4598447000636e440882291af22944020c37904420d7200bc019000636e400b8bb50cca165c19f84470076011c0208811041e16741148e1f14a232a204ec26f10c5022e05e801880c71bcc0314071801201c2041c01b001201ca03fc0a51b7501f631d8eff1e8d01ee09f80c703d101de2e380550775006e0128275033e067483d8848801731fc2568c828007002c001849d0185000e00580030016006a013c5370bb2017a00dc027003501c602780dc80df0024027844480d708dc6444065879e2f7202dc3d31f75004602a805b0021017e255851480231334008405d899e004202dc38b0021013e26980108087106c20c8252803f))) (q (ReplayFast.packedGroup 6 0x740028019019603cc221862701ee043c15940218042172c04d87828043026c2e5802114ee02f2010c5c9004a172c80385cb05861724010802596ba16ec00e877b166e1f3c17181f3005200940ca8b79140203ec3a540298b7607cc0644021857a011200cc0a1000a008400c800300de017c6e9401186ae0042012c28500210086220804900420014837805d0022034c0238099013600142618471052e01b42d4804f0412037a010c36b007e000c050805f07fd007e4c280d103f201aa00ec0730021005616180f08027004403983788023021c008809f002e04441738863003e004400b8087013e044417682ef06ee031c00c8015022a004c00e4015802a007c0088017010e027c08882ed05de00646c68780803f004400b8087013e04441738021003e20dc0128011002e021c04f811105ce011c06380190e464004030810512cd00960088017010e027c08882e710c5007e0088017010e027c08882e705de0064063837106da0ddc06783af01ca00947dd80e30b46007c0268131014203f403d40258022005c043809f02220db417682e705de01dc0eb4011810e0354008401f804a033c046917f003d004600b8087013e033c04380350aae031c00880a1005222b479e8fdb10de3c3c313826f011e00ea014c087006a00440508377002a0e9c1a481b518b1005604380c70145004e012809b03ba040400a40119042026c04380c7006a03f4050803900520044663837101d2036c00e808b0d86147406e4011810e031c04d803901fa00a4050847f126626f40168065006e345423380590026004402a4037805a021406d803701cd00a60508547005100ee6258862806b011c07a8043010e031c04d803b09be02cc00987cb009600d489985cb0eee345438780f900ae237c01b8ef680af3e64042404380861f2c272882a80970b4c47f805b00fa2e0a021c08706ee31e201ac035121500ee043823315a62e040498b8b121227440638b4c8053044c663401d81fa02840f880eb198d005663180471fb5004e03f8ee8801702ac57780b48003004c0008003018e130c002800b1c0a1d9c7018e43069214f404b801d00520024220841d1f762f7400a803b0236346468b845509da27b201dc0ef1a9632e46a78d4d08b20e644f64029818e001421d800a803b000400580c7000a381429e801300061d3c0758cf8802b0da4005c4c3000200540058c38802b004c0638c81002a313408d8348802b02840638c810006006400b83ff00d2137c04d82fb196208cc22a804280270004014801d085a000c06384c3000a00ec6338c81001630e400985170032005c1ff853d01360054021cc7b007b0f74021401588aa0054119871d0aea1a8c6428f811882264c07940138986002c61c803d00263132005c00301160364140805710423cec06980a71882035c00580af17b9004e0638c81000610b408d8013002e072402183dd07be320c03880e3000d010e002800306ba0c4c20e84428027320408d8c7b08aa004c38e86a3021500f663380c7000a000c023808b1b1a034c04d8103052e31c400b81df00f2317402180988077000400e803b018e00141b783d6805300040148767012a005c01781dc80530004023808b1a0a00f402580d30136005c045827f035631c40638c810986000c1448c3900520254054807918f6115408687b7041100a60458283051209fc0d580c7000a000c00081dd012200a489380090882010c05f845102120d740e48c83012e029c6c6800b000e027480e883a809700f40638c81008e022c6828c5d04560a2404d8c3901f6313408d83a7036a211201ec03d002e08ac89a81dc806b012c01a40418096010203dc04b00f5006606080188193012c0644033809600ca08bc04b02f5018602580608227012c0a74111826a0062087c04b1cfd043602582448213105c00c41078636006206dc04b01b5041616b80188207012c0c741018096161a07fc04b14a103ee0258a2681f3012c47040f78096257207ac04b163103ce025900e81e3012c81740ef9a860062075c04b13c903a6025881681cf012c40d40e5a2420062071d0a7003103860258b5681bb012c4bd40d5894e0062069c65b0031033e3218018818f129400c40c580962c32061c04b14f902f602588ce8177012c46840b980962a2205bc04b151502d602589c68163012c54340ad80962a3a049c04b165d01ce32e801880c7012c50c405180962cb2022c04b15d500f600c80471a0a3174638859d0b2e02b468281ab0ee100c61ae80a903b9007607e8001984e006400e80010b361a7a00ec019006233c400e8ce1000202c42cd808b05a2196c039819b033a337466f8051184e0da41b78e41008a33bc6768cc919ea1e5405a814d0792018a018cc27003200042cd803d038a0da467783c3012637ac00e8ce100022d6466e82170061024e00e8ce100022d6466e82170116390466480b506d233bc02982930292052c65f828519d5011626085bb016e0eac2054031832602c40fd819d03ce337a00ec0011c7e309a000c04b0032167466b800119c200c400e801900963384022859b012606d454782c7019d024e02580190b3a165c40a8cf7008a02c42cd8b8b0b7624a466e8575184e0da467740458032012c2ce8a5104ca02c40fd85970cd2205467b85bb125233746138369018a33bc3c785750332) (q (ReplayFast.packedGroup 4 0x14242848f036a0c3c06685410e761cf438986e104fa0b0c308860b04da10dc193832b000e0a34028802b018900160da8005210d001e3bb8741004219b42bb85790792014c0e6800d069d001639d873d0e261b846364003822e005c00280b50172000c031804701620e8401f80ac800700fc023809b000202c405680b5010a02dc0018329002e030c05c863900421cdc33782cf01ee0224007822f103d000e05880b7000602b400b80b9103a1d4c78140038006005c05c4003816a000c002c09b016d000e2f9803f0ade03dc00282470172008431c824300c6011c001873702fe4042002cae3048e02b2001c9d3048e02c2000c0f7176e037c00e80050002112c19f84450c0e000c00b80f7002207ba001c0cf010603da000c00101ee033c02384410132026c01480de800300740028443083e38740008627019e026c261801701ee000c017842f06f2001c05282e51a6a077401982a0800f0074002842f06f200fc22180090026026c26180170006019c013804113e2077400d89850015000600e80050886002420e862701da004c04d84c3002e011c001810706d20d941ae803d00ea1ae400080a701fe019c0178e950062007c00380811916008413d4013802e007400280cf00060064221844b0c4e10747028025002602fc6c6835c804b) (ReplayFast.packedGroup 2 0x2005c07040018002011c01140018002021400180150006002c002803f036a0c3c2a090870e661cec39e87130dc209f41618611086e0c9c19580bb0eee1d0431c80210cda15dc004800708223bd2004c26d082a184a002c0030016421c001800b007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23105 : (runProg 6 (evenMask 217) (s23105,get4 s23105 0) p23105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h78 h84 h90 h91 h100 h116 h117 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23105 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4294 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z5163 u84 84),Z1103,Z1103⟩,⟨Z2071,(R Z6554 u28 28),Z2071,Z2071⟩,(R u116 Z2911 116)⟩,⟨⟨(R Z295 u78 78),(R (R Z4767 u76 76) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1370 91),(R Z5343 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2243,(R Z6874 u4 4),Z2243,Z2243⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4884 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1640,Z5561,Z1640,Z1640⟩,⟨Z2435,Z7216,Z2435,Z2435⟩,Z3672⟩,⟨⟨Z780,(R Z4988 u78 78),Z780,Z780⟩,⟨(R Z1897 u53 53),Z5838,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u116 Z2645 116),(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1145 7),(R Z5200 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R Z6735 u4 4),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4791 u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1393 91),(R Z5374 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u100 Z2276 100),Z6894,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3390⟩,⟨⟨Z599,(R (R Z4912 u78 78) u84 84),Z599,Z599⟩,⟨(R u65 Z1704 65),Z5627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7515,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u65 Z847 65),(R Z5028 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R Z5986 u4 4),Z1951,Z1951⟩,(R u117 Z2755 117),(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4662,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z5245,Z1193,Z1193⟩,⟨Z2171,(R Z6774 u4 4),Z2171,Z2171⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z364 71),(R Z4827 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5392 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2332,Z7054,Z2332,Z2332⟩,Z3489⟩,⟨⟨Z663,(R Z4935 u78 78),Z663,Z663⟩,⟨(R u100 Z1754 100),Z5759,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2509 57),Z7727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5071 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6126,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2813 126),(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4743 u76 76) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1230 u84 84),Z5301,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2219,(R Z6803 u4 4),Z2219,Z2219⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),(R Z4863 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1589,(R Z5415 u90 90),Z1589,Z1589⟩,⟨Z2402,Z7123,Z2402,Z2402⟩,Z3570⟩,⟨⟨(R u71 Z740 71),(R Z4969 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5800,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3858⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5113 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z6334,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2860,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4370,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),(R Z5172 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2075 100),Z6614,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z306 7),(R Z4774 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1375 91),(R Z5347 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2249,(R Z6880 u4 4),Z2249,Z2249⟩,Z3335⟩,⟨⟨Z515,(R Z4889 u76 76),Z515,Z515⟩,⟨(R (R Z1656 u94 94) u128 128),Z5579,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2443,(R Z7297 u28 28),Z2443,Z2443⟩,Z3694⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5012 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u117 Z1903 117),Z5852,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2652,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4586,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z5205 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6744 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z332 71),(R (R Z4796 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1450 30),(R Z5379 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2291 u76 76),Z6898,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3427⟩,⟨⟨Z625,(R (R Z4920 u78 78) u84 84),Z625,Z625⟩,⟨Z1729,Z5635,Z1729,Z1729⟩,⟨Z2481,Z7536,Z2481,Z2481⟩,Z3758⟩,⟨⟨(R u65 Z854 65),(R Z5037 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z6002 u4 4),Z1957,Z1957⟩,(R u117 Z2764 117),(R (R Z4050 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,Z5271,Z1201,Z1201⟩,⟨Z2187,(R Z6782 u4 4),Z2187,Z2187⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u71 Z368 71),(R Z4831 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2342 u125 125),Z7077,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),(R (R Z4941 u78 78) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7808,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3823⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6146,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2825,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4748 u76 76) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5329 u90 90),Z1235,Z1235⟩,⟨Z2228,(R Z6814 u4 4),Z2228,Z2228⟩,Z3211⟩,⟨⟨(R u65 Z431 65),(R Z4868 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1594,Z5513,Z1594,Z1594⟩,⟨Z2413,(R Z7134 u28 28),Z2413,Z2413⟩,Z3613⟩,⟨⟨(R u71 Z748 71),(R Z4973 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5805,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u116 Z2599 116),Z3862⟩,⟨⟨(R Z1049 u53 53),(R Z5124 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2050,Z6370,Z2050,Z2050⟩,(R u117 Z2865 117),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u94 94),(R Z5181 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z6690,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z319 71),(R Z4779 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1384 91),(R Z5363 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2258,Z6886,Z2258,Z2258⟩,Z3373⟩,⟨⟨(R u91 Z535 91),(R Z4901 u76 76),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u1 Z1672 1),Z5615,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z7410,Z2451,Z2451⟩,Z3710⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5018 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1919,(R Z5954 u4 4),Z1919,Z1919⟩,Z2665,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z5225,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z6750 u4 4),Z2151,Z2151⟩,Z3018⟩,⟨⟨(R u7 Z337 7),(R Z4815 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5383 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6936 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R Z646 u78 78),(R Z4926 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u100 Z1739 100),Z5640,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2489,Z7565,Z2489,Z2489⟩,Z3763⟩,⟨⟨Z875,(R (R Z5057 u84 84) u90 90),Z875,Z875⟩,⟨Z1973,(R Z6018 u4 4),Z1973,Z1973⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4733 u76 76) u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1210,Z5282,Z1210,Z1210⟩,⟨Z2196,(R Z6790 u4 4),Z2196,Z2196⟩,Z3071⟩,⟨⟨Z387,(R Z4837 u76 76),Z387,Z387⟩,⟨Z1557,(R Z5402 u90 90),Z1557,Z1557⟩,⟨(R u126 Z2377 126),Z7087,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨(R u7 Z719 7),(R (R Z4945 u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u36 36),Z5777,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2548 121),Z3827⟩,⟨⟨Z940,(R (R Z5081 u84 84) u90 90),Z940,Z940⟩,⟨(R u71 Z2010 71),Z6166,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2848 u53 53),(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4752 u76 76) u84 84) u90 90),Z267,Z267⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5333 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2235,(R Z6834 u4 4),Z2235,Z2235⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z452,(R Z4873 u76 76),Z452,Z452⟩,⟨Z1603,Z5544,Z1603,Z1603⟩,⟨Z2426,Z7158,Z2426,Z2426⟩,Z3644⟩,⟨⟨Z765,(R Z4978 u78 78),Z765,Z765⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5816,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z2625,Z3875⟩,⟨⟨(R u117 Z1056 117),(R Z5148 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z2057 100),Z6390,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2876,(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R Z5195 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R Z6731 u4 4),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4786 u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1389 91),(R Z5368 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2269,Z6890,Z2269,Z2269⟩,Z3384⟩,⟨⟨Z550,(R (R (R Z4905 u78 78) u84 84) u90 90),Z550,Z550⟩,⟨(R u65 Z1698 65),Z5619,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z7469,Z2459,Z2459⟩,Z3719⟩,⟨⟨(R u1 Z823 1),(R Z5022 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R Z5970 u4 4),Z1931,Z1931⟩,(R u116 (R u100 Z2704 100) 116),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4640,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),Z5238,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6759 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z344 7),(R Z4819 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1499 u125 125),(R Z5388 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,Z7027,Z2325,Z2325⟩,Z3449⟩,⟨⟨Z653,(R Z4930 u78 78),Z653,Z653⟩,⟨(R u100 Z1750 100),Z5742,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2504 u128 128),Z7615,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3780⟩,⟨⟨Z885,(R Z5064 u84 84),Z885,Z885⟩,⟨Z1977,(R Z6062 u28 28),Z1977,Z1977⟩,(R u126 (R u117 Z2806 117) 126),(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4738 u76 76) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1223,Z5292,Z1223,Z1223⟩,⟨Z2207,(R (R Z6796 u4 4) u28 28),Z2207,Z2207⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4858 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1580 91),(R Z5407 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2388 126),Z7092,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R (R Z4950 u78 78) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1793 100),Z5791,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3831⟩,⟨⟨(R u91 Z958 91),(R (R Z5087 u84 84) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2018 71),Z6218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u117 Z2853 117),(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z286,(R (R Z4759 u76 76) u84 84),Z286,Z286⟩,⟨Z1296,(R Z5338 u90 90),Z1296,Z1296⟩,⟨Z2239,(R (R Z6845 u4 4) u28 28),Z2239,Z2239⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4878 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1614,Z5551,Z1614,Z1614⟩,⟨Z2431,Z7197,Z2431,Z2431⟩,Z3651⟩,⟨⟨Z774,(R Z4983 u78 78),Z774,Z774⟩,⟨(R u100 Z1866 100),Z5822,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2635 u52 52),Z3883⟩,⟨⟨Z1070,(R Z5155 u84 84),Z1070,Z1070⟩,⟨(R u100 Z2067 100),(R Z6534 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4284 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4304 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R Z5164 u84 84),Z1105,Z1105⟩,⟨Z2072,(R Z6558 u28 28),Z2072,Z2072⟩,(R u116 Z2923 116)⟩,⟨⟨(R Z298 u78 78),(R (R Z4768 u76 76) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1372 91),(R Z5344 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2245,(R Z6875 u4 4),Z2245,Z2245⟩,Z3319⟩,⟨⟨Z493,(R Z4886 u76 76),Z493,Z493⟩,⟨Z1649,Z5563,Z1649,Z1649⟩,⟨Z2437,Z7224,Z2437,Z2437⟩,Z3689⟩,⟨⟨Z783,(R Z4989 u78 78),Z783,Z783⟩,⟨Z1899,Z5840,Z1899,Z1899⟩,(R u116 Z2646 116),(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4530,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),(R Z5201 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z6737 u4 4),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4792 u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1427 91),(R Z5375 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u100 Z2279 100),Z6895,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3422⟩,⟨⟨Z609,(R (R Z4914 u78 78) u84 84),Z609,Z609⟩,⟨Z1706,Z5629,Z1706,Z1706⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7522 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u65 Z849 65),(R Z5029 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,(R (R Z5990 u4 4) u28 28),Z1952,Z1952⟩,(R u117 Z2757 117),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,Z5266,Z1195,Z1195⟩,⟨Z2183,(R Z6775 u4 4),Z2183,Z2183⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z365 71),(R Z4828 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5394 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2334,(R Z7058 u28 28),Z2334,Z2334⟩,Z3498⟩,⟨⟨(R u30 Z666 30),(R Z4936 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1755,Z5760,Z1755,Z1755⟩,⟨(R u57 Z2515 57),(R Z7743 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3787⟩,⟨⟨(R Z913 u84 84),(R Z5072 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6130 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2815 126),(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4744 u76 76) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1231 u84 84),Z5302,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,(R (R Z6808 u4 4) u28 28),Z2222,Z2222⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z427 65),(R Z4865 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1590 91),(R Z5416 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2404,(R Z7129 u28 28),Z2404,Z2404⟩,Z3610⟩,⟨⟨(R u71 Z742 71),(R Z4970 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1849 100),Z5801,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u116 Z2589 116),Z3859⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5118 u84 84),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z2030,Z6338,Z2030,Z2030⟩,(R u117 Z2862 117),Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),(R Z5176 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2076,Z6638,Z2076,Z2076⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z316 7),(R Z4775 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1376 91),(R Z5349 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2252,(R Z6882 u4 4),Z2252,Z2252⟩,Z3337⟩,⟨⟨(R Z518 u27 27),(R Z4891 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5599,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2444,Z7303,Z2444,Z2444⟩,Z3696⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5014 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u117 Z1905 117),Z5856,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2656,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4590,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R Z5206 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z6745 u4 4),Z2131,Z2131⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z4797 u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z5380 u90 90),Z1461,Z1461⟩,⟨Z2295,Z6900,Z2295,Z2295⟩,Z3428⟩,⟨⟨Z638,(R (R Z4921 u78 78) u90 90),Z638,Z638⟩,⟨Z1732,Z5636,Z1732,Z1732⟩,⟨Z2484,Z7549,Z2484,Z2484⟩,Z3759⟩,⟨⟨(R u65 Z856 65),(R Z5039 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,(R Z6006 u4 4),Z1959,Z1959⟩,(R (R u117 Z2766 117) u125 125),(R Z4054 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z5275,Z1203,Z1203⟩,⟨Z2188,(R (R Z6783 u4 4) u28 28),Z2188,Z2188⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z369 71),(R Z4832 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5398 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2344 u125 125),Z7078,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R (R Z4942 u78 78) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z5773,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z7823,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3824⟩,⟨⟨Z917,(R (R Z5078 u84 84) u90 90),Z917,Z917⟩,⟨(R u7 Z1996 7),Z6150,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2830,(R Z4118 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4749 u76 76) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5330 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z6815 u4 4),Z2230,Z2230⟩,Z3231⟩,⟨⟨Z436,(R Z4869 u76 76),Z436,Z436⟩,⟨Z1595,Z5518,Z1595,Z1595⟩,⟨Z2418,Z7140,Z2418,Z2418⟩,Z3620⟩,⟨⟨(R u71 Z749 71),(R Z4974 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5806,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u116 Z2602 116),Z3863⟩,⟨⟨Z1051,(R Z5126 u84 84),Z1051,Z1051⟩,⟨(R Z2052 u36 36),Z6374,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u117 Z2866 117),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5182 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6698,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z320 71),(R Z4782 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1385 91),(R Z5364 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2261,Z6887,Z2261,Z2261⟩,Z3375⟩,⟨⟨(R u91 Z538 91),(R Z4902 u76 76),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u65 Z1689 65),Z5616,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2452,(R Z7448 u28 28),Z2452,Z2452⟩,Z3713⟩,⟨⟨Z811,(R Z5019 u78 78),Z811,Z811⟩,⟨Z1924,(R Z5958 u4 4),Z1924,Z1924⟩,(R u116 (R u100 Z2695 100) 116),(R Z4013 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z5227,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6751 u4 4),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z338 7),(R Z4816 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5384 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6941,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R Z647 u78 78),(R Z4927 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1740 100),Z5642,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2493,Z7581,Z2493,Z2493⟩,Z3775⟩,⟨⟨Z877,(R Z5059 u84 84),Z877,Z877⟩,⟨Z1974,(R Z6026 u4 4),Z1974,Z1974⟩,(R (R u117 Z2771 117) u125 125),(R Z4065 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4734 u76 76) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1212,Z5283,Z1212,Z1212⟩,⟨Z2197,(R Z6792 u4 4),Z2197,Z2197⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4850 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u27 27),(R Z5403 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2380 126),Z7088,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R (R Z4946 u78 78) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u36 36),Z5782,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 (R u117 Z2550 117) 121),Z3828⟩,⟨⟨(R Z942 u27 27),(R (R Z5082 u84 84) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2012 71),Z6174,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2849 u53 53),(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z4754 u76 76) u84 84),Z269,Z269⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5334 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2236,(R Z6835 u4 4),Z2236,Z2236⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z453,(R Z4874 u76 76),Z453,Z453⟩,⟨Z1606,Z5546,Z1606,Z1606⟩,⟨Z2427,Z7163,Z2427,Z2427⟩,Z3645⟩,⟨⟨Z770,(R Z4980 u78 78),Z770,Z770⟩,⟨(R u100 Z1862 100),Z5817,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2630,Z3880⟩,⟨⟨(R u117 Z1058 117),(R Z5150 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2058,Z6398,Z2058,Z2058⟩,Z2878,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),(R Z5197 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z6732 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4788 u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1390 91),(R Z5370 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u100 Z2270 100),(R Z6891 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3385⟩,⟨⟨Z553,(R (R Z4907 u78 78) u84 84),Z553,Z553⟩,⟨(R u65 Z1700 65),Z5620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z7474,Z2461,Z2461⟩,Z3722⟩,⟨⟨(R u65 Z840 65),(R Z5023 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z5974 u4 4),Z1937,Z1937⟩,(R u116 (R u100 Z2706 100) 116),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4646,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),Z5239,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,(R Z6760 u4 4),Z2166,Z2166⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z361 71),(R Z4821 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5389 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2326,Z7031,Z2326,Z2326⟩,Z3469⟩,⟨⟨Z654,(R Z4931 u78 78),Z654,Z654⟩,⟨(R u100 Z1751 100),Z5754,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2505 u128 128),(R Z7696 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3782⟩,⟨⟨Z897,(R Z5066 u84 84),Z897,Z897⟩,⟨(R u7 Z1981 7),Z6102,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4070 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4740 u76 76) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1224,Z5296,Z1224,Z1224⟩,⟨Z2210,(R Z6799 u4 4),Z2210,Z2210⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z418 65),(R Z4859 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1583,(R Z5409 u90 90),Z1583,Z1583⟩,⟨(R u126 Z2391 126),Z7094,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨(R u71 Z733 71),(R (R Z4951 u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1799 100),Z5794,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3833⟩,⟨⟨(R u91 Z961 91),(R Z5104 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2019 71),Z6294,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u117 Z2854 117),(R Z4190 u90 90)⟩⟩,⟨⟨⟨Z289,(R (R Z4761 u76 76) u84 84),Z289,Z289⟩,⟨(R u30 Z1305 30),(R Z5339 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2240,(R Z6864 u4 4),Z2240,Z2240⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4881 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u30 Z1620 30),Z5552,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2432,Z7206,Z2432,Z2432⟩,Z3663⟩,⟨⟨Z776,(R Z4984 u78 78),Z776,Z776⟩,⟨Z1871,Z5827,Z1871,Z1871⟩,(R u116 Z2640 116),Z3884⟩,⟨⟨Z1076,(R Z5156 u84 84),Z1076,Z1076⟩,⟨(R u100 Z2068 100),(R Z6538 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4306 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R Z5170 u84 84),Z1108,Z1108⟩,⟨(R u100 Z2073 100),(R Z6566 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z4770 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1373 91),(R Z5345 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2246,(R Z6877 u4 4),Z2246,Z2246⟩,Z3326⟩,⟨⟨Z497,(R Z4887 u76 76),Z497,Z497⟩,⟨(R (R Z1654 u94 94) u128 128),Z5565,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2439,Z7247,Z2439,Z2439⟩,Z3690⟩,⟨⟨Z794,(R Z4990 u78 78),Z794,Z794⟩,⟨(R u117 Z1900 117),Z5841,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u116 Z2649 116),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4554,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R Z5202 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R (R Z6738 u4 4) u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4793 u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5376 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2282 100),Z6896,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3424⟩,⟨⟨Z620,(R (R Z4915 u78 78) u84 84),Z620,Z620⟩,⟨Z1712,Z5631,Z1712,Z1712⟩,⟨(R Z2479 u64 64),(R Z7526 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3755⟩,⟨⟨(R u65 Z851 65),(R Z5035 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z5994 u4 4),Z1954,Z1954⟩,(R u117 Z2758 117),(R Z4045 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,Z5268,Z1197,Z1197⟩,⟨Z2185,(R Z6779 u4 4),Z2185,Z2185⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z366 71),(R Z4829 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5395 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2336,Z7064,Z2336,Z2336⟩,Z3500⟩,⟨⟨Z705,(R (R Z4938 u78 78) u90 90),Z705,Z705⟩,⟨Z1756,Z5767,Z1756,Z1756⟩,⟨(R u57 Z2516 57),(R Z7759 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3789⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5074 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6134,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2816 126),(R Z4090 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4745 u76 76) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1233 u84 84),Z5306,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2224,(R Z6811 u4 4),Z2224,Z2224⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z428 65),(R Z4866 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1591 91),Z5510,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2407,(R Z7130 u28 28),Z2407,Z2407⟩,Z3611⟩,⟨⟨(R u71 Z745 71),(R Z4971 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5802,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u116 Z2590 116),Z3860⟩,⟨⟨Z1044,(R Z5120 u84 84),Z1044,Z1044⟩,⟨Z2038,(R Z6362 u28 28),Z2038,Z2038⟩,(R u117 Z2863 117),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4382,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),(R Z5178 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2080,Z6674,Z2080,Z2080⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z317 7),(R Z4777 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1377 91),(R Z5350 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,Z3341⟩,⟨⟨(R Z519 u27 27),(R Z4893 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1663 1),Z5607,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,Z7402,Z2446,Z2446⟩,Z3707⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5015 u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u117 Z1911 117),Z5861,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2657,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z35,Z4594,Z35,Z35⟩,⟨(R u71 Z1163 71),(R Z5207 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z6748 u4 4),Z2136,Z2136⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z334,(R (R Z4798 u76 76) u90 90),Z334,Z334⟩,⟨Z1487,(R Z5381 u90 90),Z1487,Z1487⟩,⟨Z2310,(R Z6922 u28 28),Z2310,Z2310⟩,Z3430⟩,⟨⟨Z641,(R Z4923 u78 78),Z641,Z641⟩,⟨(R Z1734 u36 36),Z5637,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2485,Z7558,Z2485,Z2485⟩,Z3760⟩,⟨⟨Z859,(R Z5041 u78 78),Z859,Z859⟩,⟨Z1971,(R Z6010 u4 4),Z1971,Z1971⟩,(R (R u117 Z2767 117) u125 125),(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨Z88,Z4722,Z88,Z88⟩,⟨Z1205,Z5279,Z1205,Z1205⟩,⟨Z2189,(R Z6788 u4 4),Z2189,Z2189⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z370 71),(R Z4833 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5400 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2345 u125 125),Z7082,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩,⟨⟨(R u7 Z714 7),(R (R Z4943 u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,Z5774,Z1779,Z1779⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7833,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3825⟩,⟨⟨Z921,(R (R Z5079 u84 84) u90 90),Z921,Z921⟩,⟨(R u7 Z1997 7),Z6154,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2833,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4750 u76 76) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5331 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R (R Z6829 u4 4) u28 28),Z2233,Z2233⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z440,(R Z4870 u76 76),Z440,Z440⟩,⟨(R u91 Z1597 91),Z5519,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2423,Z7147,Z2423,Z2423⟩,Z3633⟩,⟨⟨(R u71 Z751 71),(R Z4976 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5810,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2611,Z3866⟩,⟨⟨(R u117 Z1053 117),(R Z5139 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2053 u36 36),Z6382,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2868,(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4402,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z5192 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R Z6713 u4 4),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z321 71),(R Z4783 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1386 91),(R Z5365 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2263 u36 36),Z6888,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3380⟩,⟨⟨(R Z541 u76 76),(R Z4903 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1692 65),Z5617,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2453,(R Z7452 u28 28),Z2453,Z2453⟩,Z3715⟩,⟨⟨(R u1 Z814 1),(R Z5020 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,(R Z5962 u4 4),Z1925,Z1925⟩,(R u116 (R u100 Z2698 100) 116),(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6753 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z342 7),(R Z4817 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5385 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2322,Z6942,Z2322,Z2322⟩,Z3446⟩,⟨⟨(R Z649 u78 78),(R Z4928 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u100 Z1741 100),Z5645,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2501 u128 128),Z7584,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3776⟩,⟨⟨Z879,(R Z5060 u84 84),Z879,Z879⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,(R u126 (R u117 Z2800 117) 126),(R Z4066 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1217,Z5284,Z1217,Z1217⟩,⟨Z2198,(R Z6793 u4 4),Z2198,Z2198⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4851 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1578 u27 27),(R Z5405 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 Z2382 126),Z7089,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3545⟩,⟨⟨(R u7 Z722 7),(R (R Z4947 u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u36 36),Z5786,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 (R u117 Z2551 117) 121),Z3829⟩,⟨⟨(R Z943 u27 27),(R (R Z5085 u84 84) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2013 71),Z6178,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2851 u53 53),(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z4755 u76 76) u84 84),Z270,Z270⟩,⟨(R u121 Z1279 121),(R Z5335 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R (R Z6843 u4 4) u28 28),Z2237,Z2237⟩,Z3254⟩,⟨⟨Z456,(R Z4875 u76 76),Z456,Z456⟩,⟨(R u30 Z1608 30),Z5548,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2428,Z7164,Z2428,Z2428⟩,Z3647⟩,⟨⟨Z771,(R Z4981 u78 78),Z771,Z771⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5818,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2632,Z3881⟩,⟨⟨(R u117 Z1064 117),(R Z5151 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2059,Z6406,Z2059,Z2059⟩,Z2888,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z5198 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z6733 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4789 u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1391 91),(R Z5372 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2271,Z6892,Z2271,Z2271⟩,Z3386⟩,⟨⟨Z559,(R (R Z4908 u78 78) u84 84),Z559,Z559⟩,⟨(R u65 Z1701 65),Z5622,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z7479,Z2463,Z2463⟩,Z3725⟩,⟨⟨(R u65 Z843 65),(R Z5026 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5978 u4 4),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u116 (R u100 Z2709 100) 116),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4650,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨Z2167,(R Z6761 u4 4),Z2167,Z2167⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),(R Z4823 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5390 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2328,Z7039,Z2328,Z2328⟩,Z3471⟩,⟨⟨(R u30 Z655 30),(R Z4932 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u100 Z1752 100),Z5755,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2506 u128 128),Z7717,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3783⟩,⟨⟨Z909,(R Z5067 u84 84),Z909,Z909⟩,⟨(R u7 Z1984 7),Z6110,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2809 126),(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4741 u76 76) u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1228,Z5297,Z1228,Z1228⟩,⟨Z2212,(R Z6801 u4 4),Z2212,Z2212⟩,(R u116 Z3117 116)⟩,⟨⟨(R u65 Z421 65),(R Z4861 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1586 91),(R Z5410 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2396 u78 78),Z7102,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3568⟩,⟨⟨(R u71 Z736 71),(R Z4966 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1817,Z5795,Z1817,Z1817⟩,(R (R Z2584 u52 52) u58 58),Z3835⟩,⟨⟨(R Z966 u84 84),(R Z5108 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z6310 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u117 Z2855 117),(R Z4192 u90 90)⟩⟩,⟨⟨⟨Z292,(R (R Z4762 u76 76) u84 84),Z292,Z292⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5341 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,(R Z6866 u4 4),Z2241,Z2241⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4882 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1637,Z5553,Z1637,Z1637⟩,⟨Z2433,Z7212,Z2433,Z2433⟩,Z3665⟩,⟨⟨Z777,(R Z4985 u78 78),Z777,Z777⟩,⟨Z1893,Z5831,Z1893,Z1893⟩,(R u116 Z2643 116),Z3885⟩,⟨⟨Z1077,(R Z5158 u84 84),Z1077,Z1077⟩,⟨(R u100 Z2069 100),(R Z6542 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u116 Z2905 116),(R Z4290 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4310 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,(R Z5171 u84 84),Z1115,Z1115⟩,⟨(R u100 Z2074 100),Z6586,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z305 7),(R Z4771 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1374 91),(R Z5346 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2248,(R Z6878 u4 4),Z2248,Z2248⟩,Z3328⟩,⟨⟨(R Z514 u27 27),(R Z4888 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5576,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2441,(R Z7252 u28 28),Z2441,Z2441⟩,Z3691⟩,⟨⟨Z804,(R Z5011 u78 78),Z804,Z804⟩,⟨Z1902,Z5842,Z1902,Z1902⟩,Z2651,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z5203 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6743 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4794 u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,(R Z5377 u90 90),Z1447,Z1447⟩,⟨(R u100 Z2285 100),Z6897,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3425⟩,⟨⟨Z621,(R (R Z4919 u78 78) u84 84),Z621,Z621⟩,⟨Z1720,Z5633,Z1720,Z1720⟩,⟨(R (R Z2480 u46 46) u64 64),Z7534,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R Z5036 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,(R Z5998 u4 4),Z1955,Z1955⟩,(R u117 Z2761 117),(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,Z5270,Z1200,Z1200⟩,⟨Z2186,(R Z6780 u4 4),Z2186,Z2186⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z367 71),(R Z4830 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5396 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2339,(R Z7072 u28 28),Z2339,Z2339⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R (R Z4939 u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z5768,Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z7787,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3822⟩,⟨⟨(R Z915 u90 90),(R (R Z5075 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),Z6138,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2818 126),(R Z4093 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4746 u76 76) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1234 u84 84),(R Z5327 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2226,(R Z6813 u4 4),Z2226,Z2226⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4867 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1592 91),Z5512,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2409,(R Z7132 u28 28),Z2409,Z2409⟩,Z3612⟩,⟨⟨(R u71 Z746 71),(R Z4972 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5804,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u116 Z2598 116),Z3861⟩,⟨⟨(R Z1046 u53 53),(R Z5121 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2044,Z6366,Z2044,Z2044⟩,(R u117 Z2864 117),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4386,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1127 u94 94),(R Z5180 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6678,Z2083,Z2083⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z318 71),(R Z4778 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1379 91),(R Z5351 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2255,Z6885,Z2255,Z2255⟩,Z3372⟩,⟨⟨(R u91 Z531 91),(R Z4897 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u1 Z1666 1),Z5610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,Z7408,Z2449,Z2449⟩,Z3708⟩,⟨⟨(R Z809 u76 76),(R Z5016 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u117 Z1914 117),Z5868,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2658,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z5222,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,(R Z6749 u4 4),Z2140,Z2140⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z336 7),(R Z4813 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1490,(R Z5382 u90 90),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z6928,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3439⟩,⟨⟨Z644,(R Z4924 u78 78),Z644,Z644⟩,⟨(R Z1735 u36 36),Z5638,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2487,Z7561,Z2487,Z2487⟩,Z3762⟩,⟨⟨Z864,(R Z5046 u78 78),Z864,Z864⟩,⟨Z1972,(R Z6014 u4 4),Z1972,Z1972⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4730,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1206,Z5280,Z1206,Z1206⟩,⟨Z2194,(R Z6789 u4 4),Z2194,Z2194⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z386,(R Z4835 u76 76),Z386,Z386⟩,⟨Z1553,(R Z5401 u90 90),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z7086,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3512⟩,⟨⟨(R u7 Z716 7),(R (R Z4944 u78 78) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u36 36),Z5776,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2547 121),Z7843,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3826⟩,⟨⟨(R Z938 u27 27),(R (R Z5080 u84 84) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2007 71),Z6158,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2834,(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4751 u76 76) u84 84),Z247,Z247⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5332 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2234,(R Z6832 u4 4),Z2234,Z2234⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z443,(R Z4871 u76 76),Z443,Z443⟩,⟨(R u91 Z1598 91),Z5542,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2425,Z7153,Z2425,Z2425⟩,Z3635⟩,⟨⟨Z758,(R Z4977 u78 78),Z758,Z758⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5814,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2613,Z3868⟩,⟨⟨Z1054,(R Z5146 u84 84),Z1054,Z1054⟩,⟨(R Z2055 u36 36),Z6386,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2869,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R Z5194 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z6726 u4 4),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4785 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1388 91),(R Z5367 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2266 u36 36),Z6889,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3382⟩,⟨⟨Z547,(R (R Z4904 u78 78) u84 84),Z547,Z547⟩,⟨(R u65 Z1694 65),Z5618,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7463,Z2454,Z2454⟩,Z3716⟩,⟨⟨(R u1 Z817 1),(R Z5021 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z5966 u4 4),Z1928,Z1928⟩,(R u116 (R u100 Z2700 100) 116),(R Z4015 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),Z5234,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6754 u4 4) u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z343 7),(R Z4818 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5387 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2323,Z6958,Z2323,Z2323⟩,Z3447⟩,⟨⟨Z651,(R Z4929 u78 78),Z651,Z651⟩,⟨(R u100 Z1749 100),Z5717,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2503 u128 128),Z7587,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3778⟩,⟨⟨Z882,(R Z5063 u84 84),Z882,Z882⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,(R u126 (R u117 Z2803 117) 126),(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4737 u76 76) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,Z5289,Z1222,Z1222⟩,⟨Z2204,(R Z6795 u4 4),Z2204,Z2204⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4854 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1579 u27 27),(R Z5406 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2386 126),Z7090,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3547⟩,⟨⟨(R u7 Z723 7),(R (R Z4949 u78 78) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z5790,Z1791,Z1791⟩,Z2560,Z3830⟩,⟨⟨(R u91 Z954 91),(R (R Z5086 u84 84) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2016 71),(R Z6194 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u117 Z2852 117),(R Z4166 u84 84)⟩⟩,⟨⟨⟨Z285,(R (R Z4758 u76 76) u84 84),Z285,Z285⟩,⟨(R u121 Z1280 121),(R Z5337 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R (R Z6844 u4 4) u28 28),Z2238,Z2238⟩,Z3257⟩,⟨⟨Z459,(R Z4876 u76 76),Z459,Z459⟩,⟨(R u30 Z1609 30),Z5550,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2430,Z7166,Z2430,Z2430⟩,Z3649⟩,⟨⟨Z773,(R Z4982 u78 78),Z773,Z773⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5821,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R Z2634 u52 52),Z3882⟩,⟨⟨(R u117 Z1067 117),(R Z5152 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z2061 100),Z6518,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4442,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R Z5199 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z6734 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4790 u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1392 91),(R Z5373 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u100 Z2273 100),Z6893,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3388⟩,⟨⟨(R Z569 u28 28),(R (R Z4911 u78 78) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1703 65),Z5625,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z7498,Z2472,Z2472⟩,Z3735⟩,⟨⟨(R u65 Z845 65),(R Z5027 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5982 u4 4),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u116 (R Z2714 u84 84) 116),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1189,Z5244,Z1189,Z1189⟩,⟨Z2169,(R Z6763 u4 4),Z2169,Z2169⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z363 71),(R Z4825 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5391 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2330,Z7048,Z2330,Z2330⟩,Z3472⟩,⟨⟨Z657,(R Z4934 u78 78),Z657,Z657⟩,⟨(R u100 Z1753 100),Z5758,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,Z7723,Z2507,Z2507⟩,Z3784⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5070 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6114,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2812 126),(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4742 u76 76) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),Z5300,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2216,(R Z6802 u4 4),Z2216,Z2216⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4862 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,(R Z5411 u90 90),Z1588,Z1588⟩,⟨Z2401,Z7113,Z2401,Z2401⟩,Z3569⟩,⟨⟨(R u71 Z739 71),(R Z4968 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1845 100),Z5796,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2585 u54 54) u58 58),Z3854⟩,⟨⟨Z971,(R Z5112 u84 84),Z971,Z971⟩,⟨(R u71 Z2022 71),Z6330,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2859,Z4200⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4766 u76 76) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 Z1369 91),(R Z5342 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2242,(R Z6869 u4 4),Z2242,Z2242⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4883 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1638,Z5554,Z1638,Z1638⟩,⟨Z2434,Z7214,Z2434,Z2434⟩,Z3670⟩,⟨⟨Z779,(R Z4986 u78 78),Z779,Z779⟩,⟨(R Z1894 u53 53),Z5837,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u116 Z2644 116),Z3939⟩,⟨⟨Z1088,(R Z5162 u84 84),Z1088,Z1088⟩,⟨Z2070,(R Z6550 u28 28),Z2070,Z2070⟩,(R u116 Z2910 116),(R Z4292 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23105 ok23105)
