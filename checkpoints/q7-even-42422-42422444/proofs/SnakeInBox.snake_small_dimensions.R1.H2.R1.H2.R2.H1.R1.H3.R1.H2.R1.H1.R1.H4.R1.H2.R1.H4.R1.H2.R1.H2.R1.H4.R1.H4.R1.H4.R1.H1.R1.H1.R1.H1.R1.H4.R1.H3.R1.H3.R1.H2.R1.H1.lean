import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s34348 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 15944730714125) (lf 109963377180726) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1044931879968833548) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 1044953874094030918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 110511187370117) (lf 1138808) (lf 110511187370117) (lf 110511187370117)) (node (lf 8338730055520019054755) (lf 1032312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 127558248202260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974931)) (node (node (lf 5435957257) (lf 900803495874592792) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 128650914431082) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791167120) (lf 972878685319921696) (lf 114912791167120) (lf 114912791167120)) (lf 3162391)) (node (node (lf 12282224791) (lf 917544) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 972878683709308936) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311240331416) (lf 7969930279830390702118) (lf 119311240331416) (lf 119311240331416)) (lf 3162443))) (node (node (node (lf 1597573) (lf 83571944390680) (lf 1597573) (lf 1597573)) (node (lf 2214846491) (lf 128655343566906) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 127558248136716) (lf 56630151028807) (lf 56630151028807)) (lf 15638249700)) (node (node (lf 1155085) (lf 112159246712908) (lf 1155085) (lf 1155085)) (node (lf 88858040197222780681601030) (lf 1053942375879884854) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 8781442895090918227990) (lf 1679437) (lf 1679437)) (lf 8523800631)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 7305577260705321746440) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 7969930276531855818784) (lf 1744981) (lf 1744981)) (lf 3244321)) (node (node (lf 88520954929301) (lf 119854284357672) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 7969930263337716285448) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 936845484885573680) (lf 14967070879) (lf 14967070879)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 981879282806915083) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 126457528238156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 7305631310497920057364) (lf 1646665) (lf 1646665)) (lf 130857656139946)) (node (node (lf 7526974222789667537028) (lf 702645112806801432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786647049) (lf 954873080621727816) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1044949472826228758) (lf 5436465227) (lf 5436465227)) (lf 3227907)) (node (node (lf 46730922074131) (lf 10470015004) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452263) (lf 828750301493461000) (lf 16040452263) (lf 16040452263)) (node (lf 14967054487) (lf 7453277329477995986980) (lf 14967054487) (lf 14967054487)) (lf 3326251)) (node (node (lf 119307817394313) (lf 125355869110316) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216705591) (lf 7305577262904345001996) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 15570763844) (lf 15369789635) (lf 15369789635)) (lf 3424615))) (node (node (node (lf 188423) (lf 14630838362) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 14630715482) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 936849887495585812) (lf 119310502125705) (lf 119310502125705)) (lf 110620845065368920025317422)) (node (node (lf 1433739) (lf 119856968712216) (lf 1433739) (lf 1433739)) (node (lf 129204361715875) (lf 1026937271326900308) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 6125057710773940551712) (lf 1712209) (lf 1712209)) (lf 3244301)) (node (node (lf 954846693886673028) (lf 900814488306286632) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388643) (lf 7674593206973476683784) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568218308758) (lf 7969786164642314584102) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3244351)) (node (node (lf 120407194837147) (lf 918828889500385324) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 720652910756888588) (lf 1564857) (lf 1564857)) (node (lf 127558718603428) (lf 8781623061066245931070) (lf 127558718603428) (lf 127558718603428)) (lf 3506545)))) (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 2214830101) (lf 125356540198966) (lf 2214830101) (lf 2214830101)) (node (lf 55530505150531) (lf 972878683977744396) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 1044949476315889738) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 900799099506311300) (lf 1138814) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 55528357437477) (lf 900819989085880374) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 7969714098252183502870) (lf 120410282221763) (lf 120410282221763)) (lf 2023651)) (node (node (lf 9731940489) (lf 8486457120597125791768) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 5682227753418909384712) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 855771894694527008) (lf 5704933395) (lf 5704933395)) (lf 3293463)) (node (node (lf 13745439023113) (lf 100063611633704) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 855758700554993672) (lf 135801968320663) (lf 135801968320663)) (node (lf 190221619183642) (lf 7969786166841337839658) (lf 190221619183642) (lf 190221619183642)) (lf 3391821))) (node (node (node (lf 1597575) (lf 10470121500) (lf 1597575) (lf 1597575)) (node (lf 4228112411) (lf 112163608428616) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 7969669061156398088212) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15638233288)) (node (node (lf 81000834017453136398098442) (lf 1035947770391609434) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811120685952352403462) (lf 100064014762038) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 122058139942934) (lf 44535388872717) (lf 44535388872717)) (lf 2023607)) (node (node (lf 82814444134824463330082835) (lf 774704905331245084) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 6493929528659879837704) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 8781623044573571514400) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162407)) (node (node (lf 88520954929289) (lf 128650377510952) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 1044953869933281288) (lf 105015911211163) (lf 105015911211163)) (node (lf 23623041056) (lf 7674755358550294872112) (lf 23623041056) (lf 23623041056)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 12214255627) (lf 2483200005) (lf 2483200005)) (node (lf 2214830105) (lf 13691240524) (lf 2214830105) (lf 2214830105)) (node (lf 48933703852103) (lf 1044923084412551188) (lf 48933703852103) (lf 48933703852103)) (lf 1957999)) (node (node (lf 253969) (lf 954846689523728408) (lf 253969) (lf 253969)) (node (lf 1333091880732491784) (lf 1035937873914544200) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 127558248218646) (lf 7449731147) (lf 7449731147)) (lf 3482023)) (node (node (lf 10182728842672787832836) (lf 7822257242551085383708) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62125695672361) (lf 7969714090555602108424) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967005383) (lf 972878685588357156) (lf 14967005383) (lf 14967005383)) (lf 3244337)) (node (node (lf 7969822190145161576596) (lf 11543707692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11732696719070832476190) (lf 999880490532110348) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 127556906319946) (lf 15504007331) (lf 15504007331)) (lf 3441003))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (node (lf 2886000675) (lf 15301738596) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 1044939577087213588) (lf 128107132035209) (lf 128107132035209)) (lf 131407344877774)) (node (node (lf 1695879) (lf 10201464856) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 1035944470984310868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 1044925284241145888) (lf 62127843418185) (lf 62127843418185)) (lf 3162383)) (node (node (lf 30238650343447) (lf 1053936877918584872) (lf 30238650343447) (lf 30238650343447)) (node (lf 837769598262853778) (lf 7674611221371986198536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385241) (lf 891813892429758502) (lf 5973385241) (lf 5973385241)) (lf 3178821)) (node (node (lf 120407194820755) (lf 954857686519414828) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416589985) (lf 828752500785184780) (lf 12416589985) (lf 12416589985)) (node (lf 65428391780423) (lf 1071965570347876420) (lf 65428391780423) (lf 65428391780423)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 83571943735320) (lf 286739) (lf 286739)) (node (lf 86322065875085) (lf 12214796342) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 972854491232108556) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 1071984268622544976) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 106507) (lf 100064618856502) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 918834387998048310) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 828753600967917590) (lf 129206509461699) (lf 129206509461699)) (lf 1859763)) (node (node (lf 10805715081) (lf 1026904286380720152) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 7674476113383164837896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 891800691847757856) (lf 14698586323) (lf 14698586323)) (lf 3522841)) (node (node (lf 48929945346057) (lf 1035930175722176552) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 891787497708224520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 972878686393663536) (lf 122610245066907) (lf 122610245066907)) (lf 3244369))) (node (node (node (lf 1335443) (lf 327691) (lf 1335443) (lf 1335443)) (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 828747003763834900) (lf 127007083520195) (lf 127007083520195)) (lf 1630363545429098570)) (node (node (lf 95118293082253) (lf 126453166358630) (lf 95118293082253) (lf 95118293082253)) (node (lf 819750800901554310) (lf 954865383100809274) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920055308) (lf 8781505945485701529622) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 25233924184)) (node (node (lf 14161191059) (lf 112160655638556) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 7674521149379438624776) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 7305658340891777351716) (lf 118761551708308) (lf 118761551708308)) (lf 3309863)) (node (node (lf 119307280507017) (lf 8456634408) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466155389082) (lf 5903624713299868942348) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 1071984266475061296) (lf 7181475939) (lf 7181475939)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 10000343173) (lf 10000343173)) (node (lf 88521357631641) (lf 128657088397396) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535120437257) (lf 1044925283435839508) (lf 44535120437257) (lf 44535120437257)) (lf 62129856929839)) (node (node (lf 647215) (lf 8412490000317058220056) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 109959619412040) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 828750302701420570) (lf 14966989007) (lf 14966989007)) (lf 3178761)) (node (node (lf 117108525670547) (lf 8486421093999130017820) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795094032) (lf 7453223270889304653832) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14966907031) (lf 1044946175230820388) (lf 14966907031) (lf 14966907031)) (lf 3424567)) (node (node (lf 1269787) (lf 819749698234925100) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 6125012663782550487052) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 1071975470918910040) (lf 1876069) (lf 1876069)) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 15704342539) (lf 22541129293829) (lf 22541129293829)) (node (lf 11476967587) (lf 15435956326) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874296258696) (lf 1071938082557165588) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 131407076245678)) (node (node (lf 7600842271574581133446) (lf 8043600154838469885976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 116556286525524) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 1044926383752790048) (lf 7583965201) (lf 7583965201)) (lf 3293455)) (node (node (lf 10256632912558071889926) (lf 12482723880) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512780695877238806) (lf 7453277314084833198088) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973286937) (lf 122058140074022) (lf 5973286937) (lf 5973286937)) (lf 3342661)) (node (node (lf 8043492070650799079562) (lf 1026915281496997932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104465954111648) (lf 1044926382410612748) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407277777123) (lf 127557308121156) (lf 131407277777123) (lf 131407277777123)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 819738704125280280) (lf 1106053) (lf 1106053)) (node (lf 87971467575436) (lf 116560715481146) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926090784102505085681668) (lf 8781541968785162420236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9076870068535266164902)) (node (node (lf 1155211) (lf 109960223391816) (lf 1155211) (lf 1155211)) (node (lf 125355399856260) (lf 954863185017077814) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 7010555464011580047382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523817079)) (node (node (lf 14027071633) (lf 83571340410904) (lf 14027071633) (lf 14027071633)) (node (lf 96768634421388) (lf 6124985639985762959368) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728707) (lf 1071944679626932256) (lf 1728707) (lf 1728707)) (lf 3277083)) (node (node (lf 48930482233353) (lf 1053954470104891432) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416630936) (lf 7674737322161552801800) (lf 12416630936) (lf 12416630936)) (node (lf 122060489244826) (lf 7674701315354766327856) (lf 122060489244826) (lf 122060489244826)) (lf 3490133))) (node (node (node (lf 1089541) (lf 11543830572) (lf 1089541) (lf 1089541)) (node (lf 14966579355) (lf 13422805064) (lf 14966579355) (lf 14966579355)) (node (lf 13893165251) (lf 6125039689778361270292) (lf 13893165251) (lf 13893165251)) (lf 131407411962027)) (node (node (lf 112710479093893) (lf 9060728952) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322024707295297670) (lf 8412670170690432434248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 7674737329858134196246) (lf 114362968260748) (lf 114362968260748)) (lf 210015244632126)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 7674539163777948139528) (lf 11745452199) (lf 11745452199)) (node (lf 14564352199) (lf 7969759141945038684196) (lf 14564352199) (lf 14564352199)) (lf 3195179)) (node (node (lf 101715094446217) (lf 109962706092076) (lf 101715094446217) (lf 101715094446217)) (node (lf 483357) (lf 6493920523659648335884) (lf 483357) (lf 483357)) (node (lf 6913024067) (lf 1071961177267748926) (lf 6913024067) (lf 6913024067)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 14227767303) (lf 11074183301) (lf 11074183301)) (node (lf 10805813401) (lf 125358956118106) (lf 10805813401) (lf 10805813401)) (node (lf 119311039013063) (lf 7010555462912068419604) (lf 119311039013063) (lf 119311039013063)) (lf 69826438324327)) (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 1026932873280389196) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 828753601236353050) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 117108525670533) (lf 1026906485403975708) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 828753600028393480) (lf 1466419) (lf 1466419)) (node (lf 999917878626533526) (lf 828755801064947750) (lf 999917878626533526) (lf 999917878626533526)) (lf 3244349)) (node (node (lf 85232590831888008332066826) (lf 900814490990870572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 7674539165976971395084) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848296484) (lf 936853181466968126) (lf 195719848296484) (lf 195719848296484)) (lf 3408241))) (node (node (node (lf 79791760533807327459983364) (lf 917515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12013854883) (lf 15704457322) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7969930269934786052116) (lf 58829979623499) (lf 58829979623499)) (lf 202317723713584)) (node (node (lf 3288473613) (lf 7822257240352062128152) (lf 3288473613) (lf 3288473613)) (node (lf 3020251173) (lf 125352782200932) (lf 3020251173) (lf 3020251173)) (node (lf 114912791199944) (lf 7305703374689027883040) (lf 114912791199944) (lf 114912791199944)) (lf 3195157)) (node (node (lf 10268893331) (lf 14630469672) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 855785093397463048) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 891803990382641190) (lf 14564368585) (lf 14564368585)) (lf 3260743)) (node (node (lf 1286173) (lf 94566053969964) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 7010555458514021908492) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 130857453862980) (lf 131407277777095) (lf 131407277777095)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 1946378261) (lf 112162400469046) (lf 1946378261) (lf 1946378261)) (node (lf 1017928978064261315) (lf 101164465553420) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143526599) (lf 8781623065464292442182) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 110511187435657) (lf 1032199) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351717) (lf 7822257256844736544822) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 6493974572352735019030) (lf 113813212455107) (lf 113813212455107)) (lf 811091)) (node (node (lf 3288604689) (lf 900803496411463704) (lf 3288604689) (lf 3288604689)) (node (lf 3288702989) (lf 128651317149802) (lf 3288702989) (lf 3288702989)) (node (lf 114912656949392) (lf 122058140024864) (lf 114912656949392) (lf 114912656949392)) (lf 3211543)) (node (node (lf 6715326495144419672198) (lf 983080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 122058139828232) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1044949473899970598) (lf 1794139) (lf 1794139)) (lf 3195211))) (node (node (node (lf 1138823) (lf 83571944439832) (lf 1138823) (lf 1138823)) (node (lf 2214846487) (lf 12483166266) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 1071984264059142156) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 128108541542600)) (node (node (lf 80999653353768227677749252) (lf 116557293224020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811084653856798556166) (lf 1053942376416755766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 891813891356016662) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647)) (node (node (lf 1812111379) (lf 7527046286976412385308) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 7674512142180183867400) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1044949473497317408) (lf 48933972254741) (lf 48933972254741)) (lf 3277089)) (node (node (lf 84122774184073) (lf 1053968763756265512) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834533905444192282) (lf 999913475612999688) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610177917086) (lf 972874282441408560) (lf 122610177917086) (lf 122610177917086)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 1026915279751708683) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 128656551526476) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 7674566191972782178324) (lf 44535120453701) (lf 44535120453701)) (lf 130857655943338)) (node (node (lf 7527046280383705464964) (lf 10200875032) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1333091880732508196) (lf 1026930674257133640) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 8781587010278994346006) (lf 5436465223) (lf 5436465223)) (lf 3260675)) (node (node (lf 46731190509587) (lf 7527091322972686172188) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 720650711733633032) (lf 16040583343) (lf 16040583343)) (node (lf 16577667271) (lf 7969786163542802956324) (lf 16577667271) (lf 16577667271)) (lf 3391789)) (node (node (lf 119309428072601) (lf 126455380754476) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823216705567) (lf 7453151215494289850380) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 936857586492899398) (lf 15369789603) (lf 15369789603)) (lf 3457383))) (node (node (node (lf 319495) (lf 14630469643) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 14630764634) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147913) (lf 972878684514615316) (lf 128106595147913) (lf 128106595147913)) (lf 110621361578709332299202606)) (node (node (lf 1695883) (lf 125354526933016) (lf 1695883) (lf 1695883)) (node (lf 129205167055019) (lf 1026937271729553492) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434569) (lf 6493992592248802672672) (lf 62127843434569) (lf 62127843434569)) (lf 3260685)) (node (node (lf 954848892909928580) (lf 918828887084204072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 7969741112153366380552) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1044931881713664038) (lf 1777753) (lf 1777753)) (lf 3309887)) (node (node (lf 102814874558611) (lf 918828890037256236) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819243169) (lf 7305631306099873546252) (lf 12819243169) (lf 12819243169)) (node (lf 15369781412) (lf 936857579513495620) (lf 15369781412) (lf 15369781412)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 85771235328007) (lf 155659) (lf 155659)) (node (lf 1946329101) (lf 126456051843126) (lf 1946329101) (lf 1946329101)) (node (lf 55531042021443) (lf 122058139861004) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 1071984268219891786) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900803497552822404) (lf 954863185621057590) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 55528088969221) (lf 900819989488533558) (lf 55528088969221) (lf 55528088969221)) (node (lf 129206375243971) (lf 1044923084546768918) (lf 129206375243971) (lf 129206375243971)) (lf 2023635)) (node (node (lf 10805715085) (lf 954846691403137048) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 5903588682303826657288) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 7305766425083811184672) (lf 6107586627) (lf 6107586627)) (lf 3326231)) (node (node (lf 48929945346069) (lf 900822184887795752) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 7305766411889671651336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 190221619118106) (lf 1044931881982099498) (lf 190221619118106) (lf 190221619118106)) (lf 3457357))) (node (node (node (lf 1204363) (lf 954848891969896476) (lf 1204363) (lf 1204363)) (node (lf 4228112407) (lf 116561655005256) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 1044917586854330388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1925227)) (node (node (lf 86321394720901) (lf 1053968765970890854) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617059360931) (lf 8486421110491804434490) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495239061920104516) (lf 127555698081814) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 206716307161176)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 828744803935240200) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 127558248300576) (lf 119311307530389) (lf 119311307530389)) (lf 3211559)) (node (node (lf 101715631349911) (lf 128650914381864) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 1071984263790706696) (lf 102816351084699) (lf 102816351084699)) (node (lf 193519952724000) (lf 7969930285327948841008) (lf 193519952724000) (lf 193519952724000)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 4630683653) (lf 4630683653)) (node (lf 2214830097) (lf 119860995244116) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 8781370836397368541204) (lf 44535120453641) (lf 44535120453641)) (lf 62129856929895)) (node (node (lf 647185) (lf 94568200896536) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 1053952271484534856) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1071984264730230806) (lf 7449731143) (lf 7449731143)) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 8486340029205837201436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695639569) (lf 1044923083607244808) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967005335) (lf 127555698196516) (lf 14967005335) (lf 14967005335)) (lf 3309873)) (node (node (lf 7969822186296669536392) (lf 11543756844) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732696719070564040734) (lf 1044916486805815308) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442819) (lf 972891881070067792) (lf 15772442819) (lf 15772442819)) (lf 3457387))) (node (node (node (lf 1368199) (lf 15436177510) (lf 1368199) (lf 1368199)) (node (lf 3422871587) (lf 15301804132) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906121) (lf 891794094777991188) (lf 128107668906121) (lf 128107668906121)) (lf 131407344877742)) (node (node (lf 1433759) (lf 10201530392) (lf 1433759) (lf 1433759)) (node (lf 8633913991695816810634) (lf 1053958868554301524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965261) (lf 6494001599448057430048) (lf 7583965261) (lf 7583965261)) (lf 3211535)) (node (node (lf 30238650327059) (lf 94565516541992) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 828759097586614280) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 909828290939273254) (lf 66526426865737) (lf 66526426865737)) (lf 3195205)) (node (node (lf 120409073901723) (lf 954857687056285740) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 7969732107153134878732) (lf 1515697) (lf 1515697)) (node (lf 61029808136231) (lf 972888576092618820) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 10200743943) (lf 548883) (lf 548883)) (node (lf 88521223348365) (lf 12214845494) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 1071933684510654476) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 127558248759384) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 221195) (lf 102263642062906) (lf 221195) (lf 221195)) (node (lf 94569074278532) (lf 8486457137089800208438) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 7453232285785140805654) (lf 129207314800843) (lf 129207314800843)) (lf 1728691)) (node (node (lf 11879456905) (lf 1035911485635477528) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470564) (lf 5682263782215928414216) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 936836688792551456) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 18143619751945) (lf 1053944574500093992) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 936823494653018120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 122058140155952) (lf 122610245001371) (lf 122610245001371)) (lf 3342673))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 14966595743) (lf 128656283091016) (lf 14966595743) (lf 14966595743)) (node (lf 13893181639) (lf 693635711039127572) (lf 13893181639) (lf 13893181639)) (lf 1630363545429098538)) (node (node (lf 112710479126669) (lf 128652189565034) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583015338118) (lf 1026922978078392378) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 891795194289618966) (lf 114912724082829) (lf 114912724082829)) (lf 210015244697710)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 7969669054559328321544) (lf 11879702695) (lf 11879702695)) (node (lf 14295908500) (lf 7969741127546529169444) (lf 14295908500) (lf 14295908500)) (lf 3326247)) (node (node (lf 119309428007063) (lf 8456699944) (lf 119309428007063) (lf 119309428007063)) (node (lf 102816283967642) (lf 6051198665889813790732) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778806339) (lf 972881985465417790) (lf 6778806339) (lf 6778806339)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 13422362635) (lf 11074084997) (lf 11074084997)) (node (lf 10805829789) (lf 14227996756) (lf 10805829789) (lf 10805829789)) (node (lf 48933166948361) (lf 6494001592850987663380) (lf 48933166948361) (lf 48933166948361)) (lf 69826572574823)) (node (node (lf 81605370723245044590002182) (lf 774702706844860440) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 109959619477576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 720660607338283034) (lf 16040730831) (lf 16040730831)) (lf 3211529)) (node (node (lf 86321931657349) (lf 8412670146501176623132) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702701) (lf 7674584199774221926408) (lf 11879702701) (lf 11879702701)) (node (lf 16577716375) (lf 1044949473765752868) (lf 16577716375) (lf 16577716375)) (lf 3522871)) (node (node (lf 50031738724379) (lf 7527109346167288709164) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 828747003226963980) (lf 12819292335) (lf 12819292335)) (node (lf 195719848542276) (lf 15571075256) (lf 195719848542276) (lf 195719848542276)) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 15704612970) (lf 22541666230281) (lf 22541666230281)) (node (lf 12013838499) (lf 15436021862) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7674737328758622568468) (lf 1663051) (lf 1663051)) (lf 1076488969238724782)) (node (node (lf 1187857) (lf 8486322012608304431128) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 116556689178708) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 7305676353091263610912) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326223)) (node (node (lf 10256632915856673923078) (lf 13422362664) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015777091763) (lf 7674638242969750470664) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901657) (lf 127555698212902) (lf 8120901657) (lf 8120901657)) (lf 3162439)) (node (node (lf 8043618172539944263818) (lf 1035922479812231212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 828755799320117260) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 1071971067906097220) (lf 128108608643271) (lf 128108608643271)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 837753102634795032) (lf 1138821) (lf 1138821)) (node (lf 86321998758028) (lf 119859250413626) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926681079912863791333380) (lf 7969930265536739541004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870067985174806694)) (node (node (lf 1269899) (lf 109960223457352) (lf 1269899) (lf 1269899)) (node (lf 125355869642884) (lf 981884781841825846) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478226456714) (lf 7305703369191469744150) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147495)) (node (node (lf 14027202705) (lf 10469310492) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 6493920521460625080328) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 7453376406470775062560) (lf 1728659) (lf 1728659)) (lf 3293467)) (node (node (lf 10330573015638421454868) (lf 112157702848552) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1531963) (lf 7969885227341442498568) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 7969849220534656024624) (lf 122060489179290) (lf 122060489179290)) (lf 3277145))) (node (node (node (lf 872488965) (lf 11543085067) (lf 872488965) (lf 872488965)) (node (lf 12819095703) (lf 116561923440716) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 6493974571253223391252) (lf 15503777987) (lf 15503777987)) (lf 131407411765419)) (node (node (lf 112711552835717) (lf 9329164408) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663461) (lf 8634031099575349706824) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758972044) (lf 7969885235038023893014) (lf 13758972044) (lf 13758972044)) (lf 3162371)) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 6051252706886319079432) (lf 12819226795) (lf 12819226795)) (node (lf 14564352151) (lf 1044928583044513828) (lf 14564352151) (lf 14564352151)) (lf 3244331)) (node (node (lf 119307280490633) (lf 112161729380396) (lf 119307280490633) (lf 119307280490633)) (node (lf 368669) (lf 828743704692031500) (lf 368669) (lf 368669)) (node (lf 6913024035) (lf 108863999754308) (lf 6913024035) (lf 6913024035)) (lf 3457381))) (node (node (node (lf 738671712145571973) (lf 14228185172) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805813393) (lf 126458467762266) (lf 10805813393) (lf 10805813393)) (node (lf 128107132035271) (lf 792714902841458708) (lf 128107132035271) (lf 128107132035271)) (lf 61030076833839)) (node (node (lf 1433745) (lf 109961363914776) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 1026932873683042380) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 936849887898239002) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 702645114753925252) (lf 1035913684658733084) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959873587) (lf 747672309497905160) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621060246) (lf 828759099599880230) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3309885)) (node (node (lf 85232590957989897410068490) (lf 900814491527741484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 6125039685380314759180) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474425509) (lf 7674737351848366751806) (lf 128108474425509) (lf 128108474425509)) (lf 3441009))) (node (node (node (lf 79791760605864921497911300) (lf 1138800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15235080355) (lf 15704506474) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 999913476418306068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1657386792661942320)) (node (node (lf 5435957261) (lf 8486340027006813945880) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 1053968764695822438) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 7969786161343779700768) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227925)) (node (node (lf 10671562903) (lf 15301640232) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091735) (lf 101164197117960) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368537) (lf 936839987327434790) (lf 14564368537) (lf 14564368537)) (lf 3293511)) (node (node (lf 18143888236565) (lf 94566456623148) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 792710504794947596) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 7969930297422576746566) (lf 131407277777063) (lf 131407277777063)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 1946378253) (lf 116560447045686) (lf 1946378253) (lf 1946378253)) (node (lf 46734143692867) (lf 891813890684928012) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 1071984267951456326) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 684626317392527492) (lf 1106046) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528088969251) (lf 837769593765707830) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410416455883) (lf 828750302432985110) (lf 120410416455883) (lf 120410416455883)) (lf 811059)) (node (node (lf 5436088337) (lf 918817894384107544) (lf 5436088337) (lf 5436088337)) (node (lf 3020201997) (lf 8456700016) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 127555698163744) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 1253401) (lf 1032232) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 127555697967112) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 1044953871946547238) (lf 50033349713947) (lf 50033349713947)) (lf 3244363))) (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (node (lf 4228128799) (lf 12483231802) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 6493929535256949604372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108541542600)) (node (node (lf 81000833945388945089052676) (lf 116556688949255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120682653817520134) (lf 1053942376819408950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 936849887629803542) (lf 44535388921869) (lf 44535388921869)) (lf 2023655)) (node (node (lf 1812127763) (lf 7822194192156302082076) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 7969660047360073564168) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 8781587015776552484896) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293473)) (node (node (lf 101715094462613) (lf 126451354222632) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911276715) (lf 1044949471886704648) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973352481) (lf 7674737344151785357360) (lf 5973352481) (lf 5973352481)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 94567329103916) (lf 2483134469) (lf 2483134469)) (node (lf 2214846493) (lf 13691125836) (lf 2214846493) (lf 2214846493)) (node (lf 48933166964805) (lf 7969714097152671875092) (lf 48933166964805) (lf 48933166964805)) (lf 129207784521898)) (node (node (lf 7527046286980976582794) (lf 837753097467265048) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1333088032240467976) (lf 8634112164368642523208) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449747535) (lf 1044953870872805398) (lf 7449747535) (lf 7449747535)) (lf 3318163)) (node (node (lf 46731190542357) (lf 8486322014807327686684) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 7305631303900850290696) (lf 1450033) (lf 1450033)) (node (lf 14564253847) (lf 1044931881579446308) (lf 14564253847) (lf 14564253847)) (lf 3178801)) (node (node (lf 119309428007049) (lf 128654404042796) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216672815) (lf 7674512144379207122956) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772475619) (lf 972886383511928902) (lf 15772475619) (lf 15772475619)) (lf 3359083))) (node (node (node (lf 581639) (lf 14630871130) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 122058139926548) (lf 128107668971721) (lf 128107668971721)) (lf 131407411994831)) (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 8634112170965712289876) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965263) (lf 828752502127362080) (lf 7583965263) (lf 7583965263)) (lf 3293453)) (node (node (lf 954848893111279748) (lf 954857684640038952) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550824099) (lf 1044926382142177288) (lf 12550824099) (lf 12550824099)) (node (lf 5973385289) (lf 855785095410728998) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 120407060603027) (lf 918828890439909420) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564849) (lf 7674566187574735667212) (lf 1564849) (lf 1564849)) (node (lf 15571132580) (lf 972886377069330500) (lf 15571132580) (lf 15571132580)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 9060024331) (lf 286731) (lf 286731)) (node (lf 88521223397525) (lf 128655075131446) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 127555697999884) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 1044953874765119568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900803498022609030) (lf 100064618807350) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10773096719422698307588) (lf 8633995060882726027318) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314784459) (lf 828752501456273430) (lf 129207314784459) (lf 129207314784459)) (lf 2023603)) (node (node (lf 11879456909) (lf 954846691940007960) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 630578719186059272) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 7674701306558673305632) (lf 6107586579) (lf 6107586579)) (lf 3424537)) (node (node (lf 18143619768329) (lf 918836583665713192) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 7674701293364533772296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 127555698245674) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125))) (node (node (node (lf 1335435) (lf 327687) (lf 1335435) (lf 1335435)) (node (lf 10805829787) (lf 119860189937736) (lf 10805829787) (lf 10805829787)) (node (lf 113812943986883) (lf 6125012668180596998164) (lf 113812943986883) (lf 113812943986883)) (lf 61030076801099)) (node (node (lf 95117487743109) (lf 126453166243942) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875298467) (lf 918836587021303866) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 1071957876451164182) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 25233924214)) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 675614715459846152) (lf 7449468967) (lf 7449468967)) (node (lf 14497259730) (lf 1071984265401319456) (lf 14497259730) (lf 14497259730)) (lf 3227943)) (node (node (lf 119307817394327) (lf 128651317035048) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466155454634) (lf 5534689831825006821388) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 1044953872617635888) (lf 1859683) (lf 1859683)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 12482723851) (lf 4630814725) (lf 4630814725)) (node (lf 2214797329) (lf 125358553464916) (lf 2214797329) (lf 2214797329)) (node (lf 48933166964745) (lf 6125057704176870785044) (lf 48933166964745) (lf 48933166964745)) (lf 69826572574827)) (node (node (lf 385055) (lf 7379472332187444281368) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 1053952272424058952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 6125039693076896153626) (lf 14027448523) (lf 14027448523)) (lf 3547567)) (node (node (lf 86321931657363) (lf 7822320292945868685340) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 828752500516749320) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161600663) (lf 1044939578160955428) (lf 14161600663) (lf 14161600663)) (lf 3359031)) (node (node (lf 7969822190145161576584) (lf 7527091331768779194412) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 8781316788803793485836) (lf 12819325111) (lf 12819325111)) (node (lf 15772442787) (lf 127557308973136) (lf 15772442787) (lf 15772442787)) (lf 3506539))) (node (node (node (lf 1630343) (lf 15704342535) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 15301853284) (lf 6644097059) (lf 6644097059)) (node (lf 972891882211819656) (lf 936830091722784788) (lf 972891882211819656) (lf 972891882211819656)) (lf 1076488969238724782)) (node (node (lf 1695903) (lf 10201579544) (lf 1695903) (lf 1695903)) (node (lf 8633913990596238000266) (lf 1053958869091172436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436448785) (lf 828753601639006240) (lf 5436448785) (lf 5436448785)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 94566053412904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 792708305771692040) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 936849888703545382) (lf 66526426865689) (lf 66526426865689)) (lf 3227973)) (node (node (lf 120409073868947) (lf 954857687458938924) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515681) (lf 1044925282898968588) (lf 1515681) (lf 1515681)) (node (lf 13208400242012121219142) (lf 972891874627551300) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (node (lf 720662262378037388) (lf 109963645616186) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150469) (lf 7674737324360576057356) (lf 55530505150469) (lf 55530505150469)) (node (lf 8781695141208057757862) (lf 1071984269159415896) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 352267) (lf 954873077803057159) (lf 352267) (lf 352267)) (node (lf 125355869642914) (lf 954863184077553718) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 7674593214670058078230) (lf 129207314768067) (lf 129207314768067)) (lf 135255098540210)) (node (node (lf 14026940553) (lf 1053925883742339096) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470540) (lf 5903624711100845686792) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 972865486348386336) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 48930482233365) (lf 102262098051112) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653868811560468630) (lf 972852292208853000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 127555698294832) (lf 120410684874907) (lf 120410684874907)) (lf 3391829))) (node (node (node (lf 1597603) (lf 109955994943499) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 13422690376) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 7305604288900155785236) (lf 127007486189767) (lf 127007486189767)) (lf 1630363545428901930)) (node (node (lf 112711552868493) (lf 9060679792) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981061849222) (lf 7822338331533634011208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13960323274) (lf 936831191234412566) (lf 13960323274) (lf 13960323274)) (lf 1720444884563640382)) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 1044917586049024008) (lf 12819243183) (lf 12819243183)) (node (lf 14497259668) (lf 1044926384021225508) (lf 14497259668) (lf 14497259668)) (lf 3457321)) (node (node (lf 88520954912905) (lf 100067101294636) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 6124985642184786214924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806307) (lf 122058542874686) (lf 6778806307) (lf 6778806307)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 13690830859) (lf 10000375941) (lf 10000375941)) (node (lf 10805829785) (lf 14228062292) (lf 10805829785) (lf 10805829785)) (node (lf 48933703852041) (lf 828753600833699860) (lf 48933703852041) (lf 48933703852041)) (lf 69826572574799)) (node (node (lf 1187979) (lf 774702707247513624) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 954875278705459276) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 7305631313796454940698) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 117108525703317) (lf 8486457122796149047324) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686289) (lf 7969732104954111623176) (lf 11879686289) (lf 11879686289)) (node (lf 16577519767) (lf 1044953871812329508) (lf 16577519767) (lf 16577519767)) (lf 3391803)) (node (node (lf 50031738740763) (lf 837764096207568940) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 693631312992616460) (lf 12819292319) (lf 12819292319)) (node (lf 195719848542244) (lf 130857454469230) (lf 195719848542244) (lf 195719848542244)) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 917511) (lf 40134926082057) (lf 40134926082057)) (node (lf 15235063971) (lf 15436071014) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 8781541973183208931348) (lf 50033081294923) (lf 50033081294923)) (lf 62129856716849)) (node (node (lf 1140957193) (lf 8633895965198249279512) (lf 1140957193) (lf 1140957193)) (node (lf 3288703019) (lf 116556689244244) (lf 3288703019) (lf 3288703019)) (node (lf 114912858317001) (lf 7010555469509138186272) (lf 114912858317001) (lf 114912858317001)) (lf 3391763)) (node (node (lf 10256632915856606773254) (lf 13690830888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 7969786148149640167432) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 1071957877524906022) (lf 66526426767385) (lf 66526426767385)) (lf 3211591)) (node (node (lf 8043618171440365453450) (lf 1035922480751755308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 7969759128750899150860) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643239) (lf 122060286918724) (lf 128108608643239) (lf 128108608643239)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 954846692946640920) (lf 1204357) (lf 1204357)) (node (lf 87971467526284) (lf 125356808634426) (lf 87971467526284) (lf 87971467526284)) (node (lf 97926681115941660810297348) (lf 8781587004781436207116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108608659657)) (node (node (lf 1400971) (lf 109960223506504) (lf 1400971) (lf 1400971)) (node (lf 1368103) (lf 1026920779055136822) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 7674638250666331865110) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147447)) (node (node (lf 7674638256168252833928) (lf 819740897712603164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 828743704423596040) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 7674737335355692335136) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 10330573015638421454856) (lf 116555749425192) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228341803) (lf 1044943974328483848) (lf 4228341803) (lf 4228341803)) (node (lf 120410617757850) (lf 1044939578966261808) (lf 120410617757850) (lf 120410617757850)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 1409359877) (lf 1409359877)) (node (lf 14966579351) (lf 119860458373196) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 828750302298767380) (lf 15503843527) (lf 15503843527)) (lf 129207851638955)) (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 954873079682203720) (lf 22542605918217) (lf 22542605918217)) (node (lf 13960323212) (lf 8781541974282720559126) (lf 13960323212) (lf 13960323212)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 10469900316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 6125039683181291503624) (lf 16040452267) (lf 16040452267)) (node (lf 14967054535) (lf 828759099465662500) (lf 14967054535) (lf 14967054535)) (lf 3260715)) (node (node (lf 119309428007061) (lf 116559775957036) (lf 119309428007061) (lf 119309428007061)) (node (lf 173726729863196) (lf 7010429357724455305228) (lf 173726729863196) (lf 173726729863196)) (node (lf 15504023779) (lf 114361557975108) (lf 15504023779) (lf 15504023779)) (lf 3506533))) (node (node (node (lf 1105927) (lf 14227767307) (lf 1105927) (lf 1105927)) (node (lf 10805780625) (lf 128657491050586) (lf 10805780625) (lf 10805780625)) (node (lf 114912455614601) (lf 7305703368091958116372) (lf 114912455614601) (lf 114912455614601)) (lf 69826438324303)) (node (node (lf 1695889) (lf 112160387203096) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 1035940072937799756) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 122058139975706) (lf 16040714439) (lf 16040714439)) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 11543085096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405331) (lf 7305658325498614562824) (lf 3691405331) (lf 3691405331)) (node (lf 1108004269683425430) (lf 7305703377987562766374) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3162431)) (node (node (lf 87421711769747) (lf 900814491930394668) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819308721) (lf 6493974566855176880140) (lf 12819308721) (lf 12819308721)) (node (lf 15571132642) (lf 7969885257028256448574) (lf 15571132642) (lf 15571132642)) (lf 3457393))) (node (node (node (lf 79791760605869320014209030) (lf 1106040) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12013887651) (lf 983152) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 8781587009179482718228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 202317723467824)) (node (node (lf 2214731785) (lf 7527172385566955733016) (lf 2214731785) (lf 2214731785)) (node (lf 3020251149) (lf 126451891175526) (lf 3020251149) (lf 3020251149)) (node (lf 941365585509941392) (lf 1044931881311010848) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277077)) (node (node (lf 12282175639) (lf 15435874344) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 891813890416492552) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 7674737338654227218470) (lf 14564270233) (lf 14564270233)) (lf 3342663)) (node (node (lf 18143888236557) (lf 94566456688684) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 7305703363693911605260) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 1044949476047454278) (lf 135805324288199) (lf 135805324288199)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 18143888187405) (lf 119858981978166) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530236715075) (lf 936849886958714892) (lf 55530236715075) (lf 55530236715075)) (node (lf 127008828350631) (lf 7969930299621600002122) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7379382255801213173892) (lf 1032203) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741763391493) (lf 7822320307239519846454) (lf 24741763391493) (lf 24741763391493)) (node (lf 129206509478091) (lf 7305631311597431685142) (lf 129206509478091) (lf 129206509478091)) (lf 1666396739890462770)) (node (node (lf 5436219409) (lf 8412670144302153367576) (lf 5436219409) (lf 5436219409)) (node (lf 11068262641749675245580) (lf 5460866824533992112136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 1071957877122252832) (lf 6107603027) (lf 6107603027)) (lf 3277079)) (node (node (lf 18143619768341) (lf 1035927976698888232) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 1071957875511640072) (lf 135802505322647) (lf 135802505322647)) (node (lf 190221619183690) (lf 828759099868315690) (lf 190221619183690) (lf 190221619183690)) (lf 3342667))) (node (node (node (lf 1335431) (lf 10469212171) (lf 1335431) (lf 1335431)) (node (lf 2080595991) (lf 12483280954) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 828744804740546580) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15638249672)) (node (node (lf 81000834017446539126980612) (lf 116557293273172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952419553286) (lf 100063612108854) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 972878684648833046) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943)) (node (node (lf 5570224147) (lf 8412490002516081475612) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 1044916486537379848) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 1044953871543894048) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195173)) (node (node (lf 119307280507029) (lf 126452293746728) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276699) (lf 8781587002582412951560) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623041104) (lf 7969885249331675054128) (lf 23623041104) (lf 23623041104)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 4630618117) (lf 4630618117)) (node (lf 2214846489) (lf 13691191372) (lf 2214846489) (lf 2214846489)) (node (lf 40136939708425) (lf 999887088138846228) (lf 40136939708425) (lf 40136939708425)) (lf 1071985919098699946)) (node (node (lf 7527046286980775231620) (lf 900803493189976088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1333091880732508168) (lf 1035937872975020104) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5302214727) (lf 8781623039076013375510) (lf 5302214727) (lf 5302214727)) (lf 3350935)) (node (node (lf 46731190509573) (lf 8633895967397272535068) (lf 46731190509573) (lf 46731190509573)) (node (lf 62125695688745) (lf 7674566185375712411656) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577667223) (lf 909828290805055524) (lf 16577667223) (lf 16577667223)) (lf 3211569)) (node (node (lf 7969714099905612644488) (lf 11543642156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732412989545260630046) (lf 7969660049559096819724) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 127556637884486) (lf 15504007363) (lf 15504007363)) (lf 3391851))) (node (node (node (lf 1122439) (lf 15301640203) (lf 1122439) (lf 1122439)) (node (lf 3422855203) (lf 128658162139236) (lf 3422855203) (lf 3422855203)) (node (lf 119311039013001) (lf 127555698065428) (lf 119311039013001) (lf 119311039013001)) (lf 131407411994799)) (node (node (lf 1433735) (lf 128653061865496) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 1035944470044786772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448841) (lf 7305649331493499338784) (lf 5436448841) (lf 5436448841)) (lf 3326221)) (node (node (lf 1237015) (lf 1035922479140667432) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 7305676339897124077576) (lf 12550824083) (lf 12550824083)) (node (lf 8120901717) (lf 101166210383910) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 120409073885339) (lf 8486457131592242069548) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 8781370831999322030092) (lf 1564833) (lf 1564833)) (node (lf 1892455) (lf 127556636950596) (lf 1892455) (lf 1892455)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 112159246352395) (lf 548875) (lf 548875)) (node (lf 88521223397517) (lf 12214730806) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 1044939576550342668) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 8781623070961850581072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 100064887242806) (lf 1138699) (lf 1138699)) (node (lf 125905692565667) (lf 918834387058524214) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1044925283570057238) (lf 120410416439491) (lf 120410416439491)) (lf 1859795)) (node (node (lf 14026940557) (lf 954846692342661144) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 7305541231908302716936) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 1044939577892519968) (lf 1745107) (lf 1745107)) (lf 3490073)) (node (node (lf 48930482233367) (lf 954865381221548072) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925142) (lf 1044939576281907208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 855785096081817648) (lf 122610245066955) (lf 122610245066955)) (lf 3178833))) (node (node (node (lf 1597579) (lf 1105960) (lf 1597579) (lf 1597579)) (node (lf 10805829783) (lf 125357748158536) (lf 10805829783) (lf 10805829783)) (node (lf 13490512067) (lf 6493947549655459119124) (lf 13490512067) (lf 13490512067)) (lf 61030076604459)) (node (node (lf 112709673787525) (lf 126452897874022) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875364007) (lf 8486457139288823463994) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 7305766419586253045782) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 206716307161176)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 7305586267904576503816) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 828753601907441700) (lf 118761551708308) (lf 118761551708308)) (lf 3260711)) (node (node (lf 101715094462601) (lf 8053981224) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466155454618) (lf 5682263784414951669772) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 8781623053369664536624) (lf 6913040483) (lf 6913040483)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 9463472261) (lf 9463472261)) (node (lf 10625473221738958618640) (lf 126458065109076) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852101) (lf 6493992585651732906004) (lf 48933703852101) (lf 48933703852101)) (lf 62129856929871)) (node (node (lf 647199) (lf 7822194189957278826520) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 109959216758856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 6493974574551758274586) (lf 14027448519) (lf 14027448519)) (lf 3383707)) (node (node (lf 117108257235091) (lf 900805695434719260) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 7305649318299359805448) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577716423) (lf 7674755351953225105444) (lf 16577716423) (lf 16577716423)) (lf 3408183)) (node (node (lf 7969822190145161560200) (lf 819749697698054188) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325103) (lf 8781325796003048243212) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 127557845844056) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244399))) (node (node (node (lf 1122313) (lf 15704580202) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747592) (lf 972858889278619668) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 131407344681134)) (node (node (lf 1695919) (lf 7527091320773662916632) (lf 1695919) (lf 1695919)) (node (lf 8633913991695749628042) (lf 1053958869493825620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965257) (lf 7305658338692754096160) (lf 7583965257) (lf 7583965257)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 12214255656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437512784544503578662) (lf 7305703361494888349704) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901705) (lf 972878685722574886) (lf 8120901705) (lf 8120901705)) (lf 3260741)) (node (node (lf 6862900449933387776138) (lf 1026915280557473836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1450145) (lf 828753600296828940) (lf 1450145) (lf 1450145)) (node (lf 13208400242012121219110) (lf 122059749982276) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10200743947) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87971467575444) (lf 112162668904506) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042021381) (lf 7969885229540465754124) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076843046387410583718) (lf 130857454780526) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 614411) (lf 1035937874518523976) (lf 614411) (lf 614411)) (node (lf 1026915284114751620) (lf 954863184614424630) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 828759098526138390) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543)) (node (node (lf 11879587985) (lf 83570937692184) (lf 11879587985) (lf 11879587985)) (node (lf 95119165653132) (lf 6051198663690790535176) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794259) (lf 122056528658464) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 48929945329673) (lf 102263037575208) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 127552476184584) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244874) (lf 1071957878195994672) (lf 122060489244874) (lf 122060489244874)) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 128652189450280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 13422755912) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 7674539170375017906196) (lf 15503794375) (lf 15503794375)) (lf 1630361895557480490)) (node (node (lf 95118293049477) (lf 9329115248) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531652230) (lf 918844283200045128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968260748) (lf 1071939182068793366) (lf 114362968260748) (lf 114362968260748)) (lf 210015244697662)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 5903651732698609958920) (lf 16040468655) (lf 16040468655)) (node (lf 14967054547) (lf 828755800930730020) (lf 14967054547) (lf 14967054547)) (lf 3162411)) (node (node (lf 119307817394325) (lf 102266124582956) (lf 119307817394325) (lf 119307817394325)) (node (lf 483373) (lf 6272559594774731063308) (lf 483373) (lf 483373)) (node (lf 7181492323) (lf 127556101013566) (lf 7181492323) (lf 7181492323)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 14228111444) (lf 88521223381137) (lf 88521223381137)) (node (lf 12101460473106039078920) (lf 1044926382947483668) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 69826572574767)) (node (node (lf 1187975) (lf 100065759117336) (lf 1187975) (lf 1187975)) (node (lf 129204361732267) (lf 954875279242330188) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 7674566195271317061658) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 117108257235077) (lf 954848890426392604) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318457409680) (lf 1044925282630533128) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568621060294) (lf 1071984265669754916) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3178813)) (node (node (lf 85231410240267290920763402) (lf 7527172396562072010796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 7305604284502109274124) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603336999258325028) (lf 891817184522174526) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375473))) (node (node (node (lf 79790579942186610048679940) (lf 1106032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11476983971) (lf 15704391786) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 7674755343157132083220) (lf 58829174317131) (lf 58829174317131)) (lf 202317723713616)) (node (node (lf 2214731789) (lf 819738702581776408) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 1035953267077333092) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724066449) (lf 792721499911225376) (lf 114912724066449) (lf 114912724066449)) (lf 3178773)) (node (node (lf 100615582834835) (lf 14227767336) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 1044931879700398088) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601361141784) (lf 1044939578295173158) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227975)) (node (node (lf 8043618172539877081226) (lf 1053936879261270060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 1044928581433901068) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 127557845057604) (lf 135805726957799) (lf 135805726957799)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 981868290710913048) (lf 1335429) (lf 1335429)) (node (lf 1302559) (lf 126456320278586) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1044953870201716748) (lf 1630279) (lf 1630279)) (lf 128108541542600)) (node (node (lf 1663115) (lf 1035940073810214988) (lf 1663115) (lf 1663115)) (node (lf 56628540153895) (lf 1035927978309894198) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 7969786155846221561878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800679)) (node (node (lf 1204243) (lf 837755296490520604) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 666607516205088776) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8781541979780278698016) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 10330573015638421438472) (lf 116556688949288) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4228341787) (lf 7674755336560062316552) (lf 4228341787) (lf 4228341787)) (node (lf 14967070927) (lf 891809487940780080) (lf 14967070927) (lf 14967070927)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 918828887084204043) (lf 2483101701) (lf 2483101701)) (node (lf 14966841503) (lf 125358016593996) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 720657308803399700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 130857656139978)) (node (node (lf 6346382602072256233604) (lf 7822122132363240767512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786663433) (lf 954873080219074632) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8781559988681230073878) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 1220629) (lf 10469965852) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 6493974564656153624584) (lf 12819226791) (lf 12819226791)) (node (lf 16577716441) (lf 7305703376888051138596) (lf 16577716441) (lf 16577716441)) (lf 3309867)) (node (node (lf 101715631349897) (lf 119858310889516) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 666609715228344332) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 118759604551748) (lf 15772459235) (lf 15772459235)) (lf 3359079))) (node (node (node (lf 73735) (lf 14228217940) (lf 73735) (lf 73735)) (node (lf 725166411895472272) (lf 14630649946) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128107668906183) (lf 101165002424340) (lf 128107668906183) (lf 128107668906183)) (lf 69826438291535)) (node (node (lf 1302667) (lf 116558433779736) (lf 1302667) (lf 1302667)) (node (lf 102816082649251) (lf 112158240014412) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 127555698114586) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 954848893111279762) (lf 837764092583575592) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550856883) (lf 7453232278088559411208) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568620961942) (lf 7453277330577507614758) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3211583)) (node (node (lf 102815008792731) (lf 8486421102795223040044) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308705) (lf 828750301761896460) (lf 12819308705) (lf 12819308705)) (node (lf 127558718603428) (lf 1044953873557159998) (lf 127558718603428) (lf 127558718603428)) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 983051) (lf 84122371432581) (lf 84122371432581)) (node (lf 15235113123) (lf 1032304) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 1044953870738587668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974947)) (node (node (lf 3288473609) (lf 7822320290746845429784) (lf 3288473609) (lf 3288473609)) (node (lf 3288703013) (lf 126452293894246) (lf 3288703013) (lf 3288703013)) (node (lf 114912791199888) (lf 891813892027105312) (lf 114912791199888) (lf 114912791199888)) (lf 3326229)) (node (node (lf 12282159251) (lf 15704342568) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 936849886690279432) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307448473) (lf 7674755353052736733222) (lf 119311307448473) (lf 119311307448473)) (lf 3457353)) (node (node (lf 2214830107) (lf 102266795671606) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 7969786150348663422988) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 999917877820325958) (lf 135805324288167) (lf 135805324288167)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p34348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d943c3408580a20212389c7f90e253dfe04880f9060201140514f7d8242061c0b64f7b813608e47b44f7980d608bc1be81829eef08bc0784f7584de0a5a7b9c17b0ab93dc621b855c8ddf019c029808881a71bbc0694f6f80a6391a7b6c46301113dae08d84cf01e13da608d8f6789a203c2380c701014d068e0c1801d1e2102160d180848dfb1f4437e4f658cea13ca7b1c0951dfd3d863b986d08d8b017c04b86c51ea93b8677080d29d730c9475c4ee38eea1e0e3fd87828eef027419880f08937027c24d46ed81a63b8c0b746e981a61ba437687f90fd21b443bb8079000e108a24fc09f093d26964d289a90cb226c27afc06b066603c27adc22901263d6a7aec36d0e613d6e092836d1dfd3d467a8849e9eb300ec0534f558982017c1fc8f549eaf017c7aac44b08493d3e7a780d29ea71e3c2794f51805203c27a7c6ed0daa01ea379c6f301a53d3602f818d02dd3d2e09581629e9318bc2404f27831a3c9a7a3c6e901a50a6e14d82a28fcb1ff43f286869dd309c418c4ec3831a03f415f831f0e63017c77487a70e620a8400880051d853ba602f86d90e123ba2770cee1054d3d1638287169d8f005c0698ec70d7d1cfe3d3873e9d9302747644f418452024c7a0476d8fd21db27a1c27106291df63b2877c9ccb084c7324f41878e075c3b187a70e351c0638080d29e7f015c1868f3d84e20a4a375c6eb01a53cee781824e9e7309bc76b4f3780be03d405180791e6b1b543704f33824a05b2166c3a105991f7603587dc9e63141c2924f2f812a0b32796cf1b1e570b0c794c7350fe51d563fe87549e4f017c07e8223049e05b438287208e7b1f4439e4f258f261d9437346e58e7e1e9c3724f238d321d4a790c8e714a2051449d4f1f86660ac239ac7df0e691b2e283856d0d951f7619987dc9e3b140c2d44f1b8d321ab278cc8030f3f1ff43cf4f178c92184a78ac5a90a061aba3f7c7f10fdd1bc637880d28f2b1ff43ca4f13846e0f6a3ffc8010ffe3a7237cc6f90ff61b4a788c11103520212787c4d301e13c3626f85a28d8f04243634f0b84de0a4a784c06904760dec0c1465f80c61bbc39780d30cbe0aa239bc7f90e6d39ae0298e6a9e0f09a42f582a89e0b1fa43964f038e421b563f486d49df7018c15f8efa9e0306341274eff80c2034c77181749dfb03b41ed4e5f80a2397a77dc03d00ed1b7e3fd86de9df3388c3da4ef78e561ce63fd87389dc33b843964eeb80c63baa394c22103fa034c05287018dd21fe436e46c78132013c05f46c58efa034c36386f28d7b1ca439886bd0d8a1b443bd87009deb1bb406947018e0201ea779c3f51de3034c21286ed1ddf1fa43bb4eed8e621e9c3bd4eeb84d20a8a774c077000605b2773c0531c851d1e051834d0dbe1fec3a34ee5813e13340784edf9dbe034a382c7e90e093b8e3828ee18fd21bb276fc6ef1cb605b23a5c6c50e951c06003842485171fe43804287850e0a2c4e04edd830a021276dc061007e03f40c68ed980ee3ad60698eb50da13b5e19f806b06f20ac276ac7d10e313b4e113816c9da30cfc1c84ecf8c3a0a62766c7f90e513b2e03380848e2b1fec38a4ec984e20bba3b9c7f90ee53b1e3fd86ea83e7026c0f94ec58256060a383c7070fa21cba761c16d00ee3b0638087f90da13afe3fd86f89ca7027c7294ebd8d8a1cc275dc8030f8f1ff43e3429b8e62034c36286f0852b0a5400f829a83ef026c0fb4eb984d20a820fbc13303ed3ade1a680d30e8a3ad63fc86e89d6701ac19f87dd84de0ac2045c06701151b2636487dc9d631a6436786b49d5f008401a82929d5b044c1ab4eab89c212d2754c09b03ed389634c8e248ea715bc2778e768d9b1b343a94ea784f209ec34a46cb8a4e1e6435786cb0fe93a9674986cf8d9e1ffa751c2490b513a860be83909d3f02cc25e4e9d8d321ada367c6cf0fd61aba74dc6990d5d3a6613a80369d2f09c474ac057052d3a4e35086b68e9b20043a64e918b4e3a3e3ca87fd0f553a36287857b02aa14ba745c43b08053a2628385268fcf1f9c343470f8d961c3a3cec8010f393a1e1d783b106ca0ba2742c0310066173a741c27f067a0ba2740c25b0166086273fc33b05cd39f619c82e89cf7123425a4e798d6619dc3ff88010fad39de3558e758b4e140e3f787f10f5913e627c80dd0a0539ce1398271076539c61d783b3013a09c419d82e89cdf15442a4813c9cdb019c08980849cd7019c235808a9cd304bc0ad4e3b87f638ea733c09f09aa0fec24f4e65834204ac0ad475d8ff21d72731c0dd01da097a730c06d0d4a10fa72fc067022206d40434e5d8ef2396e3e887069cb310fc72bc5f30bfa1a5272ac0e301d200da13ac27304ea1a522acc6a50ab201b426a843e9ca7135c24f4e5183861602727c0670232070423380869c9b137c0784e4b8d121a3c2ad4e49822208bc0d4825e9c8f044403381bf010939160db85809c87019c23480889c8313442804e3f80ce044c0444e3d866e19c271dc09f09aa125a2afc55f0d16156271cc23304bd38ce2678e329c6f08cc26885a29c6b019c267845d087d38ce22e85009c631a742b986ae9c5f09dc1734e2d8d5a1754715c7ed0f6f1ff43db4e2988f21632713c60d1c31389635686b50fd6388e40087fe9c4304ec0f84e1f8ade1ac270ec69d0d5d386e2898515006d386613b83390571) (ReplayFast.packedGroup 6 0x3a6a82bc7950f6e174c3418524a0ab144429950538d521582828c6a9071d413e287852ea09b1aa40be838ea0970b741d946358c9a18d2824c5bf0c7d411e2468596a08b1eac2d3504383ce1662820c7ed0d5d40fe3d587ad0f2a1fbc29386810d5d40f60ac8532a077170c2e08036a07313842d350378ace149c09f821d097a090c27085aaa06b14442cb503385ba1902818c1bd042d40be16e83aca05b1e2c3d1502b84e20ba2814c0970122408a813c097012a4072812c7ef0f91408e27584aca0431e8480fc7ef0d5d40762d8863687470d6c1e083a2a037141c2c64f1386760ea4789501980c61dec7778ebd1dea00341515017812e13243c05015803a0a4a38fc24f0e3e028a809c0590531404636f8774a01f10947b0807a97f30c8c1978bf8a01b08cc08c8f66a013010c03080f720121fa4805c28b0db9402610380a2a00f0c841e350058b8a18fa801c3210de21d8c1e3500181f2129c02380a69fff010422384251ffb3d8403c4ffb809e03027fcc59f1fef145c2cb4ff5846a04cc0f74ff38b2238827f8c0dd01b63e642e2866e9fdf14ec2cb4fed834a060a7f5c2251d893fa6115836d02d93f9e0c18541039d3f96096822d041a07ba7a6c32504d23d327f1c0fb008e12a40534fe183de07cc09d85969fbf014c23580889fbb119c0464f8b8b9a3e2a301c6030c121a527edc77d08453f66267843e9faf141c2c34fd588c2021a7e9c03b08a212a47e8c0791f9f3cd40524fcd80b204ac0d2815a9f9708f40c14fc982263df27e3c1af1e1200747654fc58b7e17727bec0511ef93f0e19b83569eef01a47bb4fc186523bd27dfc3a1064e1c4c39b8fbf00220b4a7dfc3a10452075a7dec35f07653eee1e880f09f730cd411f8f689f6f08fc7264fb58ce219bc7d9c5c50c893ec62bc8faf8a1e14b27d6c3f508451c7e36f871e9f57137c7cc4387870e0e0434a4e4d868639327d4c5bf0c893e9e37d86e09f4b1c4c0ec4fa38bb61a527d0c4a90149390e08a8e429f3f133c27d4f9d821614027cdc7810de61b443be807b000e108a7a9c7811ea53e661a186709f2f148c0a54e739ce60a4a7bec1b91d953de636a807a9e9303fc22a8f489edb014c7654f6b87ea10927adc23b1eb304ac0c14f578dc61c8c1274f4d81461b941674ed380ee3b047694f498cea131427941b5822206d47a3c0511d951d1e07c804506021d1a79bc11909f53c1e0c68ed287271aa41c6438b87161a341c94ee19dda10923a3c0910e8d1c0604887008537018c14d4edb80c63b8232fc32d0cbd1ca607b87289cb301b472c46c5898e1b1235ec0650d793b0e1118eda8ab315642ad4719864e1c62166c0950599200619083508ffb025c7a447fb86563d6a3fcc0651e0d1fc60488f368fd3088c7be47e780da3db23f1c06d1ed51f7e1118f4c8fab088c76147d389863d5a3e8c0911eb11f2e02c829280f7017c03d407780be01da03cc05f00f101f602f807c83af024c0eb42a180c60a82053c091014d0b3e04a82ce83b3024c0ec41db8126076a213c065084d1096032842481470244051447d812e11f2211c065084510ae032842a8853019421442a580c60a92154c06305510a8e03182a2854f018c153417580c205d20b7c06102dd05c6030817082e701840b9416d80c205b223dc09708f511fe04b847e814b024405240a9812202a23e2c4eb09550b4e04a82d28903025c24042d1812a0b42042c06901091f0e0d58f788f831fc43f347b98fe21f023a8c7f10ea11c363f8870c8f671fc43dc41298ffa04a23c4c7fd0f111d0e3fe87428d831fa436046fb8fd21bea3c0c7f91e8d1aee3fc86ba8ecf1fe43c047118ece1c423d8c7b30f611e963d987a48f331ecc3cc478d8f661e323dfc7df0f951eee3ef87c28f171f7c3c5477f8fbe1dfa3d3c7df0f751a1e40086868f3720043e2479390021efa3b2c7650fa91dc63b287928ed71d943b846f58f4e1bd23adc7a70fa51d663e8879a8e471f4439146bf8ff61afa3abc7fb0ed51c9e3fd87268d0f1f8c34343bd8eae0ef237ac75b07791b0e3ac83bc82531bd409440178d86005a360c6c1002d1afe35f80168d771aec00b4ec581fa017c7624f95874208a419383c69d73018c75c4ed3824a01847694f8d84423e327c9c109009e3b2a78fc06b1e3d3c460338f109d0702747414e7d813a39f273fc09d1cfd39a602c8e689c6704547194f918232390224bc09f092d031e04c80c6818702640614e2780d6389a158c06b0561126604f8498893b027c24e42b980d60ae215ac06b05690ace03582b2856f01ac15b42ef813a0bba173c09d05cd0ba604e82e885d702741754e2f813a38ba176c09d05d910fe036843e830701a40c1408780ce021a046c0670119030604c80c0817f026405f40c581320312044c0670111388604d8e2083e3026c0f841ef813607ba0fac09b03e938fe0298e3e9dcf04547734e1980d638627c7c069009e3c4279dc069045e06ac0c14ec59e7601da0d0c22f00d206847624f8d8126048c0fd81d69f17172c01b4f898a8a14b277dc0ff1df53e1e034822f0352060a7c2c32102060d320d1c069045e06a40d14719812a08a41d0871903ad3b76027810900ce3b72799c22900c60db479947198e320b4a7c1c5a30e7b145c2ce47198e7a1c623b1c7a70ec51cb639687e90ec13e0611587308f0f)) (q (ReplayFast.packedGroup 6 0x6401386190a022e8c5a98ba10532189c29f85db0c3518663248b1500da01ac30a8618a3972c54457844101d2035c03391cb037a22bc8e7c06701d2035c2208b150a022e828e6c0e901ae110403388af162a472e2808b7ea38b22bc22080e901ae14048e251c98b7a177a8e3c68f0d1215725bbcb7716c947160338b15050611045d291c38c52189c8e0c5bd0bc546ee2c985a28e53024c39448afa37622bc8db81bd102a01d441751bf86563d72457c8af089a111c58a844101d2035c2808dec915f22bc8dec56f10f922be58a844101d2035c03685011bf518668dc88ae8c2b18643448614a3772c5422080e901ae01b48dd850118e546ee58a8441088e460c63651b99cea1ac26dec4471b7946de58a84411f4e111c6de91b58882460a7d3c06d2306370a66ac2071f4d2f5e5eb8cd504022f8a5ebc20703f62f5a8d9c28b02d946c60368069190e062462051af8a1e14ca8d6c6990d6546ae246863e966f02f425e4b1589de21da589cf1d0d612c2e1fc847a96132c2458a8b0703fa2c4a584cb091616080459b4b09840e07ec58451a98fea090c3d885a89f4f02947d3814aa34f46745be51a5802a001480751a3808201e48d0c41b0eae1b4a8cfc5af0ba52c86225845118d52c7e5908443163d30f603480671879467622584511b753ffe1fa8ffe9abb01b4035806716ba34c669882c11ab92dd615d82bd16e9465e07480e500da01a48cb85a2a33701b4034850f0ab946663ab8418a32f145c2ae51959702063c5954c3d987a465458e806900ce061c595519580d230f40338b40987b30f40c68193184d30f661e81891909464e154870702e946460c68d02a0e341c43d44b7785762dda8c7c1e7042d45368a68814a31b063467f518b857e0af469e518980da01ac8c3c5bd0c2d461689c9044a30703a406b8500a30311ac046517f8dae1de42258423000e01e2803c225200d45f618f829a8d7b1af4151517b85de0d7c1d7517987ea1114211517784c645d619682a2a2e714b40b04f799ef21e428b8c04f0212021a8b7c76d0f0945b672a843ea2d7137421f51698c02437a8b3c6650b8a18422c8c5911d51428e75382b08dc70e8417b86e303ae000c00890a28dc71c6c76a873f0dc60b3400280a2a1470c748515165844e04940ba516388021a528b0c01f02b5457e2c98e3aa2bb0c94154515b842205928acc22b02e9455e2428ff8a2ab0424044515380b2178a8a8c219229f08740968ea8a29b20940a2885aa29701ac159802d01e145263f687b70ba5451e34d86aaa28b143c8a1c6a90d294506028808aa27f104489ec5b10ba544ee20785d2a0f341e434186810c623aec3595079a0f2161a89cc5650822415a89bc219042e01540615135891a12ea890c5bd224144ce3c687bca26316fc16b8640a25f1aa42ab505d8b624174318512d8b621ed43cd8630a257192c2db8630a25302f418a4fb3813e02747d95127868a19e2892cb591ace111c6b451199ab235ac3178d749b1f1ecc3ed4c97992e356c1b68d8e909f446442751239b1a303417b8d94a24318742ee4bf386022fca88fc2890bb144762748676a237027c04d859aa2330edc41e51179c461ad288ac0990056006c04d81610435444e32486b4986330f461881fd1775444604c801b013a00b414c8316a21f0fac886c099013a0c52885c0990136086a884c69d0d59441e3528f70a20b0f047125103851244062d885d4a1ff027c04d90faa1fb11e431b50fb8a22167287cc099013a0c5a87bc01b005a0a4a87ac03b00ed17c62f88694a1e7006c01682988d9b1b343fb50f18a0212e2877c09f01361cf279ac03b00f23cd43e850ed813243ae04d821897b3081c0fd8bd8a1d3038406a8356a1cf0ce413b82b2a1cb3b040b650e38666437a13ec27d04fe1a52870c095063a1bc286fc26f0565120626383f908563b8c24050dd823613fa86dc06304c61aea86cc4c907f217ac21550d78bd610a286ac19102e537d66fa85a51a2d434e086830b0185434611b83a903dd433e34f86b4a19b045c11880f0a197045c864c23301e1431e6df84511b9543161988309218709c41734f6d82223db2860cc0d0086319a3ffc7ff0fd542fe2d88e2ca17b141c2c450bb9c561ab2855c069215542e628b9042a16f16c42eb50b5a04a18ca859c67921631b243f950af9ffa108a856cbc703222eb2855c06d0abd42a608c810b1789429e2258428a1470bdc85150a580b20582851c0a30dca3cba850c60d0571427e317847ca13b3b5437180a4a1373cd40514f9780963e5a84cc09d067603c284bc6411ccd425619f82b08df3114c29186f900f1424e0908125175d1be637c814aa12304e4754508f8cea148c4f446ed80c21bb2846c22703ae3d140b7508b85ee09a479750898b8e421e35386948e5b0c9c134836d05521cb41e5508586aa02d418a5083863a099417982cea10303bc06e82b3003e022283fc67506a1417e26a905ea0fb0ea473f507b8c660efc16583aca0f31e9440487a30f7e1934318867f0d6541de08680c2a0eb0f341af83ac8cbb19743594ea587823a92839c0bd043941c671186b2a0df13ac73c506d853e3592835c5af0ba941a63db85d4a0cf145c2cc4165825a07ba0afc165003a057a832c64d0d69418e288852ca0c3043c27f505f87f610fa82ec5d320b71ecc3e450598fda) (ReplayFast.packedGroup 6 0xbba6faca23077224f26f7c9330772286263dc33d0cdd311e2b18c7b0b4a37d42918c4698f731ec6f752358d321a745095233943a0ee449b52319d363874509522f8aca159c51b522d94420ee449d4c7b8a4631ea915c5670ad223aa914c92f07722852371c3210dc53a963508ea49fcf08f47f34b1582062c528bfc10122fd41fe083907e8e5b08ac39646c582021b12202c4e10809393604c8e4ca3a301148e851e380c6478a83cc64d20f1435e26590d69f4303ec7d050cd866a4332846c1252119489e08d83569fa703ec7e942cd864e0b32400c10310011ff626487fc8ff30ca43fc47f180761fc2903c279240d46ee26091baa30307048c051b1847246c2912c23916f5478602191e0a1430d048504fc782263f1a3f4c0610fd11f9e08987e68fa303d43e84591847216427f4c5f51fd1455602791549fe708e47f94e838c723a0a717c3391c5d35066a080c3003e008417480ef0931488e2f586bca443079c2cd521f83ce48762cc921b8d260eca6a0c0db01ba0ba401a849896e3137c19e80f096a32dc45a882bf1a812dc615d82bd16e1486627585a6a42f079c8eb521584de0ac2909c35f071948463c687e0a41f15f42af520d851241aa905c333056d4826018801d05311ba63748001001e42ba903c3750569481613782b4a4071e040078422a403125c7d451ffa04a1aba8fec6910c2d47ee33e90b10d6147e607f86bca3ef1a4c1c84f0b80a63c2a8fac3f5084d47ce1798f84a34b136419e863b0cd91af68d286bca3e3137c8f7c23f0b454576134915ca3db01640b150b7882642da8f4c3bb139110162258404a3cf2b14564864b15992b16329864d1589479635385bd0c21426e01d909a8b2304ec2c84e4d80ce042472651db8e0e05ca7fdc04f08d24552493c26306560a82492c1091ff5248e4918927082624928ecc271052d475e288859882cb08e40b251cf8b9200da67fc69919fd46ee1fb84a308f546de1d983daa2d717e48b551b5822a11a40434e7d84ee39f284dc0f5213601da69fc37b1e2534c669882bf1a7d46060889180a363135c8dd51758b96122c31f51499236248414489368713027c034838907063a9c34a8401006d3fb609583771fd919ae13782b88cd319a4077866aa1170b7418947518ca61ad440287510f720dbc34285ee9fd31a243478ea71f4f0ccc1594f459e8a076a77dc44f0952011c26183f522f21dd43ab856908313446089918097c71a6c2d791490d59228e2b388208c3317ac8ba405d8c3201748da88a2962b081c5f148a380d2475c223844b1969186658a88a30c3211042c0813f235d33be67787f499ff1b3c3594b5384c62d4a679c74906992dee2c981f0968b088c08186ec96730a4c2f14b15a36a017467980671a2247644518b7b0c322c5467f81c3168a040c11181850242039403380251df63fa41b687090e0a1d8c3909007049e0e6c0fc81fb03de2ce277dc06707c22e326f3cf2f0e7e438268dc2070e3f03dc38f4d1187d62dea67fc06b00ce476c5ad4cf3a36a017422584470c32228c5bd81c3030a01ac6798d7b088e112c09083eb23d23682679c44700da1a1a451c44101d2035c28088a31f4e0172677c7b10b55228e30c813f239e413c2b288a299cf1a4c1ca4b7b80ce46dc8da8b7f00ba09b62218b7a80bb479402e806d088209b202ec3ed00b92f8e18080a2901f46bc72844059bce11446fe405d80da479c67f805d07d633e202ec61900da01a48f38c87024201ac677813f23ca46c407280251df60c7c368873705163fa4685805d03f210145f18bd721a207bc679839b2115101630c91e523ce01b402e81f9027e46c40358cef1df61b643a5831f057e03fc06b8019017e0bc41a6405d80da01a46438121027e46c40358cef1df61b443698ebf0dbe03fc01e805d029647b468e8d11081a101405291e317c633cc79f8ce721b6025c40784b31a3547b603684e108a21a1a8f3d1b523ce479430c819300da01ac0348b151afa32e46d2812123d147ae36c874b069947a677d86d105161f7a8f3c3eb236a01b458a8dc29a7f0af469f51e580ce01b42209183162a2e628f0c20723c1478e04a82690d7d478607b80a4914715bc45151df82961bec38b4cd5808603dc66a51dd8d1e14ca5a3d1af0b012d16036806716872d0c5a384431689476e2218b60a3b32db42218b72a3af01a40338b2d1663110c59851d5a16219da8e9c36d0fa9474618080a6a39b16f42ee51cb8fe61ac28e2c263054146f603680690d1e1a242b0517d8d261a342b04dbba2fa2df42298dbaa2fb11342228b7a9f4f111c2268eeb889637b2689c0ff057e0c7c3c086ed0da2000c03b4ba784d20a6a5d1c3251dd52e7e3ff8f1a96a70aec8be48af8efe115a343cd110896344a136d19d1f4d09ae136826b0d0d186622080e901ae019c58a88af0c32140459147198ef23bbc72d8ef5001605ba30cc8af162a110407480d700da019c30c8501173118668de91c5115e2c5422091cb239a1c648e885eb0c311c6622080e901ce039406b806b00d2019c0128019004e14045d18b6116622d4c5d08ba7214a14ac0ad853f03f22e9414c83990c4e176c2f386950b4619bc1b985830c562e342408b9f0b2618ec59c8b69024a09a438c51d181d2035c03580670a022d8230cc649162a22bc8e2844101d2035c036806b00ce))) (q (q (ReplayFast.packedGroup 6 0x18b43f2401783ae3b5400b531589ce39da457c023121a311c9b288af148e28dc5308a7908f210342738fd7205a12aa457d315147a28b45319363081a139c34c83970d5e23844bc87f300ea22ba98ad3670f424c5485e53678fde1ac29b2c0231476292c528925d88f249729b1d0751cfa4d861e6935f8d52484a9aec4eb26594d6e2a58694a10f16f4843535988f249f2810d02121794d1e2b48902a16b42d43564c47988e48bc2f18e730172016410d51bd8d421ad2623c1e72562311c8de85dca563008405c92aa988f311c8de92b0958315bc560490f8ae6243a993c34926454ac62f18f3d05264abe1b283ac8ea31a843a8526d8aca2a22623cc47237b078c0ef81e70136170c2e08e55237a4d1a623c3cd079e077c0f3809b0bc60a4c7598027006a4aac059821101e24c9c623843d256d311e31384f5096a46c423983e703ce008c9368c4724b949b623983bf03ce074401192af24ba49b494a92b10fda298c3cf901aa64f4c9c93784b4a45f1a442e1930a921b243451b856514a92436917856f1455240e481856512194c7e06f931ea1e3026404f80d501c643c29abd34507594d56013828105be03c29a9c09b005a4c2a9a8c1191d3d3e066538d6f170236446318db306560db40c480ff1f012a7e34c869d0d362a7a99cc50109692ce601a80210b822ce299ac56f11b54ace27584ef145139d62db864b0c65008e99c850f1d1a14b42b1857900464d3473a850f06be1aa498293352566026c9854e759cea4d045658a631492272c95684eb08f21fb43c491fb060612b273aca4514fe28d473a8e9aa68329dc5529272a3ab13a48ea40238a1e14cc01185dd0bc605649a883650525008e287853302b24d0401192b2a6a3143c29685790d2a1a9431352b38a1e14cc0ac81510b8617049598e5501ca46f62d191bca69f0cc40868356a69b29e45308a4708f249b294ace9b25294d2e1d783b1013a4d129a4c09b013a0ec29a3d345006e078c985534586ca0d9c01b534381de03741ab53418b824acc04c92aaa53b399c24d929d0ac14aae95584baa67f043c280533d85960ec299dc403006d4ce628881e7242e14cc0ac852d0a7e4cd49858691167139d62738e74a66f19348d6533586ca170c34a533388f241e2998c5631f5d4cbe326931d89d64c72867d1d51d35276627389d8a0f716dc32c907b219d4cb63268676a5cb1a041df86330b120b2c972532b82aa15fc29a52ed82aa4bb2959c68f0b8617049598532a653170c2de916c9c530744714532789a619a48908500a64b1f6c3f786aca64742cc78d53218ca619da98fc0eb047e3a1a98ed1d51e354c0e1659302a63709d4149531988ca140298bc1d10b1940de28390368baf41d41e685d699df33bc356531583a24b4a552c6990d3a2a92989c4ef0b4d4b46968893aa6234b644e1530f93960eec4a0419f80ea067a986c0b909794c2e1d983af06760ba2984c4e70b4d4c1e6b682bf16fd4c161af9144a6070efc1d853018d220eb28f4d1e9127d4bfe1448984a5fb38ac35552fb8d4a1a5297cc51125ef016429952f58f4220142c59267a4ce3a72979ce751d354bc685d913ca5df07441d952ed84b20872975c6590d3e1aca974c41320ad4b9e1448e2ca5cb07441d852e3828a23b2970c9bd077624ca96fc2cb20e91e36209878ca5bb007c78f52db877624aa96cc3bb12714b5e1dd89368f271e4c3f552d58b5e1a6c716516386be1a9c1c850b78b2a1a522ebce7d242512be25791330bad1f3634d86ac8f670ffc8b1478d8f921f343d9878d216e0c1425752d386be0f341d752d187762712967c05701814b361a28314a59710042e752c98d4a1842963c35f21114b161fd84d509314b0e1d6823703e14b0605d8314904f209c1dc884ca57f0ffc09d8e55093d4af6266852d0a26144424f52bb966e4ae62668500a4ff036c06e927ea56f1a9430d52b5813e386c29652b382a200da958d25b1d614abe53b8a7914f649e453752ad91da38c450952ab893e133425e52a982b614ca953c033093d4a9634c901ea54713bc2d552a180ba227244dc05d11354a7e8e185e4a53b03b40c150458f3e411294dc11501114a66019802102c14a5e05e8567206e1ac294ad14714e94a4e0188ea8a52313dc078528f8a3200da946c17d241d49b69368a7c8f371e6c3eb528b87561a52944c25101e14a1e200849ea06f1fb43fa87950f6240da942c3b912691ef63cc87bca507136419e927ea50309fc13885dea4ff0bbc01a849ea4bb292c92e8a50a3ff1a6c8ff912aa4fb1a642b390211fad49ee92f923fa47e201293cc6531d6149de1c79275846a04cc0f852738ea628ca938c1190a0149be26c866ea4bb497452b526d94c241e4540526b8fda1ac2934c5671c39499e1df81d1075d49963e392638fb219da930c4ef0ced497e34f86530d65497683c8a5295cb2bac3298ae4958f193432c8ac695cf193432c8ae6a4b7193432c8a70a4b300dc1b392578a361a5292ad0570fd93d4e0838f52a4a7431c5c0525180420a62927c5670a51493601380e705dd492e1aa83188a07140c35852498c962ba2923c7ff0d5d2b2e3268cfe958b2b1456552458c9a3ac2921c4f70979490614885e2a47f1fbc78d523d8ca6433a91dc22d01e1214602e8850a0b7416c2ea52398aca159c5615025a04a18d291bc2770672) (ReplayFast.packedGroup 6 0x26d456586991d1a16c40fc839b14be48c43f687eb0fea1e7c3f28e230f6221dc43d88e910f221d42868e9d25d619742d483c5044a29c412680d31daa075c2c58473207a3a2c01b50598f9241642b3905b1379416693487c90a160d7c1ac931f0b624ab434c911712f225dc28387e520b14ab6509869d25ce261294ed34d253949a63e4850b24d21a4c0f3859d0a66056423985b106be0d9c1b2924725fe4ab2981c35f141d4ab674690ef110a4ab495a80370fda15e424487b7147244ec52452ff8d324bfc357526983ce142c349859d08e61f241af9303139626f44da92ff24d14c0e3e492e50ace416e52b869920b54b9628587c906be4b945098699222e25ba972c7c90d3a4b9c4c28e2b0d3a4b9297fc7ed0fd61f1c711901d26063a72923c5630a591f264e487c91501473e352869517c7171c8e747a383ce0eba3d0d23f266d142e5f1850b0ae6159c3d088e71d1a29423d0c7a117c61a6428585730ace491c2b187a31d1a416e97389769c57193482d47a39f5e237a3d0cbe30a1615cc3d08e8d11d9142e7158be325fe4cf428588e71d1a294474d87658a0e499a285c69910da21c474d87eb0fea1fbc9338e230f624bd42858e9d0d6616a42d384c1065e093412386f30f0e1d943d152678fda1fac3cf8e2324ce162299eca7b25ff4bfc5f1931f93962b2c4e352ff97c64bfc34c8acb222e260297fc5b117c62614144878ca22f0a2488b52e78b624b9a972c5b125ce2602923c9bd1d1a232a810ce71077e0ebc0e890208f1b1e342ea4e2ba48e3a342cf8be3137e297447085731c55491e5f192470f4138ae4bc82891c55491e2cf8a5d0b6226fc34c92e712f139c634c924697c72a0453c89c90f93260c9c48a7c8b3f4d4c2cf47c18af2413a3d1c47d09d6128c5f186608f430be452b8a7b1396159c97f8e2a85f34e3c17c89c88b3f079c1d98e71261639f40f383b304fe00d41d783d12172145c2cf859d26aa3a0424c42f994aa1e8c1af83590d262a0453c8a110b621a8417c8a610a0e1f043d087c9100a4b9453e42f994f216c40f390430b3a4c7c2cf8473267a0be4523533d90fa220474080f114fa0f3c99e8eba8f4729549ca8a79150216c49c992d303a241d41658a61217a1e8c3df86330c9a29f29c9ca81142229849c981d1217a1e94404925d14f94e4e2d89392a72b2a0453c85b103ce4b4c508939387660b2c75d8a7ca72314642e392faa71319349c44f19a17a3c647494ebb8c9a497475d8632a71f008c53551cb8ece1b723c6c7a723950bf697487ec85f3104c3c6863705f20bf282dd05b0fb21edc3e3910105f24e0a715ce2b0d61379e18e8de6a22f1aac715ce2b220112be88b87d685fb0bf4257538d817208727a8c09f1ea14dfe0f3848926fe4d129c5c1d1042d46162b29184a7130a248808d8f20b54e1e97f89caa70b1a042c452e58b62193435c92e50d65416e2d8867905ea0bfc82d9382a0e341c42d453838b6218ca9c0c64b14e94dfe0a980b904354df614488c2a30b13bc8c2537b822208729bcc5b70d46192c2f7c29f0bdd4dde0d281ab042d4a4627a9290a1f7079c87d5375822202323dec4131e621ef42ec53738ab6157426d85a29bd710346f68deb094a30429b8c4e909554dbe10b821900aa05829b6c4ef23f54dae2b88abe8fc31f842d3536989de01d45d04eab88e63aaa9b3c653264d4d9628c842f08054b162b992c4a69b135c24d532f869219e2964c5190d294b16275927d869247ea917c64d264540c623984b49d231f1c711907a93b313ac4ec4e07881a139c2b28e908fc31ec43f04c478c962b723c5ce7d0d9f0de41d641c3838640c233dc3bf2479008e3c581e7188e008c53e8a4709d629e44e48a810c9a4b4c508925d100e1b2433d83491305008e011878b03ce311c96992c50ace1b3c7038acb1492284c275927c9c0f4b4c5218aa51ced1b3e0f3922f14fe1a643678a771d3a4bac8d683bf1c0e29c2962ca3b14a2295c9978a52a4bb193435086b29c0f0ec41d786491cfa1a4c346861b258a16722f0c61d0bc122be26b84988f17311c011878b1c0e28f45258a610ace29745318a5f09d6497452d85bd0c3a1a9421b8617259239f41a0866f09be41d49a680ed076622bc349836726c94d3630e85bd086e4b2426f86a503be078c9b383bf2489497699090b1228d381e7038c472699407e2de901e9c0f311c3c5802326d249742b3936b08f24d6453f84eb23fe29d421b86a51fae16f430e861725921e8473e83410cde49bc3f7907509a64ab42be8e06a6d7159c5248acb14894976011925d14754da65288a4314f6159c34c8a771cef13ac73b5367875a1a4c2ab93658ac215f40c15363a5924c561a082b09e5f0994360873b1e5d486e35d8769083541e61cb904ca08b187480fc437259122be917861d086e1a9430b85571cfa486a3c5cc47004624344578a47146e29545308a790a0e1e2a457cc47004622bc486904520f2281c51e901f145949f634e8e76a0f349f498a8a39146611e483c8a34a62b10342738e919d223cc293eca2914061a743a98a44a08b311c01188af121a28ec5158a4b14a226f4273847924fa1a0c82287ed0f121f1c25682fd0c6d49f652884790f2d411670e8a048f2f41142c3478b881a139c23c852509561e2c3cb501f8d3a4c52316d27d203e1abc40287ed0d66)) (q (ReplayFast.packedGroup 6 0x1a5c346806900ce009400c88611ce2090c1df83c1038e212c3d1816290c3159c78a46af90fa14fc2b186a50d521a5c34680e701ca01ac423885b110a21a435788510fea15f43d8882510c20f6c42583c1105e0e648364861a1721d944304825902a3a8c41253e78d2e158c35787eb27cb388c92f519b8af2466a9f1c57f20c52d2e0c4818716954f86348868907212df65ac85eb16f94f7e1af902ea7bb4e0c14182cb062547768ee85e2a7b340cc16e9300962b010c58a517f898645fa83fc32320fd4a0e0c393d8a3a302f425d50d98c764a0a726c23f1c99400e07c91d09dbf018476f4eed844a400a38cc0610e310a9e2f590d91dda0a9a9edc5eb1dc218629ecc22316914f5e228804100f14f5639786d700ee001415150af831a45fc2258e5b0fbe004c00190aea7a7014c74c53d186aa0d4c07853cf80a2021a9e6c6490ced4f2e08c8f0ea7930cdc8654abb8ace15bc55d4c6398c62e040c48ca6a78f0c6418b835305dd492e058924aa78b03ac076866ea7871904717861aa783026404f84baa77f417c7ec84b4a77b05fc1c852ada5424ab29ddc68b0d1a04f29dcc0b309714e8e9a28037029a078c28d93a2a76f04240614d398b82177212bc0d904ae34e2371c0f90dc52ca60c9818716514ed6354855ca7671a44344838ea7631c543694a978b2e16747fc823901e12a1e5438a96a75f170c14785dea5034a0417753ad845a3aa29d5c21d043204b485253a986c63aa299ed0ef26794e9e01b81e326954e9628c8402a74705e409e509b9702352484d82bd1add4e8604d939f9d52039401b52c98d524b229cecd5517520af46c2539b8ade25ca949c5130a65495e35292569b0f026c04e83b297e7361c5f98d369b134a4c1734d399d5208625fac23f075d2fae5f58d8917fe0bec6a14beb97d60bcc1808bf497d72fac17b8d38a7334a848a14d4183ca35028a1c51722854e5e19883370c814e569868f3c9f43011c7d05015846a04cc0c14c89846e3aa2622c031202930a62e085e296670edc4e54b2596663114592818d18512d26090816e91f3159c47c4b3396922ccc0c98c889693061c0c48b48a7270cec177538f8c5e0b3a9c4c3ff092d4dfe34785e2950f15bc543536b9702364415f8d6ea6ab465c8555353867e0aca9a3c4db087d07760ee8217045e04f29a0c4890969369624a9048918b0e844624b7396e636842238da4a67b00dc98fc51f03ca4c7c457859ca63f165c2cc849903ca395297fc0f125d71684544c1e10b312a1e543856715114b9635392a10d29462e01e807896d72dac5a6918b1a5d4ab63549256a5430d8495049db86ee1a522b2c9db0aca27aa931c5470a761a525b5d26316d54a861b18036a513134427d526d86820aca934c5670ae623fa689c0631a25240e9a3936b1205498e16082bb16b1115e273845684a307841288216a48f2e146ca923f857e35ca918c1dd029a094410a4ad38d52146c1b186948a5f386c01b81510a5d2b065698567158109060bd82409d431aa4750521d817a12e28d4c17d0715426e5c0909b18114626349838c952f49b454b4ad395a6159457a4b6b9ab6462c5b546e980ca1ba288bc1e10b3941be0c09052a0b704bc0988694a0b304ec34a502184ae4a220dbc219036e086a45ac4e711693eee05882189d3b13a42564d418a3e166265aca4509ce28d245ac40d0aca37b2450d23f235900a62df82dd0c82191426c809f0c9241d45968cb50d1a3eec01481e7243a3a741d88fb71142158c6a048a19172228445a888d0d4241ba014c0291f770b742df86450c8213645968cb50d1a027c05e92412252122c9a28e3d2312187428084bc9a832cb432481e7243a0ec47db8fab2312187467f92a080530b742df86450c8213645968cb506ce1a343499075013e38ec24b80290bba3b541d881df01e20d4c18a820f07e20e6416e8b2d1daa0ec40ef80f10cce189c2be82dd20ea350276ac3cf1f753a7659681e7243a0ec48cb8fb69d0f077c1d84d418aae21d42ae817b0b4532d604f83b3075a077c0f383cf01e200a424b8cb387ca44a2596c0b106aa0c52565c64d1cf12a96352861290f332d4596844b196521d62ae8fcb0aad1f262d8913a8b3f0b2c2cf465d83ce1672316c68b0a59167e23986368a1716c431843c58c9a42cc74d40d38826034a17ec7b724c5075e165938281a7104455b4023881e447a00bc023002e299c17e869301a6491c28540d380460bf41ac80d3002e29b40eb82f914b2293428383c483af008c069801705f2008c00b80d305fa29b487786990d5e1a4c0f3859d06ce1fac3fa8e230f621adc2d483bf04860ec4743936f0432039c0eb43c58d3218b217ec023078a034c00b8e8d05fa142e011801701a629b434c86af0fd6388c99b8a68878b167c0698017004629b417c8a590d32408452642fd8ae6238a17cc5671499034e0118a6b002f005c069850b06be29e47d89340802f034c17c80170ace29420ebd37f1a81005e285835f05f2034c552835903f20e6c438886d14f629440eb8a5d0a0e48c43f687eb0f2a1e7c3f290571c46149c85e85b30b6a105c74e81230452005a0ebc50b01a6294417c835f14f621bc439869303ce16740eb937f14860bf491841d786ce4dbc8d48e9a81a7142c3499059248e142c1af87c924d241641b383650d220d6434992e51396) (q (ReplayFast.packedGroup 6 0x240e48188c18ade49a245fc8bf0ace23025e9cbd3186153461608d54990b150c29c86948a9f15242a78ea6968334045a081911909533e70e8a9c9e0327f42b389ec91a703f478048cf919e234aa66d2a120a150464658921028a26f263bd41118ee129c5e254118952128c5e14f7982023de4a0854cb831a05caa64c021087d531e0908ede999f02546674f3581ea3cd2a08c4a328213c9679284f2a98b439c8718316a9871bb438c8013084553066a58d73057a2e12a5fc3b3046e0eb2971d2e312811a062928e230d021acaa5ec6910c7246daa5dc283211552e62d190ef01e152de0e28fdca96b04549e754b38a46111447f4b978896110c5cb54b182260714046483d8a1e4bea414c83d105147f627585aa907b0eec41e4ccf864e3b7a61dc68d0d22184261acfb50c852f6e61d8bdd0402333a5ebc20117b522b65eb8c3491571a348fe48a98376057244fc8ad115622c44549333113d3ef604e809b1f7952be04f809d0c8952b67778424a9571df466954a98c9a4c9aa53c03500660da2612c0330a3a16746128596a94b02d418c811b0979528e1858335076608dc078549d84b205548394ee9817a07940f08037293a3ba489454a1a9420b649ab54a1806e07b49a5549f891212eaa4ec35327a212142cb8f690971526e2df803305ba0d9c8198fa9076613640f68496a933027404f8fa8a57b0b74845928b862e043406052878b860a3c2f15217817a2cdc8e892bd099a485c95592870a2634e423286270a02046408d86a504324a2c18a5217966e02f490b81e704323ec47c85497a1ce3fa43205495890e12d2a49c3430c813e6626c8f98a91f523c52a5491890e18faa47c413148d5236a129470a9170a244de548983ce4b4aa43c649206552167b093eca90712cc08784cd09f9520616e9074a8ff0c7c151547d802a0a8aa3dc6df23c151e63b98768a8ef08ac5a4547582024f5a91cd23915c12ae691c8ab8921315cc48453e980964fa2a39c6a7072951c655292b7086e18a2351c5c50c8117be35185eea80f35cc655836d1b6d42d62db864b216944ae3259407225551be2399004a7bb0d149ee546d8c82509430d546b867e428aa34c3ff0b1e127aa33d05b006d05962ce81650b2d519682b9040a8c31a5430d8ea728c1518e16c83b2a8c30cfc1bf82b09e2f0a7478b53c98222097a956d2ad006d488626f93c89133123491046cd87821a7444c86cd1e35517e26f84d720092fd611c8bf496ef145c9c44899853e22625abd45f16ee2d5aa2fd45f057e0af46a2545f9a6a0b046b1545d8a76428aa2dc26f2025515ea1882c123d54ede28792fd8d5205f42ae516f87ee11f48b7841aa27f013c9db456ba27e15ac97e54498c9a18ca85bd0b70765334626f944897a7515c6688bd299e73c1467954598ca61a7c73c53cb813a0cf49e55457840e2f4a5e8c20703f62f42a2ac489080546263459188a8a709bc1c29094a447132c91151a180820fdc25391a1270b03d403d4cd3844a04143794be19a96365415d8d728f3b388c3ce93850d652f565ea820103f62f825eacbd5040e334a61acc35178130b66168bb4985f07f46174c39986607f461f4c35988207f461a4c2d985a07f461c4bdf977e2ed45e084cb04c60fd422293da97a72f7c0fd8bd2a8a31114291894c99a30804668544f851229aa992d3250cf951365048289136950c601f9430a89700fc03c5449868619ba8cad195033206346535447988a056aa22c2bf27a9510e01d80a2a88304940b7543fa0b6056aa1ec27d05cd50ee11b83a91fc1212e111818d109550e613b85fb056550de13e8e7ea86b17d434a543386da05caa18c2c100ed50be1fc84c7084950b601d8078984b08e40f74b29984a2ca458d542b870a0df41f85429898a132c60a46e78ed61b9a7eec1151fb9509e02985dd0531509613b83390561508e90a805301b63b2aa10c05102c1507e80c8425283b003c00a829aa8373fa487185e286e301840318370a83312342ce54178caa1acaa0ac341056d504e0be81cca823130427946178b8e10ec30b540f8d36196435944018d1e16642ce8401115d503626b8496919f15cc2b388ce91a727ac2b488d2a817194c882540989d2103c2e9c6771b1e174aa03c4a30ced184e35385c50c25501612a940387aa0fc2a00c4950b2d4ffe28d855c9df348f477c906aa7fb0e5c12c83f0a7bb16c43d387bf27ba1752932d2650c6141862599060a7f717ac6e351f9863e47e29fcd00d099e155a9fbc2e305aa005a7b2c1071ec94fd610881f09e9f017c7a753f39d4e0ad29d8c03d024607ec07e81d9276201e29f8c4c322f13d9e08a8067047e3d9a9f7c09d067203c29f6c4c707f2108a7e8c453094e3f429f5c13324491be601e86f8a7d30fd4222852308314f9e8f0900b0fd146462338115251142e631d8c7a984b064c0c68c24a15716fc3204db39ade0db46d9506d81fe01ea781c5c5206537c672d816e964b0cac1e3489d995246445c1489b88e618fa44cc35b06dd225e3248cfe90b717ac67f484b81fa093c7818078908f111c6f847a38afe14b2357c6af0f463ec444d47a38d5e1a9402e87a31f62225a3d1c6af0d163ec402e889d0a5a4f9c44c46af8d521a5c07480e500d2019c01280190d5e42ac2d1884710fa216c44285670f4620540b08b25048621823d1c85b0ace) (ReplayFast.packedGroup 6 0xfac5dc556397962c1c07e8bbd01d6557c5d982c117723f0c5e6956117825526300954905653f0e06c85fb1f86439c18b5561843e0cbc2658bc904722ebc84980931dbd557e5e58b0701fa03ac8b490df1782179c2fd8bcd099655767ff8bbeaab7509404a8bb6aab30dac15855578c022f2aa34c64128d1541e1948bcd063a2ee4a9d944aaa070c841978bb9179a046c2698f5ea30350945db4f6f89820fdc23e4e4783462ec4235951883472f2ca818bc12a0e46045e381a309862f245e284691f21068e5df8e47176a50e48bc8f6f0ef62eb475e81a303520dac7b695571765540e2319502aaaf098c15082bb2a0d540e0889502a9b3179c19c8bb700c254bc7778bcb0c022f04a6c842aa32708ac030836d23263bd477f8f0500220aa28c9c00b001a464a8b2c31b06660cd45da8bbd04d20db4154870722c93d4e33a8f52aaab2f3406d84c509962f145e08bc9086e39024b0c31105e60b044b05553844608945d683851779554608d8bc50986551ea6b8bc0a897044c58381171762046c5e280f301b6551c5da944b2a960acaaa6cec12995512e0798113160e045c5d89547176a036ca258bc12a9a0acaa25c1171762044c583818d0446025402f811b178a03cc225944b17921b4436a87812a5e0ca45de954f9f562f32aa6c0f302262c1c08d8bc5022e2ec4aa38bb504f209ec6429518aa97130c5e095498a9e2f22aa3c18d04460af48df9545a3c62eeaaa1c185031a55060c18bacaa7f0c741799456aa7b53e470c953b8bf62f2aa6bc55117915356a968bc49c6b544c5dc4df197763ce45d9472f8b4a1c9e29e8bc6851b04546f894d71782133c146953b0bce38d4a6a8bca851b019c395872f0e4e396c0b9816f06da000c8498bbd01361bbc11b9099176603c45db8335051a2ee2a9dd1770dde2ecaa6bc32d0bd6535c934d269177d535e3bc877b1cb63af40b793db80220a8a6f8c44108ba2f045df83f5099649a49ed8779002237c28edcbad0446476ca19c4691795476e5df811501121bbc8ed8bb317820aec9348bbb17721de41ee8e5b28662ef28edc05317660aec5dc94d7175a2eec089808d037e2ec4111818529622f2c131802122d62f341969519178a0f747ec8bbd0bce0db48ed82a8aa73118c3009081087d54de033811301e154d61cd953383f207baa98c22506421e02a97c095064e3bd2a96c45b179554ae15e8bbb06fa2ed2a94c0772a4f01045df55258456548e5dd837d1759546e870951aaa3b15045d6551b820a019426080972a3a2ee4a1c951b1dea088c5e48bad0b4a54862a08bc6aa3f137c337551d8b4a2f1c23594b11775546e77793ecaa3316945e3543986360c7418f8323176e2ed4a1c8bccaa2f06c45e3434f97720b0408383230cea439c1a7951585e62edaa89c3dd17755406a80801f2a230224a87c4631795540613d8279190a044408a8bc729de2f127b3cf6717913dbe7238bb5063e04448c08bc7177e2eec0df8f6f011a2ecc234826305762f149f8877b1d7a0a843fcc36d0ff1391ea808bcd068217ec159801f1c8d5406a828bb92a0204447658111177e132c033802100a62ecca878bb5230202345e3844108d245e45e287751dde19d408387390f2213cc2508c77179208cc26b88af27de18ac8418bb6aa1f0aec93485eb0ef63af48bb550d88d20232a85c4df17915426080807aaa0f2ee4a82c3e91775540e0469501837e2eea723ce47177543862218bbe8f9f3bac5da826f020e1f3c777875b09960194a7e85e721ce437c5db833f21c22ef41158bad056a53fe1be8bbaa9fb53643e952dda5ba0222a7dd215176553e61bc8bba974f02545d354f7812a025c5db8bc3099a4262a7acee7179553ce15d82bf17962ecc5838eeb1dce2f12775cbcb29ce2c1c5dd8eeb1ede53c65e394ef8b4a2ec2a76c5eb09963bbc7828425002a1862a75cbc729d307145dd54e7820e0cb415f844b24453d9e26384c317862f1404f8f66a9cb164c73344998cc212843158498a9c72ef4a70c3df17753d765d690ad1eb9537e7d58bbd045246c45d754dd898653743e78eef29b21092a6ec4d7013e01ac10f83230cea130c330862b29ba109477787911eca128445791b100662ebc1148221044e2ef45d88bad067e0e14078825d030553761f98e530b262ebc1148221177a0f9c5d854db80e22eeaa6cc3f5177d50a61608bb29ffb08ec7fe81830a8200745e38449089a2f1458391b517953ff65dd8d3f835e06cc583844d178d01c60388bb11e7604cc5d782290ff30f7c5de4071843e08841128baf17922ef42a5855300e251ac5da40718aa234fc5db8bc1202a06bc58381b3178e11340c2854b0aa6026c0348071179a0d0c7db83db074e3fc434a407180e2435c0038ffc80e3132c2f58269012a0cb403193db084a0afc3ba877b1dde2ee475e87f906d601c477a942903562ec411291e387ba2ef2038c0fd00e22ec48f1811f1e7550a680a8baf04423f1e1f48bb09dc32f2ca6b8441177e118c2348bc1285217ac1fa8ee11f8d535e08994aba9a602327e3cbbf0226025419680630bd61fe426583f506d6068c5d88bbb1f8e06bc5de808d088211a421294ab178953560108e42a9a706bc5dd52698bd60fd4265842a851b0994179828c9dd7071473545f18bee17c2618c0b104392e566188eeb172930c622184471741))))) (q (q (q (ReplayFast.packedGroup 6 0x438c3be85e70fa62f043068bcd1fd313141978ef487130afc836405b977e2f041fa84c300ca027c22088c50476135cac28bcd2a0a2ec402d8067022654dc7af8777066a2ed45db8bbd0bd60894a56952e80b7027c26b9585179a54145d88bc1177e138411d8b0708de11b47ff85e70bd62ed487183331ebe3fa45d9805b21ce482c1598bb70062512ca34838917593ffe26188c51ffd561626b8bc1177e138411d83372a6e11b4ac295051761561611d84d7066e54dc58384c3118a561c2f38fffab0a3ffaac3c4c300ca23148d28fab176e2ef404a8225064e3bd436a93d72b0b0634a8e54ef834653baac1c5e7179611ac3134bdf97be53aaac0c4690e5e2f22787c3371e1d55f615d94f5176555ee1fa84cb088a179c212877d0db60104abb8bb12af62ed4a8294f3177155ee02083f5099611142f384250efa1b6c77780650ac655ec5dc80ff058201e45d990ad1e720df45de942500e254bc5db557b888a01047e3957781fa066403c4ef388863bca9c7c329271d55d68738bb48e5f045472047198e32108a146c28d00422f2c72181a30e5e2ec2ab9cbc529e3068ca78428da68e0a34ab7d55717690a360d18bb1051a1cbe3978bc4aad72ef41f08bba851b15441468bcd22d62f2a8edcebd22b90a360d18bb1175a088c8ed828c8797396c36b950084772f2411d8bc10e4e0f2c5e28bc9046653baab4c32b2325559e0c78bc6aac33bd436a9501a7ae2efa462c101020a2312913c45f1795197e2218fac8477197c1e58bc5098608ec5da821f244e2f1cab58bb1020a2f2411f8239177a2ebc849832b06da024c76f8185031a2c1ca80952b88d62f2aa80c0d90119489e1e58bc5098608ec5da92271762068c1168231160e2ebc5de81010ff5489eabe83cb97960f2c5838f3388d251f2493c1af01190f2eab783cb0cbf2eb411e8bc887d314042328bc687972f2c07680d907964c64ab343cb84762ed41e58f33175e08e45e443cb84762ed41b6832b043e03b407587091cb61d8c75e8927057a0afc5d98bb91776489c1f4830917622edc1e580fd012a09a48ae865f0bce38f45e6492784762ed41b6821f01d646fc4938eb901fe2ecc5db8bb90612489aa3ec0ed28bb03642804fc384fa0bba761d52700f5247e08180ff118b2ec40d18b068c1703fca18423b918a08ec58394ff123d08ee46280eb047651f4ab38bcd17760df415b860b28b908eea9388c5045e2ec407e8235175e08ec5de952b01b203ac03b86d10db21cdc3a58ec305625094130826f176e2ecc8f982cd17720bc41ab4ec3a9fe2316a958bad118a2f34a808b071f8651f47619568aa032eb406c81a317622f2caba9500aabf53e45de5501923e23145e68bad2a0255845e0550181d6540486ac60105653f0e4628bcd175a54ac10f80eb160e51f4ab480fd1f862f1c86a8e5b0dae01f403b844d007e2f2c5e0916917652316ab980d9003e231476594e92aed2316aaf8b07175a090c0c68fc3038e2312aafc26f04ee2edc13c952b176208b41188baf076a2ef45dd83a107d2257e5db8bb317720c44179895e9f872c1ca9580fd031a557c5e6957304de09dc5d98bb7007e01dc36886d905161d2cabd8fc3177955ee10f8237212605baaafcb07031a5594abd803f2abe2ecaabdc18d2a563b0c07e821f2af601dc00590e4aaf751f402f952b043e03f47618ed31db22ebc1978237177955de48f81a32adb0e5c0e4491f83462ec4a9580eb0562509413c8bb7179208fc11c8bbd175e08541da83a103fe247aa95c0d901d655dc5d6956d2a5655ec158801f29a7534c765557baaee548aab6d577175a036407581852ada2c1c765801f29fe0ac2ab6d577175a03aca3e8bcd177655b41be9214aaef55ecabb8b072a560634ab4557f8e161df4214557b81b203ac158801f04de55ec0c28ecb160e51f4ab68bccaaf703ac158827904f6007c06c952b034602245d8957b190a11745e3957d8b4a2f12abdc0eb056e54ec5e080eb0562007c06c952b011250945db8095043e2f342658329179611040d18bb108d22f1408294c2aaef55dc0d18bb101b22f2c2fd8601179a2f04ab09575830a063c046846b178d558606c836b03462ec4ab08bc508d255d40465561820a5584ab7557980a60a642de9426aaef036407582b3056e007c7659575872e2eeaab1c4cb179954ae0758b072ac6437c15b8bb32a5655d45d6556397962c1c2f385fb0c022f345e084cb2ac62eb41178bb101fa5572ab1cbc9047e08ccab15575960e2eec1608bb907d20f74ab1d563176155ce0759571aa760aca8fad1f5177d2316462956f977a08fc5e448c5960e09bcab68277176e09e41df956f176208b45d783b5118955be13b8bb7160e09bcab68bb3007e03f403b86d90e963f0e8f98fc2aadb2ecc1608fc397963f0c5dc547daace51f4ab4d56b176151f65e580eb031a2eb45dd947d176a0df415b82b10bfe14ec753547daad206345d68545178203f410f805f04762ef41978235175e024c77a8f051dde55b486b842b00ea51f2ab6c5eb0a8a2f02ab5c233179155a6ab29567979208f4856556589962f04a19c53d17913b0e1b59425176e0ca404a80eb056209bc5d9801f056e087c06c8ec3011254042208bc10996530c082943317893b0e5838ec31796132c3008bc0aac72c1c075956306d648545dd8bb30582) (ReplayFast.packedGroup 6 0x14f403987e3160e42b44628bad023e0f2c0b747e3979214f4a78473f8ff22ed22a9cbbf27ae2c1a0b8d53b003a200439f8bc502e24a6c5834171a866154c5dc891f0066200421f85e70a363984039866f0ab642b40b88e5b288a55ba2a9c73f178a00cc400843f004a00ac11d855302361f8c78795548e7f00cc400843f0bce01cc5d6866f118a2f2429e8bc71cde2c1c47d8171215a11545dc87091cb61cfc75e86d7176a01e400282a89cdf068c146818f176123ee5e4853d00e605c472d90ad0dae3b82400c07311f6396c36b950f160e39bc5da873f177254b45e288011dc3247ca80473f806208ec2a983330e7d39bea878b0711f6396c36b87091d7a1104337895f1cde2ee406585529cdf01cc5e5845f08b642b4a808bc492bf0afc1c48005054123ee0398bad11f6088c5e48bb103462c1c0b8c073175a047c29e90ad02e123ee0398bad023e05b43838b071003489c856470783461184ab38bb08aa701cc5d680610cde047c019880106660cd41988bb5177a2edc11580950aa63bd44628bc52a5a10fc2f391590e0e4572400c073175a19bc08f8033004a00ac11d80f12a6e03cc08b8b0717620634111816d1dbe396c04980010dae2ebc03c8139027646d239fd469179a1834159471b866600c4aac45538e0a05d2210ceff052f0dac15a41378e361d8c1b68f9480e7551c7aa8073179a0d045da833d176e09a400e80db066e2ee447d8bcb02662ebc1a18bbd074204d41da8ffd026e047c018895f0842076c38d873f059a0bc45e482970aa63e8a210c01d1eaa036c0398bcd06822ed419b8bb911f60cf45db8801177609a433782a31cde2c1c031891f1ffa04cc5d780931dc21b4c37584212a4e0e22770c5831eaa01cc5e68337068604d4099833d076a2ebc5de8bb70742007406d8bb906822ed447d895f177609a43378e6f160e03bc01980310e721d5c16682d305e218ac14b849f0ba22f0c5df83f908f2111c020841a9cdf06bc76548fb857e534c58348019eaa01cc5e68341176a018c0998baf06862ef419e8bb7074209a419b8bb9123e3ff407780930cde047c019872b1e0a1ce438a8ef505a6076c263862b283d01ce7fe8f5502662ebc0498137026a19bc4008bb906620ccc5db8bb5286a01cc7708b0717762f2c47d8e57178123ee5da806309961bac0d5c0fd1f8d01cea1a872b1eaa20045dc8333176a018c0998baf066a2ef41988bb7074209a409a83b51ffa024c3378e6f0dd653b45e085eb0c323b845dd8b0701fa01cc5d881ab11f553b67aa880117720ccc5da80631ffa04cc5d780930cde50d473786eb118a2f1407780332a5a10faa1ac133175e3d544008bb9066a2ef41988bb707420ccc5da82691ffa03bc337811f00661ce438a82d303b618ac317941f8b06127c5e1480190022ed40188135026e2f2c5dd837d056a17fca1a48019eaa036c00e8801057e53cc5839511178120064008bc896a7247c2f58b5317663baca7a8bc4a36b110472c8bca90032004265941e90030a74031891f1ffa3d540778133175e024c09b81350cde00cc00e86f10e963af4aaf8bbd29da2c1c0d18bb1100219d45e58bc51dce11a48da8bb31cb22f7aa76cffd00c604cc5d780930cde3bd42a88bc129da1134a90555f86762edc1348619283f15445e04ffd9eaa03bc06d8133175e19bc012802b019208841148bc917622ef47db81a3219a0cfc5e68b0717722ed415f85511782488ca7384410a022f127aad5472b1e2f34aca802b004a08ec7aa80f101e656345de955f176a04cc5d7866f0bd6132ca0f8bb104423ff45e4541f81e6068c85490e124462c1a7fec0931db6507c1b58ffcab2b3d54ac68bbd2abe2ed409b813500662f2caca8bc11cb2118ca8b5595ab1a2ef4aaf8bb52b1e56545e6558f9eaa2f2c09b81350be219c2a8bcb07057e38d27aacf55118a563a7aad58d177a3d545dd837b00e13d5625f958d177a557c5da806302662ebc049866f003a1bc477a8ebd1dde542c5e68f5509aa13345e08bc50bd6545c00a86192b2b53cc71a5517897e037421287d3088211245839517010d3d560998baf012619bc25f955f176a018ca858bcd1dea3bbc06e958d177a00745e18bc909b613445e08bc50bd60fe47aa8425160e11047fe8177010d5636ac6950b2b1a04dc09a95950be22f2aacac6712b19564e012802b047603cc46280f109a62f12ac6c025005608ecac6959181e62314078958f978a13445e4558d979a04cc5d782292abe2ed403180930cde39bc77a8eef29ae49a45e04e6f826a04cc2658bc91cde2f02aafd4ff2abd562e303860f0d2956262fa8bcaaae300c4159555f80620ac2337c66f063600c4158866f2ae22f34197955eaae319bc18d80312ae119be18d8bb5065a2f34ac4866f176a0c945db832b177a562c1d480330056009400e9345065a2f3401886391792146c92c85530279562e5da831f177208ec015831b2b120cac5de802501e20c945db803106aa39faac4cbb5065a561ea858bccab0b0f745dc554587be2ec2a9dc4db1791541608d8500a95b0db4aa25469898a132c2648bc517822f0c04f87e29d8b0634111811f0006424ca998ec4a89708ac36a8061118a54bc5db86d100161e041958bb52a76439a871c22b031a5534836c8c52a013ffe1158061118a00040038003007e05b45d9870b0e0a)) (q (ReplayFast.packedGroup 6 0x2ef45e191b107b6424c5d7839b02e105d65d88b07177205d45da81ab177a10841b58bb1160e04dc06784bf0476168c14b86a90b06145c8498baf29963a9c38187090e2a1d8c0ed8f9507362edc177863922860dd45dd4421960e04dc0c680cb01a248545e58bb30bf6515c70c951483572ec45838175176a04dc0d58297a3622f0c2638bc10c1a153c15941ab847604dc8498baf02e20e6ca7c83da82eb474cab54171819e47c42c18f450fbd04de1a08343176a474c5de407382e22f0409b8baf00e6131c5e491b1178501ce09b8baf00e62eb4337811f004a00ac11d8bc902ea06ac5e6829709be03c42108bc521523dec08a8bb117722c1c0c68b44884310842f98bb0884318640ba81ab179a0a5c5e4870708422ed40b88bc100e62eb4030866f004a00ac0d1922121c22c1c5dc8f9b0dda1dec3be8ebd0db6257c0b4807c8ddb05c45e08421176a4384015802503562f345e49221177218640d18b0723f2179c0398bad0cde01840ba8707052e3e6c9f694df178518660d58bcd08422ed45e48025005617cc5d881a324422c1c15f8bb88be705d40d58bcd052e2f243838171178201cc5d6866f023e007411190af0dda17cc58341ab979205d43838137175e05c45e08073175a19bc08f801d004a00ac11d81ab17723dec5e286191762088c8578b072a6e044c26b8ecb1786061404b86ec8c3305d45e481ab177201cc5d68421176a1c1c3378171178217ac8c98618835705c45e08421176a17ac5e481750e0e01cc5d6866f004a00aca7981ab04462ec40d1900d160e539c5e2417588422ed40b88bc100e62eb433781750e7e2f342f59193177a0cd419d8bb9176e53cc5d187330efa49a20bac0ef08422ed45e48171178201cc5d6811f0192231448f8bc51772200419b833102ea2f345db87090bd6476a39fc421176a01cc5d6866f023e0d0c19e8bbd176e08ac1b68f6288431cfc21083331772247c0398bad067e2ef411594d888431cfc19c8bb7012a19bc1998bb9123e01cc5d6833f177a08ac08f803108411cfe09b8baf027600cc00e8025005600c415882b32b124b9238dc447177d1c1e012802b047603cc46280f109a22f1230cc3e317790a5e09b8baf006600c404a8097176e0a5c5e145f3830a063c5e3952b01150a5e26c863b05de07b424f41aba032507421541378be62ef4015873f177204dc012823b0fc603c414b8bcd03562ed403981d102e22f045d68033003a186426384c31ece2f0c8548b0717621f541b590b90e0d18662f98bbd005604dc012823b00e60744019801d0c320dac1ed93450e3518660498073175a089c39f8bb9123e18622f9c73f0be62ee239fc297179a06ac5da8073175a089c0498171178219bc08f8025005608ec19b95930fc603c4a9b811702362c1c5d88bc5031a130c5dd873f1dbd1f8e14b95868e0f0f6c9a291b68c3319bc38345f3826e247c0d58bb500e62eb43fd8171178201cc5d68025005608ec25f84c301e22f1408a90a9160e474c5d84137852e2f340d58bb500e62eb4113811f04760d0c19e8bbd176e0e8409b81db0b063c345e4429783562ed40398bad044e024c0b88bc10cde17ac26582970c322ee448f8b530be62c1c1b68fc71779186614b8171178206ac5da85eb00e62eb41989165176d0a5e14b81711782132c0d58bb50bd601cc5d682270126018433786f10de63af43be87e3177253cc30c801508551f8e0398bad03562ed4a5685f28e7f0db48f145f382e22f042658073175a089c337809300c21bcc3be86f11d7a06ac5da85eb023e3b7c76d82a929e600541318bb9084a2ecc22080751c7e2c1a14bc025005608ecac841ab806206ac14b891f1f4e2ee214bc1d103561cfc01887e306720cfc5db8bbd052e17ca3f1c1ab2ae11cfe0b88bc100e600c42658bcd06820ae41b1871b8a3604f20d5c03103560cfc146d4f9056106ae03981d1277600c45e5828d118a247c5e28bb91e3e56041b1838f03562c1a146c073175a179c5de8bcb0bf62f342fa828d02e22f0426582270cde024c383c11f1dfd17ce0398bad0126089c33780610de21d8c7ca428d82e22f045e684cb00e62eb4113809300c219bc08f803300620dac38d8bb9123e0ac4a1286eb0de603bc5db87150efa0e840ed85830c82127c5e183f9085505c60b88073175a1cfc5da836d177a2eec14682232a890a3639f8bb50cde1c1c3f185e7051a2c1c0398bad02e20db45de8fc717961f8c2fe85f302e20dac019801d004a00ac018823b24b20f6a7e3c33506762ee45db891f057e2e9a39fd5570fc50a36a878fc700e600cc00e828d0112022c06e8e610a3653a42ad470780e62eb400e873f160e1c1c39f8b072a1e0a345e44fc780e62eb400e8707830a1c1c045473f82e20dac0398bad00623ff47e390ad031a55945dd8bb1179a428439f4ffd8fc605c40398bad179618045da836d057e38d671a8bbc9f8f032c06787e30bce01cc5d6866f023e05bc72d93d52add3e8e5de9099176d20060398bad004a00ac11d88008fc700cca9d843f0fc65352400cfb902362ef47af836d17691f8e019953b087e11040398bad004a00ac27088c5179214f43f18b07215a200406782230456089c5d88bbd175e43345dc8bbf27ae1b6c3b88f5509e612848af8c769eab19d4aa748fb808223147bc84f3178612848af48019792) (q (ReplayFast.packedGroup 6 0x3bd41158bac869f01ac14b891f00b62c1c02f823b069e2f147728bc3012e1b145e085ff098e0fe4160805d17662eec5e690df1e7248541be83230bce2ef45d6822b1dea3bbc38d84248d8b0d3c5e2806b0476133c078802f1796180422d8fd88bff0d3c5e2806b047611cc5e484d127de03c45db805d179a18bc02e8643106d0d4619183510c9613e4250847c869f2f2c14b805b160e08ecaa48bc109860d3c2f385fb0bfe17d45e683230cea23143fc82c117662eec3e78f39242a0df43308bbd06ea2eb4315869504562f243628bc309ae163c7a847f980b62c1ca9387f8918b016c58386d10ee653f21a7d54917820a5c1a2805b160e08ec86f8bb3007e0b043fc86d90e960d3cac3914a906b50943ee8316900318645d847f9889654223f1d5431761188e31784e1099201042288c7722de17443114749830a060a393cea705651266a6b8bac80b7016c5e541a381124204a64418f8fc607ba02dd581178a12645e6805b1782118c8b58021011653bca75405b89322f3402d8bb9287256045e288c503462ec447d8bad04460184261818f178e11ac39381851cd62efc5d984430e923bd477795830ff51d2604a8835176e0aec5da85fb21cd1c9eac08bc503462ec4a8d8bc300e62f243938093175e0874912472783462ec447d8bad2b022f14462805b177250e40c78bc708d6130c11180611dea3bbc3938749118e1fe47358bb505762eca3a4c05b177250e447d8bad03462ec4ac08bc5118a063ca754727ab0243845e2418f8986088c0c784491002003ca61449980b62ee4ac08bc503462ec43939519178256045e28499176a53cc3a44801831e1124400472788c623ec5d68bc91cde1c9a02dcbbb124e56045e281a31762118c5e0951b1792016c5e14927a9625604ab948fb91f62f142348115295523eea7888118a822f22400c2230e311266a7484988ff7130c2218f6a893311ac0d18bb12a362f0c2618d11011a022c3fc8bb901b603745df801f00421dec77783230cea110c159875b0f223d942f384988e932f043fd8bb51dd617ac5d991771e0a1d2483f47fb979611ac83f87491dde53a43fcc4c3011a022c06d8bbf003e110c1fa82b30bce1092397cbc101ba2ed43978bb32a162f34a738b071796391c5ef808c8e5f3bacac3454f8476136c2a783330cda452a2a7c53d177215442a78bad215a3b84368828b0e5d1f0e462833f06720d045de8bb7179a08ac04a8fe88e5f0ad4159836b067e05cc1158bbc8be72eec3978bb906661bb4aa980fd06d601ac1be85f3175a2f143e18ccf21263dec5e447c382360ccc11d84bf28d23d7c0b88bcc8e5f1bb4aa980fd06d62eec1be8bad0e5e549c03c87c3177d1cbe368872f0eba1f8e1cd90068f87111c2298bc10e7f50cc5e3472f80e608ec36886d70eba1c8c7ca88d32a662eba38ac6ed2aa60dac5dc891f047653e45de871517760df45d695291d8a439238ac6ed06d6247c1cd90070ec21b54a9446ed831a548a336c66d241519be7f38bc88cdb045c5d8811b178a18665dd85f386d60df41bc8bad21c62ef22a3c0db21be2ecc36c874b00e6151c5de8619175a0df43e185f3044a2ec230cc6d10a8e2ef406d90df17661b643a5828b045617cc1b581728be703cc06d85f305723864aa58bb7215247cc5d8454781b6437c5d980f306f238641f4d53f176d05be5df804108aa0afc7aa8f7917861b6c3b886d1051611542b182bf063e247c5df8bc90aa22eb485682f5177a3d541f4816f2362424a1f4c0cf044e23ec5d742f5975a08ac7ae41ab89962f1c191891f089a06ac5db809505ea2ed4a79922285eb2f1c2268f39240a2ef41be8bad215a08aca6141ab8646247c0d590e729e62ed20e3c5bf0bc506ae22692232ae9018e0d981830a76151c4ed405d80c6045458381ab17722f2c2698bbb00ba071c5da82bf063e247c17a85e70bf22f041f48bc70c321c6c35e4619979204dca8e43e9979617e45e085e700c6045458381ab1772134c5dd805d038e2ed415f831f1762247c0cc866f00fa4f548fc86d90e46033c3a5872e85eb018c26980db0ce1071e06d85fb0ce1018e2698bcb047619b45e584d307d22f2c5dd81ab177218643768b07063e018c02e8bb1123e134c11d8563033219bc03e86d90e962efc02082f50e2a2ef40e380f10e7e026c1108bae838f01a40e388108e7f134c11d80f129ee05c476c472f869a0eec127471583323e141dd8fea85eb0d0c19e8bbd176e0bd47c2470789a61402376ce43296e11a4010892722d61cbc2af461989a608ec30c8bb5057e55f4583405d89a608ec0d18119160e017415f866d976a18661a085fb229501763838bc70232247c269805d0dda2edc36887370cda2ed41a086188e0f046426993188ddb068c5838ec30cdf114c5df466d80e63b3475c836b1e761fe45d6405d83462c1c08c84d30476027419e93cb1eee01b402e8bc10cde42b403e8f610cd919be23291828cdb4fb45e191a50cd7179c8fa4619847601ac2fd93ef21be19b45db8bb30c56420a2f9c05f1c3219ac5db8bb3012a0c9c01f8ed8851b0ccc14644219d522eba0bac11b1e1d04de5d88b0702ea04dc14bcbb903570fac5dd417582e208ec0ba83371ed105c6039802d003600bc04f8bc31796131c5e085f908b645b209bc137047601ac0368bb517821f548e984c706d6) (ReplayFast.packedGroup 6 0x2edc0b790c483570014aa8800682e305a45da807d1d9a01c41b58eb9176e1aa40028007022e2ec408d8bc501b60d540b7943d0a7654620b7c169176a01c41b5807d0eba0014003811717620e6c1e68bbd044a2c920b4d4ff00e3001c002805b160e01c45da866d0d4a05a2038d54700fa1dcc0028007022e046c5e280f300b62c1c039844b0986435c9f68429179a2f0c2f391a5176e0c9437480710cdd05a603e8773000a001c08d8bc501b6016c583866d0bce428c2a68bc12aa2429a03ec6d1000a001c08b8bb102362f14079805b160e20445e381992a01001eaa38bb9000e2ed418f805b160e0afc03e86d10ee63b340b4816f07fa0a8c00a842682df01f4368877302d22ee40038bb5063e016c5838005057e3b340398bc5023a130c211801505420dac79d8bba82d3016c583844d10222f1a03ec05b160e2ee40038bb5057e00140798bc90a822f1c2268ec2800f01cc11d800729fe060a003c00501b605f40038bc10a9a1554851400782fa06145dc800501e6036c02d8b07000e1b44a1894fa800f05f40c28bb9000a03cc06d805b160e1dcc5dd8d3f242a2ecc16094310cd6151a002c007178254ec02d8b07052e06ac5da82bf000a2f1411d8007178201b40b88bbd21322edc03e85e717463b34368816880fb05c45de8005178a001c5e0805b160e0a5c0d58bb5057e247c20f8bc90a7a2f1c856845502de01f20b8c171000e2f04115849882e300145e28171000e2f04036829703562ed418f805b160e0afc48f823b03aa2edc04e8bbf0082114402e8f4f0db2025c3a58bc309aa03c419e907f179907560028bc502e20a5c0d58bb5063e016c58382bf123e017c04a8ef50daa05a65df805d80821144a84400580ba001c5e084cf00da016c583829703562ed415f891f047617cc00285ff21322edc5df804103aa1e1436a8f0500ee05a475c41d58be6001c5e084cf03aa179c21f83f307122f0c5e6823b00da00142ff9099176e18bc0b8847d09423e7a14dc223176107561c48bc3179a001c5e084cf047601b42f980050bfe42645db862f03562ed41348171052e0c7c02d8b07057e01cc5d1872b0e721e0c169839b09fa128423f858303aa1082002c3891786025c0038bc1099e05c4036829703562ed418f805b160e0afc48f823b05362e9c0028fa285370a5c0d58bb5063e247c1c48bc3012e016c583805f02e21bcc3c38bcd202e1d140038bc1099e0afc2f985e7087e0fcc1a8400582e20a5c0d58bb5063e016c58382bf123e017c039823b05363b6c002836b06da3b643a48bac8bff2ef41128bc91f222ec22f9c0070bfd0e260038bc10cc2179c1c48bbd000e2f040b88297123e06ac5da831f232612621c4c0071782133c036805b160e0a5c0d58bb5057e08ec84c8bb71796116c82f85e717462efc76680410da20e24229873e82e3001c5e085f3178a05c43118bcd09922f0c330d52d20bd17ce5e4829703562ed418f891f00b62c1c15f841f0be60bd45de8007178201b426284c1179a2f0c04f8fb68c4708ec0038bc100da05c45e684c917865554772417197920a5c0d58bb5063e247c02d8b07057e107c2f982f5177a001c5e0806d02e23eda2f9cbc9000e14f45e0441f800e551a0b4c36b00e608ec0c281692a810ff62f5834e800f016c583871b000e2f1414b81ab176a0c7c02d8b07057e247c911834f80ba2f32003c41f052e06ac5da831f00b62c1c15f891f0476539c397844b09862f3435e85e7000e2edc04e833d01e201a45d6834f101a017c7cd434f84560d3a003c1ab176a016c5838297057e0c7c261891f08961af42f394e7179a001c1a7cbbd1f562f22003c1ab176a09a404a84c300b62c1c2258297063e0afc48f805f1f36130c02d8b0708960a5c0d58bb5063e0afc1a782a10e663b343688389000e3f6a1a7c22b175a0a5c48f836b29b506ae14b891f00b62c1c02f834f06360d0419c8bcd176e02540d58bc5098a19d43118bc1089617cc5d987cf07fa179c330862f17922f0ca6e8ef3177d0ff65e583fd0c4d188e1fe81ab178a0d3c19c8bb706822f3402d8b07179618045df905f0c462f0a1fec1ab178a2f2c3e183fd17811f0e02d8b070c02153c5e443fd977e016c583829717762f2c48f834f06360d045e68339176e11042f98bb303562f14262805f083e0fd423683fd240a0df45d687c31dde108a1fec05b160e017c039823b0bce17d43e980631dde1f0c5d641ab869e0ce45db8341179a0c6c14b891f00b62c1c1fe84410be62ecc3fc8bcb1776116c2328bc1178e2efcabd81aa8ff311041a08bcd123e016c5838bcb08b62f045df84cb07ea010403d86d10d8b1dcc21145ffaa5a2f022f9c03f05820bcc8f5807a87fb2f2c1a78339176e0d045e682970be62f043008fd920be0ff45e186470c5e17fc90292c9240e2eea2ffcbb7068a016c5838bb306220b0436245f380b62c1c5df84470bfe0d3c19c8bb7052e0d142f9920512c22eca2f9c05b160e2efc22380410bfe0d3c1a08bcd09960ce45db8095067e2ef418d82970be62ec43fc82c117662eec40781aa8ff3247c02d8b072a4a3d3a2ffc34f06822f342658339176e025419f8bbd06360a5c48f805b160e179c2fa8bbf00820fd422385ff201d1b1617989688bff179c265891f00b62c1c02f807304762eec5df84472af610945e38eef00c6)))) (q (q (ReplayFast.packedGroup 6 0x413a14bc64b0ced0a3624a863e84770db466241d588e647420d5c6a306261924893418f829a41ca0b8c2dd0c8905be246864482d302fc06d810f1cf60ba209bc0b90975045e3488689071901f6357935480e704b49fa405d80a23f5202dc05b1b160bec6a2405b86020bdc69d400d87ee427a005d06108de1602003c6690ce213643224005813202e49d34003890e4012000c00d06d601745da8007175a000400280030fba2ecca839180800700341b5805d176a001c5d6805b160e002c5d8818d0002034400280f317720c740018bb7178238642f3955c801b016c0058001000a00345dc811d06460d3a006c05d176a00040038bad000a045c5de800d176e541c5d9826f0519003608b8bbd00ba2ed40068007175a016c583800b1762063400280f300e609dc03e8baf1da600e401f8bb306120a4a08bc00502362f1402e8bb5001a001c5d6805b160e002c5d8818d0002034406680f3065e3ffc5e680770da2512c8d9407da1a230c483e405d977600041958bbd063e5612006c001001a2ed418f832b1c6900360058bb10002034400280d500b62c1c11d800d177a0c84a818bb9178a18640b4400d80020344006400b8002001408b8bb906422ef418e8bb706462f3418f953d1769000e0008321177a0c745db8323179a0c7c5da94f91c4d0006003800501e6016c583800100fa2f04001800b215204dc5e48bb50a7a0bd4a71400382e22ee402d8b07057e000c5da400b8002016c0b88005023a002c5e18bb100fa2f040038bad160e063c5da805d0da20a2c766952d20be179c9ed87de8017001c5d6805b0992002a02ec16f00b9063e0b7800501b653ec0038bad00b62c1c0c681711772001407983e902de000403e8bc12aae3862001c1711772000402d8b07000650a20b8c00100fa2f0400280dd01b608eca348bcd179617e471e416f8002033c0038bad000a03cc02d8b0706d605bc5da8171031e045c5d8818d177e55349eb418f80020dac0b78bb5179201f45e080cf000e2eb400280f300b62c1c5dc82bf0e6214f48564171800e2eb4002805b160e2f14854811b17621f545dc416f800a016c5838003176604dc5e290a902362ec45dc82c10e2904de03e8bc100b62c1c2628bc9179a18342a7407d800e2eb4002805b0986132c5e290a900172f3409b8bc8800709bc00280db05662f2c8b485fb2ac62f02000c00b00022ed4001800da9f2001c5d6800501e6036c02d8b07056e3acc5d982c117722f2c08d81170c022f145d890af1781000e0058007175a016c583800d000e2eb4001829b000a000c0038bad044e2ebc0058001176a05c403e8bb901e6016c583807302de2edca9f8df082df096c8684003801600045da8171000e2eb400280f300b62c1c02f8ed9000600fc76f8bb306d605ba0b8c00500e602540498bb7175e09dc868907d07ce30c2000c00b00b62c1c0038bad000200365dd818d2a890006006800b000e2eb400280f300b62c1c0b88bb900021b5c36c94e10e461d2c5d8834d04460eec4694001801a0014079805b160e01dc0d58001031d06ae0028007175a088c5d890a901e6016c2a9418f82e22ee40038bad00b6344c5834171aa26002a03ec007175a001408b8bb1044603cc02d8b0700be549c76c400d8016016ca8b400b800e2eb400280f300b62c1c02f8bbd045600345dc811b022e2f145d8818d00162ed41b6807c801700345dc800b177a05a602d8b07000a001c5d681171762063408d8bc5045603cc02f9425176e54bc36a906c801b002c02d8b07001a0b0415f8169176609bc5da400d800a03cc02d8b0700be001c5d68bbd045600343c086d10016017602e8bbe82df09bc002807181b60ac202ec05b160e010402e400d80162ef40038bad000a036c04a8001001a2edc0388bb304e22efc0b4805d0da23b340b79215176905be1b682a082d3001406d805b160e0afc1588bb480bb0014079805b160e01cc11d805d00ee42a43f140718016001c5d68bbd00b62c1c1608071176a0db44194071aab6002e5de8071176a2efc0b4800b00020dac0038bad04560014079805b160e05bc5dc811b022e2f145d88451031a439403c416f82d2024c5d78097178602545db800b06d6001c5d6822b000a016c5838073047605bc8548bb1031a05b4793870903f21d8c0c7416f82de1dcc5e58277000a036c87390d502e105be02d8b0708a2001406e878f1796439c5dd85fb0bea1a9c1ba8bcd0d2a3d942ca84a1271105a61b58007175a08ac00280f301b6016c583805f0f023bd4368871d1dde1c140b7816917722efc02e82c117962ecc8b490df02e32f042f387fa82df001c5d6822b000a03cc02d8b0700be01cc11d8bc52152046c5d88bb91e0e3bb45d7953511a505a6002805b160e045c400407186d6001c5d68bbd04560014079805b160e017c03891bf057e2ee408d8bc500fb5584002811b178a001c5d680f300b62c1c00583cb02d901c61b58007175a2ef4115800501e6016c583818d176242a408b8bb9057e2efc020805d08a23d3c368800d1d9a0a82003c00501e6016c583805f00e608ec003811b022e2f145d8807d0ee606ac038954303321bb45dd8bc7176a0dec2a28bbd17820894195844b240501c60b48bb500e206ac03e8005000e045c5d880f300b62c1c02f8171057a2ecc5dd837b177a08941958781012a) (ReplayFast.packedGroup 6 0x13c452882c715fa3ec451944f195f60b1e521892714f20b1c32a893b14ee288453d8e9b0fda1e543cf87f50f621bc452e851715123fdc244859922ae13c43db886f10e602f49e88ee922520c6463d923705060a44a388a670b5a1752378c6990b521d4c1218a3312d2278a278ca7914f61a6453b8e9b0fd6388ca0b87f50f62195449d886d10e20e6c00b82f1235a169c2d4865709e221d437a86f096070f0493c4a6f88ca2cda521ca7914ee29bc8a387eb1c4629ec32991ac944328845214b0189d646e232ac65514f5239e1d592c1268919565828a771606194c53786550cae21b44388a790d322c043a988e70b4e16a45198e7119a615f421b877d085237fa510ca2114f12c161638a78960733fc53c4b01a54a1eb2473cea311cd2bfe22f916a95fb15bc53c42c794f61a641634a2194ee29ec27592f292ff1df43fd434182ae14c2163ca7b14ee0b1c5338a79068225fc537861d24e525fe3298cff0ac6159c7d78a50868329e453b8a7b10de21cc1a08a6f0ca633fc2b185670ae62944473904f029e055c81d85dc868329e4352897f0b7a461c1a0861092ff29dc21b927286830d04a8f44e5855e547a163ca7712fe0b1c5288fb109ca28ca284c2470e0113963a98a7888170ab414042c794ee29ec8c28a2109d6290c27284f109c221b44388afb14f239c467f8e9b124e195c33a87ed0fe61fd43ca90570e6a1ec420584170b522cdc112893b1dea092410486d50a4e01e428482c70592098c7634a2194422bee2b38a7894434bcc53c49e39f6229424edd275075d275e85986ac92d3141c7448589027e4e2a4b0c6531c49257e2d785ee85eb0bd46fd4927938a0edc1dd8a21002e24ea48fc91f15fa1964580491f8c9a194c57d490995fe2c143258b0291f7341c656818d170d231615d830101f233ca44bc6a50ab921d61128e70906f2a5c24992fe826b04d41b442fd8c9a0bf489e48338c8a204631f833d0ce112be25786768547194c151480f988a47b2406c5bd25f51c9e2ae812b10e90e461728280871f0e3c1c8833f0e4d20066768c91031a2d621d0cd59074235923fcc56713791f8e1e6835f20991f764de856713911f3e1388e7e86b70d6c3f2478f8fb61ee42f744ed89d6275a256c4ed01f212b2279c4c309e51b9e02384190dce029238ac5ad0cfe444c32046178ae63a6a2c8cda91a9e0aec6bf44a598a233a45f68c8f1aa2354c25293e687030d0c11f821907020f6c0f391f08703086410e812d079a32243e7878f013607e435485911f5633447f8914307020dfc45583730c2e14f421b939902a601440ac91350542240c27c87148b231aa410c821d025a0f3464485930b221f3c3c7809b1f5633447f885f90be20e041b0855d0fa61f740a9933a8fbb508489a87dd07ca04723eec46509f11f4e0ac933a8f9f0d0c11f8219077e3c340f383db0d52465c2b18649110a3ac443e47c3898642ba3c7d0eb1f6d1d760c993b08e9712642e78e8522c10596288848d02ca14ca0b4c5bf02de071c89a827100ae0c340b447498bf65052006c4c900191d1e05082f717e51d1649c8a4f028a239239fc64d2705108e3ba86d30846032c03c47339c7611b426684968e63048c37c472f8432015410b471b80b2015c10d4715983e38346fb8fd3175104c6098928e8de704b40f846ed825a08b40f846e982161b6602a80c08d7b15f47b8466f912e186a176c03505ce0bb419e91748cdb19b43378b3f057a33aa337c2c105762cf2336cce316760afc670466b808e03dc0fe909d03b119860dd94b48c47014c045461985ba0c5a2ffc4eb0ced17ce9699075079a04cc8738394858b1ab479482c48bc316f42f045d38b8a51b22aac519087615722a9c5c7087618422a7d2a12b15151e21b91868a7739f4a394499806600840ad447f94a6051449e441f9496051449a43e993f213ac4f143cb899a12cc24d43898ace24221bdc09f09ae432202dc05b18022fb41798bf6869b3294630818916fd002e005834d013e0d441c5812d083e0dec1068211054246c4354905120a63a9c1af8e3b07f64e7c0ac83e90b010dee096847e869b002c096838b06f607d41af838f0d4e0d321bdc00b071607e4106821107e20ccc8d8837b003e00e415986a7071e0f2c06c821f06ae0bc41c443e988b212f21bdc00b041a0fc4108837b07160ccc1a893b309320d5c06c83e88933027c03594c50d4e0ab497292c707f61774308829921b20c5a20fc0510932083473683f08017002c20f84998716109c1f88113069a3b2c353801d03ea0d7c1c74427845a4f2220fc00b07164ecc20f8f930439002e9d9838b084e0fa41bd93b301da08b4569800b08ff07d41af90508017027c1c5806b06a208742998581001641442178e3b01724a82213c3510d5241442ad835f06c6108611c8ea8883f08b41f4c3e90d4e0e3c1e5c35f27510dee1c593b306f60e3c35383cb045a0fa21fecc6307fa309c0cb8b2a87fb06440c58b1c87d3439c83a8ea9006200cc159926d01de190424f43cba7660e2c1f8833321ce0acc83a8031006a3aa40768007292e127a1bdc38b06a20d841bd43899a061c7c605437b86be0d8c75480eb0472435483743518d161a4c1c7434fa4da19021a6d0e720ea07d40f9803101d60aca18ec3230e8d0bd65ca845117350a8e2d785d2854346545a0429b8af6)) (q (ReplayFast.packedGroup 6 0x3460bb80530112019c06a826f00e2158c068816719750fce65e8323193503462b181771c7e0334029808901b6437c03380d504de01c46a885f51e1645540688d7f07e62ecc1c18cbd065e32ba1f9c26f00a605dc038808901b6437c3538bc30c46514c79c837f1b860722068c0d506be2eca066cf0b019a014c0bb808901b6437c311826f00e2179c0c2836b022a2f0c8aa82f107e610940688173085234a40dd8c4b02423464385816c885305dc8aa86231786014c044811504de01c41b582f102e6036c86f85e7085206e40dd8dd088530dac21490090fd2304c385c97f0e1510a60008c7119a61fea0b9ce0f1a4a30740dd900918f9034606880cd030a0dac0b9870b0efa10a48bc84491be510961f9805302ee022406d90df0c4609bc03880cd0bce06141b581151c7e0c8c2128719089211146d0442587e6014c0bb862304de01c4178836b1c7e2f0c8aa842517f3014c0bb808901aa09bc03380db21be01c46a885f5179d1096191832f17f233d46cd9009037631621f9c1770c4638fc1f9832f0646109464194530362366a641c05302ee022406d90df00ce035413780711aa217d471f8c99179f0dfc5d9442587e60c8c02981770112045471f8bc30ac6320c191832f02ee014c04481151c7e2f0ca298d990b4a33d21f9c1771c7e0fcc6508d3f1b2d0fce0bb862305e203441908cad07e6514c69f8db887e7331c02981770112036c86f862301aa09bc0388d510bea1a9c2f38115178645546618bcf1962112479c837f039233146e183f3197e10948008cb6995b06c40e28cac998f331ca298de09a9f014c0bb826f00e205f431147199a9e05ca007d4c3001e1c62686c223045634326e1c09f0d2a0ffc662458f8b1e135c9c44da99bd212a460c4d7f8c7e36a2331c4c5064619d43314cbb8d5215748e386931765327670d8532990f0fd464e4bb3a5924ab20bbc26f190e2ecc65d957904de014c0339205056605dc14c80e12076509a65dcbb3190e32ec902826f26a60e5c9d9942699772ecc6bf4c9d80ca132c7784bb3993a48143548bb2993f053c2984bb3993e09bc64e82b301de03ac0709205190e020c7ef81a300a6019c14c85db19762ecc9038d910b4532ee6438c9f0346483a64fc26f193a48147d380531e2250aa64ec0531975320e64e8c830b4a327a6d4d2370629364634a8d8b8a3e147401b4d899ba219d46c84d7f84de55e265dc26f1d9d321e0298ecb01b6437c1378c870c0b17ec3029426990f321c0d18d7e990f508c0298ecb01b6437c1378d88884b1b847778425197616946434d8999c60a626bfc0531d96036c86f826f0c0e509a62ed00918b9354613791e50531353e265957e9a930bc47854d3f835e0df4a114d3b8b7e2ed441946338d5a1fb43e389d705e618ca689c69b216934460b884d92065341e02b82989a070d14a5d4325877224fa134c269064a0b3a679c5cd05b61902675c2dd062924a64ea83b91251338e30e91e48347118ca9c8601006a068c06d82b299c3197c669d0111fc52dc604e8b7087fb40541fe4631894618c2668d0391cf52ede5db8e4a916b2b045f589dd13ca22d44f64aa5954a1a94753407180e20222667c067003a01fc07882af067e0ec41b44cc580ce0144a334ca58b42419a647c2891395322e0a68214991337549fd8d7298f70ceca49447f88fe23a263bc4c51ea5318e2b48af49863038c249859b0b3a3edc3478646984f1a3c31f491f81d603641ab4077807a03f40c980769213247c4844c2596163b8c9f64c0b85ba42aa5fbc0bd25552fb62d7913a97bf123480245158a2a056a5e6d37f0a590a0616d85cd05012f2e11c81f2833f15c40cf4bc989d619f25e3c50f0af614b25e2c5671d112f0e08886ee97834a8401b85cd22892efe239858a977b35246c882bb1add2eee26c849697734b8c52b402b8056056a09ec17f02792ece3548bb2976f4d1c8e34bb58cce40125d9c55d06a20cfc22a4bb181c24a843548ed129992ebe07a90f4883f107c4704bad91b2051450c4ba7822a54325d1c8eb127e051452a4b9b8ca617fa5cccc491696322a5cac691071d2bc62b48af0864f0cac1938d5897231a342ae4b538a823fd4833415787823a4a0a7c14f02ae00da35ec6a50d7917ce1b185f28ebb08843ae4b458446532a5a0c4891849234e11188d2967f13147b24a77806229da371c2290dc52c2e2638b0a967b128c7b743418afe0d0232fc4c30cbd2cee185934e8aa71a942a94b2b861a3a5a592c11325b901760dd805c963b03d4a164b0780764e12582c57b276d2bf6266906095f7136485c4a9780d64fba374c3972809198610986e888cf119c33046ed841a1bb20fbc23503ed2a269b58f8094f7019c9e94a798a2e2a5a153c32d054d29de00e931e94cf170499445958b2a4afa057c0af2485297626a905f0a72562c72c8aa494a3016474c4a43a0c6057a519c2272881288612a83f093c70bdca21493b8752036406d8c891b1204b46184927846e4262439c5931ca51a2e19e863b2055115634591f685eb0bd45ca844d089211145c942f585ea1154229844f173111566f1845517210bd617a8de490df469c6e1486d88d22cda37acb811dce372a15bc33f056d1bc6209856728c9140e2b985031d4519562d38eab0b0d16ee92a86b08b330d14270867c89e316bc2dd921a858f) (q (ReplayFast.packedGroup 6 0x2182033c02707da019a03ec29f0ea1019e013806b00d2019c44683e70715019e44988b901ce0394035806900ce0dac1e083db1aca2de415f83ef192d009e0128019004e15940b08399187a208440e8819114601f4411403f807e212a03ece1d0fda1e7c10b81d1217a207c8c78ea51035009e2b2802500320584083807d08ca03a407380d700d6019c00c802709fe41cc1ab8630820f00640128161043a4dbc35780e901ce03940368069004e1c040838299061a41d4754851720a646c47da8ce310fa21dc442927b10d1041e0358069020e0fac1f2838a820f03a4072806d00d601a403384e30dea19b418983e1072a1a4c348835f2122414c9268583236218ac41985e709022d442c88c931abe2d7c08387c28e030064012816101ce035c1ab806b00d2019c00c8027102a0a4c3808b290cd90af66298b1b057a313a380c877069220e237ac06d00d6019c6988d5d16de0aec5a74663888e3472318c29316ad183e2c184968c0f18845ab46058d36192c4eb45b9817a0c622b2c6af00da01a42be9197241d156e06480788ab33b04519454f80da01a42be93b48a6f36cc65344f180da01ac034845520a5138e035806716d513162dc84f0894b0b045b1442984b63eea212c2e50765101696b89c087e71a541d5943c84df09bc5d288471bf90e1634d869d130d0c4631f8645067a50f2137c405172e2e72118c64f09c619da0d1c6310ced05de2e1826f0bbd05b6028808882c7058c10081fd1885058e00081fb17c9034604d923a80e3068c8aa80d1055e058c08983570112006c0288071038206c4178836b0a7a05da038c07100ce10f49e8817d04aa07220b1c0d1055e01c40d1806702c605b408882310112006c07884db1ba505b606882ad0c0e183c0b680d102c6455403881a3019a0c4408a837f899e1402188c385039218341bf836b0c0e0c446ca8c0d18ce32ac682830120110c4652e84a482c70344157807102c506fe60682071a0905b60288cc501aa02220b1c0670dd20fc40888089003610f407840d1a2aa01c4307860d019a068c59294250622016c0b6816307e206d429a8e3301a1058e3078071164a18340b680cd22aa5094188860703460cfc158801f006209e4044883d01b20444552854d07b60724320801702c505b60e0853928d60fc2068cdc11b9a37546ca8c67211e373a038c6070c1a03340d181b9037e07148aa8071003e007403f8ed701a21a4c1cb8b25284a0ac407580ef209e145c2a490970c820eb475482150a0205b20bbccc91a5630848048c8082e713545bb40d181a250941ba958a81a30714038801f003606bc303860d0c82034426a8e670ab2562c2d094e5199d03468aa80cd00e201fc0e281af0372183cac58375164a156c18b853109764a244868beb137a26e46f589ba80e3019c04480d501a200c428d854f00e103460e281b9011204540d1811301b203548aa81bf019a019c01b82792b1609dc1888279209e181c30685170a92425c32080d11c420ecc0b6c311096e22d40b68e1300b624a42b2864d157505b67098e110b4a34b2068c215002e3aa2066c05304de05dc04480db21be03340d19578819b014c13781770112036c86f860504de014c0bb80710112035403380cd0ac6353c65d40cd82ee188c0b680cd037206ec6e240cd82da05dc8aa8623019a305c0e28c04819b05cc0b680d1019a014c0bb808901b6437c033862301aa09bc0388d510bea06141b580f3178602441f98c411a3e04842628edf04562f3c68543f382e605b4068806100a605dc8aa826f00e2188c04480cd030a0dac079822307e631d463584c50952011c6a4870087e7088c048812127ce3b7c2628da882e705b4068805302ee0224311826f00e20dac08a8bc322aa30546fd8d1d037631cc6a4900882db0344029817722aa09bc03886230112036c86f8d5106d604545e1816d07e605cc0e28d21183631e414982f1201105ce02981770112455408a816d180e014c0bb808901b6437c033862301aa09bc0388d51178603cc08a836b0bea0334068816d07e6061404881731886349409084cb1dbe2f3c6864173812205dc3118bc3030a09bc029807106d6022408a80f322aa10942658d4902e510961118edf024231821f9c06f037206ec37a416d81a2033402981770112036c86f862304de01c42f380f31c7e2f0c8aa842507e610a422187fb0ef21dec72d875b02da06e40dd8c0882db179c0c2836b000204843f4816d17ce08ac33a86631ce22b3a214c3f302ee45543118c11038a300a1f9c26f02ee014c03886231786022407980db21be179c06680d1098635442fa86a7030a0dac04883f3085206ec0e2870b187e048476f822b1a12345c29b94608e17130c1118edf0242317a214c4c3030a0dac68a82231dbe048463781b91b7d0fce3fd83f30eea174436f8f7505e23f8a212c053084a06ec6d78cfb17fe368c11180910886321a212c18506d60a642e8842500022f745fd870b0fd11096261809107e633dc62d8223298d0fce254804708860fd43fd9479083503460bb862301a2071471f8bc317f20fc2068cd4f00a605dc13780711786188cab681b9194d033602981770c4609bc038836b1c7e2f0c8aa80cd1e160bc4068842507e6514c0d88ddd0642369a212c425064630647018d1f201206ec63a44259b4e33e45fe81bb18b9) (ReplayFast.packedGroup 6 0x1be60cb86f891474d24451487da69221f22cfc6af0b3e474265dd0bf058d32de6e08dc7088637325ffc02117fd32c621d93a4995f3c6c5cb87f2995b43bc28b88b8994f26f41db8a1899431ddc1d64c9f802e318264ec5c708621474a2a45478a8e4c5480f4c6b814212c2496cc6b125a248264cc4bd096a02ec05a84851931326e2b3897699332094451492d876e24b264bc2490b5531be2b38a52985b10dc9d785bd26c6151a5ebc1eb17ae166c3498bf497af07ac2ce417b886e15f4637869302f62fd49074083810604725e8cc2d17a22f5c6664c938ace2ba2643c567149d2a4e2b38a929907246c640c3bb12b9241e2b9890698fb3a343934b339666289a63cc9ff076e26d2393c6a5086e15e428787270f8131d62b38a9898e328741db89c098df1a9421b8f7298d70eec1dc89b68a8f1a942a34bc397860c4a632c649235931864e38a85876e288a14dc14f0535273e4e783b71509317e4e383bb127907a655f81e90b39317689f821c8667439c19940cd819a461a62dc0b50971316602b8059043920e641c821c98a700dc44892c8989f270c1db83bb143e005c49c490b8ace15cc48546b5a0ca269435a433386660aca4c7c98f076e2592625c12d075d310e2df8ad2869f439c1a74c3d84860872618c17f07293086159811686670ccc1894bc3a59e0c525dbc1cb17860722238c5c1176d03360668470920f159c4834c1d84fa0c4a60dc50f0ac1306628b92ea982f07240e681530111305628b85a120dd304e4b883b712b9304606c80dd0b4514ee1af83cd002e4b4c83a92750a75301e2888694980b1d6c4494c0380aa0c621ebc3d707b203c25ffc0bb25552ff634983830ac12fee2968513029e14d25fcc3131a0e0c52308c68f0a9218425f1c35f079a49dc96949db93b60e525a7d03d02a200da1eac3d501e12a2e21b8b04919b146445c44ed97c62e7451a84ed002e2c92276ca3915161fd43d887eb1c461fcc36487ed0f121fbc5f18a2f173a2fe459284ed169e43c45008a2d235a3a4c3248653077e45d451885c5200a190423982e525ea212c349903c89db1a642768a290bfe13ac3248653264a28c4181946f204513b627685a70ae63a344664bf9964a1fd43d887ed0f3e1e545fd8259121a2fe4515896919a228b25fdc79f11822fe45158cd1145a1956283865497f328a430b8a2a97cf36246e54be3946a28e45178a8b0fe62f8c5ce8a3917ce3c0c5f5c64911412f9e5ce8a39145e2a2c51887f30d921fb43db865320d6340c33c4be5876210a44124be3972e0b1a5eec5810732373a5e7c82510f92f0678186650cce209474380f09767171441e4bb1817a08625ceca37245228045ce8a1514723a942b1853502aa15cc46d4b9d946e285451c8a01078224347384b978c9a19b2380c13f0e012a2e3568f1b0d3a2a2a5c8c6650cce03c25bcc66522ce13548024b7186be08e41d74b638a1e22e25afc4e127992d460ef887681cb039410d4b4f891a43ea2ccc599166d2ca6606803b01ea3d32592c92f077626e200cc01919392c6e00c8b7081a300640684ac38032364255fc0191b152a9600c8bb294f3006464f4a5d80322f02528c01914a1053e00c814e930f0064618497f80322ec241bc019106d249e00c892691cf006447347d380321f4a1bdc01906f504c600c8130925300645f148b98032473a002c019000922d600c8ee482eb00640ba48a78032528a451c0192941224e00c92e49123006481d488d803252e2445c01924b1221600c93ca90fb00649ab487780324f42434c01927f1214600c933c909700649d3484780324e8a41cc019204120be00c8a78905700649cc482580323b52297c0190a5d208e00c92a090430064948481f80324d1240ec0192695206e00c92b48eef00643bb48198032432a40ac01921311fee00c8fb68fd300647dc477b80323da2078c01901e100de00c80368eb7006470d47519fc2166a38cd2e920811c2e2b6861684af02cc12b4701817a474410d8473262d1bd62e293c28dd303ac06c83570dd11b9650a83b713711abe05e83168cdb1b249ee86788c6311e482e4617a5d249aa2c8c2dd260205c22b2d1530a65031e0638057038d13c627883a92831153e26f8f8289e312340b786430b8a3eaa271d04711321a3c246816f2876166a069cabf01a62b0a240c0191b16500401b43df8d2a0b3600c8f8a82bb42c42ff410783c6322a074c019243e410c16c8d8a81cb4eb410e406d875207ca022c04505f6099405186e5059901ae8ea86aa80d3111c6bd406787ea106200cc019105d009e3498b90804b15cc90c401990a20064357919a8033009c036806900ce483c0358025003205741cc914d18c901ae036806b00d21aa427890530d26035e1f0839480cf009c03386a901ae465c2b1887d229a039441585031039039681f882481af01ac034839708aa153a033c565004e009400c815d01ae039412f8399187a2052013c02700ce120412180e901ca041c2d181e725a60f7a083c243020e0f7e445888d07be2242240c481004e090c45c869d10c2229a240c87d004e090c12c84810ae63c7471844818d422084430881c80cf009c12c824300ce120440e83df104512060338027048615cc24088a71e3a185a240c067004e090c44283df8d322182083c06d00d601a427886a920a60f7c67340e78d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc6f585e30d1e17042e18a7911ca1e4c4744bbda53e17840e383851b421ab2302d29f0bc2071c2f185e50d1e1a249f98dfb177a0d147018a0f141618141634e038d621fcc36487bb058e37fc3c98bc9148137fe53885ef14fd37ee94f81c70bc21ac46d0c7f30d9237ca53cc3411b4229e26f9c97513020b1c667897c9be34b6c4da4a798afe29e25decdf1094a2ef429881b9073137c62bf846b07322daa6f5c2c718be1e4c6274de982260c626f0ca0f1bc247ea6f2d2b31bc74c946f0c3451bbb0c641899155284a470c5ab4dc39b862c926edca3909d229226ecca531d12297a6ebc2c71a261d145278e8914b5372e6df856d25c137162b78a349b8715d46dfc8cb077622f26dec56f145136ee2b78b249b730eec4dd4751891a46ac0b8883309be03b43a8488b8d4a222a6d9c48d235620cc6d7c4d309692ba62398ae89b5317e471d904895d3192482442ef95b21b6406d82ee92b7244c281895a85bf0b7c5e749f38d9a27ca367d0e70d9d273636689cc933f2ba4571899f241a27b26d3c8210979368e13d889101c20aca5d3cf93174e12da6d0c09d15b1367e02b80be84d33bdc1344d9b8aa211b26ccc5c528e1357e24380f092c7258c2ff896a860f0d2418348f98ae623e26aec5b7199922fe2b988be999b192c23c84eb24c92656a1286a28f2744243c99378932326544c98991199e263261cd0551abd2cbe15a8b2f02ed2dce6c28d55273a0aec7e48dac96db0d244eb4b2396e62c8c5b64bd59b8e37046668cb695af007c05f40d395ae034a570cbd51872000247ed2bd00aa1862273c4e711f92afe55f8ae085db0b341768036851b2d5404e82cd051a00da684c2971d5647fa5a1c4df10652c9e33b84e11ab91bce2328e7a8d0f12349dc883684ff342413f930b12021bca331cb430d0e1144331490181d60ba4a5f4193832624045934d9788d212f231cc5cd0c71364695c84ba8c730b3431c809d16a92bce21c883295cf079c28e84950b392b965798ae715c9362e2e582ed85da318a639c0db01ba19c231cc669059a18e40708c729afb44fc0e0821c95732ae42b7923895e72bcc9248aee9af30b8c6314ae1892a100a216c3fb085a20ca56cd28b06252b5e56b8ad915c135863228b610c7d2b66206841115b12b5e207841115ad2ade2778ab696632cc42014d438bf61902173c2e716dd191e26a864698e7172c5aa8e550ce1318e245864495e3084c25d491998c6246248bcaf1122d20be2498ff8891f3064247882e98db0fbc10c4c41970a34140c68caa987f2a7c35642a79c22360c70482a71bf930ae3148c2a9867122c7d44b199f662c625bfce0516fe2eaa615c5811206373a5ccc66917312e2e5c58560973324146ea4b8d8c52350a5c5c1a70aad2e2635289290c352dd62538c2496634a74019849c83272e640c9818d1855112e22584479662111c2288dda889737645c4844b1bad2c662e288cc915b22b4584844717aa000458c81fd1865233692b88cd006d2c865908c6d088e31ca591c4510896367a58fcb1f16452c6661f844718812c5e58b82bb16312d2e25a905f04dd2cd648288fa956f2b3c2758ab692032d2c59a48fd920213ac47e4b319716110c5c64b2fa84a1d24855448f891e03c2563cb7516b121e643c8d8b16622cba562c52d27821d6a482cac71589139e27384ef1209350e4378b9c832335bc0c88c90959b36ec5664d339b9a37042548c0c96eb35a42258d6c96df001c3204b61867a0b9a5aac6410c86027c16644a5894a2dd45aa82bf1a8512966b084a51a652c466978bef05f635621b6cdb519520db46b8406980d22c425aec4cf2a092c465888b6096b744b48804b1196b6110c5ae406980d211442258d7880d301a46be4b0f807a00ec0004b0d961a2c442218b0e96db2db42218b6e958f479c5634d8b88a2111c65c4b7f889638423cdc6350f363452437cdcd170a11446e044af8c9a12ba136c86f04da36f45bf4ad1970a37342258dc6959b2b346df4ac7958e2b4256fc4e715bd09b68ce826c9b1303bc77e4d7f8fc219f2566cb81088e3712562cac515991e3e3c785fe957b159c2b78abc9af7224441191449abf47749e092932556015c00c9287017e0374087849f096935763e390310a1535461af8b411045353e84489291125352634d8699192534fe2dc86af06630cc47e14d3183ca00da694ca050c2e280a692c57f0bc61a3c2984d21a3ba4a1c14880188e031c047444d1fa576474265fc5b1197e44022a3c61d0a8d17be2db86590bdd34762b38a3a9a3300ec38f4d17a04e142c80e83291e5d3456326911c9a1b208425a4d0b841247f2684c3b3297e1bca683c3c1248918c620986309a07159c46f4cfb80b2476267cc4ef24f933de2de883c99eb13ac5204c2d8c3a30b2673c08d22e245049bd4ce3a3ba178c669c15902a2224222bc07508ad16662cc85b8999f192c2ff4ccda96a33262238b84998f465484d4cbf8506167a434c0ef10d12dc607a8cbe88e316f423843d987b22dc25fec68d17f91846352861081d3446c07446178ace185a4f1c0f513c51f0e07e87c2846f187480f406d846e01b253bc03314ed1f4e29587d2918b0c7c4624343868652f263bc32318ed229e04c88a6998b08a47ab486981c621a265fc0471fa120de28b88368e8f0d143a34731832e1cc265ec1032a61) (ReplayFast.packedGroup 6 0x9640d781b70e5e41da13dc117128e188413d83991a96365464782ff13e109ee13d887517c11b3e54f86ab0fda1edc4cf86cf14da104c4c84947802e2cca43ac25916ae07144a8423b822e22fc11d920b0c424d0c86e8875060b0e646158dc11b9e352ca608dcd227e11846068dc7060a338243ac1170c42482c0d7898b07d6530211dc117153e1aac3f986c9117e18844c6823b07322f8413dd425056a505413d86408477045c31088bf03f2061412c823b0afa36b46aa8df71a4e534417f804d10ea2ea438f913f183d08ee08b862109da13e411d88f70a72150c9f98b57038a2f8211dc4f91b5a355470682ff09de251a0d7cdcf1aaa36149ce83dd289a06bc11d8dde92a3373c9ce8b7318b922fe45f856725c122fe54f86ab0fda1edc45f840525c2104c6dc914920d625424c8cc8f20d62b724add41107764522485d4a70f6523de13781c5196d22fe35587ed080a1edc8cf85d911374524416c3bb13851b3e54f86ab0fda1edc3ca86cf233e415c52746cf94b23cc4526462d8c022ff220fc17f071d0f16324889a85df0154177427f8a523cc420f4117a53e178494f8fb1022d09163478cd30a65045e08b83e5038e18b41228117079a0f1208bc27f048a0fac08b427f84fe18b4189910d063202dc0e390e7048a1b3c2f186a90d2230c441646cf85b230a4425462d838e09fc00b862d11ee264231bc8a1166518b612283970d5205f431b85e284ff09fc1f2862c8c6f1a3c5ca462d848a09fc1e681c713360f164ce831284ff4a7c2f0824504fe045c1f5827fa53e09fc2f082450c5a0f144ad462d84fe071c49683190626178c34786891f86036c36c91dc878b17841af92d30d9e15e483192750c5a0e521c4d07525a6439c4cb427fa53e17841e289a1117e071c122890b04fe256c1dc922d0f42289a13fc1c7048a09fc1f58d490d5a1fb43e3890b07120c4c1658e75058d0f1694f85e1038e091435887f30d920b1c31b834507d60f144add07521ce4d7a31bc245038e26844d3831321ce0b2c35882c70fda1f1c3ca895b0d52178c34785ad0d220e542a0863708e6165c4ed8dd71be9269e35887ed0f8e24b483a8c5f25a20b2c73a8c4e92b71ac43f986c9038e256c18c8313124a439c2528df292b7268435887ed0f8e071c122892d20ea0b2c2f185ad18be4b4473a944912b526864d08244878b37d45e48679078a311a4d0c39702fa4ecc2f1499d8bc6170c9c9499b879a24b24ccc39702aa0964976913f039d064e0c98dbe932f49d41c541178bc61794a0d811688170d842054993919a00dc349843b0ac1264635887f30d92263600b8a0b193d262e0dd8d7c923b0f349c948f787121a6c48588cf18262ccc3298b6c85570aac5b748ef84a6500a35ac6a926b6414213fc3971b95092e7469334848b091412589e10d69092e12581c711de09fc54385e1140d09fe12581c7141a09fc50748ef838e23bc35a824514ee43bc47b427f84fe280a477c24b038e0914477891d13162a1c63a85e124f62a4a4c5c24b038e0914477891d0d621fac3fa8e230f62262c99b92191521262e90c8a8c923b2a545508a8f15524d6454d46b5838e092c122801718f1092e12581c70d6a260434e86ad0fe61b244c585e113211ad61228a7913c22474122824b14f2071c34e86ad0fd6388c2f1929f0bc21a442e185c11b0e26341a28319062602dc165884b077e264c35a8d13134d264e74989ac931b1ab43f986c90cfa275c4c6922f0c96269a4c6c4eb1331247612581c7123a26744d489b113364d644d0491d923a29e24c5c98b058e26149cd8d069317264c4cb898d1a2a262a4c8c97d1322502c4c24a79848a071c00b824b1825282e1638651199e313a4f0d0f919c525c644885e292df13bc979494793c2276497989fa92871fd43d89218923b091487c81c714ee23bc47bc5e3105b170c44880b7278d0a5e60c924b105e20dc43b82d70625092e34e81c7058e1ab43f986c90496291452487930c9a290493091211451092e34e81c7052e1ab43f986c9058e092c3c98de5224220b2125c69d04961ab2477c1e70802178a14bc1c7048a1a7400b82c7052e1ab43f98c9f16661b249ae465193760edc50b429793762914a548a4884ff48d450986ab21624d72122c245141e09fc1228a53048a071c16389810ace3874125c7f30f764a7c2f08dfe848b091413f8a05049609140e382c71be2280c2b386b10fe61b243f687c712de13ac3288de122561784505424b848a071c4a38943123a159c27586b11be247ec3f983450d92377414b85e11289091634e86ad0fe61b240e382c7048a24c49ae8940848b071c163869d0d5a23dc12287930fe61b2412585e1148220b69ae8a748ca31fd43d887ed0f2a159c685924e84971ab40e383bb048a47044774245858e1fd43d887f30d9220b4418891b12ea0eec2b385ff179247f432786510496091475b48ef9462290447789c291ef09fc0e382c70d3a25dc51d92e10f26293c2f088ef145523d646c83b9117923ce48d88f1877225c2477c4e91bc518164df83bb126909fe94f85e1038e18142b19063177a15cc13f85e30d1e16b42e085c314f223c447988f711de333447a427f8c0a4a7c2b190630ae636fc0e385e31a4a1a442e085c304fe213c0a74a07941e280c50582c71aba281a5decbbd253e18142f081c7058e)) (q (ReplayFast.packedGroup 6 0x125a011c69d1531002e005811714da2924011861714ae3a3447685730d621fd43d8921914fd008e005811714da29244c28023128204a4476857304921ac43fa87b123fa29fa094c2f10772289c0d582c714fe04a40b5c3970fc504a627585b10c2e295c1dc8883246a284c35692f11c5a4c943f687f30812103c20a828506961e243e386c9147217fc9f1864f14c611e480e90231a2e379c10582050a1a0d740b58128835752048459235068a29fc2759324804b0ee4513400b804a002c16381ab0cae3c6c3f687b7227a1f1c2d887f30d921f220d5cf1b0fe61b242c4400b804600940db8f1b0fe61b2434c811708ae215c52282970c0e0d141f289d7117e19243298a170016290417c81aa8c0f008c01281b708ae0a5c42b897524963c6c3f58e23022e422c1898319142e0b5c16d80b705f2181c632875b0b8a301484480330d4e40141468e3b0922006430d80f10cc20dd4a0142f992ea280ca1286cd220a29043248d98852f215c78d87ed0f3e0be451d8a17052e28f485e839f173d115e0118025036e3c6c3f58e23022e115c87c87a3068a0f9445f887518ca002e1f288bf07de0fac1a98cf300160c2c32086a31841002e9768219043a04b40ac82cd051a18fc0fb800a90eb3c6c3fa87b10fe61b245e48874917f0b742c883b127b213645a847a3a1f23c6c3fa87b10fe61b24845831306320b6c05080b70f461bc441480a11e361fcc36487ed0f12408c2758473264240144be8607a1ce18843038be1072e3e4a378c6cf0de1181e87386068f471d6c78d87f50f621fb43c4942510ea4c7432486530d9e408c5ce84730f4640141cc862117c225f243ac9811446283c36786cd146a31f453848298c9217fa22bcf1b0fda1fcc364857f17361e2498e864908ae0d145e44457863202842bf8617204651bc52741b79e361fcc36487ed08ae06dc16386570f6e0b1c89e85b10f8e1f263e481a30de33ec451a41b79e361fcc36487ed0f1206dc3789481105106de78d87f30d921a644988a450772285c84582dd068a06da378cf1b0fe61b243f687890de220a66fa84eb0bfe2f249908649068a0c64050902308e640143b2ca1f0e4f0ee449c46f19e361fac71187f30d92422c1a28bc9141e3a4c8d683bf0c924f6222bcf1b0fe61b2422b82c70b13162432bc7a1148916269ae857e88af115c17ccf1b0fe61b2434c908b05ba0d1417c908b068a3c6c3f986c9179215fe30b8a5288af06bc17fc6171bdd068e32681a285f329140dbc1ab13ae194c52041af92620ee450b40258046045c78d87ed0fe61e243648a3f004a29a45e484eb0bfe0d1499086490632299480280a108e6408a0bcc40d08ad0096163935d14d1008e0bc81af0046251c4c289cb191e4b5453a8b3307760d7c4a08bb3002d008e0db852102f23c6c3f987350fda1edc34c81af06d6045c17c802312ea0a2488f920d1c5a16cc2da8a4506924c9c32b8f2d05924c9415484510082466439540238b123c6c3fa87b100461b3c4b989810afe009446140239e361fb43db8699051248340118e2d0b5a3ec417f45899e361fb43db8c830776440c906892d058e24e41af8bb285ff28c451a86290d4e0d249938f171e590be678d87f50f6226ec36789b905fe15fc465857305f115fe2bf899885ff24b41af83cd20f220a217cd219138d06de0bc81af022e06dc34c82ff05f225d4378897685f33c6c3f683b70f3e1edc34c8289223e38b434182f9082619441af94890eca28f217cca1925a652240e88589149506de78d87ed0f6e06dc64141af822e29b408b89c112f63c6c3f986c9117e28fa0bcc2f9035e05e44c28f1b19061fd43d889750d9e31f44b9417982f2272c3fc87f314921b244918a7e82f3045c0d782f902f21c9c1dd893118fa36f452292b324f91c9e43a8f1b0fda1edc3f986c90046248c62f8e8d0e4e28d20bcc9bb035e0be478d87f50f6205e449686cf18fa2e720bcc117035e0be40bc8e8d073231f431484f913b237320bcc179105336fc1a0c503124105e64148f1b0fd6388c4688dbb27c626d48d68e930a1e1af421b8649077e0d040bc9275171250941d848d19e361fd43d8921918bd21d64bd8a6d147e3c6c3f986c910ea22fe4918a6890eb3c6c3fa87b110ea23442b988be85f3045c17c897b12ea185c4bb42f9822e0be4536894794ae185c52442f9822e06bc34c82f905fe0a2471685ad128e29141a493271e5a192414e9470928f1a6478d87f30d921bc4529892386922f2217fc699137a1bc44dd41b78d320bfc97081b70de236e217ccf1b0fea1ec451f82f9243229a245fd21913dd1fe691a86ac85ff3c6c3f687b7080a447c1dd92e1082624c20dbd149124617620d7c117035e261478d897b0fe61b240db897d12ea4b5417f8bc9130106be08b87f9035e3c6c3f987bb022e0e6445f8947051218846a54947938626d44af8653138d22fe47189c1147e4b1453441af822e06bc3fcca6d191e4b5453a41af835e22fc7468f1b0fe61eec3f687b70ff2270c4da895f0ca6317a45fc11710eb3a3420247f9a41a4b62367c56f26110c1615b94c0835f2a7c08b81af21760be413dc27b0476326a13dd06b190d08ee14487f8835f2a7c35587f30d9206bc4c2898112fa2e6c4ba41b792d6259c3298962835f045c45f823b0d9e188413d920b2686437459981e7060a) (q (ReplayFast.packedGroup 6 0x1976246865c8e9b1ac43f687f30f2a1b2433c8dd88e2b1c2c5c8871507e220947cc8dae8e2b38f40ba94948e17190431f93f71abd1b0e2d18f0d2921153e24691ab1132079c5eb854e8cfb009412c82430cfa2c4a35bc1410d0a0dc433d848d02de3c4c2cd41e1891a46ac0f08b9110651a162e28a9f0d5a1fb401281410d0a1a3c2469419222e079420a80b9059919ee33e85038d621fb43cf8795004a140c1db867a83c312340f0859a8d0b16cc33ec8f9076e233a2d9c5b31396271c4da89b72816270a33dc9bd12d226fa2d9c79f0f2a00941db8503943225a450d441795fa19146b0863f05c2134c5c88670882b087410c812d07b744d47544371847e31ec1ed41418282158c7d7800b050648d43568e2d0b620b1c3f986c90282174427a80250ad6105412c8d1d0ba217fc3248cf318b20a62146c03524a1050600582830d621fb43db91010ba213d401282c70f1a16b40a0828d02aa4bb4995853520aa0c3427c84ed0c5223dc71d8644851b0a0c96a85d1004a0e641468a45148231f427c862925663732146c2830ba21e9c7d884ec8283002c141878d0d0a1a0c2d686b10fda1edc88082c7246a1fac3a68e230f3e1e5401289471a5210541e28371028209644a18a3b147a149c09f918f1d4a285a0a0c00b050610542e884f50d621fb43db9101058e1e342d686830f3e1fac71183c50bb234a42da85b30fea1ec43f986c90f2a0bc4904802503f2140c146885511ba28ec293841702821b0475286c2851b47f42ff82430c923164679828c8ad715cc68142038406212a281c8e114961c2c51e4183a02a060c1b383ae89eb0a5400542ff8a223ec48238e7b1c82043c89a420385ca21f20f4c5c509c60d042468b41176a40140b782db006e07a45c8882118b5009633d802482af13bc64b402585fe055c281930f004a16c452b8941246a222471686ad0ad60a0c3f687f314721e543cf86c914fe19b43258a7509ea080c53144f5993a326427084f709ea19f44128345114602ec18c402582ae00940ab89408a07140c33dc1570ba2250491a86ad0fea1ec433d8fb110ad19ee53f8fb109da13bc2d58249178e23b2281c503058e055c17f8941246a295c31986ad09c61fb453187950f3e080e5e28203217918ce01289408a074c3c0abc1570c661adc33d8f1b0fe62e5c2818bc711d119ee17f8f1b0fe618cc0ab87ed0cf61a645cb87f50f621eec3cf87950ba2283c43d8a5311fa15ac2b384ed130217bc5388c9d2072326235bc1571e3618cc3f98b97127919ee3198f1b0fe6055c5cb8df482af055c16346338c661e8462f463382ae4b421aecf1b0fda1edc16385b12202318434c864d0c650d0605d913482af0bfc78d87eb1c461fb43cf86990e2a0d0444d815707720d748d686490d6e0efc9ec8df50ca6287c2e283c50a0e3ec46f7435d9e361fac7118a5f10ca286c49586910b8a40bc33d8a5a82af226c1a087151e361fac71187ed0f3e1a6449a91ad0c921adc1df93d91bea0d7432988290b8a0f142838fb102ad24ae16e87d3124240cc40f864901764b34991489b868217442768f1b0fd6388c34c91ad0c921adc3a983bf27b237d2416c75312ad0d0638a8f1b0fd6388c3f6879f0c0a317c44d892b077646b41a08653119620b42e283c50a0e2f1c970492b9e361fac71191ad0ca624ac2e2893892573c6c3f58e230c0a1fb43cf83c50a0e3ec497043c5a35a0f142c3489b98be17442768dbb12dd1c5678d87f50f621fac711869905fe174444d84e31bea24ac2768fb111a2171492f8cd10ace1c52271c48d02e2164434784e292571d4c6fa489b85fe3c6c3f58e230fda1edc2e88c5f11a216b42e285d524be226a490c2dd205e3444842882491fb24f452f8a530ace239e5e290bd03f616a2468cbeb23550bfe2e882fe82af055c4a44829928a055c4a5471592aa0ee455742ff85fe280c34e893100160a0c35687ed0fd61edc3cf83bb1c4644044dd82c71052171471681af0d060b740b88f03148a11cc52486490b0e1c549918a3d077e0d1424a8ceb00ae228a414c2ff00160a0c501869d0d5a1fb43db906b14810bfe17f88e700160a0c1dc83bb10511e9e20785d90f4e1fcc70f4829a46a29fc4e58a271c5a1ab42d685b10fe60b1c36488fc85ff002c14182ff0d3232ea17fc69911ce002c1418f1b07724b5471687ed0fe61fac1dd85ad0f6e1b2471185d90826103c17f882909da234450f931111fb521c2ff4829938e288c632903285ff3c6c3f986c905fe4b84819882914a5239e4a0869900160a0c65d800b05063c6c3f687b70bb2103c20992d5127224cc49788d197661f041399012914f0d941c84129804204a2177c2ef278d21d62e2889290af15bc51c4839924a11b2247c02f091d0e462e6839083d300740f445c98052485a205c5c908151f8e2e58d788fa7172c63147c98a2614b23d1c1510fa5033630e80cc8cd7442c41c4661993e317a0f4c0df03d113c61b38c4a8903446c24044e389e2138a32bc0ef1a75181e06e898680db24ec03645898136239a2bfc2210cd5115e08688a6860b0adc31083051d5a2f82182c621060910562bf8a4486bb27fc1a5c3b912550be6412829783d60ec20dbd08b0c32492c04c80b7117e20946888691059a078c82541ab85ba4af447e801d0042415409486912586412a094c1711a22) (ReplayFast.packedGroup 6 0x120420b485f8c4235121c4c3cd07121a9c5f141d583aa4992144c9c705122602323cd9109f1186e2e28b9101e2191c30d4857a6fa232a3dad06b27ca1ed2069c9030b02034c38384f91bd921461b193bc906b2c8458f482989324a4a24ec7b309391fc605c913483c307843f847f98b8a10ec3f8c48b08051f2624591d08a5f1f2429781590a690c961928a248f1b27241db8a248e9b09640a9471f8c96499238ac48d06211c1e55b8adf159d1b0e13e8ad8849715cc12546bda26a2cac0b746b786be353a357cb910c811a1692d82c68cff51e4033467d85b6105a28dc67f20d104f628d813c8cf705f4a09816d039119ae8aa86ef0cbb045425e461182fa10dc35e928d0a2e0d448f886108c6f20dc247885085030534335427788160d8413b82808b67159c42f454f879a484a28ac52d0a2a14d2281d30d040613de24584b489db1a3c16681e5283112065a1863e886b122c01b44318cba1a3c2a7442d82a6094420a44179a8212021edc48b0b964d921c8c567121d0d7627b8e9e84f717141b8425183c6053410b4141890e36ba083d2a71d5101b60128251028201b408391d1166e13347d8927084a300940368141020e527405e8219202a41cc0a881c521da1fe43f986c90fda47448d88251091600dc16d8cf3225219241a2883507ca0fac33c836d141d094659b91d1099a11cc05e821921da1f1c12881df10ee44a4165901d058d094659b91d1099a3ec4a828501225216e406d8ec8820f01b48d78107004a084c0a0806d1f6212f425d84cd24e106f62679270820f00940a0806d038a43b42e88fb1037a13b41288fb11d1a46bc0838151059a105413d8bb3103e0c162458cb084f709ec639870684a305040368025037a3ec42e884ed0a1e3a340e290ed235e054416682ed020e0944599827b0d4a09f45f58b5484f7187c5a54251a8fa094410883da84a308647408416820f041c04341bd804a005c0de41e1886210b20e2c159271906f63fc82c7166605041ae81c5138d02a63148621086a11b2036c025028202a403685d1037a1fe43f683ef0b720a0c3db81dda2020b1a0dec259222a094c1cc8c2b037a0d4c43b8821090e48720dec0bd22520b5c6d340a9828201b401280bd0432077405486890d1e00940a0806d20e602f410c812d0136174412883f1068a0d4c0f0821f1a7e077c0f381bd04f6208459b421f851a29420f0c5d1004a05040369073017a09441f88219013622fc0f040a9804a050403680bd043202a40eecf13196502a6012814100da02f410c809b0ba202a40ef81e7037a077410f83f1068a0d4c6d3827a83bb22fc67541bd817a41cc0ee81bd04774a6495540a9804a050403680bd20e60864096809b05e212840fc85d103c208ec0c2821f07e20d4c41a830528e218846828c0d1b6e089407b8f5701510c169e2817524de487213dcabd158248bc55d421f84a241ca0dec18520e602f417881f9037a18a4436844114de087c128c3eb225216e4138901284774eac0b0801f278d0786012814100da02f48398219025a026c2e881dd0ac615ac0f083f106aa0d4c41b81f71d52073460b8239241e38cc59b41e183c241ca0eec0bd20e60bc40fc81dd030a06f4314886d08820784537821f97021fc460441e187d644a42dc82db202506f60c281bd1b9e34146db8c0d0376089438f803b170906f60c281b9037a349c6ef8c1f1752089468c41dda0e602f410c812d05e207e49d58161202a50841cc8c2b0d5e492c8e88b370072509416b88b5043e07742328cc71a0107766828c410e3e30320e2c64d03b901b603681c5058e05040f0823b0fda1fe211dc025002e1edc880823b0ace263a0f0c5b10d621e340ee864d270d07763f687f30d922c9a0e2cc9f0049041e08a8e9e80db00940a085d103ba01b412c9115020e0f9c3d3410784b20e6412d82530a9e1b0c1b886211ba501b60ee85d1052a0504012806d0b8a1e9c1f083bf079e0c145cf898480db52bc012814103ba0784083806d121a07141b880db0166369a0e2ca9f217609ea083c15301d603b41e881df04a20ebc9bb81c3103a1a4c8ba86710876225a036c025028207840a981dd0a9e174414a86c3038a0dc40598e81043a041c09f84150c921d341a2850307e20efc03683a71c4a1f4c4c28037191e0e443a48d4a8a070d140de81b9023a13dc3148e12882b45d420a8640838b050401281dd03c2054c2818715004a05040ee81e102a60714281c0db016631cc5b7810722ea10561728036838b17443108025028207840ee870b0c9250540e293431c7907162e88295082a2d5c0e28d551b0a0aec6d64415914226120f0c1dd028200942e88399185609440f0862106e202cc74080af043a078c0b0437197221c2a128c91f07a20fc20f0c54f0d86374a0eec67d109e050401281e10d1e1a4434485cd0b8a1a1454f86ad0fda054c176814d042e07740f281330b66158c9b9415382a64e320f0c84f0282009420a850304a21adc6c4837103c1105633d890d086e1a9437a86490c6d094633d8415109e05042e88295004a140c24691ab02de2ed43248665284a1adc1ab8b9103c208e412888a1130a0fc40e18f7d09491ade05991348cf72a7c35687ed0f6e09ec0a08db30a0510564278141004a0e6435b867b07e205bc48f8b3b08291e9e2e685cb0d220eb4002863d0975)))) (q (q (ReplayFast.packedGroup 6 0x13341478291070a164405e9073176204b42ca897f293e069485291730b9229bca2e8ea8834b02f411d838520e62ec4096897f293e0a441478591031e474459b8ee7099a176c24f8a6f06ba46c40d28877046a0fac0e641a587f641cc5d89129124e0fc40d2920e893f47445d88b37099a189c24f91290a0249fc1d588cc893f0d54280423b870a16442dc8ce307de41cc5d8812d04761d344b8423ba0e62ec405e823b250e079c497418f870a063c2f24385813e47420c7cd3911f2063c839812d1761063e0c783ef2251063e0c78f6d04b6090c05e8d3911f20a449d7859105960c2430580ef06720fb492391d1093e255c4288b3709c2191c2ee91210b5a0e144d589b3135e3aec4c44385870a2324677460b93164a022c8c59120e62ec409681c729321f244bf459187de096c129912905ae474445a8b36831f09640c7458da72e2f0a2c4d02f05ba4f642c887d30762136471e85888a9f0b749ec859109b231cc71e8bc28a9740bc16e869116dd0f1e3508aca8657092445f431f9b0236ac15f8ba085ff164ca0642a7a3960292143c0951f8104ee7268380815f1fec04c83808157018c00b407784b603c2031d07505ca02ac05780630b7e1aa41af892b1b0e4b4c1e685f30a9e0e5434a83ed046a314c8a1813b1c41018e057907505ca0d7c055892b29024b4c1e6839b06d6188414a800b00ee352c6a6839707d60fb442f8ce90206401c3b187250d5217cc1ca823500c649d428b904705fe15042a8856b10b5018e6a68ce9044a07e43d3824f00c615cc6aa4077815641d4172835f12560f3403b86a9072901de35492d3015e520414a800b01561884250907505ca0d7c49583cd07360dac2a7839707d60fb41438d771ac633c480387610ebe1b5436f900317e23e4c5ab8b650c1601dc4b3821118ad0a1e1b582871b3a343c15d831f118a3b3460786d11f262e3c305807712ce0844634428786d60cac14383c7044a34ac67e854b0a820aec29688c91a4d0a1e14a836b0ec21d7c78286df238a0c7c5ab828719fa3e4c60080f7014e0eec05241939332260a069cc59052502be96983cd20ea0b941af80ab12561aa41ca80af24ea06042f9816b26c2361c1f583ed01a618f434a9145154a018c2a68c59032608749c68afd054d064ea1081c70c422d5c4c140d3a0ea0b941af80ab125605ac9b083ed07d64b4c1e686a9072a02bc93a81810be60b8c6c381930d2a451455280630c7e153462c81370ce20a9c4b480d2854f3e4c069c46d038e034a0c9d2d3079a41d4172835f015624ac354839524ea17cc6c3948106d616fc3d382cd1d06188414a87bd1f623ebc0ac89490e0e13e42a28b57054d02be1e6907505ca0d7c055892b0d520e540b59361290252248a185170b7e18f431082950b2e0fb42a0852d14862e8c6288c4912ce23aa055c35f079a41e4a4085c5015602bc4cb907505ca163480286a7052a002c1af86951b0e4b4c1e6883d119a064c09b8be283270a5400586a707da04dc93a815f1fe60e5430685fb096a157ca5b81928b1b1a9c2e2907505ca0d7c6c392d3079a41247e285fb28e6153c93a83ed119a04ee62c898f001502ae4cb80af0b8a1a9c83a82e506be361ca4092d30d2a02ac376813b042212ec2c693ab038e1ef22c6c1590eb504ee8a2815e815752048f492d306be1714057900520ea0b946c381df1722096c10e80ab154902be23989970b8a1a9c96981d106be520434a8505015e47a409d87ed0f3e1634302413b9e361ac441e8918815f4b4c1af85c50d4e1a5409d907505ca361c3d9803705c65204057835715f6265c0ef870b116a451471d8afb12a20a5479f93ab00a608dc1f6826d120616045f38a3492a3002c8e087bd92a2260c4cc8a4714aa29843de8a6a9333513c4e440af932e1714353835f1b0e4b4c1e680d901ba1a543d991b12712388410180af04b60714481858118b2470c70949978a2e1a9c1af85c50d29092e125890c932308fc40a498f838e4ac2490c5bf24820b74619881f124122fe2b488be931b0a0c005498b87ce212a4c3c291114525fe148828f006d25de587807892330e4448c424184aa09021dac81f076904d61398134863f0c7c15d91c492d7098c46282bb28fd25a610e8219025a50824b3c24922911ade7de86b6843f43cc10f42eb802e0baa4b1c40f223a363c2ec46579f52195c861441388260bf238fcb3723a21384239871f154d19b6325866c92bf16fc8908833028241224abc0bd293e14446909287169d2556a82831892a323ac2b48a54919315cc2b388c892971fb41a7c7eb0f3e388c1e242aba1ce0aac1a748c7839a0a8446344f3888613ca480c90103e24c2a4a4cf9326f60232338c4d30ce1251e16c840a928b1994855493b8a324e942b084d70b45063e69c818f11f124d62778ad482c7058c66b816317b230da497c1c7278d24ae87393530759243e07f91a291f34ebc01b82910bc9107e3548823083e00da159c17f10a225fc15948f785224a7a13bc28f04ed1a3e34792410eb512de8aa84b6917f22fc2d448cf960a10bc0a748bf9d1e3a22428c6a910a1216e0af8c7f1c0236145dc885b0e8900066178000827b0d8c09e489b802e4c3a44cc6ab0fe61b2468447158a2e1c5244bc5bf16dd1c562df87149113144497c931a90fb16fc8d5486d8b8a38bc6a14481892a) (ReplayFast.packedGroup 6 0x1bc6768185093e084c62a8537094202e42598d6b1ace0fdc0c48b5922e2393c220845d1ade35a426393e90d8a1da20c4c06f19da127c109818918a914de0c38d6d09f2061c6b6806f19da127c1098c550a6e2d640cb85959ade15fe2328d728a6f061c6b6818522e2132e2348d72893f01bc6768185014e097c037849f19d9061e0378ced014e06140c3825f093f08cc6b84187830e01bc676821318aa127c5ac81898312065c2ca8c90893f3b740c3446b80aa399222fc45f1ae5061e0c38d6685ef03ec79280a4830f06140538187088211440468b58830f061c03783ef19d9061e0c38b591ab62fbc23584a90dc21e143c887d120062cfc17882f71a5e35d46ac82710d160cf41748d6b0c563dba235cd5b16b212a404881851dde1b54583867d16d611ac62a8059093e197c6b484cb0a9a15148b944cb8b22064224fcc5500be00cc095812d1922064466c822718ee35d457f865f1ad111ae0cb81891ade109e648865f0a8a35a20c3cbef030e35ca0cac1f90402109c66c4187830a029c046846b08c635bc77d8d6880df0614053806f16b2065464881871e8e31520ccc4a90dcd06560cc8c55032a16521c2cf9317dd06660378b59014e0212037c24300de06620fec6ed0b06164c8dd8d6a823f16946b7410b8a7a1c7c6b440a7823e35bc0538bef02160e1467640a783fa2d6408f8d6f1ae2029c6b68d67093e064477d85511ad1127e6b3853701aa03746b880db099633b440c8d5b03fa2d6408f8d6f093e029c6b68b1d1e6a1b4436d82f106020bdc3b387711a5e35647a4902b1aea18ac31d8b3d1ad513ce1f38d648997047c6b78385814e0c0e2d28d6c83fb047c6b780a71ada044409dc5a519d9047e6b885911ad2132c5f783031ace047c2358d72823f029c6b681131ab6127c08f8d750cea28d208fc065014e35b426184a90276359408f91f08277044467681131ab6024465e86dd070a35ca08fc0a71ada12a41fa84c300ca127c2c1811f19b2164c6128d6a823f011c0538d6d0952044467681131ab6127c07981fd0e5215fc3738321023e048c2908d6518aa04ec02888a88607132c5f785911ad235c45ac870b0e4a359c06a80dd01b633b440c8d5b014e35b424f8303160e13cc3a2c7450dc113ce06a80dd01b620646ad80a71ada03cc3e8834909e61e443a2ceef0cbd0c0e36986df06061f42392c4cb0a6e2fba385cb59014e1c7c6b644cb8b2235c4084810b09961c2c6b3471f8a821f0c648470b82122d646b4849f01e6010403c86d1014e35b435ac7730cbd14de05385371ad919f691f8b068b93128c6b345378952359a24fc0a71ada127c6b7844f1acd127e6b8853d014e10c66b68d690886359a1c2d00323c234bc62a81bb1cd5029e079810f022a2fbc5ac803b0b92029c03c9125070a35d408d8d5b022a2d640878bef0b92029c5d7923f007603cc03c84410bf2189a053c115014e35c45ac9125070214f46b7438188a6359a053c6d30dbe0e146ba811516b2043c5f7803b023233b408d8d5b01e610c41128221044635c46b28cd919220e0409993eb014e35ac2538d6688631b5c39185c9023233b40878bef01e6127c36986df070a35d408a8b59021e2fbc01d811919da046c6ad80f301b210c46b8867d01463dfc4f182f10a6d19f60fc81fd19b204b45bd45379a5e1a2c6ac44318da61b7c08a8b59021e2fbc08d8d5b1ad614dc6b4843108b6491c6b384a72002468480182f105ee17446978cfb1ab110c66b58537086235a229bc6d10ee60e146ba811516b2017c0878bef01220464676811b1ab6131ca178cbd0bce35947d58d70886335ac21886d30dbe043c5f7811b1ab619f46b38537146919f608a8119118e18362a88d70886316446b486d10516172421884c71ae235ac2a08c911466182e8d88cd888631b443b984308b9304545ac811919da06660cc88010b2b35bc2a08d7088633eb46b34385822a2d640878bef0076046407984311ade35c42ca9125070a01e4265c54110010e162ca8d69099635c408d8d5b064604545ac805f021e2fbc048811919da03cc36883850f02088466c4595886235bc2c8c53d1ae114de1a49000893f315423fc207049d10c66b880f3022a043c5f7811919da359c5ac803b08a655dc36b872303320e1466c81fd0442093a1c2c6d30dbe1b446b3811b1ab60c8c08a8b5900be043c5f7803b0122046467680f3070a32f43c08d650446324409980a7094e35ac2c993eb03ee07e44f183a91ab1029e05380a505ee07e48688d58870b13246b5859318210cee2a08c9082ef05dc98a41d58b6202f425e84e103a90ce61f6821681a3096c068423b891a195a11ac259010d079605e9134839b079428f9418834b10c400b418f86320c4c05b867c825f11fc5d187451a263c82083c0bd0b220e140c7823b05220a3c8e88b37099a069412c825b04a621dc078912905aa041c10d812f00660ffc8b98a6f24e104be05e8591070a08ec148828f031e474459b84cd034a094c43b912904b603c416a810704360cf419c833b04b2090c27085db006e2fdc097812b02a2350482d925707da1ad434b853f039a127c29b82351ba114de59b84e123a211cc53985b724ca1c7c48b8536893f127c551891515da15a429b449f99de08d64508390839b24244308ae4820f041ca4f8d30834b08ec0c78b3723a2)) (q (ReplayFast.packedGroup 6 0x207c9cb804f0176015c6ad8d2f16d60bcc4b2413b85c60eca05fc18717de027c0538d7109ae164c11c80f1027607e491281f3006200740198139017e21cc81782d50ff60cd48988bf8827706d46b68d6f030e2fbc6b884d70b26359c227804518aa148c0258239014e027c078803b041e32440908f970dee1bfc39b87730ed64fc46b48e3b29ca128420c8015045a04ec5e5422d8c560c6c1cd82e305a63562107c18717de35bc0da8d6d1ae24fac09dc20f027507f61f78d5a836b061c5f780a71ae212cc2c9823905fe0f2c01980210b963aa40618f0d2065061e6b8860b036a33b46b8804518aa081c0218d6f010a08f409386fb030d049e3908126836b06d46b88b591ade182c07a804518aa080408541b583fa06d47c88d70841735bc0228c55007606a46b3904f296507f626581b5808a315410580428333520c07dc45b1ae5010e6b6804518aa010c01d8d671f421b8477786fb0332113c6b780fb029106666b68d670076011462a80131ade086c3a28fa081f7011462a8121084d004e7d086e10df603ec2918f97002606620d3c4c30952110c17b4189808a31540908207008600ec94187031d7e05220b6c16d0dc21c140228c551ae215049418c90830f011462a81fb024600ec6b78f971acd05b60228c55094212cc8f08bee824f029c45a84cd008a315438b8f8d024e356c3bb83350741049e110803b00f1047e01d833700f2356a085c7311acd02160228c9118aa048c01d8d671f2e1bdc1458a3280f3040c127407388c20704046406fa59e002a02ec0412aed011601d80a700ba110403c8d6700de01140fc8073094212cc5f7804702162d640428c91023e029437087051466182c6b8411f80ba01e401d8441008a07e403984a100de12cc5f78d67008e042c5ac845d1ad2119c6b780a7010a324406580f722f233b43bc820d1cb60622085cb1d01ea3f3a039c079032e01ba022c06f00f2029c02284b30db1011603c805d030e01745f7807900de1334039805d088200ec03c806f099a011405384ff09423cd4178880e80e711045f7803b163a1b4c36f80a71a5e13fc2508f3520060bc45888d5b123e1dda037c07900ba16546b980a700e602145ac8d6b00f20174220803b08b635a4085806f17dd042e6b5805d00f2116c6b484c71ace029c039808516b2010402f8097088202640858213042233b466c80fd2aee08843688d710f02134411e831b01e1042e02a80451e9601ce6b58d6700f20174220803b014e32446b9846508b611a46b78d6916b20104085806f27da2fbc3bc877d0db2396c36d84a1146655dc6128cd919da160c11680728217359c020805d088200ec0fc8b7117de084c1088ced19b21564abb40799ace35c40858ced036a029c02e8079021633b408f8c911ada00ec5ac94750da20a2c3b381fd0311047e0428d9a821735b408f807980f215f402e40799ada029c03c831d19da042c6b840799ada359c03c81b516b101e6022815f007607e41098fd317dd01766b3816d008a16040dd8b590082391467680fd034e32442b1813f0076017403c86d10da60a2c3ab8b450fbe004c09382eb0ba2468c20e84a10a4e13e43cc8d6d0fea3874383405d82da359c053805d224a0dfc6b642eb8c5235ca0b6cd6f121a01160b68b59008a35b41758d6f0892324401d8d6720c651d4368828b0b4a139a0b6cfb1014e05b2224c4490c1a35a2224c2eb1ade01146b685210892127c2d28ced08d6116224fc49f05d635bc0228d6d1f62324429b8b591cbe04ea29bc03b22fe1f0c72d84e799da28cc3768cd8893f0bac831445997de359c1f1c65f008e12a433f42eb8af20baa18ecf4716b10bae0228d6d00760bac250857b09cd0bae2bd80451ada359c02e85210076029c9e78b59008251d4369875700ce086e2c88d6880bb029c22184511ad201745ac41a1a8ea128c1fb91990da501160228fb109f1065e05384cd09fd06466b884d109fd062e226806e831328cc66c406fa90a2c72022cbc709420114676806f1f5d061e2658b5880df1484053846716b2359c07e806f030e0dfc892418781fa010401d80790da21b4c145875700ce10646b480130a8a1f7c648406f808200ec220845900f235a4369875700cd01167d89271099a2bc4731403b830a01bc67681871ada062c5ac803b1ade06440cb8c5503421aa402289030a1e21a49384045814e06140378ced030e35b40c48bef03162d6401d8191045e35bc0cb8c55008a356c095825f03f2083466c821b1aca1b8c6ac88851f6235d48528d2f16d60c7210dc06f19da062c5ac803b1ade065c62a80a7030a0644117825f041a06840c38d6d07a622d439e8e371ae101160378ced03162d6401d81911ade065c62a81a10d5204ac117818917de03d40c38d6d030a029c12f83e303f208346b2918919b221a43bb8d591f6201148528d2e8077061c6b6857f00de33b40538185030e35b401d947d04bd00ee0c38d6d03122fbc0c58b59007603d405381f90436140427c80ef097e133c26684d3094235a46b580a507f21b743b3847d1ae618ac88c82eb020e18a210dc1870afe35b20c5c1871ada06147ee806f19da062c0da8c548317061c6b68185027e01bc6768d6f0316324472485351ace06245f7821b026640549b080e51206160c28b844108ba44bc6b491b116ea35aa0c4c1871ada) (q (ReplayFast.packedGroup 6 0x7e484192cf1a5d00466b88085001e35ac00484c71ad213046b6845d1ace15440228c551ade148c121800f1ad600ec64881c9024245c40628bee801b35bc02280a708820e045ac8d7322d6154401081c9010d00266b380851ade00241c08b591ae211146b480c117de15440c48c90801300246ba800d1aca08940428d6f1ae2003c6b58097008a3154053804f16b200f407e8011064e2c6c11c8cd903f6042a027c0091aea00346b28d71014e01e402e804f064e2c6c05f8f331ae501766b880651ad201842a88c90809f00346b280851ade08940078d6b012e1e0438e805d17de16940278d6c80bb08940228c55007611fa004c0091acd004602f8eb52aed00260068d65065e08940428d6f001e35ac04b804518aa00ec291805d16b20044030800900ca32446b480c517de030407a84a31ada14d422e889481eb003c6b583f7008a3154025803b08321da43b787670dfa11ec0a5858303f207ec93a8cd8818b129c66a4011801e35ac04b80851ade00346b28225065e01745ac804518aa00440608bef01ee129ca3d86ea818311048aa4011801e35ac04b80851ade00346b28225065e01745ac801100f3041407b8d6d17de013e7fd8d728023003c6b58097044a0cbc02e8b5907ee011462a8523009600ec77a86eb202e1bec3b687390e3a106425084a717de013c492913f03f20bc403c8f971ab60044869938f1ab1017602f845301fa3ad402e400d810a35bc6b88243001e35ac0228c55014e08fc05f84d1102a35646b3804b0a460fdc0068b59039e017c22980fd00ba1b4436986d50ece1d5c20c84a717de02643fd8d75050e1ff411082230b06336464881f702660f5c7e5400d808a31540428d6f1ace148c6b8800f1ad600ec053800d1aea39343fd8bef0136129c66a812319b100360228c551ace012c6b8823f014e02fc26888151ab2090c0078d6b065200343f4809b0132336410a8bd317de202c2538728801b003c6b58d590c5e359c0538d5b1ae611a47738d2f21061d043c3800d094213ea05fc085060635ba042cd710a7a02fc04280f50182031456340f59ae202fc0538e40818b45545f74085810a35c2060c04518aa081c02140858a7a35a40078d6b008a021462a40bf8a7a35a40078d6b008a315422080858a824fb40608c90801f003c5f780bf19da011462a8207008602140b68196801f35c40078d690a7a0212007c0bf19da03142598d6d020a011462a8d67009600ec03284c3001e33640498123044207ec07a87810dee052207ac1271ae203d404f80a7063603c411f8d65065e0c9c1908d751ab618ec1858ad705d1049e02280bf042e003e6b880f5018a12cc6b68d670886130c05f8ced020a021404f803b014e08e4078831b0a823244111800e81eb135c6b840c5832e35b405f8ced1ace02140228c551ae214f42a08d691922130c2218fad0183397494140bf814e03045f780bf1ada359c042803b01ea1b44a3a8b590382031207acd67010a1dcc32f821a818b0e14060c085008a315406281c10182065402140c5814202145ac80f50b222d646b38085008a315401d8d69224a25dc368877305163eb40678d7116920cea060c1c11fb902160428d70817f13341684085808a315405f8cd90246061c5f78d6f0076029c04284a1096635b46b380c1017a03145ac947502021b4c37c875703f64fa46768d690466097c2a881ca818b02140c38bef1ace12cc6b684a11ade011462a80c5041e35a2062c085030e2fbc06080bb017a011462a8d6f1ace148c2598d6d089e14d405f8cd907f603144a680c988c635ca062cd671ade35b422784a10126011462a80a703f633b4119825f0352324403082271ae6118c3f3916b1ab631dc6ba40c1808a14d46b38c551ade148c09d8ca6810b135c0228c55017e3364091818717de35bc01d80a71ace021406280c3227e07e40108b591f2e1cc424b86f70192160c7d24085808a31546b3804b09ae02fc66c81230126061c5f78d6f0076029c17880850042013c02b8497115e2d6469785830c56017c229875d19da0dec18d82d71ab20994167873b0daa1b04a3a83f51ada06646b440859ace163c26b804518aa02fc66c8123030e2fbc6b7803b014e03040fc8f970dee1c4c0428ced036a126c53b84010b060764064822704521be46488d6516b20e1c7c34085808a31546b780bf19b2048c01d8f970df616946b68127047a02120dac62b03f2336402280a7042e0dec16b8d591f7e13ca09dcd6f008a31540da813b0a46359a0dac04518aa012c6b3413b8736011462a80bf19b200ec0da8ced03b61c5c36a86fb1ace029c1bd813b09ae011462a80bf19b2048c0c38bef1ade00ec7cb81f9045a2d64a3a8d6d05a312cc27f422d813e013c363892505aa122440f83b283b7029c1bd813b0b060e6c0228c55017e336409181db04520f3c6b2413b8736135c05f8cd9030e2fbc6b7804518aa00ec0538d670096148c0da8ced06f604ec73383cb093635a46b684a1041f4fa435a8768836b048c0fd91df1f1904ee315804518aa35bc0c38bef1ace148c025839b017e3364091809f0076029c18d82e31ab204ec0a586f70e6e3efc11682d11aca098413282f10ff634bc8558e948277061c5f780a703f204ec0608021281904ee0228c55017e061c5f782e31ab235bc6b38523013e14d4245813b0d22) (ReplayFast.packedGroup 6 0x3cf490040fb8a823fba07ac1931a95033e5e38828818b0c6418980bb05b200da05fc64d03a901e62ee93c10489006605f82c714fe01e42df808514be00645298c6f01323a6a05fc0bf010a0064637862b0d621fb43ca87f50f621e7c03c8661020e23f205fc01914a6021452f8a4526b229fa042ca7f010a288c00c8a530ace02fc03c86b10fd6388c3f987bb0fda1f1c4c082c7019e29c42de80c4819f41ec2f79302810b02fc03c8085022e198443d8291073637d453b889114fe031600c8a530ace02fc35887f50f621fac71182c7010a291403c940f19fe4c245388649208a28d205fc079010a045c00c887b0b7e29fc05f82910182288c6378cff1d4a19245078da5105502fe4e3808514fe1a6403c801914a6045c43d80bf1ce221845428c5f077e090c5738c59040503062df8171051e0a44a4d8495006d02fe00c8c6e810b0064637807910f60214053893d14fe3a6c3f583bb1c46271c0608a0f017e07ac65240bfa2ae02fc06480c501e221dc05a8e9306320efc4c340c985aa0f3c1d840bf83da02fc06d80ef05aa0d4c1e78313075a25fc348934109124d9428040bf83da030405f80c5114625fc1f28f13062503169a08489293e20847fc933e81830d7c969907503da07ac16c82d518a602fe01080bb248223e46d385bd0c4d029e08381a4810b37d403c810718c101e605f80790062007c00c8a530ace29a443d86170d6229143f6806d010a1edc3e382ad0822029c51a82c7086e44045c482830c92075c20540bf94e202fc534801914a6185c522806d0f9a1fac71187ed0f8e1edc2d782c722020a0c330859f1bea0d7c83d8a7e817f29a400c8a530c2e29140368a710f9a1fd43d887ed0f3e1e540318a23076e271c00c8a530ace02fc66888fc817f011405e913514bd01e600c8a530ace29a443d806d0c2e1ac452287ed0fea1e543cf87c70f6201e40428411146a10dc05382c70b6219842cf8df520ea0b5447e8c9d182a208464c40a78fea1ec400c8a530ace171453f809919a2297a04cc5071295021600c8a530ace16ec534407994d20064529856700da1ac43f687b705064404163806314460edc4e385c514d200645298617148a159c35887ed0f6e0a0c88082c70fea1ec43cf879505321af405d8a5f206e23f200cca7f1e361fd43d880190de2291200cc09900320214534887b14fe01e4036806314463c6c05387eb0fea388c3d892f3235a16a41db84e10c92090c4e384f7261a2ec46799073025a4e82053c511039a234481e82cc813300640538a7e810b006403c887b013229fc35887eb1c4609142f192f3235a138432484bd1e7e190200cc87b18be37d453f80191242018c04240199e361fac71182c70032503c53840199bea0b1c49e87ed0776271c3e3887b017e29a403683cd20ea0d7c16582d9203a11cc25d80bb00321d6c2788d4e817f24f41dd89c718724a1c2de91c100b22b14352805920b615ec0ad40a79e361fb43e387b7058e02645349101197e0a2204cc1070cc102160368a6880f33ec46e240738c9a433a037c2c725ce230a02ec3b711b1013e0e6848d0972487434380b9059a0bb4170816e80931fc427688d0808b141c380400d801a2692021c0b7062900f65be8b86807732345a6818d19c900466d88bab0582355a007cd831c2217ac6fe400d8ca619344d140099ace011462a80431ade148c01d800916b2003c6b5800d002200f422081a101f635b2021c01108be0032008cd711ace00245ac800d008a315401d85510a7a15240e58d6f0a62148c22988fe80130034064804518aa359c0078d6b002235b425180091ade148c2278043096e2ad2021cfaf001300340048ced014e01ca008c00f001a1174267800919da029c7cf8f9d097500360048ced1ad2003400880430092132c105404983523f72021cb59224a011462a800f1ad635a40048ced00764fb43be86db231603fc0fe4011886200440048ced03f2010c5f78d6d001a013c0808048809f003c6b58d6927da1df436d8011001233b40fc804317de00340228c550076462c024cf8f16b100460048ced001a08bc0078d6b1ad20fe40228c550076029c724825f16b206b401e8d6f031611345f793ed08461de43ab8d670eb24fa429184a100de15da006cd711ad2003c6b583f9098e3244006805d0856013c381878308fa18ac00885e70cd100466b4800f1ad60fe42638c91001a0174215804f0e061e0c23e85b70c562c2c384876327da1104008804518aa04840328097014e35d488c865b0bd2192c32c86ef1a5e012435f826104ce01e466c82270b0a1f943a78085077e24741b78aa8810b35941cf83c880f301940078d6b012e011462a812107f2012435f8261001233b411984c70f0611f43158b0b0b061104053805f1aca08ac1e4839b275a07cc00e823480bf0ea49c9404f9922011462a800919da00ec027405d808a31540048ced00761de472d804fa8ee13ca008cc911ad2003c6b5804518aa00ec5ac803d224a00449f6400d814e128400681911ad900463bc877d1cb61b6c2ad8b48801b003c2e48d6a8013359c1218d71010a003c6b58009098e35a42608d6d099235d40068d6f008a31540088b59007a55dc36b87230da61d5c3688737019e12fc053852307ee106425084a708ee11d45f7875d0132336411c8b1b01e205d46ac811f1ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xfe7d8821306c61aa42878533043e002c10a82130436143c29983630d52087c7468ce703f202bc007819b06ee13e4314870704de348c6a98ba5007e330210ac213043602bc876836106c6143c2998159006e1aa410f800f0876189400584f90e0e24243348e1084270d8c1b0835f001e0854109421b8a1e086c1b08225a5ee0a6210dc35f001e0d8428782ef0a6508569e08215178e46bc01b815b07f64742109cb05015e0d8c1b0835f0d22003c28793c1042a46bc01b815b274a2ec42448228833713e43148ad10426040a057c00f06be0d84057819b042b143c05d853300b24f1a109c8ab187613945fe419b844a02ba081c61f1731033e1b08363006e10ec2a9862d171102be057882307de4432057c0cf0a1e14cc1f683ef11de0d840178fb107ce0d7c348800f0d52143c1098fe5062a3f0c91b80ef071649c459b80af0206150440d8f828207143c833849b0f46155a057c50f1f11003e354850f042a1a441b08363235e04fc117823f0492027c01b849507f6124458291731f62158c00782431cbe3cdc0578561046624ea057c16706ee09b400a819b0e221fdc3588a36801f003c117821506c20d8c12491af013e00dc1fd8b0502b6143c24a82290d22086418680b10c82040c3548387015e1582081c215001e143c124822f06c20d8c04f803707f6125411491af160a056c10c830f02060ddc1f84103842a1a44007850f049208bc1b08363013e00dc1fd8495045246bc582815b04320c34320823f1f62124405884fb061e45cc2b186a90ac23c34075810306ea0fc2081c30d0c8219248b8830f06d60a3444b81030e0e169c3d786c9148e072c88e8a368207179c337821b0cc601a422588791646040c3ea95690e5a2d9c2618b68801f143c117821506c646bc1b08249013e00dc1fd8b0502b63ec424a822909221a4411f86a9038e097c32082d704c20ddc1ba85611712003c18588190431003e18c80b109f6002c53986270e0e003a130c261063202c447780f084c30c2c636425f8c7613e4189822d801608b2124c22f042a0d841b186910c8a027401b93a5087210ec408423f846a191404e8037178e474424c4235813e10d2117d1af00b201541178fb1097612f42438954845f0854112c35f235e01640ac8224845b1c1c1f586291b9908ae3208bbb0c8908a61b1835f084241bc7544227a2e237a4043422580160c92110c7071b99086e4508a38842b46bc8a285cb0b7e17345d986a90a1e086c10a83eb07ca087c199838c842b143c886814f07be056410a421b9766143c8a2817f0b7e1734354821b072a516c199421b87c20e3a10ad10d09322944601815a802300445bf8972841f17049d240cd8d5210dc06641d9904a0eba0abc57102ad067e124819e80fb0efc03e41bd872e0e220c6c2bd162e0b0415f8c4c819732542f58cb880f716fc320889718e61632033c6012409010610791af008245045d54041841e143c29685211bf2019c70884a1008238142a28ccb002a063469683ed1ba901061fa81d90cbe308c3ba91710eae2eac020841880cf37e4107850f0a42005427c84a1235e14b4a5a8bab008206f4702806701961db43b580f30236043c37086db1b62308c51a87d1069201ea0dec20f235e52d45d5850f0a5a1514665818d037a34b2065c0410942019c3b4876d0ee61b847d693ed0196382c70b84b30a82308c66580a5031a07e471c8d2c841f16044818e14841730e45e680590a29081e083816883fb0e7c2c541f3878246f20edc2d920e90306a4c80c083b3110c1f141778e9205da0a2c1450655075e28787f883ab16f46d141cf80c6175a0e6d3c11a41072e00c8a7c8007199400141c98d4a264a0dac44117a906b62208b4a82f315c40bc41a781c20b7a0d2c035157d068699889028333171431c419780c614ea066c0cd0bc1065602381a683234c3420a418b8b12153a022c7950f3e01120c4ca51235d061e2468bdf16be48720b2c51120aa44d40b28211283105d60778496818303040e3416d8b7e05bc79f913482bb34e447c414b87ae32820a4d1710cba023209dc27d062d049e3299322823f13a45f6840f226612c202ec4a10015012e4c69100802b23ac00a805d11c6049c474804b023d049e093856b11d5049e47688eb0d32005446e8e7711d10056475805d11c623a4250801511b63c8c476406f8c3a3f1202ec8e900ba232c476806f195e0b1a02ec2f100ba23b2037c8e911da017478d87f50f6204cc46c88f500de23840f288dd0c2e1b3c09388de80df3c6c3f58e230fda1e7c8d6925f173e1924472839f177e401202ec8eb0d32232c03788eb119601b4031805c8267018c036411f91ba36fc47a8133023e0b1a099d4811816235c324815d2211047e09985ff0fb61fbc70f86b1023e236a099c64d11d9012e02581279f62236a025c8dd0882092c580401591ba4484472869b023e1aac3f986c91186226416381c7002a041c465932f24fa192427093952155005646e811f2242239434d8899058e071c14185bf118611042e881691f62238434d86ab117a0eec46587f30f761cd43f6879f0f2a1fac40b881311be09fc2838e890096050c262801524360fd41fb85ed203619240e990331759005600a826b058a243c161411f9f6215aa085c3770731041602c944682030d7c4ed40ff81c2038c33940fd9d5e) (ReplayFast.packedGroup 6 0x15c98681c50232119432340939f5204dc79e4091890e050431f408f90fe023c356887f0d32221a047c1cb012221fc0368867014e1fb404b87eb1c461e2404780930c920b1c424888703e6213401480951242215406b912110a50256334807b85ba248403d4093814e1fb404b8755012602541638849110e302c1d1884c814f1fb405380978f8e025404b8635110d029e163887f00da03a442185bf0bc61fb43cf8093012e029c2c58840814f1fb43c480a7205220fa053c5bf10fa05bc19e90c3014e05a2074c87f00da1fb443388310b7e1d0c07782830bc502463f687c701d2409c04880fb076e213207dc063058d024641d80fb0fda1f1c0749027058e00bc04b80930f3e217480d88630f12024481181e510a903ee3f680e90f8e409c413806310e103a643380e9058e018c42680fb076e20ea07dc7ed01d20b1c3cf87890126025c04890230b162154103886281d303a444340ef8122025418340e990fe025c04a90251e35035e04b80911d39033e01085cb19621202057c18f18b2105a024c0af0092002c17885d10529012606b8049077603a4067813302c9033e78d87ed0f6e0bc42e880ce81d301b406b8f1b0fd6388c178892d032e46b4031868481af01b402482f101560edc34c8a850ea63ec450a40af80da0eec17880af01562502024c06d07760bc42e8804912823c6c3f6892d0f6e018c067d14903b90126024806d05e202ac65386170ca1012603682f10156033c78d87ed0fea0edc653884f0ace1e7c3d881cb1c560b1c02486551435033e03682f1015602be1788b32813b12d425e80b9046900ae00d802a81370f4c1ea4087813a027c07080e3186900fe02f8298805f46bc287852d010e0544287809b207a3ec401f802f17624d4468f403f833205c416e8d11013e2f92017c08702a2143c04d903d1f6200440678707005e207401f83bf116622ec44780af116d00be7d880cf0e0e13e40438e8d0136143c81e81510022035c01786690c4e2424708402f805e1a94494843b1661035e21480c9091d033e7d880870736158c74681f905e21ac43f987f50d921ec400a82c700320ef495991fb0cee193c2d580730646091c1268883110e1e02057c6a1095d021e04d84291f623a34287903d010e05440088d1f09f2033c06b883d015e0da41f592871719035e49485bd2221033e7d8809b0852347c27c8e8d0a1e40f404380110c4e2e741cc886e815f004428786a5107a0da41398c1c810f397c04381090431026e8d7821102a2056404d80110a1e02bc3528929107a033c1b482730275033e04d815902a224a43528e8d202a079c0ef881f087624ea057d1af1d1a3ec48a080d7019e02bc8d7820d1d1a004480a8fb101de03a206bc0cf235e08341088fb1002213e406b91291e260fc2077cfb10c4e033c43740e98cd22cd400a40d78236191a067ce8d00220e62057ce8d00220e648d781510136056416682111d1a004480a850f015e0c54322831716aa0d4c8d880070d4a09d40e440afa35e054404d8159059a08347d880111e260b6c1f8823f061213e40e3822c810b3d0c18c405f806a173416d822a807f00dc40f9462801f2f1c020803f001e45143a591ae80231aa4008850f04ea01041124011978e3ec428780110a650156354817f027a017c1ca4011808200fc00786a90a1e0044042801f0042015418b93c7260a173c057958b123a0e52057c085003e003c02a93c706320d1418b82d500a2004487c86a90a1e157460d856307b21dec25e800b23861c1c1378d7f1469021600890f9008200fc00786a90a1e089c8a28085015e3a9c01b85cf025a0abc2fa80cf20a245ec1f58312819f0de400a83e7188102be00886a9007e0e548a283e127c1021601f9145002200d42e3808527c21aa401f80ce810b00fc8a285c7006a0cca008c01102fe003c354850f015e02142968b5317fe056a042c08505dd02be00880af02fe035c0ad80e9001613e411040e980aa0c640c090f9007e003c5ff9157294a052a06bc03f228a05fc020800f0d52143c1be8f0902020eb483180fb04fa15149658afb0c290046057817f21f2010401f800f0a1e14b40ac85450a82035c0748d4f23a200440da81028023089c27c826f0cd224141f5801081d300fc00786a901d202f424e40e982fe010400786a90a1e0c5c18c8331260a1adc16c92ca81af05640c0817f008200fc00786a90a1e301c0748cad0b2e475c965915b027502be3148041807e45147d880af00824a7a067c33301ad02be0be857b08e1010601f9145015e033c02091ae819f443c1224041815e3ec4311803f228a176c287880d001e1aa47e683eb07c20e5433490df21ce036c0778501178606b44828040815f3ec4354803f0a1e20341c7817f228a170c2e0800f0c4e23dc20f81d514ce43fc9e0889f01fe3222042c01f0d8500fe01f86911f62177431385e72482066c0458213015e0d8c007821521da06846bd843b041e11cc067821b010a1c1c27c835f058e005451b81cb13062894523807504da1e6c5c98373073a111a042c2c7010a08be9598072843713e454086b10fe61b2451c826d0cc60b1c00a808506ee0dd41b9824d046221e403495690895033e9a6849b09b2033a10ac03f0d2249040cd83630a1e4aa20cdcfb10d2200fc2ee9241015e2c142bd86270876208c06a83970cf5)) (q (ReplayFast.packedGroup 6 0x282434e81870ea629a2100c56f030d030627180c082ef05dc4ca41c18c9a0b1a081c571030d01ae5308a6300d649ec52f406b94be296c0358a61020617440e0406b840e040c531806b041a0b1c05f8200841b2984081806d0d4e01ac2e2802f14c2040c03680a90fe61b242e8806b1496185c51e80bd252e16645698505043e0392103ca61020601b405487ed0f8e298c031907505961cfc1634103840e2964081912114b5040e4bc8a5914c2297c531865302061a645b689be840f2964081818714c201ac1258979137e33e452f41759d5e16fc11590c302ea195a100ca6114c63c6c3f986c9058e4d7451e410394be29845318f1b0fea1ec43f986c900d6041c5318a3d09d64c8452d91210496040a0f7c567128503f62df8fa90456124401080fd038d0756333864080cb19243298064838b09c46228900838326fc0248a58837f526462185bf0a1e159452e41a999e608d2035c605250a286c5318a6114be06a452c806b036b1e84163406b80f601ac2b781b1a242061a035c5bf0bba298c34c8a5f10ca302c03d89210c92187451e806b030d06a62e89285143606a401241ada24249840c341a981521fb43e38a59026641d453182c705961cfc0e541a18d461714a46419b817e005a0ccd283201647820cac2d7272e0c520b9c569012d04d61df81d11e31022e08b85db013e061c71d84d507f605cc2fe85f90c02203413a90ab218a06544498037026a416c09c856f011614f4833408b976e022c5444195822e061c00e805305220da486191a90716036c2a284fd1182494a03dc087005201ea0c7c08700f5061e0cc8a3714721a640ca8187145e041c35687f50f62092c04685a6830f28e451a8195146e01b493d80a904961fcc3648a370336066451c8699032a063c5158a310e3217145148099030e28b20cdc199005e06520ccca39032a1b940c78a37026628bc1258e9b0fea1ec43f58e23146a52640318a011d264bcc1df810309c2140a0caca39146e063c5929229026628bc0c8cbeb1815063e1638a39146e1e8451a41818c4e01e20bfc5bf02df189c2ee416986ca10920b2cae7103e2b0a065c0cb198503d614a80f482bb322c848905882b7189c0ae414b9e7a08aa058c25b1d0202cc8a7401380262b42057c25b01b2446c43b80b1010a02ba0a0ca490d9e28e209ec0a9187d04de508829f130501ce53886b10fea1ec453a886b026e081c08382c7127201cc1dc84e1143e04ee9a08c98826f29c490c8a40825b313c4e19311076e287c0558a9f025a00542b985bf14e2270c435897d038e2db493e92c5188a19242708191148104b698889c3076e287c0558a9f189e16fc12c8a7110d625f45b683490c924c942168cf4824709a48ae4119823216f41af8fbd24822a92090cd511959046e3478119851e251a089c397177104464e589bb1a2a26e2081d2b30b4d03fe31185e2819b226c59940a9820602a400886b11e3615bc2b980cd01fe2a2c46a80491221033608180a900221ac42b185bd019a4c1437241038152004428786b10ac61ab434d86971e3622c44fa80490ade15cc57b8ac912262f343e08275119d02a6081817d072e1ac42b186ad0d361a5c78d8ac1192610dc3089107019a4a349ff85170a320d4422a91ef055a134472a80810151040e3588f1b1231040628c83fb25f903fe517804913b9023e04784c481f7023c3c040f78d4e073a079c0110b0102966e08cc91b8d02369598cb480ff1a3c29640718572386413c91b680cb1a8c5394061923e288202ec48b12bd01462e8911080730a7c1a48f2b2211006e5f9874705f634f2009c013022a04446e6801b0072004c0888d050226365406e80db22aa303404586232282007c0108d4b18ce10fc58a85e70dc225ac382800925060ac465583830a9a562a01cc013022234140898d95022a37340799155181a371c03284c300a2022c31191410072352c6338dc11a6632dc18081bf032a00544b983470a11014600981151b9a044400dcd05003616946e7401b802601fc0888d05022645540d88cab044603ec6ca8c0d05e20c048918f3d1a95004e6e980890042006c00f808d0026371c29e829b121a373a009c08d22aa022400d801d00420144030805d18ce37040098dcd00e2373c0e0938d232101c62b18523088a14d4515406198ce370460681f9037e08040e0823319be373c0f781f1244a160c82a8dc9094e01846e384451849018611981a909b64d1c078807122c60f3ca038a8680bb023c044805118ce37043778d4b0072008400d801f011a061402e8dc70aa214f49a3829b1956373c8e4807100c204842918f9712a600244a686f704c6101c35d405d811201446338dc10072007400d801f011a455460683f501fe341407b805d19be08e40f892250b06372426384a7054e11ea02ec08f22aa30340468089003e006c6e0805118ce004c6e680ff1a0a03dc1fa86ef1a9600e40c2812300ba373c0d89191195612849f380a506d61b7466290db1b6e4254004405d8a46111466a805d129d03fe0e08dcf17f65142009c08f1b820fd4032808900a2319c3778d4b007202340c29155181a12a47d084430dc225cc009876d1b9e106c0d88cab050a048436040fb830a45540dd8c0d2182346c63340ef88da189a074c5e30c41035e16e8bc0814f17140b74097808a2cdc3d59038812b) (q (ReplayFast.packedGroup 6 0x3340da866081cf08dc0c340d18bb643dc757882a816f3ec400940a39e361fb43cf88a11fae2b92026c06d01463ec400986a911120132051cfb10082004a036c04b00da0b1a037c047246501b678d87eb1c4646b432681ca8097011c536400d930a012c037869900da06444508981001a024e3a981b080ff159c74d87f50f621fb43cf879511cd01be0258c8100da246c00b898100fe49ec0c3806f12f901260f3804880ff15bc4b7898080db01b4479802f182501b6023897b1936261474d87f50f6201b44ba9219130101b6478891b020e304a028c0e90bbd01367d8929e8097011c4bd40498e3639ca023c09300da014400580a90fda1edc023828303b9011e0238051009204cc30b8a168093011c30b80490096021c02380a900a2174402683b91262072c93d8a410b8a0264035800b051a20ac41780b70e3631640ca80d0809b0144524404b858e02a43f687b700a2012a023c04700a228ea023c0a90fda1f1c07380470266013457585b1291201ac96f90fc809b039c023804d291201aa026c04702660d7c1cd80a90fda1f1c3cf87b700920bc4051807f114a2bbc2d8913d08f243f402684090596345c1d9850d1c5101fe05487f30d921fb403f82c68147011c099835f01521fb43db91010baa2bbc3419266808f044407381f901521fac71187f30d921fb43c4804905e2294c27585ff179219241918a5710b2286434c935d282e0b1c8028473204612ac256804701461b7407d83c3173d04465278a5324f6295a073cdef00a202a43f687b700160a0c09981dc81270124008806c80a30144036804901ce02f40499135009202a43f6806b008a004452b40458ace0112049c0510092039c00c806d026602a43f58e230fda1e7c34c809324f6044403591ad0c921d4c0c38fb102261714802809908e607f450c4113990e0114527411180a201240f280e780da01440248087026602a43f986c9003218cc93d87650b8a039c0f48bdf030e192493040e78d3201ac04c875300f237ba028c06d058e012400c8caf01520b1c02487ed0f6e077414187c70b62167c028863320ea0b54165901d08e6004452b9139030e039c5eb8d0c81cf02a43f6879500d60e240898bc480a3014402440938ffe02a2024c06d01521fb43db8019009244043d0938680930124036809313ee018c5994093858e006403680a90fda1edc04985d50b5a174427a87f30d92039c03591ab16be39ea073c06d01521fb43db80930baa1a0c2d6834e8127024c2e8806d09ea006402480a9270e0b1c93d806313861a9c2e280e706ea38bc34a80a70a0a252c03540e7858e01240368019270e49ec4e185c50ba213d404380631b161a64049839710ae0a544ae80e70c523ec4a45856d02221b2c035848d0de60fac5d384a4822315b41cb84f501521fd43d887ed0f3e04fc4ad865507da01ac9c6882a81cf02a43f58e2318ca184a049c0190092024c9c382c724f6270c073800912ba01240368019270e49ec4e185c50ba202a43f986c9057619e4324947081cf01b404982c700c638bc9c380a90fd6388c63286a2812717440368295009202a43f687b70baa352c2d686210d4e073c04980091c5e17ec32089c4812701b42e882951a96188400c80a90fda1edc2ea85b50b5a176483580490fe61b241b5829d0246024c69b872b0f0651c43248afb0cee2cf46a3409381521fb43db906b0fe61b2439a836b054a0aa41a380930cf100960128fb1040d009612c8025048629340738a08806b00d406d81a6820b079c16e83b1165a181c41240a5953a2b6c34e8e770ace3ec457140959f7a0d7c08d908681270c8c19682c281130bd4236818680ff1f1c3db85b1034644f203ccfb1030d019e009820117ba01fc109801300f2061c1cc82010c4616048638acd16ba019c9b5407f8426004c1cc82010c4616045c04079830e01e42ba801480f3061c0e5896f130900b63269260805710349b84013842600ac3118013042600ac71f8053040e0a4c88680530eb601fc0dd85328027084c015805300f2081c0c3802d006200d42e1827104e60a3c04480db01b2037408a80950a22301c730857b0126413c0dc8012812b07c48db83b5125900ae109802b1d5e43dc04a8c45178e0e6403c818709f202946e18627011a494c13686a50a8a143c528834d1b7d00ae5e38399012a01e41098207030e13e4052862704da00ac67b86930a6500ae147802b1cd21a3c72b40a589f202346e64095978e01e41098207030e20a404a8c39041639a42958399101a189c9df80a4812b3f142df8627012a23dc0e686a5287d02560018829188a06240824093a1ee0a4c3138273117101e6109820700f2024c2df809502aa4a4c82a822b1e7e4bb204ac079040e024c27c85bf2932084c0c391af0ade0e640ac8151228209b492985450a7214f4642854304e60da40b28a51039238ec5794093805e3a3403c81870cc20b1c00a85750d621fcc3648111045e376c93e898480f3081c10981810cd601e45e3839880f3081c109821b278209140488079020e061c622816d01263abc0c4826d159a51f49388afd012a454440f8b6283134f04730850f0311086e1038187020e033410acf230cc1008e78d80230d59084e94f82068423033449692d120f6313a082c18707322b340828b46841f3a6ca67420d803225bc536420780da) (ReplayFast.packedGroup 6 0xd8c1b0835f0d2602a43538001008e48cc005821f0532015c29987f50f62011c5268a3f14d2159c61e91fc804700040254021a10a03c200ec00109e9004e00785c5228601ac35386950a0a02a43f58e230fda1e7c0008047078a29b2000c00f1f8a003ca4c80012242061c35385c5001a004c08b84f9003a0a4402b805300424be428b91430ade0d7c32b80230bf242aca1b808b072e160400a93690395008e2e2914306be061c353826d0112305437a8e51009a2e42010c013022e007402982910042007c007800122421a9c2e28da90456008c9828b610de9008e27c8089030e09b41cb8580803b004c08b800f000244842e2801d004603440a5401d822e5264890818701521fd43d887ed0f3e310c2e2804112fe15bc21d93a5034a11cc0358fd7261224d42d34013801e000462185c50026490400e85f904ee310ca4c8037046a4e9200ec1a92091004e009800f0002007400191210d4e171401380f70e2a21b40168ea1235205f434991ef286e45f42fc90aa805b061c2b780ff0b02494a013c013001e0004890801d0d4e171402880ff0b02018c38a8027038e1714353869510da195c04485f90a9a425c3e79472804f1a9c38a801d224216042e286930216009c1889373038e17e484b80eb2185004e00781c7001e00048908c4300065414280810f002605b4a3e802c80a30e5c000402d801e018c058892c80473abc94f401d83ae06fa009d4990b8a0c64182897e8003473489081870ade003ca4c8001002600744908df512de18ca00ec013001e000489081870ade1ac43fa87b1003a17e460593131be90076890800f02ee061c2b786b10fea1ec42e286a50cde0502009c001001e039c148828f2242019c014825900263cfc00e80ed28be105c8a8401d801e0004073912100260b5c79f806704b200743528001001e039c89080131e7e019c12c802905220a3c2e28b1906d248c40ae401d85220a3ca4c8417050208644bf91b1019d004e083802905220a3ca4c90ab1f52251459686670bee242c31b84968003003c0739121030e15bc35887ed0f3e019c00e816d00d600043a68f3d052642ac7d4827308e617c428285868003003c00e80032242061c2b786b10fea1ec403394990b8a0004121825504ba1abc07882e3254637d2000c00f0b8a039c8908187002600740b6806b00a2203c00184a1188a00342b786b10fda1e7c0338177005a3cfc79e8053004617e4824847300d207445e88ae116120afc22881632a0a2f6c0fd800080d3406c9704023830e003c45681f503e20b8c06c802280a315bc358800f12821a6404c882c805b4484009800f01ce203c00e816d00061284622806702ee42ac32486670bf2008c06c81f1125a0ec41df8e25261d008e0c3800d0a021bbc1ab826d011220d40348663164606cc15f88790332367c586401d801e039c7578c452242019c0bb94990b8a007401190ab128a199c2fc85f7005a01b44968051104a0a5c30d406d988a31640698273195901467d484f9030e5264063892d216e1a4c53d826d009b0fac08e402d84aa097430d4023803a003c89080672932008c12c825504ba2e44824849301e20b8c4964023801e039c79e805304e21f2c79f801d224213e462281870ade019c0bb94990b8a0874011843d0a2e20341b483ab074a0b8c0168345023a03c42d08240805b4db462f4023830e15bc95b864919fe4c3a00ec00f01ce0a0c8908013030e15bc27c8eaf001a1ac43f9873500ce06142e28da9045609c479f8f3d0f96014c1368089106a39440d9866310f208241118b490e0a1c84469824f059203e4586400f803a01b40078023008202a43f58e23019a46b43248237042a061a007c02300da007400780a31f620602007c01d009a008c00e8051001e00b2028c023003a01b4020892c805b008c036835f20ea4b4c1e683890f1649d41ca8689038a178a011c0b7003b01b400e8051058e072c01185670d621fcc364802d14261a74049402d8c9a06b2011c06d005a072c00e8051058e039c1478a57004619343f986c924c2151c0c340e78bc2084a016c2c7019a3c6c3f986c901ce061c016866081cf01b4890805080ab27344f24051827a1fac711801d001a0b1c0e58051266e29d2028c7a10f26284a00ec06d01ce00741af85bd0232450c0cb401d81ce41d4165835f1b0e0074036800d21ce05ac0af812f26c2015400580510d1217042f985e50c4e0fac062818d0d8e365a02ac15f01521fac71187ed0f8e09c4108829100aa314a073c01d0c6600746fa87a124590076036800d003a0e5c07480a90fe61b2408380150146072c16380fb01ce292499691210119039e364877f0bfe05e432480e681f7295c9ae8a3a814702a43f986c903960b1c01887a1149100c62ff935d2701007603680fb0ac615bc0c391210226007401890ef0a2e0454083811712fe15ac21792fc806301b407d856f030e448408980312562045c1488114806301ac03680fb0ade061c89081130236158c01885c126ca11cc08080a30721046e2e185e3051e04562b38ca6806303ec036856f030e448400e85b3006d0076018801d00660aca089c01706be076c495936081f701b400680fb2242061c00c80a90fea1ec498940fb81f619840668c4f0f424d9c4e240fb820e006405487f50f6203ec088d219149103ee34288a081d3)))) (q (q (ReplayFast.packedGroup 6 0x134c26e867910721f643eb856325d2388c91e802c811f021c0828093010e0a0c060800105ba013481981710c9212544b18187011e2f0c18a80ad18e6043c492881f216e17dc304846e81270a0c06080010d2217148178069077e3be4011408f810e0b74045cd11004d020e28b92fa81033ec4244949f206a02d4720934080ff4b3c0d540738772012a000c00114d50196000806480df000409b406d800203d2034c00114e5019e000819280bf00043c64059800247a202bc00106490156000948e80a300041f4404f80022202026c001148d012e0008a2480930004508404780022952022c00113d5010600089f8807f00044fe403980022112016c00115e9008e0008a80803b00044e84019800225b2009c001127d003e0008982801b000454081c10395002e21c8483274900166a0806a8003002c006800f0032295c002804101521fcc3648001149e004c0838a3b1736294a00cc00b005e004a007c00b001a00640548013020e159c0e587f50f62003c022811080330064005800d0026000454f8107000a1ab400785671286280c5248b03142d003e005800d001e14842df800114ea321c04c807300d5003600c804b0002011c93d8a64800f173467982db032a001a005c005008e31c40078001001a04f43f6879f038e001411d806b0cae11cc7eb8005001602dc653400d801602dc011800f000204f43f986c9038e0a0c005800d13d227b400e89e6801b0014000800d076e2a0c5588039155d008e000813d0fe61b240058a9f000a003401183b7005a248c5b68aab0ca62ab2016c0051509008e00580050002003401189cf13f627cc4ea4023800204f43fa87b10046279478092188047000409e87f30d9200740f789de803b0014329801d0bfe274a00ec00b001a17fc02a400b800a011c638800b000a004c000800f293216fc0e382ab0cae00746c5823b090e311401190a501ca02e40598f3f1046026c5b780eb1d520ce41c940238dd2095c078809b272e4ff200ec005001e071c0ba8005001e071c32b85bf003a526424a882a803b000400781c70b7e0aac00580a90fea1c3c0028013001a007c02c805705ce4e5c10e83d327fa15ac12183ed002a00241c58167033a0afc0e5812d024e2cca005c001001e002c2df801c8017011c6388005801e008c0028013293216fc016806b00163ec401f805d01220d7441282030e9a15aa01fc02d00d6002c2b1800f004600140e38013005216fc00080fd05c63abc79e8fc500a61ccc82488330ce21374077402d801e00140e3801300520122005c0010026003c0028029252a1fb43ca800b1d12160c01181c7050600b47d88001001a293c6ec8a05007226f2005c13f0016090c009800f000a00a400080ab153e3c52005c013001e001401494990046071c2df8eaf001608749c6809106ba3cfc5e7400b8026160c0078005038e00a407e82e501a500160118001005a00fc3108043009a43a49a18e3d052a004c007800d0016229c7d8917507d60f941f780052982080c0a98968809b0004009802d0086188401f8023001e003414a84f5010e2f845ab839907c20fb404082510406140c3d384150fc619c2021d425056a0adc957403f801e0b7400981f9000200343108087020a04f43f98735036e01348948043007d013614182dd05e218ac1a28353061e0b0c164854b07ba2ca46c6402d80c6003a011c00f0046018c1034023800205fc00740138032011c0168a6d000229940098023001e25841df93df246500b6009800f00460004a4c80630396071c621897f005a01340d780a90fe61b245cd8764809b003c00980630c6500b6a4c83db02b5004e023801314da004c319800f004600040c740138002003c0118013005a063c50f8045a4f6072a016c001001a1c9c366834a8027003c016800b0506008c000800d008e2994504920900261b341a28a1d19d60b74967805718e62d52016c0230002003c0068047005a01145328a0914da138c3668a1c808b003c01180010b7e1d42016c00f00d600b42df80b70002011449c8941126602643e640458002003c011806b005a526405b84a1153e01145098a751106295c3e685070ace1fb43ca8bc50a4a05fc4908143028e289c220808f06b501160358023001e064403f8041800200345028a190d9a293a016c047126e081c7d88a4d00fe29b2011cc5f261e000493d9310803b3ec40b74013853e3cac3e640018002008c00e4001808e0004009802318e1004e0078013004b1714a5780db01d60b8c3574013801e00b40098001008e081c7d885c5295e0f6c0208907004a1d340bd820306e220841f280b30105010600080470026081c00784370d4a083c3f58e2314da46b432485d2805b008c02380010809009e1aa82f910ed008e00780230002011c7818649114229b2011c001008e004c103800f00463ec40138ab3153a2b8c88485670fda1fd43cf87b10b4e1384016806b008a42f40e98958805b3ecc02781e8804f003c000801317d60682011c00f0046002c00080470026081c2e286a50a2e09d401394710c9222840528af88047003c00080130b8a017c01394710c92228401140278b8a50940ea82b08027004c1af8001008e31c40078027002600040168011030e011c55c820c805b1714a57835f0d26078443a80bb068210dc114806f0e3631b42dc40278026) (ReplayFast.packedGroup 6 0x172c1fd8089004e0ebc1d983e10c760e6c58c926300d200c400480150afa0234065908d19b5002647d8009007a17ac8c68ca2804f001c0258017006a015410c872f00222bf401080050166183c1fd83ff01b201c410b92d30d1a45f45c58f58804305a406181d906ce0272008c0070096005c01a80550e5e085c10c8005002201c406c83d117ea08f406187a704060d9c4198027005605840e180608023001c00b80350096015410b872f043205a4008810900420f840988007002e00d461a83a50e5e085c0b4804b00ae04ac128889d0029015e01b82cd106618fc30184028043001c0258017006a015410c82170e5e004408680d902d20ebc1f8869106ce3fb401088328023001c025801701860764349881f00224ce2025c087002d0016002809f01aa037c07080e3111a01aa002c007002e00d4002805700d6019426f8c26806b4fdc1d983b10d22524a002c007002e012c0b480550432085c397884b103e00dc1d98005006a04ac128899100ca0054084863d20b614fc1f082a080ab094c03b404b809601540324079800e02aa035c04f00d501d603a818680e713bc0c340718b06168a035c59b00d501962ce806a80af124c0354055892a01aa027c1e700d5012e28e806a806b147c035401b8142006a018c33f00e1007e00f8034805f05dc597402b8d4a1552013c5131d15008649481c8802752bc21640118b960782006d4af0829001e0e580130002008c013806b001a015c003804d09d651640348011058e012c0108473200a192401587d70bfd00ae711879d073e1ae2014c4eb0bfe39e428d87d880430134035802f008e01547eb902d0f890036003804d004e01ac00980010056008402382c7001a18c2003c02700d6008c003802100220b1a003c02700d6004c000802300ae02f400882c7005a011c8c28173012e061c00a856307b61d3412c9073176245440a681f704724e842af8437000d009e013804d0062009c026802300260004163807d058e009c0268023002600040cd8073004e0134011804f00ca1cf40f680290d42012409080bb097500a60148023002600043598b97100d019601480130002008c239850b0f7e201c03292d324ba0122032c485091211cc000804f03d607b40324073804e01340118013000201a401882c70cda201c92f406590ee2d6c14180c48063123427191d100ad00a601186490ca600345ef8068804f013c25080310052015c0138649001a1a8c16b9005106e124c21491b1015d009e27584a10046004c0008027030e3ec402380550a2e019490c87ab0f521e543404065886e008c2b1922b25fa01243508e7880630134011806909d65162015c04d00260004010800d006100a6026802b002600040148031804e01e2015c02300260004026804700420b1c275841280531924781800c8027008c009804d0052072c01885bd00420b1c006806500920d7c04a80470056450c035402b88f244840c3911d242200aa032c5bd0bba1a840e5804d0c3a061c2748e78806300a4009804d00f60b1c00780690b6e008c329878f006201243ec87d706be3a42014c013009a008c0148057039613ac032945900d10196039800f0b7a072c02684eb009e148403287890f2a30640419121030e13e4486840d005612c42948473014204fc7fc873d043a21dc09c825904b64dd4042831506d203cc54b831e80cb44843d58521121a4862014c06b004600a40e540138396041c0098023009e00a403580651f624a1c0e68081030e04fc0a7801502ae1eb4386819f001d01960e5802300ca0b1c0838057005201ac027807f0116243489080690d3e2b2a045c7e1265901fe270813a80cb041c027892100ad00b6032802f00260ee4016406583963ec40c384ef28b201a42e2806500d612340538511176a506435283f280cb3ec40c384ef28b201a42e2804f00b2017c03180490d4239e4324806522ea401417284730a5e158c3cb8505207a222a016c021009500a60148011058e041c026802d00e700bc023402d9c0e061c0398fd708e64124324802d100e1b242ff40738f4a2024016d25f224201a2008d333009a00440838029802600a403940118022011c28380010b6200b402486a124ba3aec40182cb0f3e1f941ad90bd06b24bbc025402d80024ccc026802d00fb012c1dc80bf002500b6008804700024ccc026862b03360d7c0098145079a41e400a4029802600841638011008e051400a800d0b0600a40de804880530044023836b0d42497440188050f3e1ee485e81ff001e41c49bc890d185a01a2008cfb1030e13bc00883c7009100860e5802900c60124011800f004201a403e818a80430b74011806500c6012435085c502e211cc01088030d6500a602782dd0052000459681b701ae008c14187b500d100863cf802d00d600840178fd7008d00863cf8789009e00b403582dd0026162c0e8820520960ec406490230d220f440268d11004100b6271802c804f13a40119409223a1f5c71187d90f12103c17e82c7054601a44b182830b5a1744250804f004e012c0f980490d4e11043148b7900fd009e16e908b1a2206dc013812915b101fe0e5818709d201fc31483550a020fac6e6407f98d60c62016c08f0c3243e4082908b05ba022c026810d00fe02841a280c100020b7434885c5205e01a41df8457023e124c0c386430c92)) (q (ReplayFast.packedGroup 4 0xc13d805501660a54033839900222fa41f283a90035006600380ab0732001c00c862100d9006600380170b8a005405580050012012c0ef90150342199c5c8866504b600441d383a92722183c322401187e254dc14a80670075003601b82e516aa191426c860e801700342708007007e00140058045002e018c00e803900a2140c09a8008801b001c002800b008a00240e890bd0f3e1eac3ee85a6801700140038019002e018c01c800b1f6200240ef81e31d1a143c00a8399029240f403a82cd001a2e0c26f80708017001c028800b1f6218a427c8067052a354a005c007002e018c2df802f00163a3400a400b80a2006402081851f6213e41cc80ff02064c1c6bf4005809e0012004d2d3000e005c01a81690096004406e8021004e085c397913700060ae401583af07c200241288847059a002a004c0090d120242004c0151eb604c4001806901da00c434a8033068600f40048ba7191100f621993be80630b34048402b8d220242013c007004203b49698017006a05a40fc839b07ce09641f783ed075e060c348863f0cca137c15c8ca91b2636d466e836d024a0c847a0402181da03749698007002e121c26a84d7226e0f9c12c83af030645f2008d2d3000e005c01a8169000a012c0fc805504321cbc0088afd0042036405981090c1e) (q (ReplayFast.packedGroup 3 0xc023850700221f643eb879f1c46008c02485870d422ba435940119246002a006c007002d000e0008007000a00240118017005a005c2df81e30096143c2b28b390019000600380170156006400880010006509435285c503421914333866516ee428a001c0070156509400b85c5052a0964005874d0026000ca5787d30e92080c5e783e50166016a000c007002e00642e28011052a229c000874d295e00244238b1907561f4a000c5c528e219240338001009a008c01481ca8033001c055804300d2019c14a862100de34d2008c00701560044310839900d9004600380ab0032002480a81df0096005400b800b004a) (ReplayFast.packedGroup 2 0xe017c00380590002001c0258079001a16fc002800903be000c2ee85e300ba0d7404880f1104a007c101850301a61f2c3a6805308ca0fb41fe80148007000c00581cb001e24341a480731afd001600781cb009a000403c800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34348 : (runProg 6 (evenMask 217) (s34348,get4 s34348 0) p34348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h47 h48 h52 h64 h84 h90 h96 h98 h107 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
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
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s34348 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z657,(R (R Z5315 u26 26) u90 90),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z6990 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R Z7828 u52 52),Z2649,Z2649⟩⟩,⟨⟨Z182,(R (R (R Z4308 u26 26) u90 90) u124 124),Z182,Z182⟩,⟨Z859,(R (R (R (R Z5417 u26 26) u90 90) u124 124) u127 127),Z859,Z859⟩,⟨Z1897,(R (R Z7170 u47 47) u52 52),Z1897,Z1897⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z341 7),(R Z4846 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,(R (R Z5869 u120 120) u124 124),Z1088,Z1088⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7449 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3422⟩,⟨⟨(R u107 Z538 107),(R (R (R (R Z5085 u26 26) u84 84) u90 90) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1379,(R Z6844 u28 28),Z1379,Z1379⟩,⟨(R (R Z2294 u112 112) u124 124),Z7623,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4042 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z707 7),(R (R Z5336 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R (R Z7034 u47 47) u52 52),Z1771,Z1771⟩,(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨⟨Z247,(R Z4546 u124 124),Z247,Z247⟩,⟨Z938,(R Z5503 u120 120),Z938,Z938⟩,⟨Z1924,Z7247,Z1924,Z1924⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4921 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z6741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z7479,Z2136,Z2136⟩,Z3471⟩,⟨⟨Z573,(R (R Z5169 u84 84) u120 120),Z573,Z573⟩,⟨Z1461,Z6874,Z1461,Z1461⟩,⟨(R u107 Z2440 107),(R Z7707 u98 98),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4223,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z754,(R (R Z5368 u26 26) u90 90),Z754,Z754⟩,⟨Z1818,Z7075,Z1818,Z1818⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z295,(R Z4749 u124 124),Z295,Z295⟩,⟨Z982,(R Z5671 u127 127),Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z7285 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321⟩,⟨⟨Z444,(R (R (R Z4951 u26 26) u90 90) u127 127),Z444,Z444⟩,⟨(R u71 Z1174 71),(R Z6783 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2222 107),Z7516,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3525⟩,⟨⟨Z590,(R (R Z5202 u26 26) u90 90),Z590,Z590⟩,⟨Z1566,Z6894,Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4282 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,(R (R (R Z5395 u26 26) u90 90) u124 124),Z811,Z811⟩,⟨Z1853,(R Z7132 u28 28),Z1853,Z1853⟩,Z2848⟩,⟨⟨(R u71 Z325 71),(R (R Z4791 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1062,(R Z5777 u124 124),Z1062,Z1062⟩,⟨Z2030,Z7398,Z2030,Z2030⟩,Z3375⟩,⟨⟨(R Z490 u90 90),(R Z5061 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1276 121),Z6813,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2241 107),Z7584,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3609⟩,⟨⟨Z629,(R Z5265 u120 120),Z629,Z629⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6938 u98 98),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2610 u98 98) u122 122),Z7793,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z664 30),(R (R Z5321 u26 26) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1718,(R Z6997 u28 28),Z1718,Z1718⟩,⟨Z2656,(R Z7835 u52 52),Z2656,Z2656⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4312 u26 26) u90 90) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z877,(R Z5452 u124 124),Z877,Z877⟩,⟨Z1902,Z7198,Z1902,Z1902⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z361 71),Z4863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,Z6715,Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z7453 u98 98),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3428⟩,⟨⟨Z548,(R (R Z5100 u84 84) u124 124),Z548,Z548⟩,⟨Z1387,(R Z6848 u98 98),Z1387,Z1387⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7639,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4060 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z719 7),(R (R Z5352 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),Z7049,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨⟨Z271,Z4632,Z271,Z271⟩,⟨Z943,(R (R Z5507 u120 120) u127 127),Z943,Z943⟩,⟨Z1937,(R (R Z7254 u28 28) u47 47),Z1937,Z1937⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z410,(R Z4934 u120 120),Z410,Z410⟩,⟨(R u7 Z1145 7),Z6753,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7485,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z577,(R (R Z5187 u84 84) u120 120),Z577,Z577⟩,⟨Z1487,(R Z6879 u52 52),Z1487,Z1487⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z7718,(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4255 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u48 Z771 48),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1823,(R Z7080 u52 52),Z1823,Z1823⟩,Z2825⟩,⟨⟨(R u7 Z304 7),(R Z4758 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5701 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R (R Z7290 u47 47) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3335⟩,⟨⟨(R Z461 u26 26),Z4969,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1195,Z6789,Z1195,Z1195⟩,⟨(R u107 Z2226 107),(R Z7527 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3547⟩,⟨⟨Z595,(R (R (R Z5206 u26 26) u90 90) u124 124),Z595,Z595⟩,⟨(R Z1577 u32 32),(R Z6898 u47 47),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2548 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4294 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),(R (R (R Z5405 u26 26) u90 90) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,(R Z7143 u52 52),Z1863,Z1863⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4796 u26 26) u90 90) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,(R Z5782 u127 127),Z1072,Z1072⟩,⟨Z2042,(R Z7409 u52 52),Z2042,Z2042⟩,Z3382⟩,⟨⟨Z499,(R Z5069 u84 84),Z499,Z499⟩,⟨(R Z1282 u90 90),Z6824,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2255 48),(R Z7590 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3632⟩,⟨⟨Z638,(R Z5274 u120 120),Z638,Z638⟩,⟨(R u96 Z1649 96),(R Z6949 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2630,(R Z7802 u98 98),Z2630,Z2630⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3978 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z683,(R (R (R Z5325 u26 26) u90 90) u124 124),Z683,Z683⟩,⟨Z1726,(R Z7012 u98 98),Z1726,Z1726⟩,⟨Z2660,(R Z7848 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R Z5463 u127 127),Z909,Z909⟩,⟨Z1909,(R Z7217 u28 28),Z1909,Z1909⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z365 71),(R Z4893 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),Z6726,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),(R Z7461 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3439⟩,⟨⟨Z555,(R Z5110 u84 84),Z555,Z555⟩,⟨Z1391,(R Z6856 u98 98),Z1391,Z1391⟩,⟨Z2334,(R Z7693 u28 28),Z2334,Z2334⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z739 71),(R (R Z5358 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,(R Z7058 u28 28),Z1794,Z1794⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z287,(R Z4708 u127 127),Z287,Z287⟩,⟨(R Z964 u84 84),(R Z5548 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7264,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4941 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z6759,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2186 u98 98) u122 122),Z7494,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3505⟩,⟨⟨Z581,(R (R (R Z5191 u84 84) u120 120) u127 127),Z581,Z581⟩,⟨(R (R Z1497 u94 94) u125 125),Z6886,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7732 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4266 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,(R (R Z5378 u26 26) u90 90),Z785,Z785⟩,⟨Z1831,(R Z7093 u52 52),Z1831,Z1831⟩,Z2829⟩,⟨⟨(R u7 Z316 7),Z4778,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,(R (R Z5706 u120 120) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R Z7297 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351⟩,⟨⟨Z473,Z5007,Z473,Z473⟩,⟨(R Z1207 u32 32),Z6800,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2233 107),(R Z7555 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3575⟩,⟨⟨Z599,(R Z5220 u124 124),Z599,Z599⟩,⟨(R u96 Z1582 96),Z6919,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2560,(R Z7765 u28 28),Z2560,Z2560⟩,Z3823⟩⟩,⟨⟨⟨Z153,(R (R Z4299 u26 26) u90 90),Z153,Z153⟩,⟨(R u65 Z843 65),(R (R (R Z5409 u26 26) u90 90) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u98 98),(R Z7151 u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z333 71),Z4805,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,(R (R Z5786 u120 120) u124 124),Z1076,Z1076⟩,⟨(R u48 Z2050 48),(R Z7421 u52 52),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3388⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1365 u28 28),Z6833,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2260 48),(R (R Z7594 u28 28) u47 47),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3641⟩,⟨⟨Z647,(R Z5302 u127 127),Z647,Z647⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6969 u52 52),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2640,(R (R Z7810 u52 52) u98 98),Z2640,Z2640⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z5330 u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1734,Z7021,Z1734,Z1734⟩,Z2664⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4502 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5472 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1920,Z7239,Z1920,Z1920⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4903 u124 124) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6735,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7467 u98 98),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3446⟩,⟨⟨Z564,(R Z5144 u84 84),Z564,Z564⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z6864,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7700,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3713⟩⟩,⟨⟨⟨Z35,(R (R Z4190 u26 26) u90 90),Z35,Z35⟩,⟨(R u71 Z746 71),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1802 107),Z7069,(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2758⟩,⟨⟨Z291,(R (R Z4730 u124 124) u127 127),Z291,Z291⟩,⟨Z969,Z5666,Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),Z7273,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4947 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),Z6774,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2217 107),Z7508,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3519⟩,⟨⟨Z586,(R (R Z5196 u26 26) u90 90),Z586,Z586⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6890,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2521 57),(R Z7740 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4273 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z796 96),(R (R Z5391 u26 26) u90 90),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1849,Z7119,Z1849,Z1849⟩,Z2836⟩,⟨⟨(R u71 Z320 71),(R (R Z4785 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,(R Z5741 u124 124),Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z7322 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨Z484,(R Z5046 u127 127),Z484,Z484⟩,⟨Z1235,(R Z6808 u28 28),Z1235,Z1235⟩,⟨(R u107 Z2237 107),(R Z7568 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3601⟩,⟨⟨Z621,(R Z5255 u120 120),Z621,Z621⟩,⟨Z1591,Z6927,Z1591,Z1591⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7771 u98 98),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨Z163,(R (R (R Z4303 u26 26) u90 90) u120 120),Z163,Z163⟩,⟨(R u65 Z851 65),(R (R (R Z5413 u26 26) u90 90) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z7163,Z1879,Z1879⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4816,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1081 30),(R (R Z5861 u120 120) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7437,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3413⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1372,(R Z6839 u28 28),Z1372,Z1372⟩,⟨(R u107 Z2270 107),(R Z7605 u98 98),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3647⟩,⟨⟨Z652,(R (R Z5310 u120 120) u124 124),Z652,Z652⟩,⟨(R u1 Z1672 1),Z6983,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R (R Z7817 u52 52) u98 98),Z2645,Z2645⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z658 30),(R (R Z5316 u26 26) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1706 u98 98),(R (R Z6993 u28 28) u98 98),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2651,Z7829,Z2651,Z2651⟩⟩,⟨⟨Z185,(R (R (R Z4309 u26 26) u90 90) u127 127),Z185,Z185⟩,⟨Z864,Z5421,Z864,Z864⟩,⟨Z1898,Z7191,Z1898,Z1898⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z342 7),(R Z4847 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1090 30),(R (R Z5871 u124 124) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7450 u28 28) u47 47),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3424⟩,⟨⟨Z540,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),Z540,Z540⟩,⟨Z1381,(R (R Z6845 u28 28) u47 47),Z1381,Z1381⟩,⟨Z2295,(R Z7625 u52 52),Z2295,Z2295⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4046 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z710 7),(R (R (R Z5337 u26 26) u90 90) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),(R Z7036 u52 52),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨Z268,(R Z4582 u124 124),Z268,Z268⟩,⟨Z940,(R Z5504 u124 124),Z940,Z940⟩,⟨Z1925,(R Z7250 u28 28),Z1925,Z1925⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z392 1),Z4926,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z6743,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z7481 u52 52),Z2151,Z2151⟩,Z3472⟩,⟨⟨Z574,(R Z5183 u84 84),Z574,Z574⟩,⟨(R Z1473 u61 61),(R Z6875 u47 47),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7708 u98 98),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,(R (R Z5369 u26 26) u90 90),Z758,Z758⟩,⟨Z1819,Z7077,Z1819,Z1819⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z296,(R (R (R Z4752 u26 26) u84 84) u90 90),Z296,Z296⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5696 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z7286,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3323⟩,⟨⟨Z447,Z4955,Z447,Z447⟩,⟨(R u71 Z1175 71),(R Z6785 u98 98),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2223 107),Z7518,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3528⟩,⟨⟨Z591,(R (R Z5203 u26 26) u90 90),Z591,Z591⟩,⟨Z1569,Z6895,Z1569,Z1569⟩,⟨(R u121 Z2542 121),(R Z7749 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1854,(R Z7133 u28 28),Z1854,Z1854⟩,Z2850⟩,⟨⟨(R u71 Z326 71),(R (R Z4793 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1064,(R Z5778 u127 127),Z1064,Z1064⟩,⟨Z2036,Z7400,Z2036,Z2036⟩,Z3376⟩,⟨⟨(R Z491 u90 90),(R Z5062 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),Z6814,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z7586 u52 52),Z2242,Z2242⟩,Z3611⟩,⟨⟨Z631,(R Z5266 u124 124),Z631,Z631⟩,⟨(R u96 Z1640 96),Z6939,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7798 u98 98),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3898,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z669 30),(R (R Z5322 u26 26) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1720,(R (R Z6998 u28 28) u47 47),Z1720,Z1720⟩,⟨Z2657,(R Z7842 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R Z191 u84 84),Z4330,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z880,(R Z5453 u127 127),Z880,Z880⟩,⟨Z1903,(R Z7200 u52 52),Z1903,Z1903⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z362 71),(R Z4865 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z6716,Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z7454,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3430⟩,⟨⟨Z550,(R Z5103 u84 84),Z550,Z550⟩,⟨Z1388,Z6849,Z1388,Z1388⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7641 u52 52),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4082,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z722 7),(R (R Z5353 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u43 43),(R Z7051 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2719⟩,⟨⟨Z284,Z4696,Z284,Z284⟩,⟨Z954,Z5537,Z954,Z954⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7255 u28 28) u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4937 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z6754 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R (R Z7486 u47 47) u52 52),Z2166,Z2166⟩,Z3500⟩,⟨⟨Z578,(R (R Z5188 u84 84) u124 124),Z578,Z578⟩,⟨Z1490,(R Z6883 u52 52),Z1490,Z1490⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7723,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4258 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u48 Z773 48),(R (R Z5374 u26 26) u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1825,Z7081,Z1825,Z1825⟩,Z2826⟩,⟨⟨(R u7 Z306 7),(R (R Z4768 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R Z5702 u120 120),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z7292 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337⟩,⟨⟨Z462,Z4974,Z462,Z462⟩,⟨Z1201,(R Z6791 u52 52),Z1201,Z1201⟩,⟨(R u107 Z2228 107),(R (R Z7529 u28 28) u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3550⟩,⟨⟨Z596,(R (R (R Z5207 u26 26) u90 90) u127 127),Z596,Z596⟩,⟨(R Z1578 u32 32),(R Z6899 u52 52),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2550 121),(R Z7759 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4296 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z825 1),(R (R (R Z5406 u26 26) u90 90) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1864,(R Z7145 u98 98),Z1864,Z1864⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4797 u26 26) u90 90) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1073,(R Z5783 u120 120),Z1073,Z1073⟩,⟨(R u48 Z2044 48),Z7412,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3384⟩,⟨⟨Z505,(R (R Z5070 u84 84) u120 120),Z505,Z505⟩,⟨Z1341,(R Z6829 u28 28),Z1341,Z1341⟩,⟨Z2256,(R Z7591 u28 28),Z2256,Z2256⟩,Z3633⟩,⟨⟨Z641,(R Z5275 u124 124),Z641,Z641⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6955,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2632,(R Z7804 u98 98),Z2632,Z2632⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3985 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z689,(R (R (R Z5326 u26 26) u90 90) u127 127),Z689,Z689⟩,⟨Z1729,(R Z7015 u98 98),Z1729,Z1729⟩,⟨Z2661,(R (R Z7849 u47 47) u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4414 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5468,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,Z7221,Z1911,Z1911⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z366 71),(R Z4897 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6732,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z7463 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨Z557,(R Z5111 u84 84),Z557,Z557⟩,⟨Z1392,(R Z6858 u98 98),Z1392,Z1392⟩,⟨Z2336,(R (R Z7694 u28 28) u47 47),Z2336,Z2336⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z740 71),(R (R Z5359 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1796 107),(R Z7060 u98 98),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z288,(R Z4716 u124 124),Z288,Z288⟩,⟨(R Z966 u84 84),(R Z5576 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R Z7265 u98 98),Z1954,Z1954⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4942 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),Z6760,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7497,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3506⟩,⟨⟨Z582,(R (R (R Z5192 u84 84) u124 124) u127 127),Z582,Z582⟩,⟨(R (R Z1498 u94 94) u125 125),Z6887,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z7737 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4267 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z787 96),(R (R (R Z5379 u26 26) u90 90) u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1833,Z7096,Z1833,Z1833⟩,Z2830⟩,⟨⟨(R u7 Z317 7),(R Z4782 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R (R Z5707 u124 124) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z7299 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352⟩,⟨⟨Z477,Z5015,Z477,Z477⟩,⟨(R u96 Z1210 96),Z6801,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2234 107),(R Z7559 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3579⟩,⟨⟨Z609,Z5224,Z609,Z609⟩,⟨(R u96 Z1584 96),(R Z6922 u28 28),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z7766 u28 28) u47 47) u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3824⟩⟩,⟨⟨⟨Z158,(R (R Z4300 u26 26) u90 90),Z158,Z158⟩,⟨(R u65 Z845 65),(R (R (R Z5410 u26 26) u90 90) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7153,Z1871,Z1871⟩,(R Z2877 u127 127)⟩,⟨⟨Z334,Z4808,Z334,Z334⟩,⟨Z1077,(R (R Z5787 u120 120) u127 127),Z1077,Z1077⟩,⟨Z2053,Z7427,Z2053,Z2053⟩,Z3390⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1368,Z6834,Z1368,Z1368⟩,⟨(R u48 Z2261 48),(R (R Z7595 u28 28) u52 52),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3642⟩,⟨⟨Z649,(R Z5304 u120 120),Z649,Z649⟩,⟨Z1659,(R Z6972 u28 28),Z1659,Z1659⟩,⟨Z2642,(R Z7811 u98 98),Z2642,Z2642⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3994,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z5332 u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1735,Z7027,Z1735,Z1735⟩,Z2665⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4506 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5485 u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1921,Z7241,Z1921,Z1921⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,Z6737,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7468,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3447⟩,⟨⟨(R Z569 u28 28),(R (R Z5145 u84 84) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1447,Z6865,Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z7701,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4191 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),(R (R Z5363 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1805 107),Z7071,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2761⟩,⟨⟨Z292,(R (R Z4732 u124 124) u127 127),Z292,Z292⟩,⟨Z971,Z5668,Z971,Z971⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z7274,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3317⟩,⟨⟨(R u65 Z431 65),(R (R Z4948 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),Z6779,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2219 107),(R Z7510 u52 52),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3521⟩,⟨⟨Z587,(R (R Z5197 u26 26) u90 90),Z587,Z587⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6891 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2522 57),(R (R Z7741 u28 28) u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3780⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4274 u26 26) u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u96 Z798 96),(R (R Z5392 u26 26) u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1850,(R Z7120 u98 98),Z1850,Z1850⟩,Z2838⟩,⟨⟨(R u71 Z321 71),(R (R Z4787 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z5742 u127 127),Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z7357 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨(R Z487 u90 90),(R Z5050 u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1248 57),(R Z6810 u98 98),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2238 107),(R Z7578 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3603⟩,⟨⟨Z625,(R Z5256 u124 124),Z625,Z625⟩,⟨(R Z1605 u127 127),Z6933,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2590,Z7777,Z2590,Z2590⟩,Z3828⟩⟩,⟨⟨⟨Z164,(R (R (R Z4304 u26 26) u90 90) u120 120),Z164,Z164⟩,⟨(R u65 Z853 65),(R (R (R Z5414 u26 26) u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z7164 u47 47),Z1893,Z1893⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4821,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5864 u124 124),Z1082,Z1082⟩,⟨(R Z2078 u112 112),Z7440,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3415⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1373,(R (R Z6840 u28 28) u98 98),Z1373,Z1373⟩,⟨(R u107 Z2272 107),(R Z7607 u98 98),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3649⟩,⟨⟨Z653,(R (R Z5311 u120 120) u127 127),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z6984 u98 98),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z7823,Z2646,Z2646⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z660 30),(R (R Z5317 u26 26) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1714,(R Z6994 u28 28),Z1714,Z1714⟩,⟨Z2652,(R Z7832 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4310 u26 26) u90 90) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z868,(R Z5428 u120 120),Z868,Z868⟩,⟨Z1899,(R Z7192 u28 28),Z1899,Z1899⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z343 7),(R Z4856 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1093 30),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2083,(R (R Z7451 u28 28) u52 52),Z2083,Z2083⟩,Z3425⟩,⟨⟨Z546,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z546,Z546⟩,⟨Z1384,(R (R Z6846 u28 28) u52 52),Z1384,Z1384⟩,⟨Z2313,(R Z7628 u52 52),Z2313,Z2313⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4058 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z713 7),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z7042,Z1788,Z1788⟩,(R (R Z2716 u84 84) u124 124)⟩,⟨⟨Z269,(R Z4585 u127 127),Z269,Z269⟩,⟨Z941,(R Z5505 u127 127),Z941,Z941⟩,⟨Z1928,(R Z7252 u28 28),Z1928,Z1928⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u1 Z398 1),Z4927,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z6744,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7482,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3473⟩,⟨⟨Z575,(R (R Z5184 u84 84) u120 120),Z575,Z575⟩,⟨Z1484,(R Z6876 u52 52),Z1484,Z1484⟩,⟨(R u48 Z2472 48),Z7713,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4248 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 Z762 48),(R (R (R Z5370 u26 26) u90 90) u120 120),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1820,Z7078,Z1820,Z1820⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z297,(R Z4754 u84 84),Z297,Z297⟩,⟨(R (R Z994 u28 28) u52 52),Z5698,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z7288 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326⟩,⟨⟨Z453,Z4961,Z453,Z453⟩,⟨Z1182,Z6786,Z1182,Z1182⟩,⟨(R u107 Z2224 107),(R Z7520 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3545⟩,⟨⟨Z592,(R (R Z5204 u26 26) u90 90),Z592,Z592⟩,⟨Z1571,Z6896,Z1571,Z1571⟩,⟨(R u121 Z2544 121),(R Z7750 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4284 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z5403 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,(R (R Z7134 u28 28) u47 47),Z1861,Z1861⟩,Z2863⟩,⟨⟨(R u71 Z327 71),(R (R Z4794 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1067,Z5779,Z1067,Z1067⟩,⟨(R u48 Z2038 48),(R Z7401 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3378⟩,⟨⟨(R Z492 u90 90),(R Z5063 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1279 121),(R Z6816 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2253 48),(R Z7588 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3613⟩,⟨⟨Z632,(R Z5267 u127 127),Z632,Z632⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6941,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7799 u98 98),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3903 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z679,(R (R Z5323 u26 26) u90 90),Z679,Z679⟩,⟨Z1723,(R (R Z6999 u28 28) u52 52),Z1723,Z1723⟩,⟨Z2658,(R Z7844 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R Z192 u84 84),(R Z4362 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z885 u26 26),Z5460,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1905,(R Z7205 u28 28),Z1905,Z1905⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z363 71),(R Z4866 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R Z6723 u98 98),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z7456,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3434⟩,⟨⟨Z551,(R Z5104 u84 84),Z551,Z551⟩,⟨Z1389,Z6851,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7650 u28 28) u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z733 71),(R (R Z5355 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1792,Z7055,Z1792,Z1792⟩,Z2731⟩,⟨⟨Z285,(R Z4700 u120 120),Z285,Z285⟩,⟨Z958,(R Z5541 u127 127),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7256 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4938 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z6756 u98 98),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7488 u52 52),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3501⟩,⟨⟨Z579,(R (R Z5189 u84 84) u127 127),Z579,Z579⟩,⟨(R (R Z1495 u94 94) u125 125),Z6884,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,(R Z7728 u52 52),Z2507,Z2507⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4259 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u48 Z776 48),(R (R Z5376 u26 26) u90 90),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1827,Z7082,Z1827,Z1827⟩,Z2827⟩,⟨⟨(R u7 Z314 7),Z4772,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R Z5704 u127 127),Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z7294,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3339⟩,⟨⟨Z467,Z4992,Z467,Z467⟩,⟨(R Z1203 u32 32),(R Z6796 u28 28),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2230 107),(R Z7537 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3572⟩,⟨⟨Z597,Z5211,Z597,Z597⟩,⟨(R u96 Z1580 96),Z6900,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2551 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4297 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1866 u98 98),(R Z7147 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1074,(R Z5784 u124 124),Z1074,Z1074⟩,⟨(R u48 Z2045 48),(R Z7413 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3385⟩,⟨⟨Z514,(R (R Z5071 u84 84) u124 124),Z514,Z514⟩,⟨Z1358,(R Z6831 u98 98),Z1358,Z1358⟩,⟨Z2258,(R Z7592 u28 28),Z2258,Z2258⟩,Z3635⟩,⟨⟨Z644,(R Z5276 u127 127),Z644,Z644⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6957 u52 52),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2634 u52 52),(R Z7808 u98 98),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3986 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z699 u94 94),(R (R Z5328 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1731,Z7017,Z1731,Z1731⟩,⟨Z2662,(R Z7851 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4473,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5470 u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,Z7222,Z1914,Z1914⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),(R Z4899 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6733,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z7464 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨Z559,(R (R Z5112 u84 84) u120 120),Z559,Z559⟩,⟨Z1393,(R Z6859 u98 98),Z1393,Z1393⟩,⟨Z2339,(R (R Z7695 u28 28) u52 52),Z2339,Z2339⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4143 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),(R (R (R Z5360 u26 26) u90 90) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,Z7061,Z1797,Z1797⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z289,(R (R Z4722 u120 120) u124 124),Z289,Z289⟩,⟨(R Z967 u84 84),Z5653,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7267 u98 98),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4944 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R Z6762 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7499 u52 52),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3512⟩,⟨⟨Z583,(R (R Z5193 u26 26) u90 90),Z583,Z583⟩,⟨(R Z1499 u125 125),Z6888,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2516 57),(R (R Z7738 u28 28) u47 47),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4271 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z790 96),(R (R (R Z5380 u26 26) u90 90) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1836,(R Z7097 u28 28),Z1836,Z1836⟩,Z2833⟩,⟨⟨(R u71 Z318 71),(R Z4783 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,(R Z5714 u120 120),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z7300,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨Z479,Z5016,Z479,Z479⟩,⟨(R u96 Z1222 96),Z6802,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2235 107),(R Z7562 u52 52),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3591⟩,⟨⟨Z615,(R Z5232 u120 120),Z615,Z615⟩,⟨(R u96 Z1585 96),(R Z6924 u98 98),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7768 u28 28) u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3825⟩⟩,⟨⟨⟨Z161,(R (R (R Z4301 u26 26) u90 90) u120 120),Z161,Z161⟩,⟨(R u65 Z847 65),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,Z7157,Z1873,Z1873⟩,Z2888⟩,⟨⟨(R u7 Z335 7),Z4809,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1078 30),(R (R Z5788 u124 124) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2057,Z7435,Z2057,Z2057⟩,Z3403⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1369,Z6835,Z1369,Z1369⟩,⟨Z2262,(R Z7596 u28 28),Z2262,Z2262⟩,Z3644⟩,⟨⟨Z650,(R Z5306 u127 127),Z650,Z650⟩,⟨(R u1 Z1663 1),Z6978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2643,(R (R Z7812 u47 47) u98 98),Z2643,Z2643⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z5334 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1736,Z7030,Z1736,Z1736⟩,Z2695⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,(R Z5498 u127 127),Z917,Z917⟩,⟨Z1922,Z7243,Z1922,Z1922⟩,(R u57 Z3022 57)⟩,⟨⟨Z386,(R Z4906 u84 84),Z386,Z386⟩,⟨(R u7 Z1132 7),(R Z6738 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z7469,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨(R Z571 u28 28),(R (R Z5154 u84 84) u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u30 Z1449 30),(R Z6867 u52 52),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7703 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4192 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z749 71),(R (R Z5365 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1808 107),(R Z7072 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2764⟩,⟨⟨Z293,(R (R Z4735 u26 26) u90 90),Z293,Z293⟩,⟨Z973,(R Z5669 u120 120),Z973,Z973⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z7277,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3318⟩,⟨⟨Z436,(R (R (R Z4949 u26 26) u90 90) u120 120),Z436,Z436⟩,⟨(R u71 Z1171 71),Z6780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2220 107),(R Z7512 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3522⟩,⟨⟨Z588,(R (R Z5198 u26 26) u90 90),Z588,Z588⟩,⟨(R (R u30 (R Z1521 u26 26) 30) u32 32),Z6892,(R (R u30 (R Z1521 u26 26) 30) u32 32),(R (R u30 (R Z1521 u26 26) 30) u32 32)⟩,⟨(R u121 Z2535 121),(R (R Z7743 u28 28) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩⟩,⟨⟨⟨Z88,(R (R Z4275 u26 26) u90 90),Z88,Z88⟩,⟨(R u96 Z801 96),(R (R Z5393 u26 26) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1851,Z7121,Z1851,Z1851⟩,Z2839⟩,⟨⟨(R u71 Z322 71),(R (R Z4788 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,(R Z5746 u127 127),Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R (R Z7359 u28 28) u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372⟩,⟨⟨Z488,(R (R (R Z5057 u26 26) u84 84) u90 90),Z488,Z488⟩,⟨(R u57 Z1251 57),Z6811,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2239 107),Z7581,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3606⟩,⟨⟨Z626,(R Z5257 u127 127),Z626,Z626⟩,⟨(R u96 Z1637 96),Z6935,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7778,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3829⟩⟩,⟨⟨⟨Z166,(R (R (R Z4306 u26 26) u90 90) u124 124),Z166,Z166⟩,⟨(R u65 Z854 65),(R (R (R (R Z5415 u26 26) u90 90) u120 120) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z7166,Z1894,Z1894⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4838,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1084 30),(R (R Z5866 u120 120) u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2079 u120 120),(R Z7442 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3417⟩,⟨⟨(R u107 Z529 107),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1375,(R Z6841 u28 28),Z1375,Z1375⟩,⟨(R u107 Z2277 107),Z7613,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3651⟩,⟨⟨Z654,(R (R Z5312 u124 124) u127 127),Z654,Z654⟩,⟨(R u65 Z1701 65),Z6985,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R Z7825 u52 52),Z2647,Z2647⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z663,(R (R Z5319 u26 26) u90 90),Z663,Z663⟩,⟨Z1715,(R Z6996 u28 28),Z1715,Z1715⟩,⟨Z2655,Z7833,Z2655,Z2655⟩⟩,⟨⟨Z189,(R (R (R Z4311 u26 26) u90 90) u127 127),Z189,Z189⟩,⟨Z876,Z5444,Z876,Z876⟩,⟨Z1900,Z7195,Z1900,Z1900⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z344 7),Z4862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1099 u54 54),Z6713,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2089 57),(R Z7452 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427⟩,⟨⟨Z547,(R Z5097 u84 84),Z547,Z547⟩,⟨Z1386,(R Z6847 u28 28),Z1386,Z1386⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7633 u28 28),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4059 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z716 7),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),(R Z7043 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨⟨Z270,(R Z4586 u127 127),Z270,Z270⟩,⟨Z942,(R (R Z5506 u120 120) u124 124),Z942,Z942⟩,⟨Z1931,(R Z7253 u28 28),Z1931,Z1931⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z402 1),Z4931,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),(R Z6746 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7484 u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3489⟩,⟨⟨Z576,(R (R Z5186 u84 84) u127 127),Z576,Z576⟩,⟨Z1485,Z6877,Z1485,Z1485⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z7714,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4254 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 Z765 48),(R (R (R Z5371 u26 26) u90 90) u124 124),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1822,(R Z7079 u47 47),Z1822,Z1822⟩,(R Z2771 u125 125)⟩,⟨⟨Z298,(R Z4756 u84 84),Z298,Z298⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5699 u120 120),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z7289,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328⟩,⟨⟨Z458,Z4962,Z458,Z458⟩,⟨Z1189,Z6788,Z1189,Z1189⟩,⟨(R u107 Z2225 107),(R Z7525 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3546⟩,⟨⟨Z594,(R (R (R Z5205 u26 26) u90 90) u120 120),Z594,Z594⟩,⟨(R Z1574 u32 32),Z6897,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2547 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4291 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z819 1),(R (R Z5404 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1862,(R (R Z7135 u28 28) u52 52),Z1862,Z1862⟩,Z2864⟩,⟨⟨(R u71 Z328 71),(R (R Z4795 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,(R Z5780 u120 120),Z1070,Z1070⟩,⟨(R u48 Z2041 48),Z7404,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3380⟩,⟨⟨Z493,(R Z5068 u84 84),Z493,Z493⟩,⟨(R u121 Z1280 121),Z6822,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2254 48),(R (R Z7589 u28 28) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3620⟩,⟨⟨Z635,Z5272,Z635,Z635⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6945,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2613,(R (R Z7801 u52 52) u98 98),Z2613,Z2613⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3931,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z680,(R (R (R Z5324 u26 26) u90 90) u120 120),Z680,Z680⟩,⟨Z1724,(R Z7007 u52 52),Z1724,Z1724⟩,⟨Z2659,Z7845,Z2659,Z2659⟩⟩,⟨⟨Z194,(R Z4364 u124 124),Z194,Z194⟩,⟨Z897,(R Z5461 u120 120),Z897,Z897⟩,⟨Z1908,(R Z7213 u52 52),Z1908,Z1908⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z364 71),(R Z4867 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,Z6724,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7459 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3437⟩,⟨⟨Z553,(R Z5105 u84 84),Z553,Z553⟩,⟨Z1390,(R Z6854 u52 52),Z1390,Z1390⟩,⟨Z2332,(R Z7688 u28 28),Z2332,Z2332⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z736 71),(R (R Z5357 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1793 107),Z7057,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2735⟩,⟨⟨Z286,(R Z4702 u124 124),Z286,Z286⟩,⟨Z961,Z5546,Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),Z7258,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4940 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z6757,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7491 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3503⟩,⟨⟨Z580,(R (R (R Z5190 u84 84) u120 120) u124 124),Z580,Z580⟩,⟨(R (R Z1496 u94 94) u125 125),Z6885,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7729,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4260 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z779 u32 32),(R (R Z5377 u26 26) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1829,Z7084,Z1829,Z1829⟩,Z2828⟩,⟨⟨(R u7 Z315 7),Z4774,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R (R Z5705 u120 120) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z7296,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341⟩,⟨⟨Z470,(R Z5000 u124 124),Z470,Z470⟩,⟨Z1205,Z6799,Z1205,Z1205⟩,⟨(R u107 Z2232 107),Z7552,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3574⟩,⟨⟨Z598,(R Z5219 u120 120),Z598,Z598⟩,⟨(R u96 Z1581 96),Z6916,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2556,(R (R Z7764 u28 28) u52 52),Z2556,Z2556⟩,Z3821⟩⟩,⟨⟨⟨Z141,(R (R Z4298 u26 26) u90 90),Z141,Z141⟩,⟨(R u65 Z840 65),(R (R Z5408 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u98 98),(R Z7148 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z332 71),Z4802,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1075,(R Z5785 u127 127),Z1075,Z1075⟩,⟨(R u48 Z2047 48),Z7416,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3386⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1363 u28 28),Z6832,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2259 48),(R Z7593 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3637⟩,⟨⟨Z646,(R Z5300 u120 120),Z646,Z646⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6961 u28 28),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2635 u52 52),(R (R Z7809 u47 47) u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3987 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z5329 u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1732,Z7018,Z1732,Z1732⟩,⟨Z2663,(R (R Z7852 u47 47) u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4494,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z913 u84 84),(R Z5471 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,(R Z7238 u28 28),Z1919,Z1919⟩,Z3018⟩,⟨⟨(R u71 Z368 71),(R (R Z4901 u120 120) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6734,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7465 u47 47) u98 98),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3445⟩,⟨⟨Z561,(R (R Z5114 u84 84) u127 127),Z561,Z561⟩,⟨(R u96 Z1426 96),(R (R Z6861 u52 52) u98 98),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7696 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4176 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z745 71),(R (R (R Z5361 u26 26) u90 90) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),Z7063,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z290,(R (R Z4724 u120 120) u124 124),Z290,Z290⟩,⟨(R Z968 u84 84),(R Z5661 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7271 u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4946 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z6764,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2216 107),(R Z7502 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3517⟩,⟨⟨Z585,(R (R Z5194 u26 26) u90 90),Z585,Z585⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6889,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2518 57),(R (R Z7739 u28 28) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4272 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,(R (R (R Z5381 u26 26) u90 90) u127 127),Z795,Z795⟩,⟨(R Z1844 u52 52),(R Z7105 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2834⟩,⟨⟨(R u71 Z319 71),(R (R Z4784 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1053,(R Z5715 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z7302,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨Z481,(R Z5018 u120 120),Z481,Z481⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6804 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2236 107),(R Z7566 u52 52),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3598⟩,⟨⟨Z620,Z5247,Z620,Z620⟩,⟨Z1590,Z6925,Z1590,Z1590⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7769 u98 98),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3826⟩⟩,⟨⟨⟨Z162,(R (R (R Z4302 u26 26) u90 90) u120 120),Z162,Z162⟩,⟨(R u65 Z849 65),(R (R (R Z5412 u26 26) u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z7158,Z1874,Z1874⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4810 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R Z5856 u127 127),Z1079,Z1079⟩,⟨Z2069,(R Z7436 u98 98),Z2069,Z2069⟩,Z3412⟩,⟨⟨Z522,(R (R (R Z5078 u26 26) u84 84) u90 90),Z522,Z522⟩,⟨Z1370,(R Z6837 u52 52),Z1370,Z1370⟩,⟨(R Z2266 u43 43),(R Z7603 u52 52),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3645⟩,⟨⟨Z651,(R Z5309 u127 127),Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z6980 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,(R (R Z7813 u52 52) u98 98),Z2644,Z2644⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z705,(R (R Z5335 u26 26) u90 90),Z705,Z705⟩,⟨Z1765,(R Z7032 u52 52),Z1765,Z1765⟩,(R (R Z2713 u120 120) u124 124)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4536,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z926,(R Z5502 u127 127),Z926,Z926⟩,⟨Z1923,Z7244,Z1923,Z1923⟩,(R u57 Z3029 57)⟩,⟨⟨Z387,(R Z4907 u84 84),Z387,Z387⟩,⟨(R u7 Z1135 7),(R Z6740 u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z7473,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨(R Z572 u28 28),(R (R Z5156 u84 84) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u30 Z1450 30),Z6869,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u107 Z2438 107),(R Z7705 u98 98),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z751 71),(R (R Z5367 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R Z7074 u98 98),Z1814,Z1814⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z294,Z4741,Z294,Z294⟩,⟨Z976,(R Z5670 u124 124),Z976,Z976⟩,⟨Z1977,Z7282,Z1977,Z1977⟩,Z3319⟩,⟨⟨Z440,(R (R (R Z4950 u26 26) u90 90) u124 124),Z440,Z440⟩,⟨(R u71 Z1172 71),Z6782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2221 107),Z7515,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3524⟩,⟨⟨Z589,(R (R Z5200 u26 26) u90 90),Z589,Z589⟩,⟨Z1553,(R Z6893 u98 98),Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R (R Z7744 u28 28) u98 98),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4276 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z806 u112 112),(R (R (R Z5394 u26 26) u90 90) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1852,(R (R Z7129 u28 28) u98 98),Z1852,Z1852⟩,Z2842⟩,⟨⟨(R u71 Z324 71),(R (R Z4789 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1060,(R (R Z5750 u120 120) u124 124),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R (R Z7360 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨(R Z489 u90 90),(R Z5059 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 Z1274 121),Z6812,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2240 107),Z7582,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3608⟩,⟨⟨Z628,Z5263,Z628,Z628⟩,⟨(R u96 Z1638 96),(R Z6936 u28 28),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7792 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨Z178,(R (R (R Z4307 u26 26) u90 90) u124 124),Z178,Z178⟩,⟨(R u65 Z856 65),(R (R (R (R Z5416 u26 26) u90 90) u120 120) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,(R Z7168 u52 52),Z1895,Z1895⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z340 7),Z4839,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1087 30),(R (R Z5868 u124 124) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7446 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3420⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1378,(R Z6843 u28 28),Z1378,Z1378⟩,⟨Z2283,Z7618,Z2283,Z2283⟩,Z3656⟩,⟨⟨(R u30 Z655 30),(R (R Z5313 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1703 65),Z6988,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z7827 u47 47),Z2648,Z2648⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34348 ok34348)
