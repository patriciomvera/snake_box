import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s33536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 7969687075554907602964) (lf 90117)) (node (lf 53330676293649) (lf 8265123213309972791320) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 8486529193584326639668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806339) (lf 8412724220483030745172) (lf 6778806339) (lf 6778806339))) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 882787994900414486) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 7822320292945868685340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 131953610063926) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 8486529217773582450784) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161207443) (lf 1117004865827602439) (lf 891800691847594016) (lf 14161207443)) (node (lf 12148170901) (lf 9150404810258172526636) (lf 12148170901) (lf 12148170901)) (node (lf 8855378520966094717072) (lf 8855337980866691924032) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523817079) (lf 891797393312530440) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590831888008332066826) (lf 9150359763266782461976) (lf 972886377069330480) (lf 85232590831888008332066826)) (node (lf 140200686117051) (lf 8855256909476329340980) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967070875) (lf 8486484168583169130568) (lf 14967070875) (lf 14967070875)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 702645113813434392) (lf 882786895388786708) (lf 1204359)) (node (lf 8265006124671624773784) (lf 9150620972045170425880) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 48933166964805) (lf 7822257256844736544822) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778798116) (lf 9371999948313946046548) (lf 6778798116) (lf 6778798116))) (node (node (lf 385055) (lf 864791188308672523) (lf 8191237156723686408214) (lf 385055)) (node (lf 11611226252) (lf 8043735265026314502172) (lf 11611226252) (lf 11611226252)) (node (lf 5302214727) (lf 9150611981338590085174) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324271) (lf 9372026978707803340900) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339658901) (lf 15436144742) (lf 8191327234213792120864) (lf 99516339658901)) (node (lf 12282405017) (lf 8265060173910305767468) (lf 12282405017) (lf 12282405017)) (node (lf 48933972369429) (lf 125357211287616) (lf 48933972369429) (lf 48933972369429)) (node (lf 991320) (lf 3221520392) (lf 991320) (lf 991320))) (node (node (lf 144131132739452940) (lf 8486322012608304431128) (lf 8191291225207982391364) (lf 144131132739452940)) (node (lf 9371806279240076607646) (lf 7822320306140008218676) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1745053) (lf 9371999941716876279880) (lf 1745053) (lf 1745053)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 1008889888743620632) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 55528894275589) (lf 7822230220953321111580) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399365) (lf 109963377180726) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526599) (lf 139653010145376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 12483354682) (lf 7969714100451206758426) (lf 1695903)) (node (lf 16040583343) (lf 8855419025868775440412) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8043681238323460374586) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 76969035268104) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 100615582834835) (lf 1053965465221333003) (lf 972886377069330468) (lf 100615582834835)) (node (lf 16711688345) (lf 126455380754476) (lf 16711688345) (lf 16711688345)) (node (lf 53332287332425) (lf 9371972915721065496640) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243140798) (lf 118753161773064) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302559) (lf 9150449835259330035736) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 8855355988668131672116) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 131955086458956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309867) (lf 8191075021639542636556) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760533807327459983364) (lf 954848891969896476) (lf 6272586621870053474326) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 9150404801462079504412) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314784459) (lf 9150503894947532996662) (lf 129207314784459) (lf 129207314784459)) (node (lf 16711983305) (lf 8486511200076538052698) (lf 16711983305) (lf 16711983305))) (node (node (lf 14027071633) (lf 1144019866924613643) (lf 7674737332057157451802) (lf 14027071633)) (node (lf 12282405043) (lf 9372062967922403770396) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 8855419042361449857082) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175186128) (lf 936830091722391560) (lf 16175186128) (lf 16175186128))) (node (node (lf 48929945329673) (lf 85772107743256) (lf 936857579513495590) (lf 48929945329673)) (node (lf 855786745484361882) (lf 8634103141776224976940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762026649) (lf 8412670170690432434248) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260681) (lf 972888576092618760) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 8855355973274968883224) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 128654940913716) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332622835744) (lf 9150639015030982262860) (lf 53332622835744) (lf 53332622835744)) (node (lf 3227975) (lf 7674737324360576057356) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 720657307461222420) (lf 155659)) (node (lf 87046201075363972785569808) (lf 8855419023669752184856) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 56630151028807) (lf 9371972909123995729972) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 9371954912317672259668) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 837768496066019380) (lf 765694403246637078) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 8412616103305648078876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 8412697182392592056374) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857655943338) (lf 9371972933313251541088) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004465171) (lf 1026937269984591879) (lf 7969849211738563002400) (lf 29139004465171)) (node (lf 34638307581975) (lf 105564659515436) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 8412634137495366893632) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 87963480621064) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073885339) (lf 8043591147639215128600) (lf 7305793463174249873470) (lf 120409073885339)) (node (lf 140200686117023) (lf 8043618184630142189620) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245066907) (lf 8486511190180933402696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 8781316788803793485836) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 819738704125280280) (lf 1071938082556919828) (lf 1335435)) (node (lf 1335331) (lf 9372026936926361485336) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 8486340043499488362550) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 123159932829786) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 954863185889493046) (lf 8191246163922941165590) (lf 1187979)) (node (lf 3288719403) (lf 8855392004271011168284) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8855491097756464660534) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 9372063008604333998182) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283269) (lf 16644104312) (lf 855777391849848868) (lf 117110136283269)) (node (lf 16711688375) (lf 116559775957036) (lf 16711688375) (lf 16711688375)) (node (lf 48384216547348) (lf 136352327729216) (lf 48384216547348) (lf 48384216547348)) (node (lf 69826975227999) (lf 107756703236104) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 17594132365324) (lf 7084387477402337886232) (lf 8191291226307494019142) (lf 17594132365324)) (node (lf 4362584112) (lf 8412616116499787612212) (lf 4362584112) (lf 4362584112)) (node (lf 53332690034767) (lf 8043735291414593568844) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 7453178237092054122508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 1116976279532273688) (lf 8781532965983954173972) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 8486313007608072929308) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8486403093894271664182) (lf 1663051) (lf 1663051)) (node (lf 16711999717) (lf 136354743648356) (lf 16711999717) (lf 16711999717))) (node (node (lf 1140957193) (lf 900825483422728199) (lf 936833390257405978) (lf 1140957193)) (node (lf 62126769446957) (lf 8634085118581622439964) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 8633977048683239768122) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017710) (lf 936825693675814920) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819738705199775878) (lf 1117015860944044043) (lf 999917870841004068) (lf 819738705199775878)) (node (lf 34638576050203) (lf 139649520484396) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 9150666030031676768320) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 972881979022753800) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 109961363914776) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8043735278220454035508) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 8855419052257054507084) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260721) (lf 882782497342275596) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106507) (lf 10470121500) (lf 7674539171474529533974) (lf 106507)) (node (lf 90067113590792198824411146) (lf 9150422815860589019164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478226456714) (lf 8265096208204882935862) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040049) (lf 9371954915616207143002) (lf 2040049) (lf 2040049))) (node (node (lf 1812111379) (lf 1008916274136809479) (lf 855771894291660832) (lf 1812111379)) (node (lf 12550856883) (lf 8486313016404165951532) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595529) (lf 9150620990736868098106) (lf 132505178595529) (lf 132505178595529)) (node (lf 811091) (lf 693636807732150280) (lf 811091) (lf 811091))) (node (node (lf 119307817394327) (lf 8633778871607937433624) (lf 999917870841004070) (lf 119307817394327)) (node (lf 69823350956091) (lf 9371999926323713490988) (lf 69823350956091) (lf 69823350956091)) (node (lf 1117015867454554264) (lf 9150539933640156676168) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195149) (lf 999917870841004040) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 8265096191712208519192) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 8265123228703135580212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321377) (lf 119860995244116) (lf 15101321377) (lf 15101321377)) (node (lf 3162443) (lf 675621310382129172) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 7969714097152671875092) (lf 548883)) (node (lf 106113677893785) (lf 8634085116382599184408) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027736546106338197510) (lf 9371981916323250487348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772475619) (lf 9150611997831264501844) (lf 15772475619) (lf 15772475619))) (node (node (lf 6346382602072256233604) (lf 954862086377865268) (lf 936831191234248726) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 9150566945342316298294) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929895) (lf 9371999954911015813216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801155093) (lf 1117009264881107028) (lf 8191237162221244547104) (lf 46732801155093)) (node (lf 531458844581576726) (lf 109962706092076) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107586627) (lf 8043735284817523802176) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 882793492458504200) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 6863008534118911098904) (lf 7969903271426765963326) (lf 8043492070650799079562)) (node (lf 140200551866527) (lf 105565196386356) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843419) (lf 9371954905720602493000) (lf 1843419) (lf 1843419)) (node (lf 3326231) (lf 675616913140924428) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 900803497418096664) (lf 882786895388868628) (lf 1597603)) (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 105565330604086) (lf 48933703852041) (lf 48933703852041)) (node (lf 65427854647335) (lf 131956025983066) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 1008906381149601846) (lf 8191327228716233981974) (lf 1695889)) (node (lf 3154468903) (lf 123155772080156) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 9372062982216054931510) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090831) (lf 9372063014101892137072) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230218758660702340) (lf 17046683659) (lf 108856349163556) (lf 7822230218758660702340)) (node (lf 1581237) (lf 8486457131592242069548) (lf 1581237) (lf 1581237)) (node (lf 14295916693) (lf 8855419045659984740416) (lf 14295916693) (lf 14295916693)) (node (lf 69826907979838) (lf 118753161691144) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 86322065875085) (lf 7822284261949826400280) (lf 8191327260602071187536) (lf 86322065875085)) (node (lf 12953567392) (lf 9150485879449511854132) (lf 12953567392) (lf 12953567392)) (node (lf 69825498701855) (lf 8855392030659290234956) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 720652908743622668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 810733698323546123) (lf 8191246162823429537812) (lf 188423)) (node (lf 56628540203047) (lf 6863008536317934354460) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 9371846809433940754486) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175128777) (lf 136354877866086) (lf 16175128777) (lf 16175128777))) (node (node (lf 2214731785) (lf 12886007872) (lf 765696602269892634) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 8634103132980131954716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 9150539925943575281722) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372022478413690945710) (lf 720657306387382280) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143619768341) (lf 1117018061242564708) (lf 891817184522125350) (lf 18143619768341)) (node (lf 32438948806682) (lf 8634058105779951190060) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526963769369) (lf 8265060189303468556360) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 972885277557686280) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 8486403077401597247512) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692867) (lf 8634031088580233429044) (lf 46734143692867) (lf 46734143692867)) (node (lf 1144036915530023070) (lf 9150593979034708475980) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244351) (lf 7969759128750899150860) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155211) (lf 1053928081825431563) (lf 7305631311597431685142) (lf 1155211)) (node (lf 129204361732267) (lf 8043645193033766928412) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 9150612001129799385178) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 1026930672914726923) (lf 972865486348124192) (lf 3422740499)) (node (lf 12550824083) (lf 7379517379178834346028) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 9372062984415078187066) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 855766396733407240) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 7379472332187444281368) (lf 7674737340853250474026) (lf 14563942553)) (node (lf 69823216705591) (lf 7527091336166825705524) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 125357748158536) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 5903624713299868942348) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293663) (lf 9150539907251877609496) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853765) (lf 8855419039062914973748) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101272273) (lf 128657088397396) (lf 15101272273) (lf 15101272273)) (node (lf 3342667) (lf 7231799298206673846292) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 109960223064075) (lf 891794094777729044) (lf 1138821)) (node (lf 123705863905425) (lf 8486529178191163850776) (lf 123705863905425) (lf 123705863905425)) (node (lf 1035941177416278150) (lf 9150666023434607001652) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15772442787) (lf 9150621005030519259220) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980775231620) (lf 1116991672963498036) (lf 7305793441184017317910) (lf 7527046286980775231620)) (node (lf 24741830492172) (lf 8633995046589074866204) (lf 24741830492172) (lf 24741830492172)) (node (lf 5436465227) (lf 8634085132875273601078) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897071) (lf 9371981942711529554020) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980732527781374738436) (lf 14630469643) (lf 7674755349754201849888) (lf 83418980732527781374738436)) (node (lf 135802505322647) (lf 9150485875051465343020) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 972865486348091400) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 100065759117336) (lf 7969885260326791331908) (lf 18143888236565)) (node (lf 9371810785588751548590) (lf 8855301945472603127860) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1843413) (lf 9150611991234194735176) (lf 1843413) (lf 1843413)) (node (lf 3277083) (lf 7969669056758351577100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 954846693215076376) (lf 972858889278455828) (lf 2483101701)) (node (lf 55528894275619) (lf 8633850931400998748188) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512069) (lf 9150449851752004452406) (lf 13490512069) (lf 13490512069)) (node (lf 15504007367) (lf 126458870415456) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302663) (lf 1053942377691824182) (lf 720660605996105754) (lf 1302663)) (node (lf 7449468967) (lf 131951865233436) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8486367067296275890234) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735759) (lf 720652908340805640) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84022336846697872777953286) (lf 1117012562409111559) (lf 1071961172301299748) (lf 84022336846697872777953286)) (node (lf 2039989) (lf 9371900847131911159852) (lf 2039989) (lf 2039989)) (node (lf 119311307415701) (lf 9150593972437638709312) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310257855) (lf 936842186350477320) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805813397) (lf 8412580072309605793816) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 8265060178308352278580) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357932668928030) (lf 123158993305676) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162411) (lf 7305631306099873546252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 837755301926486044) (lf 8191291198819703324692) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 8412634131997808754742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892553) (lf 139653681234026) (lf 1892553) (lf 1892553))) (node (node (lf 5436088337) (lf 1035933476472012864) (lf 7969849208440028119066) (lf 5436088337)) (node (lf 3557187619) (lf 9150620974244193681436) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 126456320278586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584202800) (lf 855765297221763080) (lf 7584202800) (lf 7584202800))) (node (node (lf 48930482233367) (lf 1144050654123114616) (lf 936856480001851430) (lf 48930482233367)) (node (lf 104466155454634) (lf 8634085127377715462188) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904298930389) (lf 9150503904843137646664) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 972886377069330440) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 7822338305145354944536) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 119858847760436) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 8855464088253328293964) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178821) (lf 972854491231944716) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 1116978478555529244) (lf 82466593603606) (lf 1155085)) (node (lf 102816082649251) (lf 8855301932278463594524) (lf 102816082649251) (lf 102816082649251)) (node (lf 43985633099844) (lf 123157516910646) (lf 43985633099844) (lf 43985633099844)) (node (lf 60480320978986) (lf 9150639022727563657306) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 12013707411) (lf 1117002666804314123) (lf 936836688792305696) (lf 12013707411)) (node (lf 3557179428) (lf 8043600165833586163756) (lf 3557179428) (lf 3557179428)) (node (lf 132505178546321) (lf 8043681241621995257920) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859763) (lf 936831191234035720) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 8264916047727113371672) (lf 891820483057057840) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 8264961099116549947444) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 51683154083866) (lf 136352864600136) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293455) (lf 666609713886167052) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777233) (lf 126454038577176) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172896167502018) (lf 8486511179185817124916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976446263456) (lf 8412697198885266473044) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211609) (lf 6272586620770541846548) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 720657306655916052) (lf 155653)) (node (lf 87045020344130017658339344) (lf 8412697165899917639704) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167501956) (lf 8634103146174271488052) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181492323) (lf 8634085149367948017748) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 891795194289373206) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432139) (lf 136351656640566) (lf 14027432139) (lf 14027432139)) (node (lf 131407411765419) (lf 8634103170363527299168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 14228185172) (lf 936836688792387616) (lf 12013756563)) (node (lf 12148162708) (lf 9371765739143089799212) (lf 12148162708) (lf 12148162708)) (node (lf 8855446076609906966672) (lf 9150485886046581620800) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147495) (lf 936833390257324040) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 7379508360984463310872) (lf 999907975236206640) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 9150404814656219037748) (lf 106115691372719) (lf 106115691372719)) (node (lf 14698569931) (lf 9150566955237920948296) (lf 14698569931) (lf 14698569931)) (node (lf 3277077) (lf 7674512144379207122956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 702645114081869848) (lf 891794094777745428) (lf 1335431)) (node (lf 8265006124671624773776) (lf 9371981900930087698456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 40136939708425) (lf 102266795671606) (lf 40136939708425) (lf 40136939708425)) (node (lf 55531914428452) (lf 9150666041026793046100) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647199) (lf 900819985864507399) (lf 7453376400973216923670) (lf 647199)) (node (lf 11611226252) (lf 8412670146501176623132) (lf 11611226252) (lf 11611226252)) (node (lf 6375989323) (lf 9371972910223507357750) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 9372063007504822370404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 15435874315) (lf 8781623044573571514400) (lf 117108257235077)) (node (lf 16711606453) (lf 8633995055385167888428) (lf 16711606453) (lf 16711606453)) (node (lf 46734814781461) (lf 126456722931776) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 107756703219720) (lf 2040055) (lf 2040055))) (node (node (lf 17594132414484) (lf 8855256894083166552088) (lf 8191327254005001420868) (lf 17594132414484)) (node (lf 1581121) (lf 109963242962996) (lf 1581121) (lf 1581121)) (node (lf 1679517) (lf 9150666034429723279432) (lf 1679517) (lf 1679517)) (node (lf 3277089) (lf 693631311650439180) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 1035911486239457304) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 8043591149838238384156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564270277) (lf 8043681236124437119030) (lf 14564270277) (lf 14564270277)) (node (lf 135805726941383) (lf 126459138850916) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 1008908580441292858) (lf 765696601867190298) (lf 1695919)) (node (lf 35737416622125) (lf 9150566931048665137180) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 8265042167208377647162) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485231) (lf 882782497342062600) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985504407) (lf 1053965467436007520) (lf 999907975236206628) (lf 100615985504407)) (node (lf 2039961) (lf 128654404042796) (lf 2039961) (lf 2039961)) (node (lf 66526963769429) (lf 9150620994035402981440) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203706269886) (lf 882809985133166600) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846491) (lf 9371810764144247308312) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 9150503893848021368884) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 136353133035596) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 855760899175383052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 954848892238331932) (lf 7010456384819777716246) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 9371765730346996776988) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 9371864823832450269238) (lf 129206509461699) (lf 129206509461699)) (node (lf 2040037) (lf 8634085152666482901082) (lf 2040037) (lf 2040037))) (node (node (lf 114359947894924) (lf 954873077803057159) (lf 87963480653856) (lf 114359947894924)) (node (lf 12550840499) (lf 6715425585324827770924) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 9150566947541339553850) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 972858889278226440) (lf 974947) (lf 974947))) (node (node (lf 48930482233353) (lf 8043483061248158040088) (lf 972886377069330470) (lf 48930482233353)) (node (lf 1564735) (lf 9150611975841031946284) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 8486457146985404858440) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 972891874627551240) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 9150503878454858579992) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128261) (lf 131953475846196) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332220182560) (lf 9371999943915899535436) (lf 53332220182560) (lf 53332220182560)) (node (lf 3260743) (lf 7969885229540465754124) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 7231844334202947633172) (lf 286731)) (node (lf 106113677910173) (lf 9150566928849641881624) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027628456416746422278) (lf 8634112153373526245428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15772459235) (lf 8486529211176512684116) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293049477) (lf 864790088797028363) (lf 7305676347593705472022) (lf 95118293049477)) (node (lf 1417261) (lf 8486403079600620503068) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 8486484158687564480566) (lf 13758980237) (lf 13758980237)) (node (lf 129207784521898) (lf 9150621011627589025888) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801122323) (lf 1035944471588290644) (lf 7305793446681575456800) (lf 46732801122323)) (node (lf 65425170161703) (lf 9150449846254446313516) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 8855355995265201438784) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 765699900402040840) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073901723) (lf 8264952076524132401176) (lf 7969876249829001691198) (lf 120409073901723)) (node (lf 105015911309471) (lf 9150422829054728552500) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245001371) (lf 8634085142770878251080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 5682272791614206427148) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 819738704393715736) (lf 765693303735009300) (lf 1597579)) (node (lf 2617548835) (lf 9372062965723380514840) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 9150422830154240180278) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808365607) (lf 125358956118106) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 12214919222) (lf 7674755344256643710998) (lf 1187975)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 9150639002936354357302) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 9150666053121420951658) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6641530511650192507012) (lf 16643981323) (lf 891806189405683748) (lf 6641530511650192507012)) (node (lf 1499289) (lf 8043735273822407524396) (lf 1499289) (lf 1499289)) (node (lf 46734747664404) (lf 139650862661696) (lf 46734747664404) (lf 46734747664404)) (node (lf 69826438225983) (lf 108856349081608) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397525) (lf 7379535382582227583000) (lf 8191327255104513048646) (lf 88521223397525)) (node (lf 4362584096) (lf 8486403092794760036404) (lf 4362584096) (lf 4362584096)) (node (lf 69825498701915) (lf 8265096220299510841420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 7674539165976971395084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 1116976278524854283) (lf 7453376399873705295892) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 8633886960198017777692) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 50033081294923) (lf 8633977046484216512566) (lf 50033081294923) (lf 50033081294923)) (node (lf 15504023753) (lf 139653278580836) (lf 15504023753) (lf 15504023753))) (node (node (lf 2214731789) (lf 900825487650652224) (lf 765696601867206682) (lf 2214731789)) (node (lf 62126769446929) (lf 9150593952646429409308) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 9150485882748046737466) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 972854491231649800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 819742003801809030) (lf 1117015862219309152) (lf 93461709930534) (lf 819742003801809030)) (node (lf 34088820293674) (lf 8265123224305089069100) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526426865689) (lf 9372062987713613070400) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 1071961172301299720) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 8043681219631762702360) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8265096207105371308084) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621479582) (lf 9150566957436944203852) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309873) (lf 891789696731234316) (lf 3309873) (lf 3309873)))) (node (node (node (lf 221195) (lf 1008892087498440732) (lf 720658406972850198) (lf 221195)) (node (lf 90068884478223274941366282) (lf 9371783744745506291740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 8412670160794827784246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974473) (lf 8486529214475047567450) (lf 1974473) (lf 1974473))) (node (node (lf 3422724115) (lf 1008916276754251848) (lf 882793492458536992) (lf 3422724115)) (node (lf 12282388643) (lf 8633886968994110799916) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353743) (lf 9371981919621785370682) (lf 132506252353743) (lf 132506252353743)) (node (lf 811059) (lf 720658405899026440) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 8855139800492854706200) (lf 855777391849898026) (lf 14563877015)) (node (lf 69823350956087) (lf 9150666019036560490540) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117012018828214424) (lf 9371900862525073948744) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3244301) (lf 1071975465952673800) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 8412670144302153367576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853827) (lf 8412697181293080428596) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179345) (lf 123159530176596) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 675621310516346900) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 83571943604235) (lf 81366410887188) (lf 548899)) (node (lf 123705863938201) (lf 8855446045267516456984) (lf 123705863938201) (lf 123705863938201)) (node (lf 927851487757353094) (lf 8855491096656953032756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15504007363) (lf 9371972926716181774420) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 981883684142137396) (lf 972859988790083606) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 9371927874227233570870) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574827) (lf 9150666047623862812768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004465157) (lf 1117009263874179083) (lf 7453376406470775062560) (lf 29139004465157)) (node (lf 4353710854812276670486) (lf 8265042159511796252716) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 6107586579) (lf 8265096213702441074752) (lf 6107586579) (lf 6107586579)) (node (lf 17114783927) (lf 891800691847462920) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043618171440365453450) (lf 7084369463003828371480) (lf 7969930293024530235454) (lf 8043618171440365453450)) (node (lf 140200551833775) (lf 8043645206227906461748) (lf 140200551833775) (lf 140200551833775)) (node (lf 1794261) (lf 8486529204579442917448) (lf 1794261) (lf 1794261)) (node (lf 3162395) (lf 7231799293808627335180) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 918817895927611416) (lf 891794094777827348) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 396360752573235268) (lf 8043645207327418089526) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 531485236082262086) (lf 136354072559706) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1302667) (lf 1008906378532012043) (lf 8781623039076013375510) (lf 1302667)) (node (lf 4228243499) (lf 125354795368476) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7822284280641524072506) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090799) (lf 666609712007053320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957683957892) (lf 1026940568519524359) (lf 118753161773092) (lf 7822230220957683957892)) (node (lf 12953493657) (lf 8634031084182186917932) (lf 12953493657) (lf 12953493657)) (node (lf 117112149942421) (lf 9150566950839874437184) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826371108926) (lf 93461709930504) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 10537361557) (lf 105563317338136) (lf 8781650096957661364312) (lf 10537361557)) (node (lf 1597507) (lf 9371846808334429126708) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 9150539935839179931724) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 6272613637970259607564) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 8781541973183208931348) (lf 319495)) (node (lf 10846928735012479320070) (lf 7084369465202851627036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174300739) (lf 7822338321638029361206) (lf 58829174300739) (lf 58829174300739)) (node (lf 1974503) (lf 139653412798566) (lf 1974503) (lf 1974503))) (node (node (lf 3288473609) (lf 12885426187) (lf 7010528444612839030810) (lf 3288473609)) (node (lf 1466419) (lf 9150611967044938924060) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 9371900854828492554298) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 81366276538376) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 1117021359777448042) (lf 972881979022753830) (lf 13745439023113)) (node (lf 105015911276715) (lf 9150566939844758159404) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426767385) (lf 8412634141893413404744) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293443) (lf 999906875724562440) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 8633977029991542095896) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128323) (lf 8855392017465150701620) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 9371954907919625748556) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 855760899175481356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1269899) (lf 1053928084040663068) (lf 7674566193072293806102) (lf 1269899)) (node (lf 102815948431523) (lf 8412580074508629049372) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801099) (lf 9371972930014716657754) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5570224147) (lf 1035937874518523976) (lf 87964151758880) (lf 5570224147)) (node (lf 6863008549520194945170) (lf 7527091331768779194412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579089) (lf 7527172407557188288576) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 882787994900283400) (lf 2023635) (lf 2023635))) (node (node (lf 972865490711134356) (lf 7527046284777389129752) (lf 891817184522125360) (lf 972865490711134356)) (node (lf 96111964126363120197550110) (lf 7822239241346715402292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 126457259802696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 666609713080860684) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732825) (lf 9371900836136794882072) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 9150566944242804670516) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272225) (lf 131955623329876) (lf 15101272225) (lf 15101272225)) (node (lf 3178833) (lf 7305586274501646270484) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 112159246352395) (lf 936830091722522644) (lf 1204357)) (node (lf 123708011454609) (lf 8855464059666025971736) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 9372026952319524274228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8634112179769926238370) (lf 9371981933915436531796) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 1144013269854748679) (lf 7453367393773962166294) (lf 253969)) (node (lf 26391299260428) (lf 9150503880653881835548) (lf 26391299260428) (lf 26391299260428)) (node (lf 5436465223) (lf 9150593966940080570422) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 9150639028225121796196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235091) (lf 15033491552) (lf 7969903254934091546656) (lf 117108257235091)) (node (lf 1107989974220161174) (lf 9371846803936382615596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 981901281160872082) (lf 9371900858127027437632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121139288) (lf 999887084514967560) (lf 8121139288) (lf 8121139288))) (node (node (lf 18143888236557) (lf 8043600154838469885976) (lf 8191246189211708604484) (lf 18143888236557)) (node (lf 9371810785588751548574) (lf 9150449850652492824628) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843405) (lf 8634112164368642523208) (lf 1843405) (lf 1843405)) (node (lf 3293467) (lf 5903651734897633214476) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 10201653272) (lf 7305766418486741418004) (lf 4630585349)) (node (lf 29140078338053) (lf 9150359765465805717532) (lf 29140078338053) (lf 29140078338053)) (node (lf 119311039013063) (lf 9371810780636921724982) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 128657893703776) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 7010483408616565243930) (lf 1433735)) (node (lf 7449600047) (lf 136349911810076) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 9150449853951027707962) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 76968229961736) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256524826167014998022) (lf 1117012562409111563) (lf 891820483057057828) (lf 10256524826167014998022)) (node (lf 16711590041) (lf 119858310889516) (lf 16711590041) (lf 16711590041)) (node (lf 14295802005) (lf 9371954901322555981888) (lf 14295802005) (lf 14295802005)) (node (lf 140203773386943) (lf 107756703318024) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805813389) (lf 8486367048604578218008) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 8412634130898297126964) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382577569822) (lf 125358016593996) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 7453205258689818394636) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852209157) (lf 864776894657298443) (lf 8781587009179482718228) (lf 40133852209157)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 8486421108292781178934) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712081637) (lf 136355548954736) (lf 16712081637) (lf 16712081637))) (node (node (lf 5436219409) (lf 1080969471201902603) (lf 7305793443383040573466) (lf 5436219409)) (node (lf 3557187603) (lf 9150638988642703196188) (lf 3557187603) (lf 3557187603)) (node (lf 101553901283135817486237712) (lf 131953878499386) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129789599792) (lf 882786895388639240) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 48929945346057) (lf 6715317487938654404632) (lf 972885277557686310) (lf 48929945346057)) (node (lf 104466155454618) (lf 8855446056262632734764) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709622493337) (lf 116561655005256) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178761) (lf 999907975236206600) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 8043699234030272217112) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 123157382692916) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 9150611993433217990732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227973) (lf 7969849200743446724620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217707533) (lf 1116978478823964700) (lf 891795194289356822) (lf 42334217707533)) (node (lf 129204361715875) (lf 9150449837458353291292) (lf 129204361715875) (lf 129204361715875)) (node (lf 43985633099788) (lf 125356540198966) (lf 43985633099788) (lf 43985633099788)) (node (lf 60480320782378) (lf 9371999951612480929882) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 14161191059) (lf 954875276826345483) (lf 972865486348140576) (lf 14161191059)) (node (lf 3557179412) (lf 8264961094718503436332) (lf 3557179412) (lf 3557179412)) (node (lf 132506252353681) (lf 8265042170506912530496) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 972859988789870600) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 8412490000317058220056) (lf 936856480001851440) (lf 50031738740763)) (node (lf 106115691405495) (lf 8412535051706494795828) (lf 106115691405495) (lf 106115691405495)) (node (lf 51683154018330) (lf 139651399532616) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 128653061865496) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 8634085131775761973300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 8855419056655101018196) (lf 1859683) (lf 1859683)) (node (lf 3211615) (lf 693635709696950292) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 720657306790133780) (lf 286725)) (node (lf 87046200935750735069642768) (lf 8486484142194890063896) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 8855464075059188760628) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 8855446078252865290324) (lf 7181459523) (lf 7181459523))) (node (node (lf 81000834017446539126980612) (lf 819754097288069172) (lf 936831191234166806) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 8043681221830785957916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082829) (lf 139650191573046) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857656139978) (lf 8855464099248444571744) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161240211) (lf 14227767307) (lf 972865486348222496) (lf 14161240211)) (node (lf 1499191) (lf 9150422824656682041388) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906933904) (lf 7822338327135587500096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147447) (lf 972862187813158920) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008792731) (lf 7822230218754297856024) (lf 972891874627551280) (lf 102815008792731)) (node (lf 140200686117047) (lf 9371765743541136310324) (lf 140200686117047) (lf 140200686117047)) (node (lf 14698504347) (lf 9371927884122838220872) (lf 14698504347) (lf 14698504347)) (node (lf 3293461) (lf 7969660049559096819724) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 774702701744422923) (lf 936830091722539028) (lf 1597575)) (node (lf 8265006124671624741008) (lf 9150638986443679940632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933703852103) (lf 8043618185729653817398) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778552356) (lf 9372026969911710318676) (lf 6778552356) (lf 6778552356))) (node (node (lf 647215) (lf 900819985864507403) (lf 7674737329858134196246) (lf 647215)) (node (lf 1417356) (lf 8486457122796149047324) (lf 1417356) (lf 1417356)) (node (lf 7449731147) (lf 9150620988537844842550) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 9150639029324633423974) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 16107233392) (lf 93461307244580) (lf 99516339626117)) (node (lf 1581239) (lf 8855355984270085161004) (lf 1581239) (lf 1581239)) (node (lf 48933972254741) (lf 128655746220096) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040025) (lf 108856349065224) (lf 2040025) (lf 2040025))) (node (node (lf 17594132414476) (lf 9150404799263056248856) (lf 8781623064364780814404) (lf 17594132414476)) (node (lf 35738356162593) (lf 8043681235024925491252) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008926177527169180) (lf 9372062992111659581512) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3178789) (lf 7010456379322219577356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 1080947482513244184) (lf 7674728321559367811092) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 8264952078723155656732) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14564335817) (lf 8265042165009354391606) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720846534) (lf 128658162139236) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7600842271574581133446) (lf 1116994970222804999) (lf 84665616859162) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 8412724189696705167388) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 8412616119798322495546) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 891789696731021320) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6715326495144419672198) (lf 1117015860944044039) (lf 972891874627551268) (lf 6715326495144419672198)) (node (lf 1116998272919437464) (lf 131952938975276) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332287332377) (lf 9371981922920320254016) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148553160883421374) (lf 891817184522125320) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846487) (lf 7527172385566955733016) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 9371864822732938641460) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 139651667968076) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 972854491231846412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143287027277830) (lf 10470088732) (lf 7231817313704694988822) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 7084387479601361141788) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 116560447045686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876169) (lf 8855446081551400173658) (lf 1876169) (lf 1876169))) (node (node (lf 1204243) (lf 954873077803057163) (lf 765699900402073632) (lf 1204243)) (node (lf 12148170915) (lf 7379508371979579588652) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 9150593969139103825978) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 999880487445102600) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 8412417942723020161048) (lf 999907975236206630) (lf 10268893333)) (node (lf 35738356244535) (lf 9150620983040286703660) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622395033) (lf 8634031099575349706824) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326217) (lf 999913472794427400) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 136351522422836) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321433) (lf 9150666036628746534988) (lf 15101321433) (lf 15101321433)) (node (lf 3293511) (lf 7969930265536739541004) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 7305631310497920057364) (lf 548875)) (node (lf 106113677910169) (lf 8412724187497681911832) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217785703672605851654) (lf 8855473082258443518004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 8634103163766457532500) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 900818886352863239) (lf 882787994900496406) (lf 112711552835717)) (node (lf 26941055131685) (lf 8633977032190565351452) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432133) (lf 8634058111277509328950) (lf 14027432133) (lf 14027432133)) (node (lf 1071985919098699946) (lf 8855491120846208843872) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 29139004497941) (lf 1053958870366240852) (lf 7674728328156437577760) (lf 29139004497941)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933443) (lf 9150503900445091135552) (lf 5704933443) (lf 5704933443)) (node (lf 17114800375) (lf 87964151709704) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868947) (lf 8412526029114077249560) (lf 7674737351848366751806) (lf 120409073868947)) (node (lf 140200551866551) (lf 7379562419573154644020) (lf 140200551866551) (lf 140200551866551)) (node (lf 120410684874907) (lf 8855446071655795523656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 675616912335618060) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 837753102903230488) (lf 7231889370199221420052) (lf 1335443)) (node (lf 2885984291) (lf 6641602571436743295004) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 56631493189671) (lf 126458467762266) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 12214255627) (lf 7969930271034297679894) (lf 1302673)) (node (lf 4228259887) (lf 9371900838335818137628) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 9371999931821271629878) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 9372026982006338224234) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822122132367603810436) (lf 17046683655) (lf 972870983906312228) (lf 7822122132367603810436)) (node (lf 2039991) (lf 8265096202707324796972) (lf 2039991) (lf 2039991)) (node (lf 48384216432660) (lf 8265123235300205346880) (lf 48384216432660) (lf 48384216432660)) (node (lf 69826908110942) (lf 111055640772616) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 88521223397517) (lf 9150422813661565763608) (lf 8191327257303536304202) (lf 88521223397517)) (node (lf 4362469408) (lf 8633977045384704884788) (lf 4362469408) (lf 4362469408)) (node (lf 53332690034719) (lf 8412670172889455689804) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162407) (lf 7969687071156861091852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 1116976279800709144) (lf 7674737328758622568468) (lf 1105927)) (node (lf 30239724199971) (lf 9150395794262824747036) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829174317131) (lf 8855337975369133785142) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892581) (lf 128658296356966) (lf 1892581) (lf 1892581))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 891797393312628762) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 9371954881531346681884) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 9150503897146556252218) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762365821102) (lf 675621309442588680) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 819742003734659206) (lf 1144037459110920203) (lf 107756703318054) (lf 819742003734659206)) (node (lf 34088820293658) (lf 8412697176895033917484) (lf 34088820293658) (lf 34088820293658)) (node (lf 66526963769417) (lf 7822338331533634011208) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 891820483057057800) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 8265042148516679974936) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 8412670159695316156468) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 9371927886321861476428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277107) (lf 765688905688498188) (lf 3277107) (lf 3277107)))) (node (node (node (lf 352267) (lf 1026906486007955484) (lf 7010483406417541988374) (lf 352267)) (node (lf 90068884532267569981440010) (lf 7379562406379015110684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 8486457137089800208438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040009) (lf 8634103167064992415834) (lf 2040009) (lf 2040009))) (node (node (lf 5570207763) (lf 1008916274136809483) (lf 891800691847495712) (lf 5570207763)) (node (lf 12282388627) (lf 9150395803058917769260) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 9150639005135377612858) (lf 114912724066449) (lf 114912724066449)) (node (lf 679987) (lf 82465922400264) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 9150287705672744402968) (lf 891806189405732906) (lf 10805780629)) (node (lf 69823350956079) (lf 9372062976718496792620) (lf 69823350956079) (lf 69823350956079)) (node (lf 1117015867454455960) (lf 119860189937736) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3260685) (lf 5534689831825006821388) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 8486457120597125791768) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 8486484157588052852788) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179297) (lf 125358553464916) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 675621311187435540) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266635) (lf 765693303332306964) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 9150593950447406153752) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 9150639001836842729524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007331) (lf 8634112170965712289876) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 1080962874132037643) (lf 7305766419586253045782) (lf 7527046280383705464964)) (node (lf 26391299309604) (lf 8412634117704157593628) (lf 26391299309604) (lf 26391299309604)) (node (lf 936861435992506508) (lf 8412724203990356328502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929871) (lf 9372063005305799114848) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801187861) (lf 1117009265149542484) (lf 7674737335355692335136) (lf 46732801187861)) (node (lf 12282388631) (lf 8486403088396713525292) (lf 12282388631) (lf 12282388631)) (node (lf 14698586323) (lf 8486457142587358347328) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 909815090625380360) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618172539877081226) (lf 7379517368183718068248) (lf 8781623061066245931070) (lf 8043618172539877081226)) (node (lf 140200551833759) (lf 8265006135112823734324) (lf 140200551833759) (lf 140200551833759)) (node (lf 1794253) (lf 8634103157169387765832) (lf 1794253) (lf 1794253)) (node (lf 3195163) (lf 7305586270103599759372) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 918817896196046872) (lf 909808493555744788) (lf 872488965)) (node (lf 124256760709283) (lf 94568469331996) (lf 124256760709283) (lf 124256760709283)) (node (lf 396360752573218824) (lf 8412580088802280210486) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 531485236082262054) (lf 139652607492186) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1433739) (lf 1035927978913873974) (lf 720660605190799386) (lf 1433739)) (node (lf 7449468971) (lf 126454307012636) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 105565599039546) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735783) (lf 675616911396012040) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957885309060) (lf 1026940568519524363) (lf 891817184522125348) (lf 7822230220957885309060)) (node (lf 16711688373) (lf 8855392013067104190508) (lf 16711688373) (lf 16711688373)) (node (lf 14564368581) (lf 8412724209487914467392) (lf 14564368581) (lf 14564368581)) (node (lf 140204310388959) (lf 882798990016725000) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10537361549) (lf 8043645190834743672856) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 7822338320538517733428) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 9371900864724097204300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 720652909414711308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 819740903148535836) (lf 7674755343157132083220) (lf 581639)) (node (lf 10847144907794593103878) (lf 7379517370382741323804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 112162400469046) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711999689) (lf 131957099724906) (lf 16711999689) (lf 16711999689))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 891797393312710682) (lf 5435957257)) (node (lf 3691421747) (lf 9371972895929856196636) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 119859250413626) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 81366410756104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945346069) (lf 1117024658043895920) (lf 1071961172301299750) (lf 48929945346069)) (node (lf 105015911211163) (lf 9371927868729675431980) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601361141784) (lf 8633995070778330677320) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3318163) (lf 909835981346619400) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 8855337958876459368472) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 9150539922645040398388) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018385) (lf 8486529206778466173004) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 882782497342357516) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1400971) (lf 1080949679992307723) (lf 7969714098252183502870) (lf 1400971)) (node (lf 129204227498147) (lf 8486367050803601473564) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 9150621008329054142554) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 1117002666804314119) (lf 882793492458553376) (lf 10134659219)) (node (lf 1482805) (lf 7822239236948668891180) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 7822320312737077985344) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 891795194289242120) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 7822194189957278826520) (lf 972881979022753840) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 100067638165556) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 50033349713947) (lf 128656283091016) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 666609713215078412) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 119856968712216) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 9371927873127721943092) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101206689) (lf 136353669906516) (lf 15101206689) (lf 15101206689)) (node (lf 3244369) (lf 7674521155976508391444) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 1105931) (lf 972858889278357524) (lf 1335429)) (node (lf 7084274890716363292816) (lf 9150611964845915668504) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1646665) (lf 9372062981116543303732) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 8855491114249139077204) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 837769595577647158) (lf 7674728322658879438870) (lf 647185)) (node (lf 11611226252) (lf 9371864809538799108124) (lf 11611226252) (lf 11611226252)) (node (lf 6376005711) (lf 8486529194683838267446) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 9371999957110039068772) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339626131) (lf 15033171979) (lf 7969930276531855818784) (lf 99516339626131)) (node (lf 12953510069) (lf 7822338316140471222316) (lf 12953510069) (lf 12953510069)) (node (lf 1744981) (lf 119859653066816) (lf 1744981) (lf 1744981)) (node (lf 991350) (lf 1071944679626637320) (lf 991350) (lf 991350))) (node (node (lf 15944730714125) (lf 8264961083723387158552) (lf 7969903274725300846660) (lf 15944730714125)) (node (lf 9371810785588751483038) (lf 9371810779537410097204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843357) (lf 9150620998433449492552) (lf 1843357) (lf 1843357)) (node (lf 3178785) (lf 693631310845132812) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 981868290979348504) (lf 7674701299961603538964) (lf 1409392645)) (node (lf 55528894341157) (lf 7379508363183486566428) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 7527172402059630149686) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 131956428636256) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695879) (lf 1116992772475125814) (lf 7305631313796454940698) (lf 1695879)) (node (lf 12819226795) (lf 139648446742556) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 7822320309438543102010) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 76968364179464) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10256632915856673923078) (lf 1117012563684425818) (lf 972885277557686308) (lf 10256632915856673923078)) (node (lf 1581209) (lf 123156845821996) (lf 1581209) (lf 1581209)) (node (lf 972894631594852500) (lf 8855464081656258527296) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204243271902) (lf 108856349163528) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537312397) (lf 8633941001194523066392) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 8486421107193269551156) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 126457528238156) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 7674566187574735667212) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 900805696441352220) (lf 8191327227616722354196) (lf 40133852274697)) (node (lf 32438747504683) (lf 8412535038512355262492) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 8633995060882726027318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175112393) (lf 139654620758136) (lf 16175112393) (lf 16175112393))) (node (node (lf 10805715085) (lf 1116998269764829248) (lf 7969876230037792391194) (lf 10805715085)) (node (lf 3959873587) (lf 9371999917527620468764) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298487312) (lf 136351925076026) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7583957040) (lf 891794094777597960) (lf 7583957040) (lf 7583957040))) (node (node (lf 18143619751945) (lf 7379400274593406222360) (lf 1071964470836232230) (lf 18143619751945)) (node (lf 104466155389082) (lf 9150593961442522431532) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762026697) (lf 8043735289215570313288) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211529) (lf 1071965570347876360) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 8265060162915189489688) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181701) (lf 125356405981236) (lf 42336097181701) (lf 42336097181701)) (node (lf 53332622901328) (lf 9150621000632472748108) (lf 53332622901328) (lf 53332622901328)) (node (lf 3162439) (lf 7305793435686459179020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42333143932933) (lf 810742494416699403) (lf 936831191234150422) (lf 42333143932933)) (node (lf 129205167055019) (lf 9371810766343270563868) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336164282380) (lf 126456051843126) (lf 42336164282380) (lf 42336164282380)) (node (lf 58830449360938) (lf 9150666044325327929434) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10403111059) (lf 981896874993221643) (lf 7305676353091263610912) (lf 10403111059)) (node (lf 29140413874196) (lf 8412535047308448284716) (lf 29140413874196) (lf 29140413874196)) (node (lf 8855446076609906966728) (lf 8412616123096857378880) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 135255098540210) (lf 720660604922314760) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 50031738707987) (lf 8486276976612030644248) (lf 972885277557686320) (lf 50031738707987)) (node (lf 106115691405487) (lf 8486322028001467220020) (lf 106115691405487) (lf 106115691405487)) (node (lf 50033282596890) (lf 8265123239698251857992) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178773) (lf 7231790286609372577804) (lf 3178773) (lf 3178773))) (node (node (lf 35736342700049) (lf 136349643374616) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412634141899923931268) (lf 9150593965840568942644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 9150566961834990714964) (lf 6913040483) (lf 6913040483)) (node (lf 3244383) (lf 7231817312605183361044) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 6272613642368306118676) (lf 548869)) (node (lf 87046201075363972919787536) (lf 8634058094784834912280) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56629748359235) (lf 9150611980239078457396) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181459491) (lf 9150593983432754987092) (lf 7181459491) (lf 7181459491))) (node (node (lf 95117487743109) (lf 819754097556504628) (lf 972859988790001686) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 8265042150715703230492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980293) (lf 8265123229802647207990) (lf 13758980293) (lf 13758980293)) (node (lf 130857656139946) (lf 9150612004428334268512) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1220629) (lf 981901273039798283) (lf 7305766425083811184672) (lf 1220629)) (node (lf 34638307680295) (lf 7527136367765052981292) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609772716176) (lf 112163071557696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523800679) (lf 87963346403336) (lf 8523800679) (lf 8523800679))) (node (node (lf 102814874558611) (lf 98966247473176) (lf 999917870841004080) (lf 102814874558611)) (node (lf 140200686117039) (lf 7379535397975390371892) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245066955) (lf 8412724213885960978504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 810731505138958360) (lf 972858889278373908) (lf 1204363)) (node (lf 8265006124671490523280) (lf 9150666008041444212760) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 44535120453641) (lf 8412553067204515938358) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369781444) (lf 9372062998708729348180) (lf 15369781444) (lf 15369781444))) (node (node (lf 81605370723245044590002182) (lf 954863185621057590) (lf 7969885235038023893014) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8634031075386093895708) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9371981917422762115126) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 9150666050922397696102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 16643981319) (lf 108856349081636) (lf 117110136348821)) (node (lf 12953510041) (lf 9150503889449974857772) (lf 12953510041) (lf 12953510041)) (node (lf 48384216547396) (lf 131954281152576) (lf 48384216547396) (lf 48384216547396)) (node (lf 2089087) (lf 118753161674760) (lf 2089087) (lf 2089087))) (node (node (lf 15944663597068) (lf 9371765728147973521432) (lf 7969930297422576746566) (lf 15944663597068)) (node (lf 35738289045536) (lf 8265042163909842763828) (lf 35738289045536) (lf 35738289045536)) (node (lf 1826911) (lf 116561923440716) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7305604284502109274124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 1116976278524854279) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 8412526031313100505116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972891882211819716) (lf 8412616117599299239990) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16175128805) (lf 131956697071716) (lf 16175128805) (lf 16175128805))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 891797393312612378) (lf 1187857)) (node (lf 35737416605713) (lf 8486511165991677591580) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434573) (lf 8486403096093294919738) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 909804095508938760) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 711652314142883974) (lf 1117015861950873696) (lf 999913472794427428) (lf 711652314142883974)) (node (lf 1531963) (lf 136350985551916) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 9150639008433912496192) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 936853181466918920) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 7822320290746845429784) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 116560312827956) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621479630) (lf 8412697194487219961932) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244337) (lf 765688905285812236) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 10469212171) (lf 7305604289999667413014) (lf 1138699)) (node (lf 58827831861283) (lf 7379535384781250838556) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634004080183119200394) (lf 8043735279319965663286) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712081609) (lf 9150593986731289870426) (lf 16712081609) (lf 16712081609))) (node (node (lf 1543675923) (lf 13422878792) (lf 87964151742496) (lf 1543675923)) (node (lf 12148170899) (lf 8043591158634331406380) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 9371972912422530613306) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 1071938082556772360) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 8486204919017992585240) (lf 972891874627551270) (lf 10805780631)) (node (lf 35738356244527) (lf 9150638997438796218412) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117015867454554312) (lf 8855392028460266979400) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 1071971067906097160) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 8043735262827291246616) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 139650057355316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321425) (lf 9372062994310682837068) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 5903633724897170210836) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 7674566191972782178324) (lf 286739)) (node (lf 123708011454623) (lf 8486511163792654336024) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736542807803314182) (lf 9150620987438333214772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789603) (lf 8855464092651374805076) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 900818890580885556) (lf 891795194289455126) (lf 112711552966797)) (node (lf 26941055131661) (lf 8855337961075482624028) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 8855419040162426601526) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 9150639026026098540640) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 1117009263874179079) (lf 7969876233336327274528) (lf 46731190542357)) (node (lf 531458844581576742) (lf 7822320301741961707564) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 5704933395) (lf 116561118134336) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 855771894291628040) (lf 16712130743) (lf 16712130743))) (node (node (lf 6862900449933387776138) (lf 9150395792063801491480) (lf 7969885257028256448574) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 7822284277342989189172) (lf 140200551866543) (lf 140200551866543)) (node (lf 999919527894007962) (lf 9150593976835685220424) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 864774700399067160) (lf 855765297221992468) (lf 1597587)) (node (lf 2886000675) (lf 7379472334386467536924) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 7822284278442500816950) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 128657491050586) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 981884783653765174) (lf 8191291199919214952470) (lf 1433745)) (node (lf 7449485359) (lf 119857237147676) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 9150666024534118629430) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735787) (lf 9372063010803357253738) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309074) (lf 17046757502) (lf 104457765781540) (lf 7822230220957885309074)) (node (lf 16711606425) (lf 8412670155297269645356) (lf 16711606425) (lf 16711606425)) (node (lf 14295916741) (lf 8412697187890150195264) (lf 14295916741) (lf 14295916741)) (node (lf 69826908110910) (lf 114354578309128) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 10805813403) (lf 9371783742546483036184) (lf 8781650089261079969866) (lf 10805813403)) (node (lf 12953575585) (lf 8855337974269622157364) (lf 12953575585) (lf 12953575585)) (node (lf 69825498701903) (lf 8634031101774372962380) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 720652908609404940) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 7969885233938512265236) (lf 73735)) (node (lf 56628540137507) (lf 9371756723147742019612) (lf 56628540137507) (lf 56628540137507)) (node (lf 50032947060803) (lf 9150485880549023481910) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081639) (lf 131956831289446) (lf 16712081639) (lf 16712081639))) (node (node (lf 5435957261) (lf 954868679756480523) (lf 936833390257422362) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 8486529180390187106332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 8265096210403906191418) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762097385646) (lf 693635708220506120) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 1080989262411497483) (lf 108856349163558) (lf 1253401)) (node (lf 34088820228122) (lf 8486484153190006341676) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332287234073) (lf 112163608428616) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 936856480001851400) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 8412616101106624823320) (lf 6375596059) (lf 6375596059)) (node (lf 42336097181763) (lf 8486457135990288580660) (lf 42336097181763) (lf 42336097181763)) (node (lf 1144037465621381278) (lf 8634085144969901506636) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162431) (lf 7010528436916257636364) (lf 3162431) (lf 3162431)))) (node (node (node (lf 614411) (lf 1026906483658555403) (lf 7231844335302459260950) (lf 614411)) (node (lf 102816082665643) (lf 105563585773596) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 8634031089679745056822) (lf 1679437) (lf 1679437)) (node (lf 1117024664420122824) (lf 8855464095949909688410) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1812127763) (lf 1026930672914726919) (lf 936836688792289312) (lf 1812127763)) (node (lf 12550824099) (lf 9371756731943835041836) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 9150666026733141884986) (lf 132506252353741) (lf 132506252353741)) (node (lf 64877763379250) (lf 82466593488904) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14563877013) (lf 9371648634557661675544) (lf 972870983906361386) (lf 14563877013)) (node (lf 69823350956063) (lf 7379517383576880857140) (lf 69823350956063) (lf 69823350956063)) (node (lf 9150593986187708924056) (lf 123158724870216) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3293453) (lf 5682263784414951669772) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749213) (lf 8855392002071987912728) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182403) (lf 8634058110177997701172) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 126458065109076) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293515) (lf 7010438369321756573716) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 105562176487435) (lf 81367081975828) (lf 1106053)) (node (lf 123708011454621) (lf 9371954879332323426328) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 9371999930721760002100) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15772442819) (lf 8855473099850629562452) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980976582794) (lf 1116991672695062580) (lf 7969849206241004863510) (lf 7527046286980976582794)) (node (lf 26391299309580) (lf 8486421093999130017820) (lf 26391299309580) (lf 26391299309580)) (node (lf 1695823) (lf 8486511180285328752694) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 9150621013826612281444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801122309) (lf 1144030862041055243) (lf 7969885240535582031904) (lf 46732801122309)) (node (lf 12819292311) (lf 8633977040986658373676) (lf 12819292311) (lf 12819292311)) (node (lf 14295916739) (lf 8634031095177303195712) (lf 14295916739) (lf 14295916739)) (node (lf 1144050661371723958) (lf 936836688792256520) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1286173) (lf 7822239225953552613400) (lf 7674737355146901635140) (lf 1286173)) (node (lf 7084410014100092207262) (lf 8486367063997741006900) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1794205) (lf 8855464086054305038408) (lf 1794205) (lf 1794205)) (node (lf 3244315) (lf 7674521151578461880332) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 954846689523597323) (lf 936830091722620948) (lf 1409359877)) (node (lf 29140078338083) (lf 8412490002516081475612) (lf 29140078338083) (lf 29140078338083)) (node (lf 119310502125765) (lf 8486367065097252634678) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911075) (lf 125359358771296) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695883) (lf 1035927979182309430) (lf 6272613645666841002010) (lf 1695883)) (node (lf 4228243495) (lf 128653330300956) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8412580091001303466042) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 693631310173929480) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650343447) (lf 1053962168901124186) (lf 972881979022753828) (lf 30238650343447)) (node (lf 1482905) (lf 9150539918246993887276) (lf 1482905) (lf 1482905)) (node (lf 14564368533) (lf 8634085138372831739968) (lf 14564368533) (lf 14564368533)) (node (lf 140204310388927) (lf 891806189405683720) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223348365) (lf 8265006119719660945432) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 112162266251316) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 119860458373196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 7231844329804901122060) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 837755296490422283) (lf 7969930269934786052116) (lf 1237127)) (node (lf 10847144912193109417990) (lf 7527091322972686172188) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 8265060179407863906358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040039) (lf 136355146301546) (lf 2040039) (lf 2040039))) (node (node (lf 3288604689) (lf 1026926274868150283) (lf 7674701303260138422298) (lf 3288604689)) (node (lf 3959857203) (lf 8634112140179386712092) (lf 3959857203) (lf 3959857203)) (node (lf 62127843385361) (lf 123157785346106) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584202832) (lf 81367081844744) (lf 7584202832) (lf 7584202832))) (node (node (lf 18143619768329) (lf 1144050653250650119) (lf 891820483057057830) (lf 18143619768329)) (node (lf 102816351084699) (lf 8486511174787770613804) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622493385) (lf 8855355999663247949896) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326211) (lf 936857579513495560) (lf 3326211) (lf 3326211))) (node (node (lf 10805829787) (lf 9150485864056349065240) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 9371900851529957670964) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 8634103159368411021388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 891789696731316236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1663115) (lf 1116978477548142599) (lf 765694402843934742) (lf 1663115)) (node (lf 129205167038635) (lf 8633941003393546321948) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 119858981978166) (lf 44535388872717) (lf 44535388872717)) (node (lf 60480320979018) (lf 8855491117547673960538) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 891800691847512096) (lf 10403094675)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 109964048269376) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859795) (lf 909809593067159560) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442067) (lf 94568200896536) (lf 1071961172301299760) (lf 50029725442067)) (node (lf 96114251527134608588390430) (lf 8043600170231632674868) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 51683154083914) (lf 131954818023496) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732817) (lf 123155503644696) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182341) (lf 8412724202890844700724) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709622460577) (lf 139652204838996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342673) (lf 7969669061156398088212) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 123154362793995) (lf 81367081992212) (lf 1597573)) (node (lf 8264866511433774596240) (lf 9371972893730832941080) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120453701) (lf 7379535399074901999670) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778798148) (lf 9150639019429028773972) (lf 6778798148) (lf 6778798148))) (node (node (lf 253963) (lf 864791193073483830) (lf 7969876227838769135638) (lf 253963)) (node (lf 1417386) (lf 116558702215196) (lf 1417386) (lf 1417386)) (node (lf 7449747535) (lf 8855464076158700388406) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324303) (lf 9150666049822886068324) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283283) (lf 15301640203) (lf 8191291205416773091360) (lf 117110136283283)) (node (lf 1499317) (lf 112161729380396) (lf 1499317) (lf 1499317)) (node (lf 48933972369477) (lf 123158187999296) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121139288) (lf 93461307228168) (lf 8121139288) (lf 8121139288))) (node (node (lf 18143888187405) (lf 8412535036313332006936) (lf 7969930296323065118788) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 7527172400960118521908) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1745101) (lf 9150639012831959007304) (lf 1745101) (lf 1745101)) (node (lf 3211553) (lf 693631310979350540) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 1008889888475185176) (lf 7969849205141493235732) (lf 2483134469)) (node (lf 55528357404677) (lf 7527082315773431414812) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564270279) (lf 7822320307239519846454) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 136354475212896) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433759) (lf 864793387331960843) (lf 7674566195271317061658) (lf 1433759)) (node (lf 16040452267) (lf 8412697168098940895260) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 109963645616186) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 765688905285599240) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256632915856606773254) (lf 1026943867054456843) (lf 936857579513495588) (lf 10256632915856606773254)) (node (lf 2040001) (lf 125355869110316) (lf 2040001) (lf 2040001)) (node (lf 1777753) (lf 9150611986836148224064) (lf 1777753) (lf 1777753)) (node (lf 140204243271870) (lf 114354578391048) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 720662262378037388) (lf 8855301930079440338968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 8633995059783214399540) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 128656551526476) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260715) (lf 7969714092754625363980) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9739988966106397196292) (lf 918820090991050763) (lf 5903651740395191353366) (lf 9739988966106397196292)) (node (lf 32438613270563) (lf 8633895967397272535068) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206375243971) (lf 8855355989767643299894) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974501) (lf 8412724223781565628506) (lf 1974501) (lf 1974501))) (node (node (lf 14026940557) (lf 1116998270033264704) (lf 7453376403172240179226) (lf 14026940557)) (node (lf 92484965266054652776169490) (lf 9150666010240467468316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 101553901350691461298454544) (lf 139650460008506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194321) (lf 909808493555515400) (lf 16175194321) (lf 16175194321))) (node (node (lf 48930482233365) (lf 7822122132363240767512) (lf 909835981346619430) (lf 48930482233365)) (node (lf 102816283967642) (lf 8486529189186280128556) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311307448473) (lf 8265096218100487585864) (lf 119311307448473) (lf 119311307448473)) (node (lf 3227913) (lf 936859778536783880) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 8412634115505134338072) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 126455917625396) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332622901280) (lf 8855491109851092566092) (lf 53332622901280) (lf 53332622901280)) (node (lf 3211591) (lf 7969876222341210996748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 864785690750451723) (lf 972859988789985302) (lf 42334217805837)) (node (lf 129205167022243) (lf 7527172387765978988572) (lf 129205167022243) (lf 129205167022243)) (node (lf 43985633050636) (lf 128655075131446) (lf 43985633050636) (lf 43985633050636)) (node (lf 131407411962059) (lf 9372063002007264231514) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013723795) (lf 1080976069815566412) (lf 882793492458635296) (lf 12013723795)) (node (lf 3557064724) (lf 8633895976193365557292) (lf 3557064724) (lf 3557064724)) (node (lf 8265082710607389065360) (lf 8486403099391829803072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 882790193923571720) (lf 2023543) (lf 2023543))) (node (node (lf 85231410240267290920763402) (lf 8855211858086892765208) (lf 936857579513495600) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 8633895980591412068404) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070923) (lf 8412697192288196706376) (lf 14967070923) (lf 14967070923)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293657) (lf 139648178307096) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 9371954894725486215220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 9371927890719907987540) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 7674539170375017906196) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p33536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c3f447d78fae202a3ffc7d710051fde3eb87f68f9b200440447ab90021eaa16fc80705bd1e9e40387fe8f47201c3d1474b90221d2a3abc8110f4d0b7e3e682de802b1d5c00a47538ea600523a8c75100291d363a680148e971d2c00a47478e8e0052942c0d1009e4a12967c04f0386034c0ae803703324a1290fc053243d48de0778051246d4b1e0e192c68fb301d43ec450780ea141a8eac0e123a9119603b8464813301c404c409580e20252233c07708cd11ae03b846a851301d4144428180ea0a02141c07505050a1603a8284850f01d4143441580b210520a2c0570289053602b814c812701c4049409180e2024204bc071012d051e02b8146a38b01cc8e2419180e606420c7c073031d064e0398192882f016420b441980b210628f0c3c323c14b36160926ca5971c2c377416582ca4b0a964c05703b2059c0a25285a50a017a963c06b01d206640bf52c58c2e00ca961c0f50293015c0a452c18b5e1cb2930c0d324c14afe0ec814b80ae052a3ccc06b0f314af636f92bb8bee141295cc1dd0bda087a20dc05908351e660c1879904d94ade20e92b58e4a15b2943d1e90b9d49fe35787428f3349fc3cc47d590021f523dad2870f694ace37987408fe31f5c3f84793901e1e4a958c069019a0a4c01f8080a4f7005493d87b4a55f039c0a88138a55b076406247bb8f7609b28e4c07523914aae38486ee8eef0afc36845758aea1bba12ac05304a9029e3bb80a694cb12c406247598eb20212528ca5106d629923c1c8070f054aa60369246a54f1f743ad529d809e4a72922d245014d487e158921e8fbf1f7c3f5c8110fd511a603b84688ee3013c0538771101e1d6c031800524451f8639585ba8eeb029c3b88775101e20343ad87e1254e102a236c07708d94a8e0e6806b25454a9e0038062a54b0c2491652a381de4a861849246a53f00d4042529d85a247b490f52998932013c1dc9298a537013c94cc42708191dee3bd80a6a52f029c3b8880f0eb6018a94ac04f02ae04ea8e9c5d923a54a4e3b880a6a447488c12a476f8ede1ed2947c04f251d4a463af87c680cb013c032528f8072017a946c15701a20aac916524f874a0b42916c04f249e20043da8253001e0014916524f809e1d8c3c7924ea48b491412b47d3900e1f4a945c78b0f2d48c600a80a724621d2a3e0c8010f814a2602b81e7028d1f6e40687da8fcf1f5c3f3528790021e6a3acc759014d1dce3b980a6a467029c919817ea3a7029c26f91d30ee14a16934820284d301b4134528386d20ea2940c78b0f4149fe40387bea4fb1f043b7c8010edd1d563aa87f6a4f720043a952798a1649de2a585288ef31de4053527585ae0bea939c2dd06e20d32938c2d7069949be28586eea4db12cc0625217815a02cc90b526b85ae0be23ddc0a724621eea3dcc80f0f711ec640687b0a4d31e843afc80d0ebd49860299260a4cf055c101524780a2029c923813ea4cb0c941d0526381c217dc1125261806e017a3b4c8110ed1486e90d82cea4a701b4029822f24a609ac3d7925f90221eea922d2450f61490602992528f5b070c0cd80a701061d663b8880f0ecd1d5605387590ef51d263d687b50e921d543ad87e5248149763ba80a6a4834904031525b901a1f8292cc1e524af015c18b814aa4ab1ed440087e4a4a708bc12a525187721042927c05f000604e2926c081059a492e3b488110f89492603b84ad0189490e92180a68f1720343c552478f1649164068774a4871ddc3c681388f971d543e55241800e103291fc69d15d11e1e4078786a47b014401c80d102ae48ee02f9219814e48643ad5239900e1e62914d2290f5948de0e58138a46b203c3d6479590221e523eec80f0fb948ce3ca923190221dca917c79d04091d3e05387750e9e1e2c09d522d8272017c915c7872453203c3ad477f90221dfa910c0752441477e03b91dea44f1d543da52258bfe19da911c7b5014e1d543bc5221857a0a1290fc22f04a54876166921b814e1f0c90cc80f0ee1485e0238090a42b02b405783a0a4271c1c397419580e606521cdc7010e390e661cd80bf0731484635a873ea41f134c2ee520d83ea177a905c7030e3548260bc81a2a40f1c0439852058e121cc2901c1ff075548060fd83aaa3ff1c3439f51fd86b60d741778282a3f71bf4016802f0c351f6611982bf0505141e15e828083fb0b2c0fe83ac87cf142c28983e7002a1f64407874689fb13f40588506a3f31c241b5830ea3ef006c01783faa3eb3f7c149917ca3e70e041ad51d1878647428f8c077096a0f0c23651ef859e47b63d6880f0f8547ae05680b10b911f3e40787cea3d302c4060821e88270164209478d900e1e328f3c059096a10548f2c6390c7e1bf28f1c0b7017a00ca8f0c059096a104a8efc4b708d9477639281710add476e25f80c4a3b303ec28d51d783ba1722113c5ab0bc1088611380ad044147562f784b10a09474e40787f2a3a301dc25a8464a39b07742f4821e8b9701dc1de91cc8b8f172c06085c6a39f07742f784b10b99473624084ad08c91c7e38285510e3d472e2288576a3930afc14251c788a219ea27bc4510af9139e27384f7018947160828190a3871c1438f45198a2e146401951c18e3e1b9c17c51bf85921b728dec2dd06ca0d2a8ddccf70a9a347a8dccc410a9a31e28dbc2c9052946d626784d31ba1) (ReplayFast.packedGroup 6 0x21ec0bc893d0b262454a0b82dd1297045417d4899867a0cc442688990262085c7d0894aa18b17fc13190c388a219f27d0c5a10b2e245449e89538a1615140888528826301c4013801900e604c24a8c3311132504c4a88882826304c40df495180ee01c403a80731f3a08f44a8931712a6098c7d0829321a13e76038807500e63e74861828f2189505e19888988c6f18dc37e541589821b5a1a8c26306a142de038807500e63e8485b819f1ff1504e03a8071054124de0bc8936a82301dc03a932ea81f17fc310540d8a1616ac8e5540b8e0a0c42a04c5ab0af1250e16e82fa921b24342a18942a80f0d941d55405804e02cc0a654038a86470a7d5c19f03323eaaa00c54327ff142c29453fd8d5e1b829fdc19d1f7d4fe634e9212a7ef098c1a54231846208cc37e53f580da0aa43bc47df89420ee420887df08b94fce029822b0e8d4fc625283b90c5e10429f7c06f094620029f6c2b703aa49729f5c0cd01ae3ae29f4c5d70bb63d929f3c22b04854f960f08355031d4f8e25e8418a7c30ebc8b953df8a1615e29eec5ff0c454f6e16483a8a6934d2420553d99f0a056c7b653d782a6058484953d581c203747c1502985560abc81453d3851a09a29e8c431085a427a925c03f24954f3e28591caa79b4b5c3b553cb80ea0af406253c981ce03bc7b753c78e961d723a7c0510e9d4a2e0e5817f251604ea9e2c28f278708bc13453c1845a0a4413453bf8e2a1bf29dec2a9045a0a34135524b88e60a4c042924b059d4eee0ef80fd02994e9e25a93a6a77307841aa82bd072d4ede1aa8506a76b19e49d9c36304b60d629d8c37b05d20d629d7c5fd0ddd4eb62fe8620826b03dc0c7412f826a006c09753ab8d261cba9d4c2bd073d4e9e1e184148807150429643f987f2007c20153a581be02529d1c04909120ef41fd53a18df2189a9cfc2e306bd4e761b4834ea73701a40369376a7330b8c18153978a861c6a9cac2d506d60c429c9c3f30c4d4e4613b835ea71f1a4c33d538d8c161a129c5c2d305f54e262d5857aa70f1c0438d53858a524e0e372871aa70307fc2f1537f8dc6187a9bec60f0c1a00ca9bdc6bb01894de60938302a6ef0b2414b5375822a069a9b9c2770d0d4dc613b8358a6df0b5c1a8536d80de01a49b3536b80de01b49af53698dfe1c6a9b3c4d108f54d96035806926c707ec0d25361896213ec062535f8bfe19f29aec50b0af94d6e02987e524b6489c92e800b04a94d6603880dd01894d5e1dd843708254d560248092a6a70d241bc53518b3611a29a7c40d254e018a532c1dd01c229921b9c2ad074a0dca9a6c6110d094d2e15683a50ef21f541b95349a54e01828bcd349230210bc8bc5349884610a48be51c58b22166c0c8801b012516262c491c48acb15942fc5347865605329a2c1d1061204e2962c6192589190e2b885c88c83190432186fc878f1c4c39e43c5878e0f1437e47bb80da0acc1a487baa45348a412a5343892206ec0495309808e4c229a0c3c107f54cfe35c873ca67b142c2bb533b82d64a2299cc22b251e4cde9148252a66b015c0f280c4a6671b0439e53318da61a9a997c6af0d114bbe158822f00da014c92e87790f621f0497752ad80ae4ab2996c5fd0c454cae06184fea65307a41cb5327869207340bf5325873e4c8e174835ea6430dfc06251db83d2476a98fc6cf0d9a1844345531d8d620312966c1e500ae4b323cfc20501061da43cf52fd897e4bf298dc4bb0835476e16091daa63312ec20c53178c161a2a98ac7810ed549a69348204a5fb1cec97e5313895e4c1a96ad2d50eb54c462cd83faa61f059c0a5530d895e104a985c2d706954c2606f81bd0922024a983c3bb08254c1601883fca6070b741a653018e4a15aa940d28102754bfe09d87870ef948be400922ea5fb0b0436752fb8e76174497cc5910b9d4bde0f485c8a5d34ba41cb47838f061d4297ac3bb083549f693e8080a5e70a2c04a52f1845e48d43dc92ef84a609b41828347072d4bb63af8062a5d712f41dd8414a5d30b0439e52e787460892972c1e501eb03d40a252e38fe61362970c73b0b9d4b7e3c6813aa5bb1cec160839ea5b70d8c1d5476d81de070c3b587670eda1e2c3c987a3027205fc101830525b30d1c1d18396a5af1d7c02f52d58f0e203a1e0c3c1077e1bf2969c59b04454b4616a82f8a55f090c3d487bc826316840985245819a00fc1499244a547038427f529f899e11e294ec50b25370f642935295887e1062949c7b30f1a04fa926c157246d4916034924c8eb301a43ac522380a6488a3d6c0532489144606587ac87cf14441f3528d85564a723a4c0550e9148f60e2923ca3cf0f0c8f3524f855a493a3f0c4ab0fc1494e15b92a2a4a3128c92851bba37634a2408c1c5255d203e0e29294901b0714946480b89364a6a404c069253d201e158925280c7013c031405f809e017a030c04f00c105fe035817e84a7014c129408580d20212135c06d04d506060358180830701ac0c1440f80aa103a206c05508190206034808088b301bc22c440b80aa102a208c05508210966029825884af014c12b413f80a204fa09dc051027504f6028813c8273014409c445780de115a22dc06f08b5020e03480829007134423c426d80da09b222ec06f08b91d36406874c8f5320343d44781901a1e02400c80f25251d1e40787468fd3)) (q (ReplayFast.packedGroup 6 0xae425480571fe202f405584ff08de141436980bb01720134010802300de0ee43f786710cea40b4141828b2436478c0e585a303223ff27d3c1190a3a159a4aac035279a020a475c41d1086134c2668955287623ac2b3842d00b23e9c29a919aa17b067c98a4fa7a876107442184d3099a25544758567017a02e491448ff91fe42f40ce8fb891ff067c0cc8fa691d710b4218841d017a02e402c88eb233223fc2e4544982da06e410f48ff8b2a009400b88ff288f197c1fe544582ae442aa21c05900ae41c40a9900ca8831654a16543f88c21a12a1dc843287650f62a68928a877255402c8f5b083a210c05e80b91eb250e69148566a853016479582b9056e3d7439d8f4492ab134c421842528521c844aa5437875e0892a1ac22b219550ce4218566a86305c41125429883e109c42180bd017250a47a99229083e109c2128f51083a159aa17c62f0d5150b605c80210b460642a15c50b0a4d50a60128017083a50a432f83fea853109405e80b90a6a48a44754ecf9d6e3b44759819b1d9d3ade75b8eb9033a3bf275bc19f03323adaa13c23d0c494c5604193150231210e3928842a69f004c002934ea84b0b54440542387be14b2a0fc42d2131506e02c941b084e10b4820541b80b2501676e841f1db548a62c985c8924b19a4492489f822214b2421c3432836210c91488eb067e0cb444f48eb80b23da421391aa913f02e4055822500ae195c334941f280a508477d8f19113e0c247a492dd11d62482a10c05900ae109c8538157222d507e41f84d310895076947875b04a22002a0dc3430cda4bb2a0cc059084a10c47954f6b9236150447348438686210a475c0591ed618bc7ac48438e4a0cfc05e80b90156016402b82250cda195c334850525da3d8c8569167234e451488e918502ae23ac15588131086102491e5417a0fe3c9c0ab90f0a80b015c798908702ae43ea976c83b1236153c47352938d2e1cb2914c66d11cd48469498258a3c702f4055859509fd45ae1b59204913f22c40ff889e91d723ac41881ff1195452e0ab815d1fe944be2d091298b460fea892c3810761434e02b838d05d20c6a41ec0bd015620f2868c7610fc6109c205800700c10dce0e38372827b48ac09e50cb8556488a3a4c74904a942e637b86fb046942de174835aa0c308ac817c2b904a91fd697687f4a057007c012802b0062146429e47db8fb61fb280ad1e30829401e25e84149ff702c4057873b0da13fe62448fd3877a11927e7c7130e7d3f1e15780cd24b91fbe22c86a70f9a1fba7e1c57303053706036806b1e720d5478143cb87961bf266dc6fd097219fc1e5846695732ae42c88e3095731c0c727870519021b9c3728fc706c60e3466d8dc10b4e1cec55c8611069615dc12d84490d192ae655c8cda9b831bfc39e868f0d7a39547e186e311212ae672a91cb1b822ae41a64fc78dca1bfc3818e4f0e821cfc2d386bd1f8d3f362ce81909f8f39548e58fc38b36370255cc1790b462ae24c6c98d1f8625940888aa29f87043408a89ea931b2634523810f17993ece0bc85789f5301fc0d44fa58d6a3e8e388873c9f430f7c7cfc5ff0c3d3e7637285289f371c4c1c287409f170f6c30f495183b64f2a49bc8bd0dd219da291c6e90a46188a48ac5fd0c3d243603f847e91870b9c08f8302917b16ac2bb48b78d2222be3018676913b023c150489986d60eaa449c049013122269148062910f169c2f048818e16180c37748738e224842434c2dd06e24fda431c4cf0dad21661dc92309083134c36b483d8dbe141241cc4d10bb920d62d3868f0e8520b61f0861e90570f8429348278b921d0a033c06728262202411c11105f5113e08388a888971c1438e425f85aa04c2054c2d505f5019e19f889900ce227419e8331105a222416a80a910b204c608682fa815320b409882170e3e230a033d405067a0cc403380a9110e20ac41c927481530cf41988131075e02a4038807504be112c22782931f1e0c247e3444fa1120c248a5444b80e201d48b582931f9d097e19e833102620ebc054807510c502a603880a9069209764a88914815324dc7ce406786620cf4a0280b30152009c00c812b00ce0ebc10f886904ba097c48685991045097e0138019025601c40bc834904be3dec147902e84bb02cc054821f075e009c00c812b00ea01cc12e8887105604347fc81790b2222ba12ec027003204ac038807500e609740bc8fa104be3ddc149901484bf208c2c9883d021a224a12ed06121a60c24865406780ce21a20fcc23d24d5019e19f8899067a0cc40138019025622f412f825d04c6501403b807500ce21cc3458611116e1c72033c027003204ac45e807700e2019c039890d104616642cf8f9f1f523e2c7cd93c900a207140a88841106a209c0fc81130896164c41e444b8896113c9184f9f851e067c85c490d80e201cc7b7828f1ff522e67c58f9f06123e9245bc7050e0622da439c8b910e61c142c98591121a1c6a7d0c07100ea3f340ce902a92a30a441468fd2926f01c40398291051a3e8a48acfc3051e44ba45ec075216e22f40cd819d200d22f685b807100ea3ddc0cc8fb290e724dc43948a98a864e12448c4510ced218e894907706124492429c54527fd20e608885a11151208e4118853104e045441c4853821e043444848239046214c08888629133231c45e89511132) (ReplayFast.packedGroup 6 0x3b340e9804d0ef61ffc2dc92230e4e1b4c05e80bb0c521a5c3678ee6907f05b40128017083a14d41ff4249883a05b41868059107e410c82682490ba6176480688458a6a4772124c0591dba40cc39280571fe6074c24e80d5204610740268025002e2114827925d0ef61d7c3d487b10fee09241fe846f09ba1b4c337862904aa08ac80c42498c3a406401c822b251e092491e8253029e0bd4806830506120d141d7903a908b016476e9033093a015c7f9919b201a055c2ca8845103e48f480c519b8e4a10740b890cb8ad616642b650518456094a819c05920460aac819504f817a0164034806f1efe3fe4825504382da1074012801720a140f613191bc9ed71a5c31948d18d2e210e1b59212907f05b42f8841d017a02ac24684fe8c5b1234869416d883a0094010801702da166c2ce859907f618b44218133066e04b2316c021002e18b4099812d0676240c2a389288c5b01643168edd085e4102316c42908423b6a0b6c16d083a02f405584ff091a167c41f862d10870164771904f0846411a41fc41d02da02f405584ff0b46167c2608021002e432c09983330c5a246c43288d10c6307ec2f1462d883a3dac481416d861a169c20e8059004a008400b884302da466c318862d207a469c88b842d284217648cc883f0a760fec2d19042a07b107402c8f6b085e10c48cb853b120518c62d3816d233610743188f6b0852109421089030a763d3a318c0570c62109c8b390ad223a055c81e9184a33702e4055944882db008400b85f90b3a16640b6812ca07b129c02681d3103a249606982ab10021d3c3ad800300bd230620e80bd0156141448d86d30a9a2494494484380b2210c460904f08624132460c429084e415a421c059262a3b72318cf191ec6176448d462d8b4e01647898f5927d2246a186c41d0c62210c18688c10c5a109c2118429207a468c2f3919ea28f08bc9115143847a0bfa316c63110860c34460841d00b218b48a1842f086240f48cb514380b210748d3842d207a4662886c2b12481434ea2385008c5b23044218631061a179c31650af81a601648938fcb0072202614993cd101118b620e8059235610bc218919b0c5a46a2850c1d12549230618688430c62107402c88c121423d647ab842b207a3d32850c41d21423d8c20f903d1ea1428620e842508423d3c81ec025002e14ec98850318eae1f127aec4211e793d4e2808025002e511a204c2ab04560a4c3ac808508121dac497c7b104a923064218631061a179c20e80591ed23d6c21284211eca3d4c316c025002e123429d83fa861b210c2f8862d0c62107418688c11eca107c0b787251ea614e42b548c18bca210a186c62d00b23d5c3928929125e18b402c88431eb63cac02b8ef50a7e0c3402c85ed1e26036402b8ef5038a02f405c88c11e8a174402c80571dea02e401094290e761ce440e88ab1eba434c24f8195248e03bc78048c180b217b478980d91e56015c77a80bb017200840118363206222ac7e7871321a623040ca8f0124a60d2424c8f371eaa1a0c1445031817a02e42e8492f8c5a016439288431eb616f4494839b125d18b64218631206218b42cc8423085a17c402c80570042005c8d490a502de17b40969115032e03440ab81c5207a44fa316c8430c6240c42f2862ca0b3442c213910c8c5b107401280170c5a41642139051234217dc888505980b2009400b919b20a314e41fd816f219518b6316805900ae008400b80d120a2466c854853902de07140968197207a450a828c62d084e17c406880570042005c8d090af0a7205bc0e2812d228e065c81ed269251d18b620e80250042005c0a7903d0a7218b41fd503d80b2015c81e8427233642642f69444a07b40f48d0909d0bda055c886503d8bd617dc85081572221408637382fa9dcb01648b1941922c122c68a08431227d18c6818891b0c62016476e88b1209a10c482785e520a1211602c8edd0862413ca0d841d004a005c1fd83fd0ab620cc267865f108922c602c863120a2179c421d031123518c63188423084e40c420e88430fde41642148427017202ac02b8ff5204a415c772883f02ae403c11283af064a40f418488b09dcb406c19e9021206d210e3188429084e210c2f385e520ad210e82e85f120b118c6772841d23c618c442192ed0ada3b8a318c0571d9a50c476881c528723b8c2f58ee1093603643928630a4533b541558ed68c633b5402b8ecd009a2074494943d24520adc184925d248e496c00884110c621c6a914d2291dcd50f631782b924ba496c2088011248e0c36186871aa873056441d54318bda17bc98acee3084a3b828f1cee52062478c76881711dc6109477085ef1235478e772805703da05cc2f291e2a4533b641cd873b125d478e772841d017a02e44219438a053015c76681c51daa016476e804d107a3b5c773902901ae12a431791e308220034008874ea3c71f8c92d878d24ba002409d50318ba640c28a5c7211091432e01080170c5b168c09640f1855601343b990cb0e9618c431680f101e61bba82dc06b0a21412615b92a4a0870cdc099503191d6210ca1e85dca05b12147bf5021a04a0aac069822b00ae3fd405c8ffd201e452c0e2880d251e4a94182875b207a48d496e82550c5e416a7fec0b9015650c23f7c0bd015613fc41e848d209240c406987ef0906410a3f7d0210c5e))) (q (q (ReplayFast.packedGroup 6 0x15c0268017085a218443690831f2a4264049809109120a2c851908f10d601bc24c92610eb61d8c40087cb03de0b32436c021032e02e4078813f085a21840c7819f00b202ac00b886d1f96455c04980910912453c8af806f09320a7c1aa912722a20ab491e486d81e2039c0cb813f085a21840cf815d00b221b47eb8f3da5aa4982769c025002e165409e486d817200840c880ab002e1654049486b80b2008415582b7056245cc9f2916c90c306640cb815d01a201640558057009a005c47f90cd20ce436c04981c50912437c037849921aa49841559218903f3cac435478181a23b4a3b6c76d038a015c02c81c92152070c83385e7083a02f4055944109fd1db609f80f102ba034401b841d017a02e4055805900421e0427f850508de207c79b859f0b461654246819111fe21843b683df0cbe21b23b6c0bb0172016402b8fdd2132436c40e80e70eda1dac8c4878b26893cde05e80ab083a3c0624884fe903f02f4055841d09fe04fc02c80f1103e12447e5481f80ae016484180e7017a02ac27f846f006e20743b5878b101d1e0609f80f102ba034401b878125ae1e823c0c5d3027e03c40ae80d1040a02e40cb802100b203c43c088ff0b2206423c0c1970156005c2cd8092827f016407887811eb204fc789881f1e0217c47ab4f018ba6016402b8ef5038a039c0a8813b0f161e8405c80ab01b208140cb819f03323b148e28f00903f016402b8ef501e204fc78981c501ce054409d878b0f421e3c3e58789083a3d547ab80d91e5608140cb819f103e3b12795c5d911d5207e06c805900ae3bd40e280e702a204ec3c787cb0f1a3cac0268f3709a6132479e881f0556029a7aac0591e2602f405584ff0a0a1b4c2d18f55007a010c762848f1e993d56237876900b220747628f378156005c048828b00b23cac79e82ab01ae0b3a40ec19f1039240e036822f0e9520760658082827f01643c08f5900ae3bd4073841d017a02ac481881d027e3d5c1bbc5a309fd04fe7fe83a300b2015c77a83af1e8a07447958f3d05560c2409f878f0faa0ddc393890301b63cdc923925300d23c040d68ec49e6f016405e80b9093a12647ad8f550afe173240ec05900ae3bd407387811eb2240c2e982170bee17b47ab8f5b103a3cf402c80571dea074c24e8f2b017602e402682ab01b6491c3bd830506121ffc7a285b90e4e0e7a481c17100b23cac02b8ef5017202ac95c821d043e3d6c1d785f703a63cf47a28f570556036c184849d103a491a3c0c059083a02e40558025002e1e0428e85410a4a151c7a683fb12063cdc2cd8223043e0d044a34f3780b2015c77a81550a7e041c76e4903883a1e0428e8025002e016429291291e991e0602c80571dea055448187811d8a02ac00b8f370126016424884931eae10ac7a64f3780b2015c77a81550f023b1429f810703763b760b9883a8f03016402b8ef501ce1e0478081cb25fe1e7a3c0c03d00b2015c77a80e71e5602e40108191032a065c08c877d0f021e1c3b5934502763d1404d835501023fa479b49038b26240a3cfc03d033a046226bc1190f021e5a124c025002e1664988416f833e1e7a0b6c0cb217903c60b682491f8e03c420e872509ae3b747689029029e15b2078c0f1049205ba802c0590fdf3c4478b841f1e2505be3f7816d02de3f1c95b5003883e3cba7facec9083e3b0a7f5cf3b083e3cfa7e3c24901e23f1c0b64fe9851e3cf2186c2ab06193f1e01080170be216642ce87ef02de04b2773c0571de63b7e20f8ef88fdf506c770430d85623cca124c16d0fde17c4124816d083a0c3402c84d71dba403226bc17125690c363f7841d09ae00ec124816d061a072406880bd015613fc02c8057009a3b747f98157206620f482984ab00be1d6c9f78801209601a48164edd82de4ad23f7c4d7085a09240b6841d00b241340b787250fdd3b56184880c9da7055c41fd26900bd1fbe01080170a6e04b42ce856e8eab0a4c04244d7849203c40b6841d00b21c94820816f09ad14e67f881572015093e1558510849310740b680f10846109c124824f0e4a135e29b856a88130c143d6424f883a05b40788423084e05bc124d0450be21fba078c16d083a005c01280f1027b14d41fd40f182da1074078853902de4c02078c16d09ae0f3429f843502da0c3412484d7049e1d540e984a7027a1024247848901e24092204c04d1f063dd47bc84810bee3e047b8806f02ae249209ec4a708de1d540e9804d00d2032441f84810bee102480f9009202e3b4c0ab928f283a04f2204c0c9006a01a4026840902ae249402f90130eba0a4c3b4808488130134802840920053b4e0269009206a405c0ab9251254e4a3a3aac46f00ae3fd424785f71eda3f9c0e48fed00ae3b3406480351fd601342048fe8849f135c1868249094e10741e680570eaa1fbc7fa902503a63b4c7c1848901e341541dc903700de0aac069804d124a497402d925b01e21044007824f248d3b4e20e83cd0fde11bc41fd037019200d4812804d0812406a3aac4a700ae3b8476690190902123c0e98edf1d663b54026883d1dce3b5c9f8925b1f8d135e1868249094e05b420e8427107e0fcc26b85d30bb2477476844d7a0323b4c91480571d9a074c237804d09ae1d5406d8ed68eab1d5426e44d789ae3b7280cc06900de3acc2448ede9dbb3b54115922900ae) (ReplayFast.packedGroup 6 0x440c03783b9278e4982050c22b00d20324947875b0f0e48d49f9813b080e028412a43d1833e06647d6422381e2088c0a987850446017421487208447088c1e8891b0a9a10742da92ec8f0b24a41a1883a87a3107402e8223084210941e882491e9d0f46078822302aa0f4441d85f5123615342dac34312510f460aa810700ae3b72111c0f1020e015c3c282231db90dde06b874e8447107402e83771ec6107c7a8824900ba0ddc3d480f101ce1e147b1849b07a202e405582230b6a1e443a783771ec6074ca1d891a8f533cc41558f408f23036c7a045b580d201ac76581ad1e090f46798804d075e3d047a482ab01b60c240e8924310260c9c40a43778f0a3cc402e80f1083a02f405585b509fe0f441d78f4906ee0c2419383330422167c4538855022a22121e8c05d015603c43c285b5083a02f41e845b581ce02e40558021002e174c2f78f6903a6129c09f883b0f22084c3ff88650b6a15c40c88f05033a15cc7658f61090a024a3c2c05d01e210740a781511e321e147a8841f1ec617d41bbc0bd017202ac1bb478581e2054478c814f083a02e40558025002e1e14897821e8f0b1074124477f883a10ca316c03d00d2039c0e2881d01961dac3b3878b0e9a20041268138891f02f4055848f1ea513760558025002e0ff404a87a90c3a0a2c3c287ab048d10ce0128017092604f2104c0e7027504fe0e9813a81d7039c96a405d81d604fc078841d017a02ac02c8057004a005c26e805d08664f5c8c0843122fe434c02c82091fae032401b846f0c5a1d7402f462d8192016402b908f229e00dc0108769010602140cb819d22624354148886b22da4ce49f2830922e510ce02e841d09ba03ac078813f006e10cc0a980e70c5a082477292610eba1dfc24987a98156009400b809307f6065c795462d8866054c0698037083a01643168ee524c21d6c3ae87870ed21d5c45887a91fc210c47f147a98456009400b87a9052611bc123861d07f918b605e80ab004a005c31647a980b2008c0418085033a1d54145828f105e431c9db912a8867034c01b8059083a015c853843102c2429402f875d0ec61da43e582091f2a1ea4237843301091ea602b805921060aac05e80ab0a021b4c1678433852641ea104c0ab002e4d0a02ec41d09ba03c409f80eb00b2015c0b885f70e4a10cc0a9805d214a423c83d881b212a1ea47ca8829041206b407490668f53015c02c8153210605c401b80ab009a01a41498833032e043495c93e721521ea424e93ec90670a4c11582ab248a130c1d1876b0f521ec49f3825305ea0c141a2420980ae016484182ab083a17dc85281710156013400b8829035a0824833879b247201ac0e687cb014e132424c82cf21460a2c2448094905302e405585f3043d082602b805921060aac05e80bb009a008c0cb81ad20ce01ac0e69327030205fc8458571068e3fe414090a30516126490e83a30411206e1d7820889870a4c0404433827e03c4075805909ba1c940b8853f006e041c02b843301aa017c3ad87870986206c84780e7268a4f848b98ffd105217b4182918303a604e2261c0590e4a00dc08380572106453c073805700b2420c06a81711026013402f875b0f0e21848a882ad03a220042618499106642bc244915e90c3015c02c908302e20ebc4148ffd060a17b409c81d322c9206e06a884903da0aac930875b0f0e48d48e1881a905f016402b907b226a039c9a24829817602e41d7839727320d1240dc05900ae20a499c8253064a41ec007882f268a0eaa219c4dd0a7e0f34219476d8a7e1c8226ec13f00b203c4075876d09ba05c440d8153107520fe16483ac9037016402b941f21491db63b683af103517de05e80b9015605c42fb837786ee087a40dc059083a02f405c80ab00ae17d427f85a30b3e087c8ee814f22f2034c41f842f2132455c40d9188907f034c02c8057214e458c8c7881b855642823b6c41d017a02ac2fa83d187a213fa26ec4dd086210bc8cb44dda33210b48d343d1817202ac2d192d2841317cc7fe40eb80b203ac88080f100b2015c075907101ce43dc083813f288602e4010926105561d6c3dc8787268a441c104819707a23ee447f93e5031e43f41a393c487a303c409f80eb00b208240cb805720e2039c083944321ee49843ad8787268a1d8c3e582ab01a602ac00b809105160eac166420980b2015c83880e7020e510c87b92610eb61d743bf876901a600dc20e81190a3a082488a84dd22160f641e880831f7243b49f9806f1036121488944dd80b2009400b83fb08de123c0418fb884130164069841d004a005c260842d20b20fec237808309263ee2075c0f1027e00dc20e805900ae03440ae876d10c220fc05080a3038a071c84190a5211e10b4218886d24c24264853875b0eba1d843b28725246a1dfc3ab87a30fee082426e851d0232003c07582532816251c2ad884889bb015c02c9083004a005c1fd83ff20f611bc30e822b09ba0b24123483f827e03c40ae805900ae20fc8b090a522fe3cf60738f3c907f04fc078815d01a200dc436883e9e57147408c486d8ba63caa430c76d027e03c40ae80d10156016402b8017032e067c0cc8861214a3f8487081c501220a2c01080b9031e0d1c02b8059214a45848bf886b24c24a943ad918d0f724f949e1917090c303c40cf8197027e057406880590156)) (q (ReplayFast.packedGroup 6 0x18bc83f87550ede418205dc02300860174078841d00ae01342148423213e109c856848f1f32041c05d817320ea067c0ae859d104102ee026842900ae109c2fa90ac809b015c20e8efb084a108477c8ef304922302011c0570086017420e82030046013477585f7108a05ba026c41d017a02ac0128017017610742118427017202ac02b85a3009a41cc0b8821e809b015c2fb848d20dd008e101804300ba03c401180370846109c08c813d08de015c0268595285a088c246848321023e4c832909b00d21284127908c844711bc02b816f210a3e5c834848700d2207407490ab049a41f209ec119083a10cc248816e823310740ae80d1084e00dc02b80bd0156009400b84ff02de42141fe861d20fa4244115928f0eba1da43ab8223048e4bcc7cb40238406010c02e841d017a02ac0128017004602ee27f813d02dd008e078804300ae046475a819f007a01a4776820300ba02ec026802308de20743b387930fd2168c40f8ef9091a16542418ef3285a3bdc1da8ee90942116407481c30a2205fc338830d068e0a2208cc04300ae080c79b81191df1088e0cf84c2840717c420e805d008609240b7c0571dce108c213909c8087010c11192b70e4a10740b6c5990ad5028601e816e81231ebc1294043844603c4073805d083a009400b81710142010c101809102da01a403c803d019e092429a8ed307f650b423785a31d6e207c0418f091e2a3c1c126c76707724fca0b6c2230142010c0b6877f1d7905b620e80430492017407882230142010c1018091093605c40a780e702da3c54037891b11d613540e9824d0e9d05b6078805d04460284021820301220466436891a812310740b8814f004a005c08c83ff0ab602440b683731ebe3c5c0738f3f094201bc2034373883a053c0b88119004a005c1ff855b012205b4073848f1d8e137475c416d9e5e123c75e4091802e107401283fd08de0ffc28e80e7007a02440b68f08812300f403c8017083a00941fe846f01ce02f405c80ab06e63c5c78a850509420ee4369824d1e1a4fac04881d30396074478d8efd1e1e173c3c287270e762014a178f1c849b0aac786411982e2053c073841d009a009400b837700d200f43c48f5f1e5e3c5c25083b9038a067c065837308de0fec28e855b0ac20464316877d0f0e1d1c12688108f130ddc20e83cd02e2053c3d4846f07e600f429f80e70f123c2479680cb103a12841dc90bd0ece1fa4a1584568f1301e420e83731e1a3c549f582ab09420ee404881d31e3617aca194785809a00843b4890301063c2c0cb93e4812301341b9803d00f201a4073802124860244184876912063c3c0418f0b032e4f9475b4373807a039c0e2837310390dde0b8814f01ce10741bb848f1d8e3ae475e84dd80de12847608407855603aa1bbc77f1d91080e0218223083a009400b820302790dce3b480908407121c021413b8b160642075c1c506ed010e11180a1008605c4078841d017a02ac07585f109fe168c2ca942d1d6e2192075c491083a02f405585f109fd02463c4813a808701740508feb044605c480280d7038a053c07880e70122010c4369281040d010e07582ab02e2401406b81c5029e039c05c802100864d14184878f0f161f543d0837304060d1c0cb8199031e3c0a021cf4f00860ed40b8900501d6053c7a3833d038a039c02688172502081c10185d30f22101c79c89030ee50246050805d1fd6088c0b89005074a024424d84a71e8e3d942f284068123028402e8feb044605c480283a509ba3fd407582ab01ae07140a780f1017202ac0268021002e1e1420f886d1e86204c10281970332024477f828b031e4f941a38f35045e205613487c127e9204e0e280e72501202618293b88f0b05c480283a501d60aac06b8725038a053c073841d009a3d3c7a383b500861e14940877312063ce43c882050ba618b23c8c021032e06649f28f028f0b0e8c05d80b91b820cac1cb462d81ce20043be8fa689bb017405080eb1fd60aac1118171200a035c0e2814f01e2039c0268069007a067c94082050406174c43683a51e9e3d1c1da8407100218b43be83d90231101e05e80b90952129c7b392e11ec903ae8018f288143088c0b8814f00ba03c420e842301d6101c050848f21fe123c87a80e7017a02ac930875b0f0e04fc88885eb1e01028620380eb00ba108c0788037044605c40a7841d014243d47d887a90192438c237880921e5028620380eb044605c402e80f109ba028406480d31f69028620e87a9090211bc0b8814f01ce02f405580a124c21d6c3c3813f0f0a1e447e086d30bd614123d4c0bd0156009400b84ff0ab60fea3c2d2610eba1da401b87850109028601b80e71f6a02848734791806e039c93082ab0eb61d8c3e582cf0f0a3eec03783b927e63eba3c2c0e724c21d6c3c393450eba1da401b80210142020c1478197033a43a487293e521691376203805d084603c401b822302e2053c0738fb7014243aa203c0eb00ba108c0788037029e088c20e80bd015603440e285f109fe11bc2468491080e3cf47ea819f12a9101e05e80ab09fe11bc0268fc9107a01a440e915d229a1d9c25482af100103ae02e80f1006e088c0b8814f080e0344075805e89134b549474407883a108c213803701ce016482c90f9080e3ef405090ee880f43bc87c8037009a08ac26e84892232) (q (ReplayFast.packedGroup 6 0x96c22485910b2e4d7c56a8ee715891d262c188550efe197c3c2874904b6065c0998dc11dda3ae408a844916be2d842c885851f523c741f08ed30a593c765918c5d047a0b5417e4eb984b6112475c4eed8892300c224935f203e193c6034dc184b611246e08f1d022a1d242248b610b22161479b83e101523ea47768c989f530ba41bd835a9e6f1c6479b938496c32d846eb807f1f0e06a423d85910bb23a0a78ec11504b64d7c33e86e90a52150c2c88e369b833be460145838b06197c2cb8ab70892096c9af86690b223c722c1c6690cbe096c22490030b06351c9af8d3e8b07215480186690cbe096c224904f0b062d7e5b38de105323a6a2c1c19704b611242c185911b81160e224825b26be04540fd85831f52414c364864f035201fc5af5053a6be02a462c867d05d21c3c2fd86fc9f532d8c7d48ddaa09f3ff4601935f0c9e407a14cc23d00fe0a62801c44904b6197c827811520064e12827c25b08923be460b9003270d1dfe016802f0efd300e5758c03177e41361f0807f08f93d4e7a99384a09717fc4164b9597362e545cb8543241541160548c9a96fb470c9058b7c90ab215414f504386be40be0ba902f26c541061f0903b822a404a81bc17526e940d6817847ca067037c049502f80f20a8a816cbbb177a1a7491248558cbe2152814c36307513bde2568ef6a04b19f436486e31c16193c38e8e109e171bd48f94cdb80f20a9242ac25b0b2a165c22488552046336c7d2902520524d7c7858e1f00ba3852785d35f1e162b6c7648caa9e173e94801935f270a017478550299f4a409472290290d92382a814c6c9159e3b2464e50259ffa407c9af805d1815336e38688c10e7a0d4c2c18cdaa0470e34810c7130e81407e60186c91801404e430852a9e6f37842a18dce90ab096c22488551bda4d7c6f84855a026096c2ca8597089221542c88f370c9e407c9af8ed39c76199c769501f9c861b247224f3784b63cdc9af8ab726be04548108dbe9e6f391412d8ab3022a3cda42ad01304b616542cb8449203e4d7c42a8e57200716448014855a6be215408a93851bc240861f0852c90ab215456d501fa026165c22485911c8a096c80f90031c91407e12d8f1d2036392278ecf1d1589406e08a9384a027096c2249012a03307ec80bc4cd0bc5404e77c8be0a00b0f0c25a8466a007150c71d935f1c6d3ff6603935f18293fe61de86269feb0644992462d8c5a1d027f5c1d703b60d727f4c68f24493f5e174838b06b13f5603c93629f7702b47dd4fcb83f607cc5064fc983ea178a7e3c66b0ad9240e4818a729f8715342a889ce9f8303041cf496983f625a27ddc191016200bc2364fb98a9a4e1a7dbc02311ed232e01188ca89db150c71b40bd89da0312012c02501793ed69af8ea29f6305d49ae4faf8e123eb61b5872e817b02f42364fa7871a1c4c3a24f978a8e4e1a7cac17926dd3e4e08a92748edf1dbc33e4f6b8e2219127b3c6e30e393d6e2a38d749eab150c2a38d8a9ea7150c71d4f478a86151c6c64f3d83be03f40c84f398dda14a279bc67d0dd214a279ad3871cf53c769af867d1e3a2b4a796c5430e413cae810871c9e3b1b8c9cb4ebd9d7a38ea78dc5fd00993af69cb8ebc9e1f0f342954f0b822a2b5a783c1fb03513c16285852a9e07142c2fe8f0185aa4b2a442c54511093bfe2a68d5a9dfb142c45e4ef9a6be2f72245c48b05493bde25c86e09ddb150c2964ee9817e0892773c543270d3b9621e8412915304544544edd8736387a769c5411ae93b2608a80a89d8f04542944ebd9a8e480456d43f587ea189a75cc1150cfa3ade37582fa9d6b2b7c08a8e229c031a5c9094dc1a6be19f47008ac50dd6252a4aac11505fd223e011888e928f15042a18d98926f15042a18d9e920707d44dc485d8046217247fc11511d707ec0d148c18e1a1d02458c1fb1a91229e2a085431af122162a089c890db19ac247486b979a4d7c5e848618dda0bea42ad38715b91b3615f86cc908b150c5f2483da3862e12417c5410a862ec2414c5430a8a263a3ddc1cd0f75028606580a090431c1c7b5481f81aa434240ec3db12290ace15993529037034c946479f81d21e7a3aac03f0ea9205e34989369027073c7e1481180724f9a3f0c0ef25151f6606b924e8f5307543f0424f8932093a101c1e3040504ee0f1813a8f43034c9f5479183d24b723c4c2e306b116260f185888f0f1a043ec47498e9202543c2c01d003e1dfe14180c308cd1df6317845e8edf1ba42be475d80d601b49b74749815e02c4141803108cd1d1e25f82bf01891b26301867c8d8f12ec9ab462d8dea0d622e6c23d0531156e1f0847c870b0e147e7451182ae412226ec0d308bd1356915806089870b8c1ad440f876a103a247c4b9057e1a0c365445fa69e1d2222bc3e127b910ce4af895d0a8e25b21e8c3d127f64302203cba91ac2045454443c79c320f846ee439d84560adc1294377946228dc1f08a3286e7033c24f8758861b1854019424f876e11c422b424d86be0e82124c63d200d088e1ce83c7072d080e25b858b0b9905be30b845f0d0904f636380c30d91046613b829e81e31a5c39740bb8eae1eba02ec7030e39013616a86ee808718bc8174023817a02ac02b841d01e201740218023009a10a401b8423084e421c84f90ad091e3e6484980c9017613fc41e846f2166) (ReplayFast.packedGroup 6 0x2bf4912935f1e560ad4085857726ba12ac0e7817f0f361f3402e86a895fb3a242a1871b0dc61c149ae867d194605d412d932295af39a473f8e7316aa297e2a1823d2381291e6048bf5183a4d7c52f825b05d2226a402c17700fa2014523848b05160d1c224839b15fa3a1c56b8dd095fb0a2c57e8efd15ae372a57ece71281a376a523c80500fa122c5238c0717862fcc5fe850b108a20aa523cee717b5201603e8a47091611242348497100a3a8c9af8a4f84b60a7a402c6d3068e3904725828b0a864d7c91282b524161aa4402925f04d208b48e04a4782ee01f45278c0917ea30745ff850b0a8620ac2d18bc482ef197c0bb486b80620a0a0bbc17700fa2bbc5f08115089221ac57e8a470b36450c5a88efd16b1291e2cd8a4695fb3a748a18b6895df01f4245823e948f39b477e8e8290ab0f84295458382ea0d721bbc28306b105de32f837704c2122c0bb807d10aa166c08a8449148e489434e91430892160c3278b571dfa2d3a523c449145a18943278e6b1dfa3a02516ce871dfa39c242ac37704c2122c0bb88550cd23a8a42ad40f1f4208f458d866716d90dde52e817685bf0ba41af8fd70321098603e823e82ef05dc224826117ba28b43128fa105be193c3288bb085bf303c3338baa84c311243348647183a1894607417780fa11240bb83a3047e0b7c2ff935f244a291c12d8fa110aa1c041bb865104c22e9444dcfb106bd0dde5be859b0a860dda42acbf5170a142c9ae87050e931bbc0ba82d306bd0b7e2248bdd0c8e197416f93870c4a1d2216fcc111766151c905423f9dee11a20bbc07d068e112457e8aef09163e840bb823f1dce19442cd8ba684c30b4c377850b0ca22e9211fc651176505de912885502ee18945f68efd0b362fe20bbd35f04c201b42ff8bf511363044285935d0e061dfc3778177281e3e7c16f823f07ae1d42577c197089211a423580c3018200bc9af825b03222bba57ec65f17b92bbe7fa835c95d33854637877f1c3d292e5258e1095c708f44aa4ad787c248949af86a108ae11f423c82412782033c93e4acf98e6017463648af915e2b3a56ac0a919412a769128a9c954f2df456a8c06954b2e545538aa495ab3e843358bb0954f2a9c5fe8c07181e3ff40fd93ad051a0eb2553c71d0e421c0c2a18bf8954b2bb4574877f15c52a660ba88ea952f151c6b7458d8b1a1bf254ac0bf0439297e5c2940317fd160e2c186511f422c6203ec59500f9297608a8f2a94af04549c2854301523252523d35f244a096c9d88b9d0d3a2e5c3288fa1171928b63348c1c90ab48fc577437797fe1a745fc42998e1a1cf203ec8550532197c03e902306ee28b45998c6f16be3832516d023089228b45238a4ba44a1a3c39e870d18e62d7c59b4a479f4a11247058a971c2128b67d28a2d244a1a3c39e8a398dfe1c72516ce0b0efe31aa1bbc2990cbe01f48118fa508922f445e68bcf16e61dfc1bb8bd48eff1c2c38e407d90aa0a642cb8fa500fa1dfc5168a9914722b5c56883e1146308f49964a2d8892408c2cb8fa5145a3e94523904b14ae28c2523cacf152e2b4a516ca2d20962a545184a2d959e2974301870b05aa013438d852105f51dfe2cb8a3f1496412c523407d8532408c42a807d0efe28b408a8449154a297c054904d15fd2a963348e9a945b04542c88f528eff215414c807d20460454054877f228631ea03ec44918063e941a3844900fa3e94516904b153b30046038a978c062926386873d14671a3c33b4a2d97862eec1bbc70d1fd21cf203ec37700fa0174600437780ba2ef214cc59710aa0a641bb8aad14822a9c51984490c4a2a945168647154528b63c28aa686ef0a641bb8e21145a196c76e4a2d90aa0a641bb8b331b5e01fc71084491c1a11f41ed8d650736199c70f43778cbe0a6442a844906ee292451684490c4a2a5c3c28e110c9e382a54bcb370c9e2cc2524cbd7179a2f54912869d0c9e2f3a1bbc377073628b659c8e130f0b08f4a074377976a2f5c5e685ff244a1a745e78f8b0ca22e8214cc59705322adc32f88550b2e0a64516844914921e141bb4a3785aa4aaa3c2c449146e161456a8ad30c4a1e1251bc44915362a74312864f152d0dde51b83771f3d29262cb8afd14912a5654a8a5794ae2d7e11e92d095fb2bf42c28ab295fb2a54575c23d22861c8429293dc9493165c518904b146d28b62248a4f145a292c57586470c4a2922575c449149628fc523858587c24d7c23e829108ad0a6632f885505321614435c44910d5297e3348de087970f241e5486b822a2d0c435807f08fa0f84722486ba286375a2c2c449177e2bac03f8c0308fa0f6432e8bac8b072db43128b648533160c14c81150b0a4e2c1af477f95fa412c57945838cbe160a3a4c54717551896301869d0ced01f603e935e8b07112477c834717ba160c03ec3e1244a0ad423e845700fe01f411692af2781160e5ee8449178a40b43288fa1173d0a6632f8583053218942cb8aa68c4b096c224935f0b2e2a8a14cc58310aa197c12d87490532096c22486248e93112412d865f0b0621aa14ccb331b5e0a647064625a6be40922c1c8550cbe096c22485830e92165c312877f149628e4568823d0b0a3ea49688a5e8eff165c3bf935f0d921e163278ace8eff4d7c56946258b2e1d2442a865f0efe292c51c8a9915a208f41f086248eff))))) (q (q (q (ReplayFast.packedGroup 6 0x50ac5cb83d918a250346254b97a70e318a4a4c5a1172a065c1a38b97193637446c78e951292251479b8e671d1e3d4c16a83d90e12472c377845108fa3bfc0e786070c0a00f40858dff82fe48e43a84b979b22315c2a38f551aa235f42288b970c4a36343238d8898af470c62b8c45253a321a5cacb951f7637fc6ae8fb91bf93eee826901f0a9a3eec6b5504d9c3e36cc6048e26a03f407c8e18c6f181231d280fcfbb1b692e56703839b1c1109e62d1901f0b422e5413c8b4f02ea3d4c81185a727be372c6c184cd0a8217727a9cdd11e6e399c27b8e8e84f316845ca82e9209a3d4c829817789160074018827907f605da829c175209e38ca7a9c2e906be0d640ba8363209e372c6c18f5307b2150473485090a4d413e7da935d1bce1144757504d9ba2363c7338e8f08a20f6403e864718052e566fe8e071c3e36cc22888bd1c4e2d3c5ca8b30a05b142c27b5025803a00c41fd437b8e260dea80fc5a12007229c3904ffd871a408c7e786b90b913fd6228876e9f774e1c2a68d4d1aba30246b24e698c124efa6e9c39b1e5a36466c88e691ba6151ca154fb58a1650226e9cdd307b236421f6c3ed0c4d3ec664d8e8b1e6e50947474fa9993615046274f539cfe39e49fc8e749e6f399c2858e069dff14ac703482f905e2ec45fe854117a920be77f882f0a9a2e8277fcba70a8e2f2a54bcc690a8e3112418c0231061229e54b88a71dfe37d278ec2ef06b13c2e54b88a71d1237d254bcdeb152e38fa781c6dd1c093be638d8eed8e021c143818ca696fb13442698b9e81671c341c08c1123fe12fc2e480b316f93b7675c871a9da7180c34886789d7b2ff4709871a9d731c145ba4c1397ce16ac5ec4bc197822fc46098c0918353a76039807506b93a4625f91d69d1315442a689c89b832d3c0c38dc09d0727dc2a98d6e9b832d3c6e08185028d300e6018e669ce7114440142ef85de0bc40194e2186ba0d6c03a86f51c4139ae7858c1096fb078c5be4e21870247f41ae8e15857e1cfa709c70518f13706174838d0e260c6a6d7c0c30b9135561748fa7071a1c4c68bc3590f0e1bf260bc38d256530461c08740981f321c27b8c5698170ef42334c0988a222f2601ce931ba2363c228929e97f3114440b4bf78a9a35ea5ebc54f27012f16301869d276a484a5dfc4d10dad160e37283630cf215e412d858297671a4436b4b9d8c9239821bdc37b05d20c6c1938146972f1a4c22891c716c219dc12d83630dd20d740ba84f6972b05d412d876e970b11449c7825b06b20d8c5b04b7f8d2e1b5a5bec0bf03d247f25b4c28d0db122f62d59389117a05d437486e50cfa1cc4525c25b14952a9638782e906b606140c38aa496c31a4c33b86e30e5d2d5e0ba8b4f85d20e341ad4b3185d20e341ac4b1b8a9a470a57fc2c915a92bf61b190b695df0b2436c4ae99666345c6d78add85922b5e26886dc95ab07ec1d64ad185260bfa567c5ab0e612a9e0fa81a2954b0c6c1978146953b16ac8b54a8d8c2a1bf252fc5ab1c7d0b7e17482df01ee0d7a245c35f06b60af4141423f8e361c045f34025891600942cf823e94af0d7412d867c94970d8c1ae460f8df20d62245c593004901f674a86251d150096334802500fa387c1cd8e211f4a408c574426186d60ea203ec66900f905de307828280fb197c0bb8261004a01f452b848b2046112452590231f4a112c5674a5788d24cfc457c6ff0e3a37d2130c65f115e00941308e270892489434e86531c3129161cf835884c3009413048af804a384c1cd8e1090d70ba41b044efa58e0eaa130c65300ba0e6c70d4177978e009632f866904c2166c03e81771f4a408c2778261115e29140128ea519563c0c73c402580fa05dc43584ef04c2122c2d18fa51dee11b401280310d760a0c31683631d7a1c0c7264a459d363a0c45485a315a122be60a8c0b0efe2dfa435c07d070221ac3a1848b148913be27788ae948f142c71948af8cbe22ba522c4b908d122be0bb90231f4a11241308a450e1a168c39e868f148e489445781150cee02a43018c9c948f1c3439e868f0e323e942248a9c948b291403e817704c2122c77b90231f4a1124012868f0b464894457811514ae2b52012c46d0062009403b87430e7a0e3c1c886f5050603142d18fbb06bd291603e817704c2122c522886b87021d0c31684b90d7621ac2364a4582ee098424590231f4a11242d1866b154a29144538aa6945b17fc0268afa82ef19a40bb42f787c20f7c6aa417782ee0bdc5168a4714be19ac2ce8f971519297e2ce8ada948f167456e4a2d85ee01f4577865f1459183e3078626945b11245168a471dfa38ea523ce791dce398a516ce9d182e2da47578a5f1d21226e2a0889a85ef19a417b489b87be149a17bc2f709df01f411f84ef0dc212e49a8480582ea096c1af47498d3a1c1c39642f78cbe0bda394c3d90a431504a1542f7900a05dc03e8449148e226c290850b05ee28b42ff922526be096c2bb935d0e521d2217bc50b0e022b5c2ff8f2b05ee4e1a56bc4ed270d1486224852116a61e1451645218e022b5c2ff8f2b270e148417bc6ef0a4a0bdc9ee4ad79dce397a44dcad711363bf45fe489b8a161c0477e8bf70bfe19f4377825b05a6226a56bcbe91dce2fca523c449148e2b5c57e8ea316da3ed411e825b25a24d74658817526452bf628586d3068e) (ReplayFast.packedGroup 6 0x2bd65d1823d1621148657a82f70a422c366258b1716be2eb257acae90a162bcc1f08451239650ac2ea847895e72c3461e8b5f173d2ba62a083df285526de684872919f925ce08880a8900b11449af8805149102ce5b98189016523b6245835f005a00c428d823091d30f84a1547fd9b56356a330cdff1add01f62cb85a300f905de28583030c4e041c787407d82ee2dc432d807c8cbb030427f417780fa1684171817703660c0a2d8c3630f1105de32e817680fb01f45ca437b8a922e9a0bfc68f0b4e0a6203ec3310b6219842d0807d02fe398c7018dcf11d21c141bd8c9882ff16c42d0817f0cca2bca0bfc5b10cc205fc18f8337190e28042a591c282ff16c433082e30a1605fc1818337020e49dc4ee417f8cc216c43fe82e306060cdc08388ed02fe49e44bc48eda4f226da0bfc2c902fd1ff61718303020e048493c8a128b630cc42d8471f81860afc41345b18cc216842d8871f11da2ba238fc5a100fa39dc70e854323861ff465445b18cc2168468985b111da2cac6d48add1a2116c668986610b4225cc38f8b1d1a0a0b2419b85b08e3f1684228831f066e345456e8af50e3e25d268ac8b70c9a3452689c5a11be625ce33088ed85c6113c181466180fa168433088ed16e60cd40ba8f5291db19842d0833911d924de25f85c891db3a4c5ae8d3905923d4c0ba90290985198619886610672372c5a98e7d15ba34ca330c3310cc20b8c2d088ed067236144f848ed8cc223b42d083391a3236cc268866517ae35a2330c9371a26198419b89808cc30cec4b987290cc225c2689c93711da0b8c19c8d1313c6361609083029a272b7419b89c0926f23b419c86650a8a344c6ac89371a19344e2a2872909a24e04681493789a64e02476c5a111da0ce471148ed8672379439486651b4523a638d854b066e284203ec66500f905fe1d4836311d240b203ec66302fe0cc403e48e982ea130a03ec5a30b4223b46f588ed0cc623a449b807d1d1e373c6c58f55253924de6be8f971ccd23a66c88e9480fb23b42d0866302fe0b8c49b807d1f2e374203ecf9708a22e14474807c926f35440bb8175205923b62d0866302fe23b47818d13126e35947dc8e1e926f3bfc49b84511f7236ca49bc8170c4a3ee470c86471c4523b633188ed126e361479a8e789b0b36146f187291b41361649b93871b3e1ca46f048ed8cc6374c7468dcd1cfe36141ec854d11d93a367468541270e38ca6e9c66302fe3cdc7d387291ba6379a7d3cdd31b493cde2d58f370a821ca49c38d0d0bbe07fc8b589e30642318279bd40d1dce3562689cdfd1a2235746d4854d2386344c1908c669e0736d47138d6b1a3613342a68bd7238627cc1908c749dff30246a64e8d9dce360a710c2c90db538160ff85de9bff15244fb4dab8a9e27926aac5a706c62302689cd5d13ce324e2668bd69493114427b857b0dd2169c5244c638d263eba62dc451116d315e1af93a906b5305e3838d7298071a445774b97871a2a925cac66316e12dce1c08e2096e3165c0bf4b1b896e119a0bbc17706bd2bce6af8b2d1b56344c70284cf05923c0a4a4c4c10b4e177249dc68f0e7923a63238e92914b08b43a687bd04d105fe332817e8ffb2d3c0ba93df0b4e305c6aa479f8b4e1d021bdcb590a162d3c5988175030a061c7fe825b26ba15e41bd8e8d0b4e34dc1648fa7052e1a3c339c4730db509e6968804105aa013430382788b6327642d6c1ff075909e68e586ef09ee073c30280e91bfd05fe2d1817f0b4220bc13c8bc317622f5494e8bf284f305fc2d185a104f220bc2d685b123862dda2d8c5b1253a470c5b745b1a3862dc22d6c17f0b4209e441791c316e505fe13c85a302fd143e2d3857682ff0d1c0cb85a10b6219cc3cf8727114a05fc6c18c911cf224e449d8b531b9615041ec84cd0a4e14b42f185dd08f214342878117039211342dd89490ff905fe2d0819711d2229c28583470a5250ac085811707b20f4c62788f911ea2c646cf91cb09ee16b40bf879712931d3411b92d091d3142c5938de11ab231842a082d51102377432387111bca46d42ee85a7182246fc68648a58a8623a445291c30a86310c1ec88eda706149a452c8e90a16150c1a3942b23860f8c1ec83d3114a228c6258af10a5213dc8e5810b0b5a05fc3cb91c1046e1d32474c54323862bcc61e920b18b61c443238c5f09a646fc2ee878318591e7e3cf8dd11b1e3cdc7338e8f1f620f648e58c03117b169c7d2479f98ae151c7aa8a971aa235f458988e911da114416a87050a164d7417d82f923961bbc0748117046e073c3028dfe8f07169c60846738b4219cc2d888bd18e637f46b48e1f121e2cdc4898db305aa1334228847908f60f741e789490a9e1dbe17d82f9046e0a443b780e90f061e7a4a4cdfd1b66387c228847b00f231cc16a85e303da4b4417d8291020e1dbc0ba81be917b22f44a4854d089630fa4a4d1c3187e2bd4266920b0bba31b42d387110c8e304463891bf185d22f66298b1b1a9919ce703844b18d116c62d08b9512922e5c3398d83192239e449c893b16a6372c73f854107b2133416a85270a5a11fc2ee84790dd21434287811700f6128c2d882f9046e0a443a686790d424972339d04f0ce61ca46d2940d1b3d19ce6f08de718c222f438485ab05aa15d4339872c972f150c8e18b97270e324a5cbc5432386)) (q (ReplayFast.packedGroup 6 0x3b7249dc845178d23b62d087490aaa1c042cb871b0a8637a2451c543165115562d08554907b169c49d47498b420482377d3790242155477383310b2e04842aa874906421bbc9c34749a70e154445189fb06d61c0456787488aab048419d8f2d1bed115e41e91c315d62c0a090caf3002a23b400a8b47002a395c00a833b0aaa04842cb8b0d08ae168c3c28bc288af302422b823d17e52c363c28c1c8243005409088ed8aaa165c2d188ec82430cc418f8015067615546418597162e130c0ba8121163a0dac5864b1d9f6a34ca090c2e31cfe0c0c083812110a628aa58bc59706c62c361718303020e04845868709162e0eac39881ff0b56282a58bc9c110a634ca586ca2b2406352a524c709159d0cee19d807d149238da583c70518f52926583807d067637b42a18b171c8a150c586838d0e262d3c598817504b61c6c37186e5149238aa586c54316192c5e0c48b4f161b470c63d4b0786762bce03e80151c9129262bc8a490cf11d9e22c87e90ecd2a96a0786d9051a0f3a524c5a714671a3c3a24815855220524fdc337132d228e19b89b08e93319c8e18551066e279a2aac0151be90cee2aa874912660cec59e47498e922f6c2aac8a31e5a228c3a485970aa926de11e93dd0a4a0bfa2aac0150aaa24cc64192d1047a2d1a2aacaed17e630542aa85a3178524ce1958dc091471d245e38df10f0a2ca23a4c5970e92228c2d18e291c762cf42aa8db891db3a3c7338b5d0aaa3742474c54b13ed228e6f587498b2e0b8c00a85a30e9236146e088a3280631dc4cc88e918a9228e71989fd11d2370a3a4c337002a37046fa86ef23863192377c55113c9160e26893808a1b0f841ef8d56866b0f841ef8d50802b0cd400a807d1c6d0cd600a83351c750d062a4942a866b165c00a83350672168c1a082e91c8238a459e8bdb1b7208f45c293dd1c7a0f6c3338d6e8683005459e801506722f6c19dc23d25a231e219ac597002a2e5c19a81750b460ce459e833b047a4b4417c86ed181d0cee5f48a4917710cd62d0870d0b2e005447682d305c62f6c17c823d16790ca65af8c68802b01f41948e4500fa0ca42cb80151c9638ac60485a31b750ca619d83350a1a165c2d0858306521bbc6f88953068227ea377cc8d16be2d422c1c6690bfe0ca437785831be632042858a368ddf2cec11e8657275a38b2286c335002a39643c28b48866b0cec00a86ef066a165c609850d0b462f8445187490c9e2fb2451cc09176d1436194850d0e5a2f843498be28ddf005419a8be68b0b15049074335866a0cee2cb807d0b460cec00a8e2b1c9636ec6048e448677168c00a859706760ce437785848edf0f7c6da46ef8dde1dbc60486691ca91dbe5a4876f0cd23ab23b7c78517cd1bbe6e285ab163e36fc3a487851782193c5de458586720cec2d185971676161471786ef08ae08f45ec46ef8b4237a22c2c6691b91155622885848a3707fc44c433b8b4600542cb851b0aaa0cea2d6c6e50af115562aa85ad0b062d0a2d6c5550592160c56b8dbe8aab2d246e28e5908a216142d08df6867700542cb85a30676146c2aa8b3b0b5a1a4c71745ad9c4213446db45558dde2d5228dcd2b1a3a160c692433b8b4600542cb88a30676168c2cb80150a3616b42aa8b43102e114458f455586761dbc2aa45ad8b5a2cea28dc51b16911dbe0ba876f0985242626885e291d3151447448a39a563474692881708a2341a2c1c5ab0bfe1a4c39985830e5920162a287f982221f8679c82fa8edf0d8c9ed46ef97ea1e1473d45558aaa45ac2d685790dca1cc439683630d262a9463f45ad859216b44fa4555859216b4270451b907e07fc4ff45138d260f3a286c70916e913be2ff86ee89c316ac4fa40158b460052262c23d08f30be4375862087bb0afc8ff43cf8bfe19e2189d1ff097e230213cc4b70b9102f627080bc816700c428d40158166005211bc23d05f1005603e8015046e09e42d08e0c84f308dc00a83390cda01f45cb82790626348426283cf0b42165c6fc43cf899a2f5c2288a4908f211ec03583dd079e1684597890918d60b543b744c58b4236b2189c5a1179909e62d08d60846f005419c866d172e08dc586827906260f6ca1385a116650c4e5918b5f18b909e62d08bd0846f005419c8b97046e09e41ed8f9e846f19b419c8015046e16842cb8d5c846f2e5c11b893304f316845da8c5316be2c7211bc237172e1c640cb834726d62bcc228880514924d7c91282d302ea096c34782b506ba0a641b185a723961b942898ba304f2053c3f08313098a15543fc879509de0bea262c5dd0bbe036426281f124650c4e0298313114509e6912868f0532169c13c878505f60eac0af897084f3177c0ff89c8846f2e5c11b82790a1a24ce26683db0a43114423c450d960e2d7c61642798b422e3a11bc5a119e9005619c866d00fa148400a8dd71b2a0f642a0942b0b2e39b200ac521136e2e5c3938197068e09e45198b170b2e150449a8c89169a24cc6e382d525a213341ec82fb047608dc2f185dd0a4e11e408581f1094616ec28687ff00292c5e2cb8bea9467165c6bf42798a1609e43948bbb18b20b5444086571ba909e65d48d5311e223bc623845105aa472c17d85a704f20a643718a32936f26dc2cb8d2e8a432e5c2908b171656165c17b942716a12cae2cb8bee962f2e5c7d0904b15e5) (ReplayFast.packedGroup 6 0xa34166903104853516722928e8fb716447e643e9876e11643ed83e898df0dc416e834a8eab1a4c33c458d8b1a0d7a09dc27706ba0d6437c810302761a2a300c61118dd091e1498013000e1ebc3b487570eaa091c30083d50c3d33f6356934c997301d415f8cfc986f351465c8371186d1df6254877c9daf04f436584bf0e813af615f82889d5b12bc20c45ad8b5616b43964e8d87121d021c1c1e71b9a17441c18fce9d133e14800819b20213a0e3d187c89cff39fc0b18157212539fe77781591e8139ee0a781469cef08c41404e6d896e3f4a731c5710321395611885069c8b4a441664e3d838e418a717c7051881387605680c10a01302e2568c0a9c2b006c70a4dcd83ce052a654cdcd19523b5a70ac02f07f93836018802f05e60f02704c06d05520a3490e4ac7833600fc0414a75958e259c0ff8a7498b303f462c4d3b896a0f0c20d4acda6b61034006c00d142f004c911496f92de34ec4e181f514f925be4b78acd03e6285a4b7c1ff03f625ba701c4ab093e17726ffc4ab0d5508263c582088d371a6c9604df99bf21c7226dc49909b537e637186209baf12dc23249799bae25e42a189749bc72cdc5ae85451301375e2a8854b1659375623886d69ba73bdc3588684847708ec93544dd8556137213ec27d04de00523a8c3b7008a1d426e7c04f252d0a1625083b90815060607481c3030108ce142828104661a12366c6830d99121606f84ad090a024c00f84649b9b05740ab8fec9b93182c3434dc789a217826d0c6af0d0d20ee6d08929123620ec2a887208f3f0d8c3cf4dc181a6018a6dfc367075122d632c88b49b6b18449b94dad8ad2308a6d5c4490d0936a611e93ac81e703cc07385289b4319b46c8c02311cd361608a852c9aaf0b741b2830e9aa7293c1e74d5181260a9268ac57f0d09183e9b982770c1d20ce115927b07390ace0e682b28eab03343aa40c9819220ca689c0532839207e0e3934a85630ac4978480f8c5e4fc492a825680231ecc3b0805f000a0952001c157103e109c3c6880f0022000c9a44ad195a20eb2688c04b23ee04b2684c04b07f53416238911c99fb03849364ccf8e7e0afc194835d02060642098c2d70261330e35c937a9967142c656c10f0a510e261c48387018932a60ae81511ddd2a963808aa493230da44c84b59895a13fa54bca9716b132660578ee897ff2ffc6a54c8b9a1e151c67b4c8988a2189263dc28d075131be3568686985b01dc6164c6783d20d6a62ecc5d22de3f64148913298bb317414682931fa131767e2828f22591976056865c98b3077c0a34c4b9c4e30f6a158e7e985f077c07e8144927738cc49d8e56985b0ef40194bd197a2330c2a38cce97a3150c5e847299c4e1ca474a4c239846404477181571fed308e60a8efb02ba41d260ac15102a63c62609d10f1ea245f482392cf21b91ca66d28de70e5239fa5e0cbc115d90f261e48464970b297c7194a97952e15345c24b558e6248145aa4555815a1552607c2c10da12ef65de8b6c98131c249ca4bff99e20d946584bfb86d20eaa5fac4571c652e1661f8c450a86313a5a5cb4b207d03ee07d8b8497d30b5c9fb4bd79d123a0a5e8c54d19792f065c5826318292ef6757826319e12ee634586b305012eb608e8032972f0b941738032972b02bc05886d0971f12c427f492580a624925c2ccbb06e230e25bcc8c306060b940194b75899a11fa5b8c36906d6308a5accfa918e52d563838ca496972d2c84b4b5186d20d2a4d7c365135d2d2e0a98f4889c313844fb47fd910a1ff25a1c7170df92cf66598371185d03ee1b58369185503e607c80fb0df9184e3808612844b02c406082248f7708bc3dd4b3b86d23802599c4cf0db92cae26683d90a82467a591c5970b4609dc305868b0d0e12e47fc846486fb0df49904b1d81120a8258bcdf513fa15246bc4b0d8a8e154c4f24b039eb637c257dcde90a8e35b257bca2b0a923692579d09d1de6109c84c4aeb8b3a0052552c7071ca128b605780ad073d26de1dd8416927711446e14933871a21ca271c3e109c51d268fa913c8ddf2db46a593db1d61184e3848c828aab02c42e844f186d64f6a276c6571915138e1ef8d5888af142c6fa433b8d222a92194c38f1c2a0d62090c4f109c6031203ec6030cf100562d081210e92005403e823f270e392a11fc4ed1bd904862d0833a802b08fc16982e3002a04845fd823716b104862d084571266048400a823f05d2165c1948b2d15f62d2c382850b14590ca64db832888af04842ff8015047e0ba417182d316f22f2c382859724de2fa200ac5a1002a08fc17482e30242115c2a18bd118de2d7c5994457847e0ba409080150676470c9c38cac802b168400a8749047e0ba43c288a30ddd005619d8749047e0ba4171801512762f1c9c38456861b184c186423f8b4208fc71d823f0aaa04846f58aeb167924ce39081208aab16842aa48ed83120d6a2aac23f17b60cdc3a4823f0aaa23a46f545558aaa4e1c3a445558b4215543a4823f067638245ff854b066e285a2aac555047e00549bc8bff11da0cac75e48ed802a370475e4555847e0cec720423f8e9224cc11f88ed0aaa16ac57985a111452bce380823d0e620d8c1ad82f913f705d4376857892671c843a446efa3862bda11fc5a1047e1bbc00a893a847f1d2437789fb126608fa4fdc7490dde))) (q (q (ReplayFast.packedGroup 6 0x42120ecc62900063dfc06081d903ce4bd47be41e78076429a0ecc0031efe070421b8f7d0076373c03790a080c300ec6e7400780c2001c20640039eea000c7b681e51ef60adc09f8f8303b23dc406c8eb3084e126c22f862f1f1204fc7c180031eda07647b880d90936077c7b7806b03823dd402981e51ef60adc40087f303ce3e1c2ec8eb3084e136423790790da6029c3d380c1017e18a436787270b6e15c42b98f811b9e3f4c01d8f7c800704fc7c187d91ee2126c06c80031d651f6609f8f8309363dd40eb81db1d663dbc7bd80d524a50f0e25383c31efd04fe7598f7500a607043ec8f7b03b607940f081e921523dc47b68f6f27923e1c068806b027e24947bf83c326263de47be82ab007648ea1e1c4ab09463e241e18f80924b1f647bd81e11ede01ac0f48f8703ca3db48548f750382129c4928f78827f10742208f7d0076135409f47d98fb23de21e1c3c304911f6682c90951eda07647b880d103be3dbc03581e71f0e070406080ad074a424410385d30fb2175c28284451f091f667ba82b700a6070436986df0fb23e247fc87c2a123416484a8f6d03b23dc406881df1ede01ac0f38f871eea0adc02981c10f3a1e8c4008011094e18a48518f7ea0b342547b681d91ee203440ef8f6f00d6079c7c38f75056e130402981c1029e4164848872521323dfc25388010f863de4857c6d70fb1425606080ad212a416484881571f12111495e8f70a12b3dd418482b7215e42547b880d126723dca857c78f244e3dd4184839d1ee542ae9158064a153076c0f28f7102ae3db2853d0911eea014c0e0923b00d63dbc0ef81e1214d08c611882888a233dd40e081e703d207747b685111ef5429e7c88f7a8a2314447b850a38946428669d8f80a13b034c759509ba6ae3dfa84ac1d903ae3db491b8f6ea10b076c0f281e11ee242147b6440f881e3df23f1c7a70fc5416682c90919f0a4f640b181d91ee1416684890591ee207640eb81db1eda3dbc7bd8f752116494a82ccf750182053c84881571eda1c9484c8f7f01a2070402781e51ef60aec0ef8f6f00d6029c3d387790f9a497492d81e71f0e1cac84a8dff0ce2426c20e844320b2103284dcf871ede0704060856d0ad6174c2c885b70ae63e042cf8468a13310fc86550958c5218bc94a8f7ea12312ac8478f8703ce4f62847c4a9093e12947bf8f831f0210ec8f0508d888a4aea845c0d31ef142169268f6ea1073e149ab8f7c854f12f420d42598692060a007c1d100a20c24153925d248e1ec40078258854f0024005921081b71b5406d82a7057a3dd47bb8f73221a47b48275081a0f6081a83ecf811a763dfa83dc14f02ae35160a28f6c84d30aa41468d4525b209a283cc49d23a541d620e80c71f064f5421d8f711d663e140b18064a0e707a497d50718ce20a22837c42708523e0c2f58f84831f0d1c0cb818ea0cf123c36f80e2828305ac0b3814082e74f540a1c49b0932127c7bf8f811f1218f469d41418282050c0b95065887a4c32675c16925111f768298f7901b600e4031875b0fba33ac7c484b9050a3e02831d3d51d66414c01c9054a0c305347b65059876a3df282ac0d500c5414e2138eb2a09f0a34167504da3c23dfa818c0530ef6488c3f8801308b940b60369146a0534ee47b7501f8c5e12a492d87b1081a400600980429ffb036c15c84270ef9302e2408c0a84530aac02992230ef2486c114822f0f9a0a2c7bb86a7276e141c338835309153f9e000800b11113e467b693d92549350639385ce99d73de415780db084e1df47ba4ce783ca330e0a58cb782d63acc2148f84994f0704653930f1ee1329e0e193bb1edd18ee31783b50952104231bc63b0c6d30de0628cc3267e12c4370441f883e3d44213919e883f107c2118f62986b0b749fb4c29986e33ac1b28ca6984f328c6a0836519cd2ffe5ff8c3506e232da5ffc36b06d2309a4e1cc3706d60da461449af932226bc4e149919322269a07dc0fb17fd3e360ad816102c63f9a6f1c0d124cd0a3e1478291051a3e42147cf8d051e41e24bccd1914f604545cd47f592f2378a23bc47720aa11d47c1447788ee11c47c044db81aa1fd426d43c7878e3a5a7fcc4ab100104ce025813289b711c426d4fed83964b7a695c35f03c20d624c9c5f5254526464c889929a371be4340824c92c3258454f85491505334e63a8cd306ca346a66fccdf190a0d946954f9b8c0622420b9d34702e53cce0f981a29d1311449af43d187a23a22033c3af00cd3c862d38f9a9d834c7c34443a783e60e9a42cc4a110b13afe03a807326453aee75f8f211d760a347604f21851e0a44790406780ea01cc192835d00cd3c7e03a8073273d3afe75f8f1f05263cca7ecc031005e0bca546c71115193f4603a8077262d3f361fb86269f8b0b6c08482fa9f77285426889e29f732f541f08bc29f631bac17c4fa98cb237ba7d3c11515213e5e56581151c0d3d6e55581111499138627089fe86a30b5c1a84f558e120dc43974f538c221a1a79cc1dd03ae39aa6eac6911baa22da79bc6110d7a1a1a79aca4f23793cb604482a498b3316418d4f0f86ca0ea2781c44926993bfe11e8df89def1c948cf4ef3803a4c12777c0d3251d026602380989dd310b48be4ee7897e12dc9a64c6783c6319a722c04f1c893b7616c82fa9c8b014402a8ef4859b034c154822d0072) (ReplayFast.packedGroup 6 0x8400181c1018a031c0038f7b1eea03f47b7825109420c1c0e18f7127aa414c22f8eb2860f01ac3d68acd060a339a12cc0270042000c0e080c5018e001c7bd8f7500a603f47b7806b020203fc12880e5005e00b439b873b0dfa3e1c0e782591f02128c9f78573014e1de43bd87c32472489c3f88813068e0a9c1448f77205a487c31483050d960e5c36983a305a23de2153c6710c221eea12cc67f0f51086639b8319049907067ba824f04323ddc1178497000e3dec02980fd1ede01ac080825101ca000c12c8f7f097612d425e8f870b1e3e047c481cf0ae619d43bc81c10f324bbc913921f0662250c5f74259854e3e0c7ba824f04323ddc24b805301fa3dbc035825104b23e2425f84b91f0e3e040e7905324ba496c1424259845e125c07e8f6f04a2010c31787b7205a1f9c0e782591f0e0ee425b8f80854f093c10c8f77092e02c40038f7b1eea03f47b78251004e12bc96684b11efe3e247c3862f039e40b2127d08b1d6508660038f7b04320c5c6534219892e3dd402980fd1ede01ac12880a70ef249743bd9239244e496c3f882191f12093c25a84ad1efe3e0c317900104b3202c759424f81fa3dbc0358251092e3dd402980a724721dec3f882191f12497492d80071ef603940168f8103820a241a388131f0e12ec2588f7f1f0618bc94c8eb283833e047c4849700d60944029877b0fe249743af925b0ef21f34338938d038215cc7c384bb09623dfc7c1862f07721a9c20684cf08b1070624b802f0036117422d83b9076e11bc7bf8f7d07fa107421b8eb30382019210cc49701ca00b425e84bf09723dfc7c38f810ae6204c1dc84d8800f3dd402980fd1ede01ac07f825101ca00b41b181cd000e0864204923904b2125c25e84bf09721dec7bf8f871f021fc42b9881307720d24127845c84b3102491c8007043203f47b781cd06c63dd4035810101fe0944016800304b218a43208f7f05663ddc28882a70ce21a0c7c38f81094e15cc81842b3839a0944072802f045e0d24816910d030612843d785711f02497c236867104d90a9e28886810d7a1bf497c87be84b3009c0108003018a102491c8007043203f47b781cd06c63dd408080ff01ca00bc01684e70f660a9c7c087a70a22477c7bb857104b10a9e01780070f660a9c7bf821901fa3dbc0358251039a3dd402980ff0202009c0108003018a139c3bd87f108121f4c91c836301ca00b41dc86ab0a221b447bb87270e6a0d2415986fd03060c2c18385fb0ae91aae02980030ce211742b887bf0dfa1a0435547bf8e6a17423d9c007043203f47b7806b04a207347ba8053005e03fc08080270042000c06284e70ef61fc4204923906c603940168f870f663e042b9881306923ddc28886710f7711741dc85b68f673dbc3d387a988da165423347a780a619c434186ab8f763dda273c4e71f0e129c2dbc2a71efd139e00182a71efe126c7c184e709423e02273c5b709e613ec58d86af0b9d1026003821901fa3dbc0e68f7500a601ac08080ff04a2029c204849b09323dfc7c086411a75102601780ff0202001c3b080fd1ede073403582511eea014c10c80a7004e00840018497018a139c7c387c90f660d8c01693d51ee23de41d282d10da610247bf84a11f0216dc314910d1eee1a0c28845b78d961b3c33f87350df9139e24e84a71efe10263209075200d086601080270006031c06a80c509663e0a003c0fd1ede3dd4010802700063e2400380c701aa03147c184af096212b47bf8f871f0215cc10c424f8ce214447bb4219a7e21f8c3d440079f12086400340bd942e1042003c0fd1ede01ac12881cd1eea014c273877b0fe21de43e6802f000e3e1c05e862f1efe34ec20b90651f0210e47c18573049e3df205ec72b04a237fc33880bc800f139c017931b1efe3dd4317805301fa3dbc0358251039a49743af925b081237340a78cb7000e3aca204cf750c5e03f47b7806b04a2073420444e78952129483e42199f123dd402980fd005e008401380030c5216dc3888715029602f410c84970956127c2548f871f063dfc2e784e72619086633886291f123dbc0e6806b04a21de405387cd24721e8c355872b1f0e3b9c0a781cd01ca00840138003018a17442e785710ba608640c18f7106d2081a05ec0fd1ede07341b18f7500a603fc128802d017916de3148f8901fa3dbc0e683631eea014c08080ff04a200b437e8611017b14447bb822f069216dc13686751f0240b40178021004e000c24b849f0952119c7c18f7f017a4c322dbc06b04a203943df925f24721dcc0c184a9094a15c47bf91f11f0114461ad828889b311741a3907089ab204c7c042519eea079e1558f7883bf41cc7c341d98e7a1bc434241c1829e000c92b93d8827f074c0e781c91eda3dbc7b880fd0006059c0a3406182d2498a001ceb300c204fc7c180031efe0304218842d2105018609f8f8301aa018424e8f870a223aca030ceb303b23dc409f8f8301aa3dd4030806b000200247b781df03c23db47bd815709aa4d12030c1d91ee204fc7c180d500c23dd40e085110ee23e1c15b82ab0bb23dec85480650ec21e8c1d4820683b304fc7c180d500c23dd40e081d703b63acc7b78f7b00d60adc3b840d581aa3aca030ceb30c52000c7bf81c10182079c0ec8415274e0eec7c08f7d00de01820f3cf75056e09447bd90a92156)) (q (ReplayFast.packedGroup 6 0x3dbc0218f870b163e042b88f7501363dfc0038f6d04a218bc00787df1ef619d415e8f7681ab00840138003018e035406284b11f05010e7ba80431ef102f60098f6f005e00b4036806f1eee02f47c0404380863aca09cc6831d7903f6317800c808742740038f6d03a6026c7bf80131ede0944017802d001a18bc7c4804300da01bc7bb8f81057e02f625c8683051206342364043800e3db412881d300263dbc08180e50e9e491c0a7815727b20c141848f710e4a3dec1d78303068900369ad800d0821004e04d8f7f000e3db4028825100d6072c7ba8f790286427431480131f0e129c3bd87e70179004e07e8f7b004e3de40218021000642740e080c500263e247ba800702ea026c7bf8f6d005e006c39d81390942126c7c08f8327aa3acc7b8880d0dbe0c14366814a8273004c7c480fd1ef61cec0138f7900860084001909d038203140038f6d039601ac028825101ca1dcc3ca8139060a0e841a381830ae2155207ec0fd1ef107060098f89000e3db40e5806b01363dfc0288251092e12e4259877b1f023e0c3f382068287004c7c480071eda072c035809b1efe01441288f79213a07043bd87e7028612e42598f811f06081e1dc90530815050e7bc909d000e3db40e5825100d601440e0877b0ffe1dcc92f8f7502860c247bd83050086004c7c48175005e006c0108027000641cc7c382071eee052c7ba822f000e3db40e58251005e000c39385bb0b7215c42b98f8108da1194338826d068e0e5c1d78f710bb2120c7c14207800e3db400180131f123de40218143060a3dd41848f7b20e63e1c0138021018a42740e5825100d601440e0877b0ffe1dcc3ca80e5005e081c39385bb0ae215cc7c0868308d9081e0018b9507421a0c1a384d48383001c7b68f7502860c247bd83051ef2010c0098f8902ea026c7bf802f003600840138003092e129c25080c51f0e3e0439d8ffb0d06052e1d082ef0499050e7bc80431eea026c7bf80071eda008401380030272125c24d80c527aa3acc4068f7082733de484e813881fb010c84e8f75000e3db4929809b1efe001c7b68021004e000c24b849b018a4f547598ed51ee1010e84e80131f123dd40038f6d0396026c7bf825101ca00bc00180c305820afc7bd8f7706120d2407e81390306129c25085711f0e3e0423686c30ba1004e127809b1efe12a47ba862f000e3db40e5806b00a209443bc877b244e1f9c0218013082104e60038f6d00d6072c0728251248d026e7ba8eb3029618a409c8305000e3db4017830902863dec04d81d3038a072c09b8f871ee23dbc25d83af27723ddc88692350eb607020a1cf791d66050c0a5862904a200bc84e8207097a104c20e8fe70ee1081e128909d0286052c314902d1eee001c7b6813906123dec1828f89043208a4103806b074640a210ccf89005e1b5410c4207a13a08a4168800b125e1f1a0a1c20702863e0a103c02f092e3b920b4cf7b27963dda0a5c02f0836001c7b6825101ca00bc24b84bb096a12bc7c38f811f06074c03780d50e9e052c20b4139800e3db412880e50272125c25d84b5095e3e1c7c08f8303a601bc06a9246827300bc2098f751d6604e43c687610f1e489c20e82511ef2059e6e0800504a504e620e80071eda04e404d80a303a6072c7c38f6f020604147ba8167087a3e0a0b3cf7904a200bc001841b0c52190412b8f890f6e1b543fb87d709be1aa42e98d408273001c7b680e50272052e759843f27b103f63cb87b1045e01861848252800f00bc0b48f89054e16dc00381691f123de47ba805301fa3dbc1608f7b057e3ddc1a4822f213a0184035825101ca3acc0a5814f196e059c0328f710eb61d843b183a50f721f3c3c988010f461f2c1688375040e09b40c184a1102d052e00381691f123dd412c82bf1eee487c18280030295096600381691f123dd402980fd1ede0b047bd82bf1eee0d241178f79213a0184061806b04a2039401787af0f62497c3ca925d04da060c250867104b10a9e00381691f123dd415f8f77045e3de484e82c11ef6030c07e8f6f020203fc12886290c823dfc15987b504a905a60b48f7884b315c42368f8082d305a47ba41c180ca10742094169805e05a424f84a91f0641947bf4169a13a3acc030805301fa3dbc035825124ba001c061802f000605a47bf862f203e1eb41828cc282d3106c2098629083a1dc2030c007018602bc07e8f6f020203fc128802f0042009c001809b039e070c0e68f871ee23dec8ed8f891d663de47ba82591efe1df47fe841d085241bc7c18f85171e05a403085950705001e08080ff005e07040038f7f04b3479420d4219a0ca3e0a0efcf810c5234ea003c1df1f12009c01080030382031406380071ef63dd407e8f6f04a218bc25482191ee2070c1834219818e4f54829877d1d65077e01380210006070406280c7000e3dec7ba805301fa3dbc035810101fe09440178259062e19c410c8f810616077c27386fd0d02346c7bb8305045e487c3d787b124be1fac92e826d02f60a9a0efc25903820c2c36786d3000603f407f8101000e3dec18b82191f02009c01080c5018e3dbc12880e506320e841cf834707463de416887c50f2a204c0ef430b800603f407f8101000e3dec18b82191f0218a4320830b1efd086633f868304321bf218bc2590382001c7bd810101fe18dc607430b804e) (q (ReplayFast.packedGroup 6 0x2947bf84af001a01647bc8f75055642740018171205a036c0b44171814a3dfc07e81638c523ab206dc00d1ef23dd41558eb3213a013c003800324461eb40028305061248ec06d8f6c82833dec257800303aa071c7c38f71263247542f788730b9d03f6052843d1efd026e052801381fa3dfa006c00d00263e0a006c09b1f0e3de47ba82ab213a3acc05e800d00863dec0528f7f00b2127c24c8f891f0201dc8ed4013814a3dfc0098f89094a3e0407ec43d23c1004e04d8f871ef23dd4155909d1d6602f400680431ef602947bf80590026476a04dcf791eea0aac84e8eb3017a00340218f7b014a3dfc02c8003093a12ac2518f831f123e041609248801b02f47b68497014a3dfc02c8f791d66000c8478f8901363e1c24e84a31f063e0421d9249274e003435b92bb1ee1026e8478f89014a3dfc3638f7d01363e0c21d80a38c7a4f8a04dceb30076028c0528f7f1ef23dd424c842d20aa3e043ad809b1a7502f6003800301f9029605280a3017903f60a3814102990296003800302c60c1483080bd02c6060c7bd8eb31ef23dd415580a51f0603f484e845f08523e1400181d3038a3e1c7b8906f02e250da09bc305000e000c0a781371a89058e0528f831d663de484e8f75055603f40088f8908be108c7be82570f6e1f5c4078f81095a302c0b18671266103f631780111f1102f67bc8f750556427405e8f89095203f205ec0a500223e0a052c4051ef23dd41558eb3213a000c7fe80a5084e126c7c4845f0c5202f47bb8075057e031402b8f6d040e0634037881910da3e0205ecf751d663de4155849b213a109c22f86291ffa3e2420280a5000e08bc05e8f7b058207041038f6d266a01cc03b8f6f1f02073c0e183b91f0e3dc439d8ceb181e027433887bd0fda09b40bd845c840f001c00181cb03a607147b78f871ee206bc101c581032107067ba806d09363acc2138f79055642740c6c04f0ee902f67ba822f00da126c75984271ef20aac84e804f000e000c0c6880124ba1d6c3d8806504a6053c18480bc831b3acc2138f791eea0aac84e8007000607447b6818304a648d43ad8e7b00c9060e0e88f6d060a329a0b5c2a9209d058e22084810a01052e213905482871304216847709b60edc82a86910eb61fa422c4121a0f63dc2082c7ab0ec5036e0a78144814b3dfc7b987dd1d650276155909d000e000c3af87b100ca059c0a793d9060a051204dc2ab213a013c3148fe71002127c31e8f8880873db40e88f908033182c313401189821a3c25986df1ef2427400c8f71008602bc759804f1eea0aac7b980111f0a058c04e809b00ca1b2c3ad87630ce21ee43e593bd215e3ddc7bd906725fa3e040138f8680233acc7b980191ee20044155909d000e000c0528f6d02ae48f4947800925a902f60a38f6c8023001c0088f87001e4cec7b6409b8c7a3dfc3148eb31ef212cc00c8f7505563dc484e868f0982058c04e806509ba1d6c3b18011246a1f2c04d8f8704ae0e8c1d283050f223dea021cf751ef200647b8909d0dbe1a3c260800300a60aac7598f73045602f47c2816326724a3c182875b0ec61ee491a87cb04aa010c85786291ef64bf41348f871eee009c2478f80817b00e415580191ee21b7c2598007088a14142e985eb1f0e00440e480bd1eda3b5491e87811ef601b403581971eee03569f28f6e817b001c00180a582d6051a04dc6d705a1010e34782c1215e3dea00cc0a51f0a427436f84b3008600647bb875b01363dd2052c0e10dbe12cc84640199d6612cc00380030a7e027400c8064813b10bc2148f7d1efe18f497a409b800e000c91a910d243e18a418292c91eda0c247bd82c1075e1b2c33882b080873acc07086df0966000c03a82bf19724ab402c80231efe026c9ec8065254e010a04dc4450bed010e1428f81091e1a0c3148c0b081d00ae280859b0a0900a60ca8f6e804f07249f74019829e051c9ec4011894e3dfc21e83c2801f3dc47598011001e3de2008c0110027001c0148019005601dc7c084a11efe18f421e9014801f055c04e80a3000e000c7ba880d1daa008c1828f7b00ca1e443b083a30f4642042e9800e80233dc47598f791eea00340ab809d014602940038003101a3b541828f7b0f220e8c00785d326c2420497e87a30c520042007c73b092e173a006c2c11eea3b547bd40078006009c010802f000e3db404d8f7f00263dbc0818105001a125c25484a70942126c7c48f871f023e0c2c5846d08ca19fc37e8735239e080c7b8812105823dd47bc8f7b1daa3aca006c0071eda09440728021004e000c0218f87001e00347c480bd097e031406a93d51ee23de4759815701d50356007800d1f1202f40218f8701aa3dd404d8f7f000e3db4028825120a63acc7bc877501b61f943f392270eca059c09b806481b7026c7bf9053001a3e240218f87097e004c7b7802f050a102c7c083b50b1611942438f7c801b3de404d8f7f1eea18bc0218f87001e03540038f6d04a20084013800d038a3dc45328eb31ffa3e0a007cf7501363dfc0038f6d04a2050c127814b1f1218bc0078f7b057a3de47bb80db221a3e0c3db87e727e218ec7c085cb1ef9052e7ba80071eda094407282c1057e3dec7bb81d106124aa20a1cf7500863e1c0098f6f000e3db412880e50b163e04037824f02863e241608f7b03a24a820a1c24f0026) (ReplayFast.packedGroup 6 0x4544c7443f86ca4c0a21ec36906ca298a21dc3d9099a150429685e3033e11fa21bc2d71045107e74985451c450e0e1c18d37159207cc50844139d2622c456f441192ba29b40ff8a86881f06645fd440d83f62fea205cbff184d10261b49270856f1bd437d82308207040c0c941238e0a1c04642411b8236048c0194061856e01821e2c0cb158d0ed605f83b4830306640c04141836e05021e1c38f199d0eee9038b548773033492543b5870e1c7a1d0c155182909e613c8b16873f2214330439d81ba4d5201dc58b0075080e0f180f70366080a009c013083e10a421284211e9d004e009839d085e10ac7ab439da32e10c47a64013802646621c1c38303ea07fc53b438392d226f20b3c50b2856059c2bb4349858a1a6436c4319821e404218bc5c3267d0c2e0ee9286860f0fe482342fd9aae201c8de40138026469a159c11503450ac62cd83f8854f0a9c753869d1d550a9e34986971d49091e7548eb10d223aba01fc22b00a60a4c01f80690f5e091c3b487570e964ac47e28242851f1af49a642858d161a1415f86ce84f32c344e4854b1ab509b63fe86611bd5074e0e9828f1f1d09a6195831f025d09667ec83c484af09fc11a425385ae0bf2128c365240509360f99208845f17f44164219845e150c10c824d168d093e4688b0084531a3c36a8228849b15141a1866d12e108be10c8b0f0cda228c59b4229910e1d1210cc5411651081e2868d6707b636c20f3c15702b23b2a0efc7110b7e1b1439e41d380f20a3c83b82932111073e1e2841283830074016812c831f02bc54a418d9752060e5cf83e11741025e06e809682e71c443a04171a5d21d020b4c4ad08c9059e23885dc82c701bc42c414d84c63b4a0a5c777181e0d620a3c0f70321050e02390328283037409fc047012504de1e28416802300449d0830282432dc461840fd9bba379c4688c6081b709dc15140d5824a4e6205ec6af0e7d0296359931c813f2e5c181409d83e60eaa032c7031c5a02744fa80650aa61c8204ec70501370cac63b40658cb235b202dc02f003e04aa02cc059154204345e44059821e0444521404f96d62d742688b268087010c2a585511bd5010e71f85451be900a601489fc8077078c13c4029805223a44f440298a862792009c41f085a3d62008c3ef07ee14ec5bc400f85ce0474181400d80722222005c2770d1500260948302800f26444d7836b06e226a2001c0e7061220ca000cf7503ce003400081730002003407180031f02001c0094003817a3db425284a30005001e05e8f6d001a126c25484a71f064f54001cf89001e3e1a000cf75000202f47b6800d018e02bc759800700063dcc11580110eb61d843dc92350f46094c182800b1ef209a47bb800907460ebc7b881c51bc648f40cb806b01a9002675980031ee608ac00680c7015e0004008875b246a094c182800b0f723de41348f7704aa02f47b680092772344c0e58f6e801702f47b68f73045600443ad923504a6000400680c71d66013c0ab81371ee220041d7800a80233dcc7598039017a3db400680c70162017c9ec81571ee24f54014814b21363df2005c06d00d6002c7bb8f6f1012094a004c0bd1eda00340638eb300da01ac04f8f771ede202491640019ef200340638eb3009e02f47b68f7b03a2002492e87b10f1620043ce875b000202c40088f7d1eea0c2482487ad02ce0164314805b02964bd47bf40119d6600ec008400980123dca008c00d018e3acc00380030052017c9ea8120801301bc7c080bd1eda3dec0e8800d018e3acc0048f7127aa3dd4184839d0086004491a8f7d0eb6110c831904c80133acc00480bd1eda00340638157091100060008f7480b302f47b681d1001a031c759804f000e000c9ea8f711ef249341d2881f1ede063c6f14001817a3db47bd81d1001a031c7599049060a02f47b68f7b03a2003406380b11d664f640ab8f7127aa3de40088f7d26ae3dfc213818d0002002c99b8dc0802300ec014842d1b9e1d6c005923504a500360528f7f0136003425d813f1f0d003604d80111f0602947bf80591eea3de47598003001a3db40e881cb03a607147bd8f6f1f0e3dc49e5807323b63ddc7c486d500ca053c09b93d9103617b49734065814a3dfc7bc8f75013600347b681d11ef6000c0e58f6f00e601640e98f8723b63e240088f830daa4f2c7bb82ab213a01943b187cb209e3dca006c0111f0600340528f7f00b23de47ba82ab1d66001c001814d028e0c140a780650eb648d490f825304ae3ddc002862900ea34ec97a80c51f023df415f81431f1101960088f83014a3dfc7598f79213a00a40328f7d083a4c1a04dc0111f0600340528f7f1ef23dd41558eb3213a026c7be803b085a373c7f3806f03bd026e00680a51efe3de47ba82ab1d66427402783bb013649740378f81013a18a47f3841d23c102760528f7f00de3e0425a92f4813702947bf809b0826026c0088f83001a02947bf8f791eea427425e84b51f123e0436a806f082e18a406d82291ef5026e7598f791eea00447c1875f00523df40528f7f083a10dc04e4029807610b482a4011802203f40528f7f02c6026c7c08f89014a3dfc257800300b203f40b4814127963ddc33a8f75045e00347bc82ab000e44343d787b724be1fac3eb826d0d4e0d1c369850108de116c2b8817b005105a604d8f8100de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8e67a8057197a35742d18a8102f210fc1918c3e804f099402b85a90672168c0138ba51f262a12013c5a30672009c6808baf151e045422e80a913aa0cbc6264027867211bc33f81790a163ecc2d3935d0532230434783630dae1b64938834f05522e344468027075519fe2d18a8288bb07cc22e45a986722e1c2d481150b46299a2d4c0a9065a307a132cd7900ae0994227859b064e3c2c390444f889631021f1c5a315090b8618e859b0cfd09966ad805704ca35fc6c1844b18861a041708ba485ef01e4224849485c30b842cd8303089e35f2132c05704ca32fc17b8da31b3e340c2d483e3189d16a616e8365237a10fc9fb825b02f22c6444e8a9085ef0bdc645872085ef0bdc38e872115723d1a17bccbf00ae09946b885a90d061c4c28582f68d071a043478aef063e2f846a98ae48d031804320d37f0e3916a622585a88c033cac29287208b53166c54b872084cb09946c1806515f61c6a132c0571ae232fc13286010c82367435e85a88c83166c3208721105e3cac38e852526fd190639083211e15180665f826500ba368c68183e387c616a6389850b0e7a168c2d38fb315210f8e3478aef1632023c1528a9100f20c7c0bc937517610bde39e85a70b463ecc54142658a16099417b83e31a061c14645871a87c746f412d844b1e6e367217bcc49051e1af422482678aee169c7d142658a1617f462082dd259505ee15e82330d06395202bc17b0cd2015a05cd32f017236820bdcd4f1ada015c6b8817b04ca35946b4845100ba358c7d285a70aee1b9438e426587c2412c6cf8b03285505f6228922482f732fc02b817b1ad201746b18fa519fa21cc30085a708920d8c12d85770dda0d2a0bdc0570ca61a02066c6f10179015e6a78057019a412c6ad40cd80ae190434c8d6505ee245432b8d9a80af190434c86a91ac236546bf84510a16365c47888ef09ee472c0bc817b02fa169c45b8a890532364c34780570b3a19dc13382651b0e181440185a926ce2b5c1f180cd24611aa66648cc5209632f234ccd4f1ab6190435486b707c23e7c34c8d9e8d6f36546cc8d971afe114428584f702ea05e4544859d1b0e150ca00890926ce041c0f686ab80f206fa354ccc920963312353d1d10d091a667b3882c816700b405946838de60f2428693328d0335c41f08675922a35ca320c6810cae353c34086411ace32f433a833f19e919d600b8d5d0cea16946af84d1177e46fc3478b0f23fe0a64152836303d20224341829f096e4f2a341c68904b64c2c19c8ba08ceb16741a18a81138e05e40f9843f034630fc0868323174119063408d710c8219d419f83e1122a33fc1968f35189119061f086408d0319bc30886bd051e47447b5467f988e500c6c3467587c20ce448a8b15284e2eaa330c1150a55190648a8cc68c7701746b1463781be14022fbc893003117be2c885ed868609b22f5cd6909c636622dcc6fd0b6b005c96245639f4e35a22abc6bd1b6904ae01d86848173185c6eb40ab8d7a3e8a02bc71102e61cf41b1868f06961bac33c4023802e04945d640179b2219b400b833d0046167441d40238046005c02b8879112e16d4424832504be22ea02bc0171b220c9438e87050e0622d2011c331002d008634e83ce802f00842ce80230b6a005c01087190b4215a2011c023002e02ac48d85631251008643285b50046005c29f80ab1236158c8a580570046005c055891b0ac6008429f80b91216482c48840b98046005c055891b0ac614fc494810f270902ae2da85d31075015e00b80230b6a155a011c021004623cc00b8725004623dc29f920a8043008c010876d002d008632b865911ed005e011801712421964473401780ba24a4336805d0b6a3edc19c883b0b3a223c2da88310b7202e405580570042005c095445f86ca31ec8de412b843a2174095810d08be308a2dac32b0b6917663488be08ba31a3c57745cf86c616de1148bbe811f023c15245b58b6a16dc38e45578aae20ea2e5c2e311d9170e79d8f5d1e8116e646585b90cda23722dcc8cb00ba196446c45b78e0a22aa2c5c6850d160afc73b42b7857a0ada2c3c69109b21b5a0cec38d0179066e2c3819d0336403a2c3c00103323ef22bac18d179a0f645dd455580fe0002288c6fd0a1b161c25b83c8804f17640134029808600a208dc11b0a7914166578d4906ca33ba273c73f0ba104ce099862689bf124c9aa44b9801612e49b944dd8182119226dc4fb0dc107360e681cb038a074485d41cd89b6070c0e6906c89b738f482f449980ea1d1a013c49901b2009c971445b815a0304282443d88b610f453544d988e219da26ac38106b112f67008b6481a331944cc854b1905017e01b80d102ba017a10cc2191659091e153824689772f5c4fe8d790a9e38fa25ac1cf0c8912c63838ace895f04340fa9208894f1514659437b895e129c1bd8bca895f260c4c58541130912b60bc843e89531abc14c44a78a9e15145d0449f8a1605e49ef85290bae482224ec449051d11660ff84592405126e304862688b31e7c2ef40cf819e116224bca67021a26aa244c17924e5121e0ed817089033b640ad8fee88e70564766445f83e63e34768445d82f20aca22dca51087b10f453e837114a5016602c89e7022a262222cc47309321d62222c0dd0439110e2858ec6888311047ad810f021a2f52220c9f112da) (ReplayFast.packedGroup 6 0x5fc0d4810d16f907f60fe89950646260a0fec1f3107e07f21cfca870822009c0bf84d10b3e29fa1bcca89139e0ce41968ba904be311a0fecae504be2bc20eac339001b1aa40068da31b1a27542a881fc801b094417086a90cfe0e7c006872709760752006c221151e10441bc866f0c5243c487d91051e320aac11582cb00190f9e1708a8284a333dc1f3834307ce0cb424b86a905c2009c1288593087d0946533825114a9125e19c83e6887f125c0988365087e0eac0bc81f3139504c64ca813116dd125e5c38c1f092e02a21f3cd7905c21aa40138a831aee1c8438e86e50dfe32fc6b78ad503f648042c983631ada08a47d985d50dad0de6548895d0aa22a1a09dc1f307560d8c41f91ff11822c4c347813b1b160f3c12d8b310f12311412f8ba683fb1c846d141d5868e1c8447c88f513ae363c0f98631241a48040fe83ad09961b540ea82ad07ce1de45d887d504be0de21cfccf7004e0e7c17085610ab214fc6b781fb0d6915862ac85610a7e2a1c20886b58bbe35541d5439f8a7e0e7a128c25106ca0b5c1d582fb0822066493846a98b32009a10ec0b10182087234cc0170e7d1a0e10a820b23ae005c0c4835c82b31a0c0ad81591e2a3c442388f168d071a0c0ab8f511ec611c47b04683a21e341488d46818e823a4439f467f9b32361c7e187208ceb38341fe4251974e2dbc12889828c8b39fc88244b58dee1bec25a42e18b42009e013833f05c2356a31dc1c1060517a62f4874289330e0460889370e7d03362c4819105e2345a013c0cd0cd2009c0668d690ca618ea013c0270cd2033200bc0170931046e00b811a813f005c04f430d802e0c32008c0170021029600b80a48bdf005c61b45ed802e4df22dec0171d1916a600b8f1c8ac7005c616437d802e0df2291c017172d0bbe00b82ee8a33005c4a844ef802e4f2a221c01726b10e2600b8a64818b005c0624033802e00ca129c0170a3100ee357937304ee1be4378932f06be00ec39e4027819a094c4538027071235e2129c0cd0cd2094a1c4d20b238635cc4998c40819b03346ad433583fe05fa0c6c10d1e55033667b80cd08860e241708d71068606320bfc5e102fe1b5a0c6c221025e13bc4e481f3021e063419a880510a616545d24335974e02a41968c44831b0fe48058335100a0632277ca3d150e20144ae4389819a0b84221859b1ae20e241a18d4f07c213bc3748af50c4513be293852b12c2045408789828713009c1c483431a9e08bc13b8557166231244e8897317550336170859d06860332253c6911aa503362d1826d0199110e19c82e0880f0f844e243e783f60b8c41f8b19208609dc12d83cf1b3d0d362da937285c30b84129c0270b3635c46a78389069a0f8412943e383f624221cfc7211af1015e6d18d590bd6015c6c743899a9e412c6ba434d9af21a045d142538cea0b8c38881df0d7a184425a4027804e19a41294333857a02f217bd1e10c89009e013859505ee0cfc12940cd9a9e35dc0668d6e85ef35dc129802705ee169c2de83331a9a357c2f688388667094c01382f70b7a169c1998343073d0cce6a788391add0bde129802705321a3c2c882f71a9a2efc6af42f7804e094c2f78027197e094c6b8859111820d8c17b8cf3119233ec1f08ad710722424293852d1006035c0e486ed0a46128c704834a85ef009c65f82531ae216446a788c106c60f84293852d0a121bb41a681750b1e11242cb83ab10060664543425384a60b868018d7884a7164401340cd907205fc5df405789a2467a013c0570cd2009a02bcd5b00ae1a6417b8027019a360c9058d810d6a0e148e18c42819b16a41f38057004e0bdc066838905c2094c02b802705ee03341c485a907ce0b8428583e3088628bc0fc8a3c85c30b845488d8f094e0ccc4eb42e185c2101c2858443a38613bc7d986af0b4e482c33f4407863a1b12129cd9916322ec42b1823d04a50f8e20393fe87131a0c66040cd85ee009c02b85a3019a1a641c48d5d197a35846b48a81270613ba1c4c057004e0bdc34c85a30d520e246c1859b1afa482c6c086b51f4a2524370438987122a441f1844317610f8e199859b13ae129c6c7438987120f8c28580cd09df13bc35bcf211f650f8e19286c487131adc2cd83e2819b005ca0986af0dc213cc27284830712033434244ef9f66169c9058fa51892366c16e870509dd1b168e18a548d6f3664544859b1b0e129c4e7833320362ea2354c05705ee330466586830b362f42341cccb0a16168c53382650a5226ac08a8333170d0bde02b802705ee33d42d18a810d061a662cd88a68d0735a42cd8d5f03f6177c2d3920b1f4a358a33fcfa50e7a1c4c62445a98b46015a1f1c9471b0d0bde1f38cbf004e015c17b8d8319f235f41f1854303f6177c2d3920b1f4a360217bc8a70a16168c2d48d031522363c0bc8631285613041e6857d05ee4d8a2d4c5a30b5229b40bc93df0b4e3e949058cfe8b53142c2d1942b079a482c2d484c10cfe3ecc31885a71f4a362233fca87151622f42ee45a98b4616a40bc8fb30afa169c2248fa5092a3f546c445a995161ad4370445d8c2219121f3c59b00ad09962a58cac804f099419f802686472d7c4b8402784ca015c23780271aba32f46b0832317420f9c2d18a8087cf0b5c47188e502f20d341b188c10cae169c6b18fb3122a4eb4022823907cd)) (q (ReplayFast.packedGroup 6 0x2d0a455ca1503f62702452c77b01f5228e1708d03189e0dac6d24897800e03ec2a9872101f5223e8c98f49084e463a446cccd1b96093468647ef8fde3d22444c415200e4e9c0618232910b2ee43424879815a21b62c988658322315a42ecc2f25ca0d6a42ccf490846463a424ca25141626b450e89e3218a2602420ca470a51118e36084630d0920f620d844690773a8c3498e9a8d1b185c34648359c0e3744743822f1d1520ce5108e190a8a3a2a20fc41f144d12c67538e7d1d6212c474948319bca3a7c753822f1c4520be1f08e22904739d49ff8e1890172e1472e4809944a28744f1904b13e11fce4048caa8fbb1fcc3ee47e390163f92215c7e3085610bc218917a88573cfc2158f3a8fc71f8c7a0481f823a049418085ed0df91fbe8c9842d23151f363f787cc886710cc2a4855315551fbe40f87ef02a220ba40fc153103e208a417d4051dc1208e80584232019207e0ae81571fe2108c7f9478d87361e3240dd0ad27a23bea01ac03516cd20667a09185084e46020f3cf9903ce3efa02bc2e109fa015a40bcda31ab213446c7480f8b42168c1fc480d93aa271426889cc8a2f1bec28b8379060513862e3880709c246c2405c431084e3f8a403c8071426133c4ee48099d5e2b6c67684891cf11f3657987cd1dbe3bd2403c4cd09a62782400c01323c218f49a647ff85c2275a3fec0190ac64c5a3fbc01305ed1fce3f98f2f085e45623f9c43108563ca23f8d1b51bca388c5958e92873b0fb41ce82a4820b0414408444f889e275a3f6c6870d1201dc2da47eba30e45a489090b11daa3da23f4c04b0ba91f9e7939145084e45021ffc04b07fd1f961fc80128fc73ba48c247df89062d623eecf3122b610b48b347d99e62458c21391668faf00bc00f812c8fab02bc05f821e806b2cdc7d08b62800300dc01a80008f9f106400947cd885a108c85247cb9c7e153c4fe47c5a6324f8c14c47c39b9a1d023dfc66300191eee4fe8e3f03ea2aea3dcc4cd1bc91616420883d0b091ece2698fc88f03149c374861e881f102420792748ec73bb438e412382461946328871c8247112c3b181230f021c72091c59d02451e063738a591d72252c63247638b32048e09186cd88961eca091c59f08961ecc22585a1024630c2328c7810d99048e09186510e3a1bfc709876318aa29642688bbf03f6480436e87b786c608a2328c71d0e421b3432891b88f6b112c2d087b38eea1c821fac6e90a550fb618183f50df20fb21fad4130606027c37c83f48f630b943d447ad88a20ad23d5d4131e5a031215ad36b244a4d7c15a88a48f531bd475e81630e7d1e9e1af8d2b028d1e7e12d8c6e8a470fbc291445f88be4eb21c5c00d1ad50ade3cf8fcb120634d20fec38b03f9058e1a982b68007014c00140c9806a032202ac05502c503be0778fec878702fc1e1477d85721df23a8c06f0ea11e8ea0980108b533a742d4479f94e625940ff8ac48f3b133c8df45439562150c54f44b58de612d23cccd2b148902ee84b907f2126421c77d82ad045602ec40846d5a33e45f436a91a48f2b0f04200c04b080102ee05d82548f270f7c1ed89d88a2b1c4428a47818c9a1e023c8c6fd078214cc684478f889646e23c6c5470aa627ca28ac30d0a291e0618f87808f171e2c6bd4781866e1e023c5c5471bed1e0632c878105c21c842a9839b13fd1e0618f83370cb20034390855308962662132d3870e361b9438289a718ea099453141738722319c0b94487890e1d023bdc7210e3a1c1470985511331048e091871c8e9f1d3c1294779870205ca2a5c54b0a8615444cb477598f2150c63247718eea1dc45e547758a862f1a3b8c54317b51d9605f85c88ec71c146404761943e267c1b589b88e9f09cc85c47478e2e03e213ec4c30f12061413e80c48e77150c6f8471f810e0a92380c01d1aa11b664e18c288da31c6c366c7030d99152e4ce854b18d10fae1f883eb0a4518ee172863a8d9b1c1463e46c787de00ca362c175034d1ade8b5836b0bae0eaa066cc110e7e078c06646b5825e0002354c5530a8e27aa33fc0bf1b5d18c63818bde8bab03e4096439387261aec7e7456185d22f122acc4fb09d64cd2279ca7503e607ec50744e589e613940624497872a125a119c2330d11145612986fc89f3145437e44e982f213da24bc4e909f2031221fc39301890de60948378882338540c843e79c8215444ff40a181420a6a1cfc10f1f39064e07b819286f3047c019432381ee04b218ec1f311310c6e1b88a4885ef35e4170c39b001a112c628425185ee4d320fec2e903c60d6a0eacf3d063504c6357813101790036006866902b506362e4817082571abc05e927f0dea1bc4095835a82f703741d8415b9af2003402e86531ae504c60bd80b8804f074c0ad8eba801b003419f800d067a003401383e703aa04c44eb8bb104be0c9462741318e3a1b9437f87050b2606340988cbf1822169c2278b570af104c635b8130831b2e940c689ca83ab35e4006871d063a38ba09dced70e7d003667b800d068604ec6d1800d08960cac626413b87ce003401385990656113c6c781fb24020d8c227859f1ab213445df88350bc10036170800d027627545478339175e097c1968c4c827707541708251001a1aa40138379073e195c19681fd0b3e0464152829f00f2096c09d89d11da6274a09dc1f30276) (ReplayFast.packedGroup 6 0x45dc1668f4a83cf048c0f340e78c8a0cc407e81230672091c073829f04b6107c75583cf1d3d107e19883390c8a03f4073829f04b6048c123841f1d5e0f3c751441f86620ce432280fd01ce0a7c12d82e30246091c20f86ef0eae0cc409188d1079e32aa3abc3cf1d491bbe74d8c631941107e0918d47178a350a073c123048e039c7538d49195e210c75840e781ce048c20f8eaf1d522db46018d4a883f048c123841e8da323444d28b01096307cc41f441f82461b4419d8aef049d0cee6a3833b161503f607e864506620ce4258841f0daa1bbc3a7ccf11a963cd465846ef81f638046a48caf1e6a33ba36acd43194a3cd467444b1867203f43228331083e079e07d81e70ddd080e5b18aef1a7d079e07d81e70da238045b58d49195e117c67740fd8232080c2d08339083e12c407e8e268da3350c753868b994a13c45b2463f85c63c7c092811d004616d412b44b186620ce408c841f096203f69cc833106720464101841f03ce191408385a301f912c659b8e2318e613c468c441f8c8a1d8a205cd4315b20c7465243f5985e315c0f2835a84070b8c78f8645066e0ce419893990406230c09485b504ae094c5a14203a732041c17182030b360fd43b18e2701fa3a8a1fac59b020e1d8c20581e701fb03f4753822f1bc903f620f80fd07c20fd4416441f9a8608bc6864203840625bc3b18b6d1d6220fc6a54203820e080c3b1840b0c7e12c420f87f510661a5c57789c10a8a34e2258c8310a5a0f1c1f08697164e2bbc6864203844221740838595040615a401486d110161fac41184b08407319c1018c568c8b1964004463f856e328475188991a7d17560918cf11a9632c45de91bc8a4707cc51d40e78246039c6508ea31f5e34fa24ac07f052d10f6232868a886729a44d6809d197510b62058e268857312c296840b955631cc68c831d13e1002619c80090cdd017e9d392eb0d09002602f859d0011079e5b181e7077334fc650836b1d450dde6a3836b19550c36061827d06ed079e74f93db1a7d05b650e8e111ce232cc56940e790763a7a02fc05f06720cdc0b6800880bf00241988339066e017c2cc81e680ab3d248a99175226e40fc84b919121b2463c06980390556039c0e5805483cf166c9cc82f7081610f202fc33106720cdc004859900bd02ee0f394170526191202fc05f07320bdc20583ff0a461f5c98682f707fe09e405d405f87fe0c04083885d00be10b42cd88b50e9e0ee470e8143061a315c0ba827911de456c8be8f51227a427c7ef8ed5034603221dcc8b507fe041c3ee842b00260aac31c863d0c7e40142ea86fd008e14241dc8433092a28744f8885513c50ee68cf913d1fbe1b541dc919c8e9f21743eb81191002050c186930d0a4609e48ad8749213e0c2458044e1806a117422d8748892b15247138c73063a346222ed41703ce19141498b0114762c2c18e8b6c88b728741ef89f0885b1ffc4518a91013a340a186ca2d04fa140202fc2e10f1a1c82004c339001219ba02bc8ab12d900fe0fd8a1480130ce41988337001218a42cf803f0b4608849cc83ff05c615bc785859500ae017c516827d00560c343ff82e11522340c45883aa861b08841ff8f0b0ade004c31e872111b2090c15b841307be1b52121d10f223a10b478c405f90ba0d6c7a49097221203dc0c8815708b61fbc3ff405787fe15bc1b188a306b60c8c07b8191008e116c24a91e1002500fe785856f05ea0bdc2d183990442102c8a99175221244dc7a482ab045600e412a87af246a00fc3ab875b1fb6090c02f8eef051640fc0ab921701ea425a004c339066e13f40048f0b0ade0fe402b8721048b1fc445a919e81770e6420587ee8013168412288c309fa0ce4198833701763c7c17193990012048c3a7830d0ada1bf46bc863f0a76004a05dc2210516230c27e862905ea0e6417b88970ada12ec0a480bb1e92464c8848157100d09161988339066e168446184fd044211740918593048a0b8c9cc885d10ca319c2b684bb101614ec6bc881b22423da40ab84e0848b048c17b87f311e23e7c1ed82448d7f1f8c765445d8c2213f42c9845d05c64e6429b853b0a621bf431f87f688bb184417b88590a7614bc18186f50b163f4c8e886bf08b921661cc856d097622943f746a9a74e22240188884880f271c20389ce87ff1f5c1ff45238a461aa442c4523a3123d0c214918a87ef0fdc29145338a662d0a354c42f08423d1221ec3f90d520bda205c43d119223a420546a987321aa4477c56b04f2462a354c8b511de1aa413248ef8f260f6c2a9844b11dd23c66ed8e9f16c61e7469f48ef8e423182476c71b1b8523a60878006848b0914666427d81863f020d5c2e31e3e0d6c13e81b10356038a125cd191c4e3ebc63941b383660d6a122cd0d18c22c9c81e8de0800b0914002824a91cf02bc05886ce910b185c442412199be04841b88b711969236670388d91bfa16ac71348e39ac635a43bf8c3e91bb4e1c6cc84e30a59236668c8e2722d631ca45dce071c4613446d9405787f2015a2a3ce230d26389a205c40b1192151ca1148b5916a22ec70848cb8e1631822a3c0fb0a8e23266698b3d06d20dac61048bd8246091c7548d431f5e32923bac44b0ee922ee1ec83df1bb522d61ed83df1b65205e8da88168db3482c36c48b183ea07cc69c48239c02208a356c5b50d5a))) (q (q (ReplayFast.packedGroup 6 0xb419c833701ce0ce403183310042002419b86530066339464d8d391d0e3a2c22f8b5c806734a402a810500660b7438483ab0e5e0ea40ff820103e2380c157884b108e029c18880ef2605041690189ac80c700b419c833700c6039e2d080288067480c515402d86720cc40108009066e00b4335803280ab30e44d29203193500ce17b86530ec603ec0738249103a0562016c0090cd60154010833100120e6419b833905ee1aa401680fb006604142c9816e836322c40ca81ff159505be2b78159231e454c447862f0dbe4652019c337067212ec010802d00aa0024354859f00650566510840b1d5100ce19883390066008407d82f7066e0e642b788d907be462c246888e820b164c785402d8672015419b859f1e163be2010c0090cbe0024335833900aa00b408c8331024604142cb808f0b3a0b8c1529399036205bc62b80c108d20cdc9bc81b7053e096c1fa8f0b0ade0fe4394865d02b200846ce8fa11c3105665128d9f1bc2056440d416f9d36376c74b8ea3191239c2082c02d27320a94023833105c60414461816f10f2024a125cd4715b623ac747416f8b3e04160169399054a011c082811900aa0cdc19c87d7025a186c3a340339d0e32847518d3f153a39c2016c0090cbe00b4575802d0b4200b42ce8337067200a4004866b0065052e9ff852d07c2372a019c063067200b42d1833100aa00cc347824b0296138c29681072731052e74b8ea30772484a031c0551df100ce016805505c63c7c19c939901aa047431f85b500c61a12016c05500120cdc1988033005a197c0b7402d85c6052c060830d005a21b431d416f82de00cc19882e300121acc3cc827f1e3e0ce49cc88c30a2e04a4356416f801219ac0b7859b0b220ce419883372732041c13c8265049210b4271842a8493287469f8ad3077202720b7c339066e15bc01980090dbe4e643eb83ff0492004c3bd8d7881cf374454d92011a19018e38b83ca80670154198833700120ce4335865f0066018c2cc939905c618ec24580e701ee1f6a031c33906620cdc00480550cd6197c01980630b260884091939905c60fd41ff863b1e1615bc2458323008e138422e803912e1018e19883370672002402a866b0cbe00cc091939905c604dc016803110ca03042368062826f122c073814680674e6417183f50066166c2cc86e1013217d41ff85f104f2099401c845d130100ce9cc82e31e3e1c5c0b78033118604a42da84f88067165404c8717026e15b425d8221020e0fd41ff81e712de093c2608721006505be171871727323c7c3d3827f02de169412ec8c30252145c2dc424f80262374471416f85c64e643d3827f09760fd478f816f06f21b84260849104ca00ca0f3cf19220a448c87d9117221e1e84211877c832b27044588a7a81cf02fc1418d2a80c715b425d822107ea171c4059169235a46cc890914921620ae403784a5247a3da202ac653001100ce2b78f0b04420ffc007803300731d2405d845b13ad00ce4c0938116b9003e4e080bb1615002601983390662003c09180091a923ac465782471f5d00261988339001e048c004803300721d3c19880090672003c09180fb00c500e609180fb00aa1752004c0090cca00e4198800f02460ce4019824701ce3aa47578aef16da0a7c0bbc25b1da5039e19883390012003c78f803901ce168406a9399023a17b40198627079a048c1238337117a484c1b1836b0b96313c4d28c7306823242073c039066e0ce4198800f0246039c5158ae103e63abc01982471d52180c41f8b6d053e096c33c410584e60a7a07eca2116ca12c456c40e7801e0cc409183390066091c01c82e301ce0d8c1bb836b06b2329412d807c81cf003c198833900c700cc02ace01117900e6198800f02460ce46a380331a86180c6a58c390e121a4c171872f06c60d6412d875480671934004400f80120cc419c8337003219940198399001e00e45138d49195e3ac407d8cef05ba2fec0f98adf0b4201545b5829f04b62d4202ac05504b609749d1931680ab0b745a8404b8c1608d43fe400f866200cc19c803901f6003c6788d4b19620b749ed8b6d053e096c1a5400f86620ce4019803901f60024332864d0032182c7e883370096003c2d083f70a661e8c031400f809603ec1cc860b00be3f4407380fd054a003c04793a301160fec14283bf018205142cb8195020a15ac13c805522a608ac89b41058e2e207a07ed3db0979039e02580fb0c16018c15293a3271a239c9aa83ed0e2e1fa2031d3db16ca1b4451d404b81f638046a14033801200641e6866506620ce419b80330072368c5138d49195e3ac418e8adf0b2e168473e83411c4500e6004864d0ec500ce00480192732012c30582e304ae0f347e886650c9a0ce419b87630072039c01983ef1c4e1f5c2cb806281cf0f3408f91f71c4e1654031caf7187900e619c80090c9a04643b1803900c62bbc19c80090c9a04643b18039049e2d92031c6970d1500e61988339066e002432680190c160b8c12b87631fa2350c38386970072165c2d08d3302ee346201cd39900960b8c397836306b603dc363832280130cc419c864501fa048c12380e701f6002475392131d610026322833101fa048c19c824701ce0e6407d813d0012079c89c828b083a0bd4166917722aa3d2c1658039020a018a166c33906620bd46a38d3f079e) (ReplayFast.packedGroup 6 0x7fc09c41ab845e2d8a09cc5e3107e013a07ec737036503de78f80d5273204742da80190cca197c1de859d08c64e3427e81aa809700449cc82e3063e001c19b833900aa0cc43d3827f009603f43eb813901ee1abc370873d0bce169207bc0f7106103f69cc82e31e3e0972025c01127320b8c18f8007066e0ce402a83310de2012c3eb813901ee20c435786e102d21a1207bc3e902b20d8c1ad80f70322319c3a1868f01fa080c5778915164e0f8459b4159a7b60b341d5413980321994684404b863e001c378801105c64e643d3827f01320cdc42e8f1f067201541988379009604e4357866b0dc2374c2cc853b0a6e106400689930976003c0f38021056e13cc40e89e28273015419c8331066e1664090ce5b01c734a45a381eb237d012e1f7801880230c7c003833706720154198804b0022038c1808127024a047418e803302ca20c41fa81210dfa18641fb85b500e2237c17b88828243041c01988310a12476401883cb02721a3434781210b3a00a2090c3e915de14a459b40e380aa0ce418f8007009600cc00883030b420cc419b80e30cde05640908e5a82b30b9409c86f90d0e1be41dc41398502141c05f80c30d860efa090c2e705ca1be437d81210b3a162c3f6856923a2158c3479415088d04861728281017e030c2ce818c81c70c7c09c800680c7048412640118662015418f8339066e001c025803300c6041c0c9830d01320c04008816502b218ec3eb91d907ea1bf41fb8d291d76074c071815705b90fde14085070f0e02fc06183bf89ce1d120c9cadf19de289c0c98d4882b3018c09488c30662015419c8337020e0c340ac8d290ba21fb20acc0630252230c180804b00ea16d429886fc8243008416e406386720c7c003804b006600441988055066e0c0c173806300bf052472d83e9049a038c0f683a500bd038e9ed8b4680c70c7c00380330b320ce402a8e5b06060b9c18f833702920cc4110833900aa2d1c69482c927b6017e12482dc80230064332860b00be00441808790802317dc305866500323f4418f833900220562025c31f000e0cc41df86f506060c7c00381650672015419b833101c6049c08e804b0242167403141218dfe04821fac24d07d30fa469f424d875620fc5828365160104862ce81bd037200a42b489fd106a20c4007858311d9012e00c86650096342481283bd0241038e37a8303020e0cdc19c80550662038c43d884d118e237c126893c861b2c2c5828981147609345a941eb9f7606de010883e8327093473e40e381c61bd4181831f000e1bc419b83310d0e1a141868743026212dc01887d7050216643b240e38dea0c0c04c833100aa0c7c19c800703261a3c39b81650d5e06dc0f686c30d821cd40f580c501c6130436b8e5a87db0064332853b1a210fa66a18d0d045e34621dfc01f0de204c41dc81d90d0e0c343a143b9803e007436186c1050210f21ccc221005236b44fe43778d0e1a2430b8464868349643e1431d803219949a0430d8a0e0af41cb803109b90bde75d81d31cb6055c9ed82dd935a0d944d242cd8a4626020dbc1b716162c145808a3b095a2d4a0dbc1b71bca20fc68641b7836e20fc72d41b794f630e465d8d3300fe06da15cc6110e221af432c8250855f0d8c0f542858ad20a0e33782a5027e050c058883c84cb087406e91cd0a321d02127d3290e79092665490091e1a054c8354223900e20320dbc179117106ae39b81aa82df0fbc1bc4139803219942d090250c160c0c37a81390d0e141c39f413986061bd437d858b077a04e436085970879056619b8007066247dc0a4815906061bec37a858b077a16442328e6d018205c20acc2790ad613f41108c23089e201c3f386bf0fb2206482b911d1ec6067c06441318e6a375c342412185021b0c9c641058afe1cf207dc7031c8503be34b8aee81cf134c1f440638d5e00cc378866b0dc2374c32e84ff0b9202bc111874280ab0c7c32840338d5e04c439e402d8d5e002627286e0800f002432f8006804307fc0f98aca800f0cc4016802100120ce407d8337000e194c33582f70aa61b62016c02d066200840048337067200cc02a80630b2216642ce866b05ee10cc0738f3514c2324463985491965039e79a89a480c700b42ce806300660ce402a80e7013a2982073c0630066008402a80090672194c073809d14762b4c22f8ad881cf02745344063866e0ce402a8021006600244d689a5143a2604329845f1441015600486530ec500ce016859d00660cc419c8a7b004232ec6a58c39005a12242c88d3280670cc41cd844b187500b61988339004200b4091803300aa018c12d829f17790156019833106720084016812301f601547478ce5193630d479a8b5c80ab00cc19883390042048c07d833700aa039c14f825b240646f44d240e780660cc419c8021024603ec901833106720cdc016812300aa28944c088691349015601983310672008409180fb066e0412019c3310672008401681231a8e30e46a58cbb00662c2c3cf829e806703ec61c8c35197500b619c833100420cdc4528331005a0a7c12d80331a3e01548de8c7880ab008466b403386720084019802d053e096c198833700aa04148de8c8280c733c48de8cb080ab30e46a58c6f197500ce19b87210aa200cc1f3855124021adc2a585a112b500ce19b8331136500b619880210242)) (q (ReplayFast.packedGroup 6 0x20c43eb84010cde001401380470126050c058841b088e392429f8038812b015419c80350046004419b8665054a15ac0a180611af100d60118011063e001c09480350cbe19ac006853b0a6e0a940498143013100d60028337067201542cc8035144e28847dd8bb3144900d62cc8027002204a404980af015a02c42c980050d960cc402a833900220c040a385c9006a0d6c1b18d2900420eaa01ac331063e001c1cb8742804f0a94011c31f000e008c32f866b001a004400283370672015401383f9116a15ac13c915b1ea244f48be8035032e04940648fdf012a4e9404cc0b10f9d00d645a80990e9200d2013c31f000e008c32f866b001a00440b2805506720cdc19881270132166411087cb0ada003c01389e312da406450a4027844215b43e5800f01762c9c6498b5c80470154002833900220cdc18f833102ca035401380290046199441a883113fa04e407140238ad200a427e8d7900c200540118e5b236a3d8c85681570bc6093469c40618fae344420b8012804f167418f80d50022059402a800506720c0408383370662026431d80610cca20c42c881371c920c340118287004e00e2030c1070b2204dc03080e481ab164c06a40e39a9234fc19d8d4281ab00440938331067201540028301020e0cdc06a87a704b603d42cc80e31d56379474f8e891cf903d600881270662015418f8339066e059404c866501ca34a42cc84fd0ada12ec11080bb0042013c88e40e5944e26044e089e30f3a275a06ac1930b32038a05dc56d0976088405d4061861a01846818d9f199640f46274061861a064c6948abb05922ccc4464011800a0c7c003939900220a7c3d8830280230c7c00380110cbe19ac0068005066e0ce402a8061116a027e1fc856b04f2411c7a8880902ba054c88792bf213d01862d080110cd6197c9cc8005066e0ce418f805506621664110856d0976164c4248c230292040470a853c80bf4724910873e809728544b682dd24010046008830305ca4e64002831f000e1ea414f40399cae17fc7cf83c70b0e2a6c6d9839f11d900469cc8005063e001c19b833900aa0cc400883030dea0b9c2d0859d004600e42cb822523ae121a01cc149005236b2011c9ad130226944e0903d14490046008833106720cdc02a812080230c0c17386f52732001418f8007066e0ce402a83310682166402f866501aa063c09d81db072d001600882a5004606f400882a50046022418f80070b3a0c0c37c80050d5e19ac34287df0dc1001619c80110232015418f80070606008c14f827128260a9404486f90116027c23180c50b2e0b9c37a859d066e0cc42d08503000a19bc36a8149005215a44fe8c2303b6475c3a2868f0ad200a47248e5b122a0f3422384050bfa1b5c45d8633148e20ac4654005863e001c00883030df20a94011808b2826027c231859d0112140c19c82e70b420a7c08c828b066e015419882f50c3a19942b78f0b083205246bc87e70fb2001411587a5246a00e44478519009500e62828061236a42b2011c011054a0c7c003802302864ff401183370022504c14f827500720ce407285910b261f5c200828481cb015419b801128260a7c13a802300720ce418f82a5027e02b407a8141023204d41388331072e073406380b1008e041c03c800701ee04b40728103007e29ec65d8d331a32127c69c403f823a06a4010803e823b29a479a8a6082071f5c23284010232041c0c983e90506106c29f85e51c8a1b540b6874103b217f448a86ff0d1e188431a86d70692052c47680450456244c1ea84c7246103de1988055063e0ce419b80110232008c0838193053e09c4152813f015a0e5c0588079000e16642e487430d1e03dc07eca7b197634cc0ca920881ef1b5c7dd802103522aea011c303063e03dc2c882e7066e0ce402a8331004503de008830305ce1be4152831f000e0cdc19c80550662040c07e80f702920e6207bc31f000e004415283030df2040c07e833901ee0b9c37a829f04b6046419b805506620994169814902b20fa408e82dd0492308c1d280d11f1a3c241848eea82b31bd416985e50e820d8c08ec34b0865040e35786e1090a1a1207ec331066e004418f80070b32088419c805501ee0c0c08c810305ce1be437a86fb053e09c415294130cde0fac29e853f0292396c07e801f0e3e047406084650d0a1a3c69486d71f7600840ac83ab0b4e0aba0acc5df1c7d04761cb869902e103f618186f90dea027c0498463015a063207bc01106060b9c152831f066e0ce402a866500320e743d19355015a051406ac56b04f2012e61189fc80730064332816f1a210046008859700960c7c01c81650132004419b833900aa0cc42c98591044200a42b489fd017603da031c06302b1012e01c833707d900e60088597063e0c0c1738011066e0ce402a83310b22008e0a485930731004618f800700223c7c1719399009603549bc811d0b6a095c0118039063a0f2c07e86af0d0903f619c82e326f201540d940f7964e2d940d58b3680730c7c003801105c64e6478f804b01aa04742da825700464de419b885d0672015419886f301ee03f40e9859d0cd61a140de81b9005215a48f3880f001e079c01c898103fe2d720e9c055067200449cc82e300964de418f80071e3e035408e85b504ae008c07b81b3866e0cc441883e90b3a00a44fe88350273) (q (ReplayFast.packedGroup 6 0x1407e80d5004204a40908d21073638dc5598e4b03f6480438983ad06c61c7407d88730b6e391a094c0fd00422acc5ee8f2b022a16646f6412181fa008409040358f6e1b5a010c021006a0e6c6e2805d01fa1c643908dbd1b72153432c815a80ab1c4c35e865900a900d62cc8005004200d2080c713033900d63208035176e3cac08a8da6806b28fc3008a928043001401a8021027204a41c682e901fa1c6432083db02b605047958593025a050c086835b02ea164c38e805d0dca040427b832b13e9050e1ad835902ea096c5578ff5156d04b609c81411e563bfc0108119146a04341958976825300840a5812d07360d1c77f8df91e56190412083d50b26050c08c8abd125a396471a81090f59008601a8153004203f438c864107b6164c0ad871d00ba1b940808129028e13a432c8e2c828f196455a41298cb23362080c6591c9900d60a381528043054c0a081290c820f6c08085930b32008402e8035053e2ad4716825b1f29008679581070c820f34390805d0a7e14f437d802119b1040607e87190202056a0a9c1390736052c390859906560f9a0a5c64107c20e6c6fb41298282050c0a385930b3200d409441478e4e190408181018cb204020a1ceff07362d220a0c12d0c8203f438c83db02b61c7432c8630827304e42258c548273112c07e864107b60b8402e865918f904de1b18ace81ab0c9405dc0d50e4202ec32c878e81ab02ec3908325067a0352093c23d0529035609380d50e39049e2a88126826b277c4f583d9139d04ce3c9840681770c9405d412d87362f9a094ceff00ba2d0205dc5990e42112c05d412793321dfc4fc41038c3a040a07ac61501e9049630b8462808312fc34140038082000a02cc19700b10486583871c82070f841ed838a81fb193433281030b4203f42ce8102823f0ba462c835a823b218c94f811b8d1e36aa081c7210206199438e8703020b38e42a68d728207166400281018e3a1c0c5ef8ab514ba37ba07ec719200503e65fb8e4081ef03e409940f585d608d2072c55f023503563818705192d03461c0812a8193086c05240bb8e320cf406840b185263f8a04fc4490d1e4e32046c1d506b5018e1ca843e80bf1abc082932e80ab1844128404b8d861b0406240358e221af4055873f006a4bda01fc449262d00d625b828e805b1abc05e927f0de23452013cb4700fe370a003c6af265e1a14378805e800b0c7c0028657066e001a007ce0707c23742003c005000e00b4007812700aa19342d1859d0cb2194c01a400f800a194c003800f000a164c2c8864d00aa009a007c02d020e015401f80c9001e0b8c01687a7007e070400280070e221f5c8ec86fd0c2204dc137860925863c7c314805503be166c0b98795028e0314063865908da15ac13c81cf0132466489e909f21ba46748be84a1039601aca1a915a807f00140078f1f05c6001c0168129023e14542988a8c805b4e64007c0050cae003a013c5950059003e01385a300aa0c7c19b803f004e168400280070ca6003c32c80b0807f1674013c31f066e001402a8331007e194c01380630b3e165405d40278662015419b803f063e00140138653013e02341728d2900962aec04e8363000a001c388873f1d7a0a7a04fc05506620cdc090803f8b36001418f8007004e0cdc1808055001e0ae42cc86590132027a013c0050ca60cc402a831f004e0cdc0318303020e00fc694408d800a0c7c15c8006805b196401a40278b36164402a8005063e0cdc003800f00421c4418185990fae1e540ef80270cb2119c04c827912764672013c0050b320cdc32c856a80431c4430880ab0a220a3a007c64d000b0ce418f8021001e0014003859f0b36168c01383370cd6197c9cc85690fae00341ff82a5082e12440094027800a00842ca859f0b460b8c0169399066e009a016c021000e003c002859b1e3e04ac1c8838f0059003e01082e3000a0154007833726f24e642cd8597020e0322007c055066234a4046800f000a166c19880212732041c171833700aa0a7c12d80f507560d8c1ad81750496068c56c8ed315bd023604685a30009032601480e4811b0084171800501aa003c19b80db27224e640468322801f0cdc00280210b3603542ca82e300aa15a4014939910ba041c198822101920d8c2618147242e003c42080f6819321040648e2281ef27c471181b7166d03d620984f31da60e0a010c0050b460082072c8411be90086010831f000d00263579411001103264208d1915562cdc4f882c9074d008619880c9000a166c19b8221063e015406a8d29007e041c01040bb8442039408380210175039607e803f99b600fa02fc05f06660252064c0c901aa0cc419b831f000a01542cd80630cd60392010c0290ad2012c6fa802106322aea072c221005239242b4800d1a52012c6fa802115760f7c087910f07fe4042071c54f0f6503562cf80048193197c19b8331063e015406480639cb6018c69440c98b36001205dca7b1382043c68c40b187f2003427e8f0b0ade091204cc8b50bd50256357824f017901864178de4807305e47fa403587f20034453856709fa0912013c1c1026d008e59b8db300fe2aaa008c365160900160088005037a009a002c02300220c7c0038337067200d4002865f0cd600342b582a502860182002c33900aa0cdc4fe805506720cdc01a8011012a) (ReplayFast.packedGroup 6 0x1ac0348345104a07cc0d04345868624aa0d0c10d03410d061a0892b00d201b49cd85cd06f90d06002892b27360e2a0a0c399069e0de41cc885b00de213c0a0806f0732213c034806d0cbe17344374141a73621d2037c39910ce0de4469806f26ca2472037c92b0cc6050403789350282166c2cc88fd073e241a037c34b06820e7448f806b00de01a41cf81a50af611ec23e81ed03e6169c26083db0b3220dc2b288e4868301ac037935d0b36166447d414182820e641bc80050b222144445936517b505061bc806b00d20d2c0a0859326ea233a0a0c34b26ca0d041a585911d9205021a0c341068a0de4470834b00d616444a681fb0b260acc48b4345868a16441d08cd7072222ca1d0c34b068a0de41d09365117d0e861a5837907224d944504391969e1604811434b8732219a1a2c399068a00143ae8850868b164c1a5806b00d200142c8834517b50d2e9b28379000a0e421a0c59506960de41d088db06824db446643a186f20d2c49585930b2a233c466839f0cb6235a1cfc06f00d2156a1a5c34126ca0e7c08c834a869f0014428434186f20d041a58119069e164466b439f87320de4035806d10ae4e7442d434b873216541ce834b073e0e842c88940874301bc036938e873f4db49b2885e86970e741cc834b10e216449b2894086970e7c495806f00da16449af86c906950e7e1cc892b00de4d9443a86250c9e248a1cec37911a50e662d08597120a01ac037935d12310e560888dea87231d74445434f86d201ac036834e871f4e4413b82f106ba0e4416e438b8cd222521c1c66311ad0df63348663129d04e625c827702710de619f892a8697248c324893e868b4dd46f543418b22235219dc7b50251090e80387cc816f15b40af40b58aa61c6a03bc24317b501d603a8077016a02dc76041cda08a2f6a0d8ca9b1a1a07ec6e84003a19e41a47ff90c90006435a017c5a9005e0d72069c0d3055647bc0e640578362015a129c1dd04a50ce63098e5c8093012415243378c2218f435342b18cda017211fc599056105062c98dea804308fc010859b028108fe2ce8141825a08fc0968141000a1c640ab88a71f3e1c7479587030a4a3ea2096c5a102590cce0028be2848749d466b41d983b24bd4121425184a226c2191c11120250c7e32c8e50833349c40cc9274863b00145e74319a2f2170a186c2a9045a4f4a184c0050689076e2f981da860f16ac39942a186d609841d582cb05ed04f632f813c81ff03fc15041318de204c2020c21700810c0e0868aa6860318ac18742f785aa3ebc8b592d123f212ac0e4943485db3e2c1ed85fb0239067e11e82c905360bfc0cf883e85d7104c1d68d4885cf0cac2b64011960200445854027804e2aea172c98115da044459b42e18bb2306216ec04b06990b360868aca85731db42ae855f13f90abe5768b3703a6404a150c31502910a5644f828787b20172142ca0b1bfa15246c1408d85d20232141c1e7170509fe306862683b717d40ed86e084f3352c74a81fb15c109d60028b8084e7110435a427182ea2bf2137c08b054109b60a7826c84cb166c2ce802081d303a40cc84d7258d0976266805c84af10c402e41578ee2055a129c4bf018909464f481fb12bd08fe38c823f049f199445341c186d20702126ccdd1bea3e4c5f2401789de005c273424b9d6a3062124c72b0bc1091656881a8846b0d8c3a0873f0b4e1a3c2f083a50db50876527930a823716ac77e811b0e5900fe12d803f0af9063e75b8678827b006409e40a38146198c0ed859d046a17e40c7859b0b320fe4009833f19ed063e1d18343043a063c32b86ce846b16642cd80a30cc6080e3f2800c83d719ac02e41db8b3a166c01081da83cf298408a8c7283b7197c2cd85990cd619a432981db07f2004c33580a283b736646ac8d69045e36720ecc1d903b63c5c2128f1883b7109c214911c83b344547898431222d07562b885c683a705cc57640f18a8a116202ec1d503a635cc078805d1af103c607886631ae103c60e98d730c3a00346bd8c1703b232fc0ed80f103ce35da078c36901e1079e30e800d1af60e6c3348d7883b7074c30e800d1af6305c67b833f03b507660ec8d7503d633dc0f380bb067e35e20f5c1d91aea074c6b9861d001a35ec34e8c1703ce3eb462041e783a618740068d7b0ac235ca0edc71d1af107660e98d73275a08f408c8b1083ab00145d1411f8656047a0e9c6571af21934006839b1af5073e2a18aba839b0aac82840bb8176048a0e5c37d06b507063498b610e6615cc204413d8c9a04f20dcc07908f506de21c89b682bf308c7c681b70742057c77541b79f1a11cc7684161a3d62e3a0aacb4b090205840aa8ef0815f02bc99541b3a6324f8c39e41ab85da47ea07ac27301e9066e0cd90bf03363eac7ff419d88860a920cac6f71f9a094a02dc05b2055064e7578bbd00fa3aa20c6c60b287d05ce59b8115147505c60c385b50116036a0b7c17924e10596785856f02c905b64f88e0703ea2aaa0b2c099060d0576099891482b70f7c5da415985d24dc20abcbfd108a2f52081c1030edd054e40b8e930f72368a0a5c2e9071a4dc20a3c6af27fa02f439e81e909c9050e0c3835e82831cec71d4139963a0df2094c12d02521b32096c59f004104a62cd802082431a3c9a640c9841e0322017c02f0321008607e80211b76))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4472880050dfe03843698051180e2fcc5f082e10b3605f45e140518176394402880dd009a328206ec0bb1ca23c6c2c880bb01b90386006859b01c1039e2ce8ad281c31c4c05d870d008603847558e9f00c23e7a070c00d0e1a1c4c05d818c8087197c38687111ca2010c75586030e1a003432f8591000a2f8c3888e5117ea1c4c7808cae8087010c006870d00d61c4c00280e118fe2f8416a859d12962b6a070c70d001a16445fa87111ca21c4c37f859101c2039c6488c5b18c1039e301804c81c31a442c8800517e63e6c5e140dd98fe324462d80c78b363182035c70d115d010e2cd800d808600349b4404b8996039a021c04b0b2a010a033c0012249010637886f50081010e021804b0e1a00346fa8dc300d60f64033805c80d71c346c285971575012e386800d17ea012c6fa8dc300d64a6c02e406b8a4e019e6e183e10cca3922028c5fd0c063a6a025c70d1bea1c3402187131906168c7648aba80871c340028be480834dc439b9372801b1c340068df50e1a00340208e490e22394448a870d001a0104724800502ae1c4c64182d50e22394437f851f275d0106386824e801b1c4c3ba4001867a0e0474e80010b22085c10d800d18221cfc1e18252801b000410b833f01aa164410d8f39000a1bd48f981910036024c2cc8273054a03540134001800216840008f39067e087c8f480e1008200342c98498801b0e0443986f523e6197c7e3866b083200342c98411002501068f4804b0002164c1c083990d0100060008e6b035e0e0400087430c5a0afc3bc833f0096035400291e9025e1104365865f0cd60592000c325067e0e040258001002a010439f86f523e606b41524001a57e03544fe80430ad20e0474e8f39068e001439383a3043e01ac0978441018e03740aa8ff720723b8c82b805103a20ab400083750fa21f4c3af87c9014e415426482d08097012c38886bd075e1cfa025c20f0b2e083c10b83af042a019c105804b0249083e10a83af00ce08c4107804b0bd108c610a833d067e03544fe83af00ce07b4002821f23d23ce40ee81d724fe1d0c2de86f317ca08c414f848f0b1e080c55d8cdd095e38ca101ccd71596080c9048e66842b0cfc06a800517ca037410a821b067a0cfc06a82a504632aec013823084070b345ed4131a632080a092c73f0e86209c09281308143028417f42498b8a40820cac29f0e023af2082c10504fe390a082c105032a00847284195865a0412096c2490dad04160ca8d230576394c1c38e39067639440968dbd020a393c2688343066a27e2082c3870676394471c8105156a165c2d08e2d1bde142c44d866700b904161c38e390576394c19d8e51032a348c3338104825b0e1c71c800517be168c55a859f02590e1e2ce81291ca22ad40028bdf18fa0b5417d810d068627e217bcfaf22d612ac1b582d507520eac96891f901ae07241e242bb832a348c63e836b000a2f7c1d483ab01ae0bda13fc66301f5065619f80fb81f63942096cdef025a40ec1ef82b0825b22a4728410583f601740828e2d0b2616546f7843b1b79041602e85d315d237bc2cf8dbd099a0f6c80b85e10a4204142d38e4d0952394207dc021089631f207cc3ef04fd03d636f81610e79030e05f80c3070e1aec413405581ea0652010c72101f2008402a812d0e3a03f407d412d825a1c74390802101f20014381805517bd04b63908021025a015407c412d8e421c7438186e70dc60bec30f8525025a37ba07cc721073603e415d878a81f303e41cd82bb8e3a1c0c32c8e5281f30e6c390859901f10246220901080d30aec048400380d2000a150c06905410bde03482f687d301a491743e780d248c21e2c069286903ae03480ea857701a43a540a780d2029a14bc0690ea50a26034874c81d301a490d4037806e03a200bc5bf002d08c64fe810d032e1eec0d4403f82f200fc9b7418d8b3608c46e140d9968e396c1448e490cca01a430582c9075220fc0e3892700ba1b745778b3301b2132434782bb1b861dcc6e4938d031a1da412d84491c6646dc14b83c527264d746fa42899cb62d1c0cf8abb0b3a168c71f8b471cb62b746e142318cbe39243298e5103c720740f541839ea639420adc18307b6056a0f0c1e103c62302059c23101660a221e5c7270cd20e821e3c66314050efe3318e2a876b0e843318e6e87430ed40028bf107060e846fd83df077e0d0c50443bf8a92227a1dac3a11bd20e241c183df074238d4002834306460ed41df8a0100b216744b143bf87060ee61ef9012876b1c342c243a78cae39821d0c34307420e0c2cf89db103a195c50243a1867e16647188d1d070638a46498db70b46038c557439f9cce2b54699438387060e76032871c87331bd426a83b50e220e04365874318ce209a1c1c3831c6905de0bb8e50871716641c54383870638ca1c5c94b1bf90e260028bd8870719b43df437d83fe37aa1bcc66d06110d3e1e68f04828305340a0409f89a200641e68803013e1b5a1a5c81d00b90d163aa93b327550d063ce805c834328cc36d41418c9a3942037c2970ce619ea036cbc3149a01fc576406b8faa0e22034c06900de1c74381892300d60154036806880df01a422588ac80db0e6c498406b80d20084390406986f201ac037887f125601a40368005111617341c1406b80de0d04035800510f901ae1a0814100de) (ReplayFast.packedGroup 6 0x170400b40a3a826166c2ce8599053e1c940c183430cda19a4331818702b2037c09880a2830f38742e080a282b305640c385bf053212cc2fc4187818a13bc1ee41838c9e19540ef864907f218dc32a805d03be164438680130c7a0cdc31c91ff096a058c37e41778cae1f120acc33f08890546386866d0cae017428081b30025053e1968343029d028e0518298829f0cfc1bc8663047d048e4bd891512f9047e4b2891512cd038e0718d270cd2040a071c0051722047c69080e3098a2c22071c12300ba053c68f81291a0e040c0478a6f01c60d0c4d9414f8252166c6834129823e3484091805d07b63e7c1768d24824719b4081411f8cc6040e08185a100d634a2081c1291a5103ce2c8803481230014134809081d72f9455d84af19b90356081805c81374a0c1468b5081171abc39e40598b2a00d606a8d1d006a001402c814f17d50166002803500b205645bb4059800a00d408f8bf101160f2c71a805909e22b9a02cc005006a047c5f8808b079638d41b5870900b24eac5f04059800a00d402c8b89023e2fc4145808b079638d4384867111a20bf202cc08b079638d418283a300b2026c07586f926e61a3c7d740eb84ee0d643cc827d05820dda04dc005006a047c5f8808b079638d46318be0806b00d404581510796037471a40358136022c196812302ee00d40798c870b4203aa0bbc0f313ea056428d8c7682b30cb404540f3829e022c71a83cb1c5503ae16a836b02b2146c4f38c0923f20ea41d5916b055616bc2eb80f301d505666f58973140105461df808a829f198c045411f8cd2022a08ec715023d022e01a808b0b4201aa045c0591b96022c7388035023a0f840a7411d823a017404581511ce1047608e82a500f201646e5808b1ce20f6c0918b751ccd05567d88622823b00145f9808b02ee39c205ac3db03d5022e02c8dcb011639e430586650032197c02e83cd023a39f2045c155011602d20a7c5a11bf902d601a859d0169048e2ce8034816b2d4c05a8ce30cbe39f402c8dcb1cce050404f8e78816b00d4575865f1cfa01646e580350b3a027c73340658d1e1a5c0c140598b4600d601a8129016a2b0c032805919220b541c540fd899e017202cc32b00b102d61a1805880cb001402c812917e60cbc5bb80fd025219a4719405980b204a44fe83c700b2019450481290cd227f2032c00501aa01644c389b5016a266c09489fd0796019205ac05902520cb44fe409d87be0172032c0951c69016602c83830736048c0028bf300b20e0c06a8d33158604340f98bfb19c6097c648809d04e23cca02cc0350b32048c002805900d62fca02cc14f016a001402c8123083a019414287e11bf902d60918ac300cb019405a4123955e0e24196825f18ed03f606a8b9317e2198c32b8beb17da23441d040e981ae03a206ec0dd05ed00d607e8669006903f60948e32806b048c07e803502b204a473e415999c203546988ac103f62fec1da403581aa34740028bd9024603f455781fb006a05641c184d3031a38cc2f1854f0cc60d0c501415983f62fec66a403583f600d41d0812d87560ac4269812c806b07ec01a809517f630940108ce2806b07ec71a838309a604a46719407006a1c4c6484129804204a201ac1fb0dba00d41d540fd824603546968cd701fa397c0ac839d1ccd056673283a116760e9a07ec66301fa399a091c187024606b40c3812302b2399406a8d2d000a2f6c04a83a0830f061c0ac812301aa34740fd920106c60dac71a8383076a2304269888682b3048c0c3815901aa30cc6438c8f035e323457f920115f20d8c0e8825b1da613b20e8d02f06b906be06a8c33035e323a091c0d502b2048c71941af95fe046457c418d89a615342f1418782b2296c0c3844b1585061e0ac8ac1030e0e840d74187800a290c52d80d5012a29c20accaaf02b2035468e4159804205641968e6682b3082c010818d1c62061c71a80d505d207ec0ac81d1023248041b1836f06da0d6c1ac817504b60cb449c8e790d2619e40d1839f0dc61814303811302120b2c34d83e683a32d4c30e81d082b305641968b5282b307ec71a82e902b2083c1d5836306b60d640ba825b0606144c73c832f140d083e1968e7084170014010832d17e5061e71a80d5000a061c5ed8aff1725061e06a820b098a061c57f80ef173a397a105cd3315fe399a0acc1fb25b605620c6c0210e4e06341da8e7c831b00840c68e67079606b63318e5e831b00840d6818c83a3198c5a641af8cc62afa0d6c7270706134c1c681ad03f617842d388c11c6506b61968ac2831b035469983cb030f198c6974177898a2d4a0b2c59f0019035606a833f1c65055632f8e7c82a3245418f41259452044471240ed8a4a49d2073c5471c3d03861b4821c81bb1c1c2fe804d1f5e02a41b58c090756098407686a50d46054407540c78e562bba04ac8d10541022e3268177053d022635780bd012a19ac39e82bd27fa4cbc05784610cfd01c613b82a300e20224045838f030e061416e406b8042099436640518cd602ba025c5dd00964cf2021ca39000a1c345f28a3900a2010c00c83cd0e1a00342c88bf500d616743308aba80a31c343888e5100d600343898051194208bc063405180d600342c8870d17ea1c4472886ff0b360b54028822f1296039a028cf1b1bb5010e38980bb008600342c8870d17ea)) (q (ReplayFast.packedGroup 6 0xb5413241b5903a167c1cc41b1831a09920cec32f066a085481e8336832b08540548248802f166c0158017071d02e69d680fa802f005c2cc80430056164401a80c508a2102c05c850f0e7902e60158591006a0314228865f1fd2107200bc6af08de16442cc8043011602e426d8016828b0e4411e8398814b029414f414385f2093a09fc2f10285040e32f841c81d7187430f83df01d637aa072cfa1016f03946f540a584ee031405b8363000219ac02e81030cbe10742ff80a51f160322052c14f04ee040c32f841d016e000433580c504b60d8c09f85a1014904fe74480c8820702dc335805d06c6168c0028595006a000432f859f083a03ac5ed8deb00420ee2075c41d15d20396687920103bd03260d883ab071502de32f841d0b32166c14f825b04ee02dc27a80991f3e031205bc0c5083a1b8434783ce814b02647cf401b873a0e4440283868003006c2cd801b0002076c1d84001816e0004056829f0dc20b04347865f083a096c1e780c527fa09dc9324001816e1b84347865f0cd600041fc809900361674198841d28260a7c12d83cf018a032405281e5067a106c1fd812f0a723b6a05bc01b282613ac27d829f057a14642ac801b00020cc42f8859d067a106c097815e805f0464062401b800219ac32f83a3067a15bc785801b0b4602641fc82a5037606f40da8c12803719ac198833d064a0004785856f0cbe0fec097801b208e0fe424982a480370cc41fd805d083a0f7c18f80a9060500061928599067a00042d0866b00ba504c20d83af053e0af4152865300361b84017859f02321abc3589215266a137c049813f003e090a017c6e10d1e096c32f841d079e031200dc0010cd6106c15283af0b42037c2cf93090cba024c00d8145016d00062d083b100020cf43ea83b1067a47a40ce40018762168433580ad0182075c017859f06ba264c13b86e10ca60002017c3b1041a106c0ee80ad03da16842c98035066200bc10180eb01ca1d0c93f859f032903ae19784af03f9039618d824f095e086a017c33101d6335a000c195053e00043bb401d877e197c062841d0b3e0e8c01785ff003a040c02e402f8b26101a00ec0c50cbe10742d0859f071e504c2ff82b90b2600d401790c32396007400f83f104b61424072853d05be0c2215cc53f1c0a0ae2081cf8b071d00be0628035080e0efc1c782a10206082c861916b2402096c1e283631fae00ba211c0dd07351086599805c82e307ec0b843018cbe131420e404d86d61c247d7804d05ee0b54180441f8c9a03ea010c0211f2d039e01080e682a300840a8441d80423922058c0210161019601080648123008404840eb804203aa101c02104050506010814080db008403640d980420362011c02100450a0e0108282883700844fe433980420ce20d8c0210361073601081cc8023008400840278042009a172c02105c9015e010805685d700841754273804209ca157c021055d074e01081d284f3008413c41e78042079a125c02104950936010824c832700840c9441980422f020b9c02102e505b6010816c8827008475a441180423ee2007c021001d054e010815280c30084030409980420262205c02117e9101e010880a880300842a343ff80421eea1fdc0210881091e0108246854f0084153404f8042013a1fbc02112f10fd6010845687df008452f43ed804221da1f5c02112890f76010892687b300844ac43cb8042255a1e4c0211be90f1e0108e5a878b008464143c3804233721dfc0211c7d0ed60108be4874f008465d43a1804234e21cfc0211a910e760108db287370084630439980422c9a1c8c02117850e3e0108dc2871700846864389804237921c3c0211ba10e0e010890086f3008454d437780422b2a1bac02115bd0cee0108a3a866f00845cd433580422e2a197c02117050c7e0108bd48633008461c4303804231ca17ec021166d0bb60108b6a85c300845ae42dd80422c2a168c02116d90b360108e92858b008464d42bf8042352a15dc0211d610ac60108de68547008467842a18042397214cc0211d290a4e0108cb0850b0084713427f8042333213ec021160909a60108cee84cb0084615426180423342129c0211189093e0108c1c849300845804245804232ba11fc02114f508c60108a6884370084570421780422d1a10ac02115d9083e0108a4c8417008455d41fd804229820efc021155506be010890e835b05e409841ab87b62dd20c8c713071a40840fe887305d20d6c32f8589072206ac0c8408d871a1644389808c831b008416a82371c9103160108e5681770ba437e4021804202ea005c6fd0972002c1e4800b04ee1632031c063049203120c3c2c51b7d060e0f9810d048905de11a821c82e32b44783415982e2002a0a8c005180d053e2cb803480d701ac71141318b2600d202acebf05d2015473441059f6a343a058cf9f0f02387a051cfe122fe0a4c89f402b8e4a053c05181050cda01743348131002605442598b450162037c0154151853204c42f38012820b166c33186d30146056434782990b7e19b432b813102a2017400980df01622cfc082881d163d0566a0a8013026319b40bb40b1863202c40988f2305263b0a098c13105263b2c2108ec482633c942108f26816304c4217842301624502098c749085244ec1498fdc8027004c223805c8147028c15240178b22) (q (ReplayFast.packedGroup 6 0x1c40ac8b4f166205d4072825b0b46168481185a7030905662d1859d00e601c400381cd02b2053c0eb841c83b3043ca1541d7878e0e3c1df83c907c239ca0acc07302b20e041b181cd083a01c400283b5000e0a2c1a3813102fa038c1e383dd078a0e3c1df83a905964b4422883ab244a08b40f88695102907460e48814830b4f7c7fa839c82b3168c0ac8071039a053c20e825b02fb4d7c228838e82b3073420e80710bfe01cc1ae835902ea039437a889d0e821cfc2d3868f11220742038c07300e2031209fca37073504e61508075878e038c63183c480e716740a7813f00e601d409c827727220d7437c8363014a4dcc166868f060d04e62d18073027e073420e80c50272000405284c3216e0ed40ac845108460e2a0acc5ff14ad04e61e380758b4604fc0e6841d00ea0314349813902fa0e1a09cc0c517f20e3a03ac13f039a1074369807304ee4e4403a835d00ca1be417182e906c604e41da8307037901ce1df81d702ea01cc09f9389030a11240ac80c483af168c1c741d18b424f7c1ce418588a24e241df413f829e075c0628277027e0294307835d0d621acc0c287aa827f168c15883d90576074413b813f0dae1a3c137834c83af075c2d182b083af1684142850b02ca472a0e8c2bb09a20a620e6c65f029e2c8c06285a30c9a03ec1c78f9b0d220f1a0dec299074203741624135867a04d20d4c0a9035206ee124807f073506d60c8927483670c9419f81b3000a0ed4000819101520bec0d8824505261bac16986e7068a00ba0d9c005076a06442cd832500ce06c60dd82fa826b0cfc2ce8135067e00141da833f064a0f1419f825f083504d60028191041e0c9405481fc81a3034409a4191867e06420d5c1150415067600283b4832b093c08a821a832300142cc859d03170cf41fd418997c603f41c8416b87121a4c1584169864a0cba05fc8c10626037c05f864282cb0fbc15041618c9610720a8c4c10aca03f20a3c65901f5017621a805c827710a402e41338a920172095c4d300b9043e2a0805c820715c42d241018ae211aa01ac58f006903d60c5803481d715fc01a40e5831200d206fc0070275034630e8132819b106c414938081931a442c88f9b0069030e2b0841e8177182438a80ba817b245420e40b3883e1072058c4d1072102be8df833a811707340108bda8113045417a83f703f648041d6836303a2096c13b80c51da603ec326841d0a260f3c1428043045101b647582712401005e00b838a80c702a41cd4017870e0de454c801680bf043c190841a80a30f34201805c808303bc07d40318656106a00bd0b706c60322006c0e104610026142830306e20982003c6690ca603ec003865f0b46168420e800903c60e72004c0070b46197c20e865301f608bc1c74007800e16540048017006200340f540318cd2197c0a84017800a19a41c8400d800a005c0048bdb000e165400681ab0cd201b2004c65f001a002400385950cd2107401881e307322d7c1cd40318ca619a407d40078cd2197c329866b00ba03ec20e85fd000e005c1b1803500622074075859f019100ee1ed805c800f00240038017025619a432f800d000a031420e940f076a00ce20e823d042d00c6004800700ce005c004800701a200345b983810b2a167c02180cc801319ac00480170cd20b9a004c653002e002435c86df0cd20174192832b0976088402b81d8801319a4004402d825e088415b898d202100267e7838506c60174004865f0ca6005c07d80c5083a03942cf891507b60322004c00d07261c4c3578101017a022c11981e90afe0024019400d801a00eca0886af006200b437080df054900c6006803b072600c404580bd03d2504400b91eb0bdd00ee00680170076001a018c7130082001a006c01700621bd4389800d0e1a001c05280c506b2167c2c9825b0ca603ec00b866b00fa1a3c37081610e8500c632f8031000e19a405280c5083a1cfc3478d52806319ac018865f0cd216542c9841d002e229c04c80b0806300c40c883930b3e02cc14f4031802e197c334841d0ca603ec1c98915079a00c436f80f50e7e504c24b4031802e19a4329866b03660b9c009402d8e260c5c1c980628023096420a40078cd200440628089000e00b43788619017a141c02f402d8b2a005c6d0802d050201449fe402d805a368413d86af0d0a165401887390a1a39da018c0170116164c00640078112004406286af000e00cc3788da10d0a02bc01881690dc102be00b82810a0e19fc93f400780220314a088017000e030c0b28146800f004406286af0dc2022400880c50906001a044c011018a005c00093fd0cd6040c0578165011102be00b865d015e0e5c0b0927e820719ac2ca805d0cbe107432980fb103a0e3a008c005076a07ac0de81030022197c20e8653036a03ea008c0110cbe10740fc81b0802306f4008865f083a0bf40c68017000a0cf40b5418d87be07aa0b5c2fd05ca1fd42964011837a075c32f841d033a0b5c0088237049100460eb819d000a197c0de865301f6005c369818d00220b74170870b05ae06549358f0f280e08040ff81f1062246f40b582090f8d067600281bd0339075e0de8005066a09f4081c785020506f60f586530cbe107407d81bd103a3e8413f859f04c106f632980fb083a06f40008f3501c506f640e8fa10736167c18141bb85ae) (ReplayFast.packedGroup 6 0x6ee17f8b69031d06e610d81fd012a08fa0d6c2f501522bfc1fb40618b3601820cdc019083905e61ce811506f1059e0ca828482af1bac16986e705aa0d14149413784b6063a093c2ed02560b82084cf5f0ae63d9207bc3d11d9e095c0cd40eba23e44642b990be81bf0f0402d40b983f2107203ec07d01f502ae38880fa810731bc7aa825b00c9018600283b501e6020c030841c81070b5402580830156252c1bc40ab8106174c968823d001e412c062408385aa03cc2e980050096077c68781af073a067c96882fb001e074c1208109018a3cd42ff845121860ad412d83d520690186030804b0152020c06280ab073a114445b841e81570b5408a850b06f2220407d864b01fa0a1c290406180860014025806b049600145f1804b06ea0e2481d927507c20a1c134841d0106192c17d80a905a60914194838d01bd003e0718083083a012c007841300d60184809400f8096003c1bc839d07323e4c08c827e801f012c05880ab001e02e2058c33b20820bf2007c2390482012c33880ab01f62454117834907aa003c0ef81af01e63f1414487bd04d63e5408c826081570a3c05585570892169c07580b1267a0982041c00b01060e2c1d0809f073d020e0ce8005010601ca066c3770b4e073c2ee40bd83fa0b1414181bb1e0d020e005804b007e0b5c14f825b26de02f44a581ad010500fe08c83c280171664079803f019a0fd400540cd800a182c025804301ee08fc1fb838b074e04642fb855505b9002e0ce803f0b32010c07980cd0096002c08c80ed84620454130400b8c160bec169800b00320d3c13040cd833a00fc002860b0096166402180f70bee03341c483750826155417640cd809600142cc860b008603dc066874106c64f6c025833b05fa09f476490230491033602585f701e616642d385e70aee11249c6868f15de0e6419d82fd02e611dc81d403f800a0ed4025820b01e616641fa803e817b0ddc1bc809f06e902c699e857b02f2077a041cdeb073a027c035404b803616742d080050106001c02180e501620c7c6878deb00d6012c11a817703b502c6072814f0b4616742d0804d019a001400d80830162001c05e83a1026e0d9419582c4817b020c2ce814f0b420014066933d0892006c9e780c5051e03ec0728167021e055c07686650179039602683c2810701341e182a1029e033400d808306d2038a058c0070836049c05880e517b5049e6878deb00d607fc6e340e5883602c421b8cd6809737ac268806a803716742d08005009a168c13f838b0036106c0258f3506560e6a025c5a3029e16742d080050722013413f838b01ca0ac4003838900860e7493a811705ae0e1c066839903d24f6c41f841d046a05042ed804b2855039693582d716a24a0c070828d0731020e3988aa50e621b9404140cd824e0392058c41b000e00144a98337016203320c2c28703b1056693a9271020e05d42b981b9037d04de2ce804d0742335c5ed82cd27b6087417041278b4e1684021874106c600140038121009a0ed410e83c28243038c1e3811ba7b6085a072c59d02ca053a041d1cb0aee1ccc3478f03018901360a1804d0b3a16840eb404d802a020c3058121029e168409b80e5009a0c64384811b0b3a0e82026c14f0b4204dc07281430242142c0938245009a0cca093c015024e0106326804081cb050c0728015024e0afc15d82c90cca168c21082b08287197c00a4121800a01c400a80830cbe0c9406c407d818a091c03e408380e22baa00ac5a100e200140a780e50b3a0054093841d026e020c09081430c4608f40c241438dd605640a14121826e00142d18203083a10441f081210715050e127823d0285020e2ce8203083a049c1d0808317b5080e19283c5083a049c5af85a1040502c60588be2840716740c241eb865e0dac19b41e98722051417c41e5847a0ed20f1c69d0e0e01f4525872e824f01c410b412180e2085c041c121024e0d8c04141278b46049a0acc5fb0dc6046a093c23d25a20e6c1f08154824308f41d1807101ca053c96881270526167400a81210379049e0a7823d05d2020c1d583a902aa0bfc17c81ed01ae0b0c1f283d7020e042c16c812706be05d49ef935d0392128c1ee83e6824f096c1aa86ab0b99020e174814f00e2065c1ad835902ea096c0ac841d047a055409393df07c20f941eb82c726ba173457584a3010619c43b34159829e056432f83c682b30ba416493db06c60d6c1ac817504b64d740938449083a193407d8ed3018a17449c64137826e03ec2ce815883b74f6c17e4137826e01ac07282850e0e16740ed413780e20bf4002831f01ca0a140a7859d0cbe37ac20e85ab026e27ec11b415980e2005430880e5050a053c6f585ab00e200540ac84490d0a1a3c39687330b5a1c241b18175216e0c0a0acc0e5029e0a146f585ab02b1076e6f5814f01ca0a142d5929283af0c942d1814f01ca0efc0eb828500d60e7418185ab0e12371c56781ed06c60ec20ebc3bf030a053c4a981cd867a106a090c5ab1dfa0c1c1dd8449024104de038814f01ca0bf4142823705a61b9c09b835a830b053c2d1800517b6039412785ab030a2f8c1c88839000a055a0c2c65f083a001418f814f0a16168c1c88005063e055c415415987ea15da072c0e50b46019a072c0e300e2001c2ce8015000a01ca06cc0e300e703641da407180e6)))) (q (q (ReplayFast.packedGroup 6 0x167401c820e80bf064400b800524ea085201fcbdb0f0a0b82005c00b077d003e0a986d6801700141da800b007e0a2c0038599001d00fe00581b3077d002e005803f077e015e0da8016807f001409a8bda80170674025800a807b199407e400b802e001401e800b083a49ac0a2823d0b3202c2005c007001500f61c382e107420ddc93a819f00fe008420e8665007a04c200bc03f02620f0c01f80f3009a005c192832b0442015c01485690121005e1e18067000a005c1e1803f01e60134031819d00be018405e831880c30f0c0268005033a005c00380a90496074c1fb84d1035a02ba01fc03f01ca082a027c665068100fe1e18061032e02341df803f002e013a030c03f002e0184027c04f00ea085c16480e280eb001c1e3404f807e174c00b8197000e021c03a84d100fa013a03ac197002e00fc2e98087004e01d2043c00705d501d601f801700ea0e6403ecaff071501d6002800708f6114406c80c480c300141da8061078901ae2bb847b0b4e0542030c3bf007e0b540cb859900c20bea01fc005064a04d419e841b007e2f6c12f82c4807f0cf420d8017064a00141da81f5021a06a201ec0fd121a11ec1e6803b08a2107400c80c4802f00fc1e18067002d00960548318802f005c0628007071e16641e383bf0262114466d9366802f01c400280c5007a009400b832b07f5005e598825b169e05d41c68071000a0ed40798043002e0bec061818f0dd6404c347867d08ea11c43a293750199009601e802480d3058407d402580e203cc0318005076a001c034824b01120092034c005076a02a41e2403d807a01c40814063800a022a02fc17900c500f6038808d018a017c01e4061800e0014125806103cd017e22880550d1e48947cd80b280ab010c39e83f50a1d00f6003838900c20e6a018c3e1045e200c24e80fa804b01c4105401f803a01c401280ad01820dfc07a81cb06ba1bec13b805900620ec400f81dd08ce00d2012c01d026a009401e801d02320bbc038829f054a058c043833d043e0ec201ec01f004a0074038803182320164152829f0126058c0bd4025800a009400e8001078d009600e83b5000200c408c80c500e21a4c012803d083a17fc349801d079e096c1a293b1067100f624d864b0dae0f34095815306ee0fcc81d8dea804b009400e403182320ed400e8325003a000415d80c500e2086c14c8157004a00c420e864b02561b5c4a5813101cd00c600e8001057603142ff86590256187c36b803b00b205aa012c001149e01f200ec00500ea00bc0528071076a009437d835b02ea007410583c911fe038a00ec119005e00740798055083a031401880250df62f1407d83b5014a04740de402580aa107408c8071005e007407983b500ea00c401283771bd6410402c8386804b01c4105841d01c603141da85ff01ba07ec01e85a7004a00d40ba82b3079100f60fd83b5014a178401e811500da0f1201ec1fb076a0a2c0d7830305d242dc03683ad07560d640ba8113055a0dbc12d81a5019e19f2018c01d01e604c40028299007a01c401883b4807b0a1415f80710436017c036401d80e201ac0ba8069003a166c082803d04360afc14c828511d6017e02f8166820b167c00e403d803a00bc052806905d20d6412d807100aa107408c80c500d605d42cd83cf0d4211bc14581050272077c0d78deb018602dc9b181fb06de00f41b982268273007401780a500d20ba41ac825b00aa107408c80c500d605d42cd83cf0d4217fc33e84550da60a2c9ef8fb50b661cac1f583a901d20eaa082c1050741007601780a500d20ba41ac825b00d605d402a841d02320314038828b1fea0ac41c583cf0d3e1a8400283b50272166400e413987060de40bc839d1e0a068c0d382ff008a07bc0fb875880d3001403440c383be343c4758dea80d301ac0ba8055083a04640628071076a01d403480c30b3606f40ec85ab10c215e2061c5ff03b2218427b813e80eb04640178599003a038a035c119018a00bc0528055083a0d7412d806b0b3e05f2035c02f00e2015420e80a5098642dc1da835b05a60bec034c28307ee03740b3403182ce0762017c11900d20ba402a8071083a01ac15f821b005e031403a825b079e091c08e8363075607cc018407580e20afc1ac83630756166413c406b878e015420e80c500d20ba400286930bfe0a2c1a383b5244a0f3c12d834506b21b9c1b182f901c60f7439983a9075608b425182cb03a101a609c80c4805f01a40628005005d01a61e38055018a107403484a701f501a6038820b078e03140028055083a01c42ff83b500d20a140b390130cb20272034c3b505d20d14373894b079101560ce80690a3a015432f81da80d301c408c80c500d601a4061821a80d3197c08c80c500d601d40f182e9060a04544a5895520763f1476e86eb0dce01141e6834509360afc1e580fb048e22dc31a8349076e01a20f1c07106ea0aec81d8561079a126c07d407580d6046406280c3050901ae08c80c505ea197c017c02f00d5015632f8119018a01d41748055178a03ea0edc28502320aec062807104360afc03a82e900aa03ec769825b2086166414c40758542046403a80c480d701ac687828518c60c0a017c071076a06e408a80a905f609140ab802e83b302a414941b983720dd20ebc0c501f601f40f182910d89014633280510031) (ReplayFast.packedGroup 6 0xb249ed81c704b60a6c1b680a100ca01ec1f484c71c41010623c841c8073067401c80330096005c0ce83c9004200e417a8019079a404c1578041032900e6010819d0096007401c800d801a086a01cc19d0042007400b83c9007204544a58f9320261bb413f83cd10aa066a01cc0210b360074025803880430084025820a8043005c005846f033a0f2402582f5022a40ec93a83cd05fe252c02282db05b2018c00c841d033e0f5c10b811904a60a243b580851e0e008200bc005076a0f2400b86ed05f6012c0d54027821e02743c04017809606ac013804b0a52010c00b81ce8087009c00280e3015209341e2801700da0efa010c59b0041009e071804b004e010c027819d018a017c033869300c1019e7c982a280c3045417f806106d20db4129894b20763f1476e818f0dd6011433b83b70ea20a5c91c87c127821b9c9ba88130e59018e16581f70759018639786e71295017e062821b04620de40e08058809f012c1058005007600bc027841d076a067c10b4055833e0b42027c0050086031401d804f076a00ec01781150376085a027c64d048d010e062828500761004021802f1a1e2bbc17e4027804e0f22021c261000a343c02581df081e0c7a013c03b018a012c0218693009e009c1298231000a0cd44a580ed12aa40ec7e286ed05b2017c0c7804507a60a2436d87bd0619009e071803b005e046c07180c50076012c02186931f5e00141da803b005e11bc025805502ea009c9ba820a80bf14ac17d86eb09b101561b1804b007600bc02a8173049204dc435405586c60b24037825b10d60d840dc82d31295013e02583470416001412640438436010c1518f930339010e15f802f05a20b2403f849504b6010c1498ec927b616c4127404385d24f6c1b1878906c240dc127403f847a013c20e403b800a0ed4071803b007e49ac16b80070542026c10b403b8076050c1e1403b80760f2481d820a807f00fc01d804300be001c00e805519ad017e071803b007e010c00380e105320156335865f021e1e0420e4043800e007402a80e2807f038c0028007007e0c7c02182fd003a015602a8260808700fc002831f0cbe107401d9426807f00141da803b000e00fc81d859d043500fe071803f068e174c01d86d300c20c8c03181150086017a031cf0501e5018632f841d0ba61b4c0cb927524d6044411e805f85ae2fec941840916a2035c0e182a9059e3a0c102403f8cbe1074025803b000a001c81d8155046208f400e82ae807700fc01d8d0e807f001401f81430076098418f805505fa015e32f80b880ab001c07082848087001c10d823100620b5c04d4035806a082a01fc03b007e001417e8301063d00fe0028007003a0ed401d828504c2103c0ef403b8cbe063420e4039877e0f0c10582a1081a038a01ac11502e100c693580ed05fd008601080768037005c20d801b022200a43f0401b802e15a400d841b008600146f5803107f604bc0b681df24ea404490682610f060882018c5a30015006e005859b0051005e2cd800b800a005c00583c9076a0c941e289730399005e005800f8b42082c00283b5064a0f1412f81cc801700141da800b00ea0e3c56b80e30016005c1c7807509a2003c164801b026200c429f890910720f8c0f683a502b2082a018c00f0016005c1c782d705f6041c098807509a2168429e86f3046a05dc0b7833a8037002c1c7807509a2003c1e68803089204c429080c5013e107448a828f01f5003e1c783c90016006c03a84d1001e00d401880c4806b148422883e1116e01a2018c09f0062107200dc0750252002c2e9804300ea012c00d81df016e2b540fd85ce8037012c00b819d05ae002c03a803500364c2c12d803903f608040f883ed05f649ac0c393db022e042c0c0822d02e61e5c3cd9239053a0a243e080a700f209ac229936680730eac00dc04b001601d4268819d002e174c00d89091f26073a01ac017033a002c025807509a2174c938801b12120acc0e7401b86c6002c2e9804300ea07ec1d280cd0341003e0ce80170016174c3938075000e054c00780c5003600d44538d0f07c6012c0ef4035830a043c1438909107214b46c2880308fe149c0e480cb0b4e045c224844d0b7614243fd80350ed205d41a8808080370e7408780391766107a007c01705ae003c17d801b02f100e620e80990f01003e0058075013e002c00380750132200c24e866e8017003c003800b0b3a0b32007c00b000e0014166801717c649d42cc824a801700e400581b3001d002e005800f018a00ec20e803f01e61144912868f0b32015201fc04b000a0e4401f80168077005c002859d00760e4401fd2750b3205e201dc0c50192107a007c38700160314003800f1f3e37540a3803a801f107432680fb0d22199400740398016031400b80050072015c170803f0282107202bc017018a015c02f839924ea166408380f308a200141fa82e502e613dc1098175037e01e4035405f80ae03cc062801704c64dbc5f4836300be471c33d8383071611541b39377107e08ec82d4057800a0cdc07980c50722114400b83470832085433d93db06c6017a01cc057001600e400b800517b649d40a781310041015e005803905c2015c1c3405f8d1e1a44055873e80af0314228801704c6053486191c701f61ba434782668073005c00280c501e6017c13180570722)) (q (ReplayFast.packedGroup 6 0x2c004804080cb2d7c011c6970045018e1d580630751008e004802280c70714074406185aa0dac383830e80bb036c13b8feb0885004e01e8012805300a45564017802e017202fc09d113d0176590812b1649011e2fe8b7f122a13041e68821080a004a021c003009500b604e8d850b46011a012ce411bd600940108042804b0dac0108c94801b0094006402b804a00b2000c02b0001016e0128c9880b300943b040579dee000202ac025044901463918000809f1c34000404d804a038a025c0251a1d01260128d0a808f009453c4045804a34f2021c0251a69010601289be807f00945cc403d8e4a000201dc029155100e60148aa2806f00a44af403580522902019c5a301a100666f58019026614b2014c005005100be0128d0f01ba31b41a58c52805300040178deb005637dc0148031865a0002014c669005100be0178df7004a00040188d0f03f619b4000812b02fd00c60178df3000e37da017c0250002002468781fb025a37ca014c0251a1e37cc6328095178d009619f80008047003c7234021813a245200fc09d0a5900760ad8574803719b40004019872a2f6a00bc25d01fa2d6a007c66300010036687837d04a1000e000866d0002002c331800280170d0c00040038b42000c002805b0015000e00080030b4216642cf83cd112614ec70a8ef3001a003c00a8669000203fc002833f044213f419682f302be088c091811f014603dc1ab8ebb0276317200ac6570001003e0008657036d0036000853b0a5e1c8c37e85fb0b3e385400185a111260f3419f8599044204c4004800d02be0004002898709fa0cfc110832d0cae047c07b8e6303c2187c00b8019143626e4468899e801b00042cf8e15065a0522001c003001d002e2cc859f001213f400a40038a5e00342d08001026214ec2cc859f0a3a0cfc0028343065a088433686630e4619a432b83fd001619d41e084fd053e0ecc1de815f068e04641a9835705a6261c11180bf0006075408482fb006e03aa00cc915143d005e51189bb05ee2682007c0010b3216842cf8005001e0d0c02d8015800219b432b84170025003e00086690cda13f2006c0490a7a011c152400b8002167c1fe8e1502920014387831501bd00263348001803600140068665001a197c00580250e4e0ed4007801d002e000427e8153001204c41f781d5236216848dd802f0415002600b80010a6a003400080f9004a1c9c098849b003204f455282a70011002e0028029000204c400b8217002a007c1e380fb0016003407791bf007a0ac200ac017042e003400a802117c60b2432581890db90086323800c802b18a400b800b002a0034150838f05ee0f1405d8509004215dc8e58449018a33f40394021801e005c00582a1042e003432f8121018e0f1a00fc65f0019005600a8021003e0b42010c00d0cbe0054010801f049e0aec9358017007e0ac2010c01f054500561e1800f001a0da432f8120801b00140068021002a107410b83c3076a07949354021801a107400b838f042e008c00283b5016a509a006c19d00420034007801f003a00c40144025803e0a82011c029004a008a018c2a106d20f0a017c2a1081e0f0a006c00f003e0074014800d078606641d5400d801e00740064029801e038a012c005083a0094262820e804b1074012841b005200bc0cf83c6805f003c19581ea8053007c20e82bb00aa093a012c1f3107e060c5f14023878e003c9ed80e2801f003c00040218b42000200fc0010b3e002a00dc5990001005e2cf800080130314080816503aa46bc3968451056100060ce8023002e0c940108009000237ac1bb8ec90589000600d8029018a005c012832500020ce415094130d26007a014c1190049007e39685ab003d009610b8023004a08f420e80090002006c1e480290da60a8410581150c9a075a014c0210012006433283cd114e36141054025804a0f2200dc01b002d009600489550415008e1e1800905ae0f244a5820a8013005c004801b867a006a004c02300e20f0c011801700e20a7c12d930b06c60ec4108841b086e0c9400440238b3a008c0268029005e00a406280e5004a000436980230282049a017c64d00021b4c07d824716fe064a014c0e5004a00040118197002e0e8c1928029025600bc028810f086e045c2ee85e303924a1400c83cd00b900be000828501060c0a014c29901060b12012c665004700cc0204001802e0f1c0008023009a00a401282fd00ae0982012c029004a005c08881cc8053005c00281690042008c0268005066a2f6c1e38007005e093a012c3c7000a0084011804d002e001c012824f17b60cd40148327065e00be18d814e805300140108023004a2f6c18f841b10a6053a012c017064a008c02681b08047005c0028023067a04ba011c005002e062c00b833d00460f1c01080070ad200a4017830b20ba059402c4023802e00840118025067a00be2b4802907fe4042012c0050316005a011c017078e000404b8005076a0cf40028017078e000401083fb04e600a43f08022804304d400bc03b078e008401282dd033a012c11f8d0f002e40ec57183cd033500960ce82f5009600841fb8017007649d41d3802f02960092010c04b033a008401c8035003a00c201ac03900420f240ce804b006a255410d4035809600e40ce83c9002e255417f83ed0676044441f91b7006a) (q (ReplayFast.packedGroup 5 0x28c462f85a3025e40e480e8ee301a6409a008c0030042003401f800900360144007801d0022004c025802d0089004e009801716be017c001803b011e2cd200bc0031c1e3a8400080f11d090046001801d0042003401f80090036003c0088e0f052a3762008c003001a00242fe8011009620b4024401180060074004801b001a081c5af803f0016004400080131c4a0494296401380463eba008c003007a006c00783f9007e0024006820700420144018800b0c52006427e81ff00ae004c8878f9f0696005c02d80551bbe017400840218006003401f8009003600f4007800b003a27bc50d8041013a28c42e98d8512fe25ac0478223004100360148025001a1c9c00d800f0062002c02140298006009400d800f001627ac01b803312290096006801d004a00a4001804b0036003c0188629005e00d2014c03f0ff20072012c00d007a011c001800d0046003c0268aef004a00e40478b2e804b000c00e800d001e1c9c00d8031100a38042cd8024801b00fc004801b007a00740068003001e37b4018801d0052174c000805912e6328a014c003003a003c6f6800b00561fe402c812b0b460086001800f0016014a006c003001e00c40058021009600a46f5812b237e178c0ff800d12ea023c029c3f909fa03448cf4029800600040148b5f18e900fe004801b003a00fc099810f0082014c0108059801e002c5068001143d014e00d803f0266003c018800b0e4e010e01080591c0101060078031001600744d18a1300020104514403f8006002400d800b007e00ec4f7859d04d900fe001800f007e37b46d48003001e37b400d800b005209b410c8037011e0572014c003000200a459c808f01aa245201fc003009600f40078031008e00d64688c6a803b000c00d801d002a00fc005800f130e04cc5e68035122900fe001801d00360c740058133130d00760048015001e00c400e804d007e2dec02188d1180100fe00a8031003a1c9c01a8061007e014a01ac003003602740ad85a300690186001800f009a00f400d806107f2168c3c0803480c345f47a8915b227a0b24155822b10221e9491a891504a9007600e8bdb00022f9a00ec0090006006c2e9800b06f6003c01e80610056007402140618006006c2e9800b06f6003c030803517a600762d1812b07f213f400e805680c3006c0134041943603740204053983630340119212807f09d41b5803e803b000c00e4037806e000e01e8002804700c4011869700123202011c023000a1a5c0048be28087003c0048c0480471a8c34b86a500ca008c1b5806100a6018c6044023807a010c011869700360274034813300cd01a6296811100cf) (ReplayFast.packedGroup 3 0x3600140078015001a00040048011002e013400e803101ba0062000c009001a013400080070042004c095800b003e000c9c0400d809a0024006804f0002002c0118a1901e23a02011c001003a02740118133113d008e01389f6801b00c4005801d0012003450c897319390036005801d00120274006832313410036006804d01ba0072006c00b003a002474c800d1445000e001826c8043000c6f5401f800627b200cc00318d9005e0018e0a8027000c70b40118006386a006c1110266007a004c003001e00c4005801d007a006c004803f001a00840088c9f18e217f4088809d105a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33536 : (runProg 6 (evenMask 217) (s33536,get4 s33536 0) p33536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h92 h94 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7064,(R u1 Z4 1)⟩,⟨Z778,Z4876,Z778,Z778⟩,⟨Z1763,Z5403,Z1763,Z1763⟩,⟨(R u57 Z2515 57),Z5768,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z268,(R (R Z4220 u43 43) u107 107),(R Z7219 u83 83),Z268⟩,⟨Z1070,Z4992,Z1070,Z1070⟩,⟨Z1951,(R (R Z5478 u43 43) u107 107),Z1951,Z1951⟩,⟨Z2758,Z5838,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z428 65),Z4545,(R Z7437 u88 88),(R u65 Z428 65)⟩,⟨(R u92 Z1317 92),Z5220,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2079,Z5595,Z2079,Z2079⟩,⟨(R u57 Z3019 57),(R Z6772 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z621,Z4782,(R Z7714 u88 88),Z621⟩,⟨Z1583,Z5324,Z1583,Z1583⟩,⟨(R u110 Z2325 110),Z5682,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3974,(R Z7099 u83 83),(R u65 Z25 65)⟩,⟨Z807,Z4896,Z807,Z807⟩,⟨Z1820,Z5421,Z1820,Z1820⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z5785,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z314 7),Z4319,Z7269,(R u7 Z314 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5013,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z5497,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2840,Z5861,Z2840,Z2840⟩⟩,⟨⟨Z478,(R (R Z4602 u43 43) u107 107),Z7483,Z478⟩,⟨(R u92 Z1423 92),Z5261,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2140,(R (R Z5619 u43 43) u107 107),Z2140,Z2140⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R Z6795 u68 68) u82 82) u88 88),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4808,Z7809,(R (R Z673 u30 30) u142 142)⟩,⟨Z1605,Z5353,Z1605,Z1605⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5704,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,Z7145,(R u1 Z43 1)⟩,⟨Z884,Z4942,Z884,Z884⟩,⟨(R u116 Z1856 116),(R (R Z5445 u43 43) u107 107),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2651,(R (R Z5801 u43 43) u107 107),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4386 u43 43) u107 107),Z7303,(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z5033,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5524,Z2030,Z2030⟩,⟨Z2865,(R (R Z6720 u68 68) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z522,Z4659,(R Z7548 u82 82),Z522⟩,⟨(R u92 Z1439 92),(R (R Z5280 u43 43) u107 107),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2253,Z5642,Z2253,Z2253⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6835 u68 68) u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4836,Z705,Z705⟩,⟨(R u65 Z1695 65),Z5370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,(R (R Z5722 u43 43) u107 107),Z2437,Z2437⟩,⟨Z3524,Z6943,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z163,Z4082,Z7176,Z163⟩,⟨Z1030,Z4964,Z1030,Z1030⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨(R u116 Z2706 116),Z5818,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4467,Z7378,(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),Z5056,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,Z5563,Z2057,Z2057⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),(R Z6743 u68 68),(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z561,(R (R Z4742 u43 43) u107 107),(R Z7613 u83 83),Z561⟩,⟨(R Z1499 u125 125),Z5299,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2284,Z5666,Z2284,Z2284⟩,⟨Z3355,(R Z6870 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4856,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R (R Z5386 u43 43) u107 107),Z1729,Z1729⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z5748,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3645,Z7017,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R Z7071 u88 88),(R u1 Z12 1)⟩,⟨Z784,Z4880,Z784,Z784⟩,⟨Z1771,Z5407,Z1771,Z1771⟩,⟨(R u121 Z2535 121),Z5773,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,Z4260,(R Z7227 u88 88),Z287⟩,⟨Z1075,Z4996,Z1075,Z1075⟩,⟨Z1957,Z5482,Z1957,Z1957⟩,⟨(R (R Z2769 u118 118) u125 125),Z5842,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z446,Z4565,Z7457,Z446⟩,⟨Z1358,(R (R Z5238 u43 43) u107 107),Z1358,Z1358⟩,⟨Z2083,Z5602,Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R (R Z6780 u68 68) u83 83),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z635,Z4791,Z7769,Z635⟩,⟨Z1589,Z5332,Z1589,Z1589⟩,⟨Z2334,Z5688,Z2334,Z2334⟩,⟨Z3424,Z6900,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3990,(R Z7106 u83 83),(R u65 Z29 65)⟩,⟨Z811,Z4902,Z811,Z811⟩,⟨Z1827,Z5426,Z1827,Z1827⟩,⟨Z2613,(R (R Z5789 u43 43) u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z4332,Z7275,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5018,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5503,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z5868,Z2850,Z2850⟩⟩,⟨⟨Z486,(R (R Z4614 u43 43) u107 107),(R Z7503 u82 82),Z486⟩,⟨(R u92 Z1427 92),(R (R Z5268 u43 43) u107 107),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5623 u43 43) u107 107),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3228,(R (R Z6810 u68 68) u83 83),Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4813,Z7824,(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5357,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2403,Z5709,Z2403,Z2403⟩,⟨Z3491,Z6926,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,Z7151,(R u65 Z68 65)⟩,⟨(R Z888 u20 20),Z4947,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨(R u116 Z2694 116),(R (R Z5805 u43 43) u107 107),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4421,(R Z7315 u82 82),(R u7 Z335 7)⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨Z2036,Z5528,Z2036,Z2036⟩,⟨Z2873,(R Z6726 u68 68),Z2873,Z2873⟩⟩,⟨⟨(R Z543 u107 107),Z4667,(R Z7561 u82 82),(R Z543 u107 107)⟩,⟨Z1461,(R (R Z5284 u43 43) u107 107),Z1461,Z1461⟩,⟨Z2257,Z5650,Z2257,Z2257⟩,⟨Z3318,(R Z6852 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4840 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5374,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u107 107),Z5729,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3548,(R Z6963 u83 83),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4088 u43 43) u107 107),Z7183,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z4977,Z1044,Z1044⟩,⟨Z1921,Z5466,Z1921,Z1921⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5822,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4485,(R Z7402 u82 82),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5203,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2062,Z5579,Z2062,Z2062⟩,⟨(R u57 Z2945 57),(R Z6748 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z579,Z4747,(R Z7627 u83 83),Z579⟩,⟨Z1557,Z5309,Z1557,Z1557⟩,⟨(R Z2291 u107 107),Z5670,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3373,(R Z6878 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4861,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z5390,Z1735,Z1735⟩,⟨(R u110 Z2484 110),(R (R Z5753 u43 43) u107 107),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3661,(R Z7039 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z7078,(R u1 Z16 1)⟩,⟨Z796,Z4885,Z796,Z796⟩,⟨(R Z1791 u43 43),Z5411,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2544 121),Z5777,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z294,Z4276,(R Z7243 u88 88),Z294⟩,⟨Z1082,Z5000,Z1082,Z1082⟩,⟨(R u110 Z1965 110),Z5486,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2826,Z5849,Z2826,Z2826⟩⟩,⟨⟨Z456,Z4582,Z7465,Z456⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5249 u43 43) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2100 57),Z5609,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3055 121),(R Z6785 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,Z4799,Z7783,Z647⟩,⟨Z1595,(R (R Z5343 u43 43) u107 107),Z1595,Z1595⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5692,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3430,(R Z6906 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4002,(R Z7120 u88 88),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R (R Z5434 u43 43) u107 107),Z1836,Z1836⟩,⟨Z2633,(R (R Z5793 u43 43) u107 107),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),Z4342,Z7287,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5022 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z5508,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2854,Z5872,Z2854,Z2854⟩⟩,⟨⟨Z490,(R (R Z4619 u43 43) u107 107),(R (R Z7515 u82 82) u88 88),Z490⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5272,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u110 Z2169 110),Z5629,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z6814 u68 68) u83 83),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z683,Z4828,Z7843,Z683⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5361,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2411,Z5714,Z2411,Z2411⟩,⟨Z3501,(R Z6933 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,Z7155,(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z4952,Z935,Z935⟩,⟨Z1879,Z5453,Z1879,Z1879⟩,⟨(R u116 Z2698 116),(R (R Z5809 u43 43) u107 107),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4434 u43 43) u107 107),(R Z7332 u88 88),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),Z5043,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2044,Z5549,Z2044,Z2044⟩,⟨Z2877,(R Z6733 u68 68),Z2877,Z2877⟩⟩,⟨⟨Z547,Z4688,(R Z7598 u83 83),Z547⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5288,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2261,Z5656,Z2261,Z2261⟩,⟨Z3323,(R Z6859 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),Z4844,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1714,Z5378,Z1714,Z1714⟩,⟨(R Z2453 u107 107),Z5736,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3609,Z6978,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4107,Z7195,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,Z4983,Z1053,Z1053⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨Z2719,Z5826,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z401 1),Z4491,(R Z7407 u82 82),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),Z5210,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z5586,Z2071,Z2071⟩,⟨(R u121 Z2955 121),(R Z6755 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u92 Z591 92),Z4772,Z7668,(R u92 Z591 92)⟩,⟨Z1566,Z5316,Z1566,Z1566⟩,⟨Z2295,(R (R Z5674 u43 43) u107 107),Z2295,Z2295⟩,⟨Z3382,Z6886,Z3382,Z3382⟩⟩,⟨⟨Z768,Z4866,Z768,Z768⟩,⟨Z1753,Z5394,Z1753,Z1753⟩,⟨(R u110 Z2491 110),(R (R Z5757 u43 43) u107 107),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3670,Z7045,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3927,(R Z7088 u82 82),(R u65 Z20 65)⟩,⟨Z802,Z4889,Z802,Z802⟩,⟨(R Z1816 u107 107),Z5415,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2551 121),Z5781,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z298,Z4308,Z7265,Z298⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5008,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),Z5490,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2832,Z5856,Z2832,Z2832⟩⟩,⟨⟨Z462,(R (R Z4591 u43 43) u107 107),Z7474,Z462⟩,⟨Z1386,Z5256,Z1386,Z1386⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6789 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z653,(R (R Z4804 u43 43) u107 107),Z7799,Z653⟩,⟨Z1601,Z5349,Z1601,Z1601⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5696,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3446,Z6913,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4012,(R Z7124 u88 88),(R u1 Z38 1)⟩,⟨Z873,Z4933,Z873,Z873⟩,⟨(R u116 Z1847 116),Z5441,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2642 116),(R (R Z5797 u43 43) u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4356,(R Z7296 u88 88),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5026 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5516,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2859,(R Z6716 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z514,Z4641,(R Z7538 u82 82),Z514⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5276,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2177,Z5636,Z2177,Z2177⟩,⟨Z3256,(R Z6824 u68 68),Z3256,Z3256⟩⟩,⟨⟨(R u110 Z691 110),Z4832,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1672 1),Z5366,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2426 u43 43),(R (R Z5718 u43 43) u107 107),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3517,Z6939,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4068,Z7164,(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R Z4957 u43 43) u107 107),Z943,Z943⟩,⟨Z1894,Z5458,Z1894,Z1894⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5813 u43 43) u107 107),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4450,Z7366,(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),Z5049,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,(R (R Z5554 u43 43) u107 107),Z2052,Z2052⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6739 u68 68),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z553,Z4732,(R Z7607 u83 83),Z553⟩,⟨(R (R Z1495 u94 94) u125 125),Z5294,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2280,Z5661,Z2280,Z2280⟩,⟨Z3328,(R Z6865 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),Z4849,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R (R Z5382 u43 43) u107 107),Z1723,Z1723⟩,⟨Z2463,Z5740,Z2463,Z2463⟩,⟨Z3632,(R Z6988 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z4114,(R (R Z7204 u82 82) u88 88),Z247⟩,⟨Z1060,Z4988,Z1060,Z1060⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5474 u43 43) u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z5833,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z421 65),Z4507,(R Z7418 u83 83),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5214,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2075,Z5590,Z2075,Z2075⟩,⟨(R u121 Z2962 121),(R Z6759 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,Z4777,(R Z7705 u88 88),Z609⟩,⟨Z1579,Z5320,Z1579,Z1579⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z5678 u43 43) u107 107),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3388,(R Z6890 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z773,(R (R Z4871 u43 43) u107 107),Z773,Z773⟩,⟨Z1759,Z5398,Z1759,Z1759⟩,⟨(R Z2505 u128 128),Z5762,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3726,Z7056,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R Z7068 u82 82),(R u1 Z5 1)⟩,⟨Z779,Z4877,Z779,Z779⟩,⟨Z1764,Z5404,Z1764,Z1764⟩,⟨(R u57 Z2518 57),Z5770,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z4248,(R Z7220 u83 83),Z269⟩,⟨Z1072,(R (R Z4993 u43 43) u107 107),Z1072,Z1072⟩,⟨(R u110 Z1952 110),(R (R Z5479 u43 43) u107 107),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2761,Z5839,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4554 u43 43) u107 107),(R Z7439 u88 88),(R u65 Z430 65)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5221,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2080,Z5596,Z2080,Z2080⟩,⟨(R u57 Z3020 57),(R Z6774 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,Z4787,(R Z7715 u88 88),Z625⟩,⟨Z1584,Z5325,Z1584,Z1584⟩,⟨(R u110 Z2326 110),Z5685,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3417,Z6896,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3976,(R Z7100 u83 83),(R u65 Z26 65)⟩,⟨Z808,Z4897,Z808,Z808⟩,⟨Z1822,(R (R Z5422 u43 43) u107 107),Z1822,Z1822⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z5786,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z315 7),Z4321,Z7272,(R u7 Z315 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5015,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z5498,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z5862,Z2842,Z2842⟩⟩,⟨⟨Z481,(R (R Z4603 u43 43) u107 107),Z7485,Z481⟩,⟨(R u92 Z1424 92),Z5264,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2145,(R (R Z5620 u43 43) u107 107),Z2145,Z2145⟩,⟨(R u116 (R u92 Z3106 92) 116),(R (R Z6798 u68 68) u82 82),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4810,Z7812,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R (R Z5354 u43 43) u107 107),Z1606,Z1606⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5705,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3472,(R Z6921 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,Z7146,(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z4944,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 Z1858 116),Z5446,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2656,(R (R Z5802 u43 43) u107 107),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z4396,(R Z7308 u82 82),(R u71 Z332 71)⟩,⟨Z1184,Z5034,Z1184,Z1184⟩,⟨Z2031,Z5525,Z2031,Z2031⟩,⟨Z2866,(R Z6723 u68 68),Z2866,Z2866⟩⟩,⟨⟨Z525,Z4660,(R Z7549 u82 82),Z525⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5281 u43 43) u107 107),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2254,Z5645,Z2254,Z2254⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6848 u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4837,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5371,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,(R (R Z5723 u43 43) u107 107),Z2441,Z2441⟩,⟨Z3545,(R Z6950 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4084,Z7179,(R Z164 u20 20)⟩,⟨Z1032,Z4965,Z1032,Z1032⟩,⟨Z1909,Z5463,Z1909,Z1909⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5819,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4473,(R (R Z7398 u82 82) u83 83),(R (R Z386 u68 68) u88 88)⟩,⟨(R u121 Z1268 121),Z5193,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,Z5564,Z2058,Z2058⟩,⟨(R u57 Z2939 57),(R Z6744 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z564,Z4743,(R Z7614 u83 83),Z564⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨Z2285,Z5667,Z2285,Z2285⟩,⟨Z3357,(R Z6874 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1730,(R (R Z5387 u43 43) u107 107),Z1730,Z1730⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z5749,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3647,Z7018,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,Z7074,(R u1 Z13 1)⟩,⟨Z787,Z4881,Z787,Z787⟩,⟨(R Z1787 u43 43),Z5408,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2538 121),Z5774,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z290,Z4263,Z7231,Z290⟩,⟨Z1076,Z4997,Z1076,Z1076⟩,⟨(R u110 Z1959 110),Z5483,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5845,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4570,Z7461,Z450⟩,⟨Z1359,Z5245,Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z5605,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6781 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z641,Z4792,Z7772,Z641⟩,⟨Z1591,Z5338,Z1591,Z1591⟩,⟨Z2336,Z5689,Z2336,Z2336⟩,⟨Z3425,Z6901,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,(R Z7107 u88 88),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4903,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z5429,Z1829,Z1829⟩,⟨Z2626,(R (R Z5790 u43 43) u107 107),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4334 u43 43) u107 107),Z7278,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5504,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z5869,Z2851,Z2851⟩⟩,⟨⟨Z487,(R (R Z4615 u43 43) u107 107),(R Z7505 u82 82),Z487⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5269,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z5624 u43 43) u107 107),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3231,(R (R Z6811 u68 68) u83 83),Z3231,Z3231⟩⟩,⟨⟨Z679,Z4814,Z7827,Z679⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5358,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2404,Z5710,Z2404,Z2404⟩,⟨Z3495,Z6927,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,Z7152,(R u65 Z70 65)⟩,⟨(R Z890 u20 20),Z4948,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1873,Z5450,Z1873,Z1873⟩,⟨(R u116 Z2695 116),(R (R Z5806 u43 43) u107 107),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4422,(R Z7320 u83 83),(R u7 Z336 7)⟩,⟨Z1202,Z5040,Z1202,Z1202⟩,⟨Z2038,Z5530,Z2038,Z2038⟩,⟨Z2874,(R Z6727 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R Z544 u107 107),Z4668,(R (R Z7567 u83 83) u88 88),(R Z544 u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5285,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2258,Z5652,Z2258,Z2258⟩,⟨Z3319,(R Z6855 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4841,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5375,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u107 107),Z5730,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3550,(R Z6964 u83 83),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R Z7191 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z4978,Z1046,Z1046⟩,⟨Z1922,Z5467,Z1922,Z1922⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5823,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4486,(R Z7403 u82 82),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),Z5204,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2064,Z5580,Z2064,Z2064⟩,⟨(R u57 Z2946 57),(R Z6749 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u92 Z582 92),Z4748,(R Z7634 u88 88),(R u92 Z582 92)⟩,⟨Z1560,Z5310,Z1560,Z1560⟩,⟨(R Z2292 u107 107),Z5671,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3375,(R Z6880 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z754,Z4862,Z754,Z754⟩,⟨Z1740,Z5391,Z1740,Z1740⟩,⟨Z2485,(R (R Z5754 u43 43) u107 107),Z2485,Z2485⟩,⟨Z3663,(R Z7040 u83 83),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3895,(R (R Z7082 u82 82) u83 83),(R u1 Z17 1)⟩,⟨Z797,Z4886,Z797,Z797⟩,⟨(R Z1813 u107 107),Z5412,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2547 121),Z5778,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,Z4284,(R Z7244 u88 88),Z295⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨(R u110 Z1968 110),Z5487,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2827,Z5850,Z2827,Z2827⟩⟩,⟨⟨Z457,Z4583,Z7468,Z457⟩,⟨(R Z1367 u155 155),Z5251,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u57 Z2102 57),Z5610,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3057 121),(R Z6786 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z650,Z4800,Z7787,Z650⟩,⟨Z1597,Z5344,Z1597,Z1597⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5693,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3441,Z6909,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R Z7121 u88 88),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1839 u52 52) u164 164),Z5435,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z5794 u43 43) u107 107),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z324 71),Z4343,Z7289,(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R Z5023 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z5511,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2855,(R Z6713 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z491,Z4625,(R (R Z7518 u82 82) u88 88),Z491⟩,⟨(R u92 Z1432 92),Z5273,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2171,Z5630,Z2171,Z2171⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z6818 u68 68) u88 88),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4829 u43 43) u107 107),Z7850,(R u110 Z685 110)⟩,⟨Z1659,Z5362,Z1659,Z1659⟩,⟨Z2417,Z5715,Z2417,Z2417⟩,⟨Z3503,Z6934,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,Z7157,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z4953,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1883,Z5454,Z1883,Z1883⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5810 u43 43) u107 107),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4435 u43 43) u107 107),Z7334,(R u7 Z340 7)⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨Z2047,Z5550,Z2047,Z2047⟩,⟨Z2878,(R (R Z6734 u68 68) u82 82),Z2878,Z2878⟩⟩,⟨⟨Z548,Z4716,(R Z7601 u83 83),Z548⟩,⟨Z1484,Z5290,Z1484,Z1484⟩,⟨Z2262,Z5657,Z2262,Z2262⟩,⟨Z3325,(R Z6860 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z4845,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1717,Z5379,Z1717,Z1717⟩,⟨Z2454,Z5737,Z2454,Z2454⟩,⟨Z3610,(R Z6983 u88 88),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4108,Z7197,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z4985,Z1054,Z1054⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨Z2731,Z5827,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z402 1),Z4494,(R (R Z7412 u83 83) u88 88),(R u1 Z402 1)⟩,⟨Z1282,Z5211,Z1282,Z1282⟩,⟨Z2072,Z5587,Z2072,Z2072⟩,⟨(R u121 Z2956 121),(R Z6756 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z594 u68 68),Z4773,(R Z7698 u88 88),(R Z594 u68 68)⟩,⟨Z1574,Z5317,Z1574,Z1574⟩,⟨Z2310,(R (R Z5675 u43 43) u107 107),Z2310,Z2310⟩,⟨Z3384,(R Z6887 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z770,Z4867,Z770,Z770⟩,⟨Z1755,Z5395,Z1755,Z1755⟩,⟨(R u110 Z2493 110),(R (R Z5758 u43 43) u107 107),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3689,Z7046,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R Z7090 u82 82),(R u65 Z21 65)⟩,⟨Z804,Z4891,Z804,Z804⟩,⟨(R Z1817 u107 107),Z5416,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2556,Z5782,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z4309,Z7266,(R u7 Z304 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5010,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),Z5492,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,Z5858,Z2833,Z2833⟩⟩,⟨⟨Z470,(R (R Z4594 u43 43) u107 107),Z7475,Z470⟩,⟨(R Z1393 u83 83),Z5257,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R Z2131 u107 107),Z5616,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6790 u68 68),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z654,Z4805,Z7800,Z654⟩,⟨Z1602,Z5350,Z1602,Z1602⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5698,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3447,Z6917,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4014 u43 43) u107 107),Z7138,(R u1 Z39 1)⟩,⟨Z881,Z4935,Z881,Z881⟩,⟨Z1849,Z5442,Z1849,Z1849⟩,⟨(R u116 Z2644 116),(R (R Z5798 u43 43) u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4362,Z7298,(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5027 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5519,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2860,(R (R Z6717 u68 68) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z515 u43 43),Z4643,(R Z7539 u82 82),(R Z515 u43 43)⟩,⟨(R u92 Z1436 92),(R (R Z5277 u43 43) u107 107),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u110 Z2180 110),Z5637,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3257,(R (R Z6831 u68 68) u88 88),Z3257,Z3257⟩⟩,⟨⟨(R u110 Z693 110),Z4833,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u65 Z1689 65),Z5367,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u43 43),(R (R Z5719 u43 43) u107 107),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3519,Z6940,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z156,Z4071,Z7166,Z156⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z1895,Z5459,Z1895,Z1895⟩,⟨(R u116 Z2703 116),(R (R Z5814 u43 43) u107 107),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4459,Z7370,(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),Z5052,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2053,(R (R Z5556 u43 43) u107 107),Z2053,Z2053⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6740 u68 68),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z555,Z4736,(R Z7608 u83 83),Z555⟩,⟨(R (R Z1496 u94 94) u125 125),Z5295,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2281,(R (R Z5663 u43 43) u107 107),Z2281,Z2281⟩,⟨Z3351,(R Z6866 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),Z4851,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R (R Z5383 u43 43) u107 107),Z1724,Z1724⟩,⟨Z2472,Z5741,Z2472,Z2472⟩,⟨Z3635,Z7005,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z263,Z4116,(R Z7208 u82 82),Z263⟩,⟨Z1062,Z4989,Z1062,Z1062⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5475 u43 43) u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z5834,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z422 65),Z4515,(R Z7419 u83 83),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5215,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2076,Z5591,Z2076,Z2076⟩,⟨(R u121 Z2963 121),(R Z6760 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,Z4778,(R Z7707 u88 88),Z615⟩,⟨Z1580,Z5321,Z1580,Z1580⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z5679 u43 43) u107 107),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨Z774,(R (R Z4872 u43 43) u107 107),Z774,Z774⟩,⟨Z1760,Z5399,Z1760,Z1760⟩,⟨Z2507,Z5765,Z2507,Z2507⟩,⟨Z3752,(R Z7057 u88 88),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R Z7069 u83 83),(R u1 Z6 1)⟩,⟨Z780,Z4878,Z780,Z780⟩,⟨Z1765,Z5405,Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z5771,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z270,Z4254,(R Z7222 u83 83),Z270⟩,⟨Z1073,Z4994,Z1073,Z1073⟩,⟨Z1954,(R (R Z5480 u43 43) u107 107),Z1954,Z1954⟩,⟨(R (R Z2766 u118 118) u125 125),Z5840,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4555 u43 43) u107 107),(R Z7440 u88 88),(R u65 Z431 65)⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨Z2081,Z5598,Z2081,Z2081⟩,⟨(R u57 Z3022 57),(R Z6775 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z628,Z4789,(R Z7723 u88 88),Z628⟩,⟨Z1586,Z5326,Z1586,Z1586⟩,⟨(R u110 Z2330 110),Z5686,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3418,Z6897,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3983,(R Z7102 u83 83),(R u65 Z27 65)⟩,⟨Z809,Z4899,Z809,Z809⟩,⟨Z1823,Z5423,Z1823,Z1823⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z5787,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),Z4323,Z7273,(R u7 Z316 7)⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),Z5016,(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z5501,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z5864,Z2843,Z2843⟩⟩,⟨⟨Z483,(R (R Z4610 u43 43) u107 107),(R (R Z7489 u82 82) u83 83),Z483⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5265,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2151,(R (R Z5621 u43 43) u107 107),Z2151,Z2151⟩,⟨(R u116 (R u92 Z3117 92) 116),(R (R Z6799 u68 68) u82 82),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4811,Z7814,(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z5355,Z1614,Z1614⟩,⟨(R u110 Z2396 110),Z5707,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3488,Z6923,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,Z7147,(R u1 Z45 1)⟩,⟨(R Z886 u20 20),Z4945,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u116 Z1861 116),Z5447,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2665 u83 83),(R (R Z5803 u43 43) u107 107),(R Z2665 u83 83),(R Z2665 u83 83)⟩⟩,⟨⟨(R u71 Z333 71),Z4413,(R (R Z7309 u82 82) u88 88),(R u71 Z333 71)⟩,⟨Z1191,Z5036,Z1191,Z1191⟩,⟨Z2032,Z5526,Z2032,Z2032⟩,⟨Z2868,(R Z6724 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z540,Z4665,(R Z7557 u82 82),Z540⟩,⟨(R u92 Z1443 92),(R (R Z5282 u43 43) u107 107),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2255,Z5646,Z2255,Z2255⟩,⟨(R Z3263 u125 125),(R Z6849 u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4838,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5372,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,(R (R Z5724 u43 43) u107 107),Z2443,Z2443⟩,⟨Z3546,(R Z6955 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4086 u43 43) u107 107),Z7180,(R Z166 u20 20)⟩,⟨Z1038,Z4966,Z1038,Z1038⟩,⟨Z1919,(R (R Z5464 u43 43) u107 107),Z1919,Z1919⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5820,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z387,Z4475,(R Z7399 u82 82),Z387⟩,⟨(R u121 Z1270 121),Z5196,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,Z5570,Z2059,Z2059⟩,⟨(R u57 Z2940 57),(R Z6745 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u92 Z575 92),Z4745,(R Z7615 u83 83),(R u92 Z575 92)⟩,⟨Z1554,Z5305,Z1554,Z1554⟩,⟨Z2286,Z5668,Z2286,Z2286⟩,⟨Z3359,(R Z6875 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4859 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R (R Z5388 u43 43) u107 107),Z1732,Z1732⟩,⟨(R u110 Z2481 110),Z5750,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3649,Z7027,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7075,(R u1 Z14 1)⟩,⟨Z790,Z4883,Z790,Z790⟩,⟨Z1788,Z5409,Z1788,Z1788⟩,⟨(R u121 Z2541 121),Z5775,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z4265,(R Z7240 u88 88),Z292⟩,⟨Z1077,Z4998,Z1077,Z1077⟩,⟨(R u110 Z1961 110),Z5484,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2771 u125 125),Z5847,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z452,Z4576,Z7463,Z452⟩,⟨Z1361,Z5247,Z1361,Z1361⟩,⟨(R u57 Z2091 57),Z5606,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3045 121),(R (R Z6782 u68 68) u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z644,Z4793,Z7777,Z644⟩,⟨Z1592,Z5340,Z1592,Z1592⟩,⟨Z2339,Z5690,Z2339,Z2339⟩,⟨Z3427,(R Z6903 u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3996,Z7110,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4921,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z5432,Z1831,Z1831⟩,⟨Z2629,(R (R Z5791 u43 43) u107 107),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4335 u43 43) u107 107),Z7283,(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5020,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z5505,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z5870,Z2852,Z2852⟩⟩,⟨⟨Z488,(R (R Z4617 u43 43) u107 107),(R Z7508 u82 82),Z488⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5270,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5625,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z6812 u68 68) u83 83),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z680,Z4824,Z7837,Z680⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5359,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2405,Z5711,Z2405,Z2405⟩,⟨Z3498,Z6928,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z4044,Z7153,Z88⟩,⟨Z928,Z4950,Z928,Z928⟩,⟨Z1874,Z5451,Z1874,Z1874⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5807 u43 43) u107 107),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4427,(R Z7325 u83 83),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),Z5041,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,Z5540,Z2041,Z2041⟩,⟨Z2875,(R Z6731 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R Z545 u107 107),Z4671,(R (R Z7580 u83 83) u88 88),(R Z545 u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5286,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2259,Z5653,Z2259,Z2259⟩,⟨Z3321,(R Z6856 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z4842,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z5376,Z1712,Z1712⟩,⟨Z2451,Z5731,Z2451,Z2451⟩,⟨Z3559,(R Z6971 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,Z7193,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z4979,Z1049,Z1049⟩,⟨Z1923,Z5468,Z1923,Z1923⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5824,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4487,(R Z7404 u82 82),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),Z5206,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,Z5582,Z2069,Z2069⟩,⟨(R u57 Z2947 57),(R (R Z6751 u68 68) u83 83),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u92 Z584 92),Z4749,(R Z7636 u88 88),(R u92 Z584 92)⟩,⟨Z1562,Z5312,Z1562,Z1562⟩,⟨(R Z2293 u107 107),(R (R Z5672 u43 43) u107 107),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩,⟨⟨Z758,Z4863,Z758,Z758⟩,⟨Z1744,Z5392,Z1744,Z1744⟩,⟨Z2487,(R (R Z5755 u43 43) u107 107),Z2487,Z2487⟩,⟨Z3665,(R Z7042 u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3915,(R Z7083 u82 82),(R u1 Z18 1)⟩,⟨Z798,Z4887,Z798,Z798⟩,⟨Z1814,Z5413,Z1814,Z1814⟩,⟨(R u121 Z2548 121),Z5779,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z4303,Z7258,Z296⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5006,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1973 u118 118),Z5488,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2828,Z5852,Z2828,Z2828⟩⟩,⟨⟨Z459,Z4584,Z7469,Z459⟩,⟨(R u92 Z1370 92),Z5253,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u121 Z2115 121),Z5612,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z6787 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z651,Z4801,Z7793,Z651⟩,⟨Z1598,Z5345,Z1598,Z1598⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5694,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3443,Z6910,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R Z7122 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z859 u82 82) u83 83),(R (R Z4928 u43 43) u107 107),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R (R Z1844 u52 52) u164 164),Z5437,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z5795 u43 43) u107 107),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z325 71),Z4350,(R Z7293 u82 82),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5024 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R (R Z5512 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2856,(R Z6714 u68 68),Z2856,Z2856⟩⟩,⟨⟨Z492,Z4627,(R Z7532 u82 82),Z492⟩,⟨(R u92 Z1433 92),Z5274,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u110 Z2173 110),Z5632,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3254,(R Z6821 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u110 Z687 110),Z4830,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1663 1),Z5363,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u43 43),Z5716,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z6935 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4062,Z7158,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z4954,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R (R Z5455 u43 43) u107 107),Z1885,Z1885⟩,⟨(R u116 Z2700 116),(R (R Z5811 u43 43) u107 107),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R Z7346 u88 88),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5046,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2048,(R (R Z5551 u43 43) u107 107),Z2048,Z2048⟩,⟨Z2888,(R (R Z6735 u68 68) u83 83),Z2888,Z2888⟩⟩,⟨⟨Z550,Z4722,(R Z7604 u83 83),Z550⟩,⟨Z1487,Z5291,Z1487,Z1487⟩,⟨(R Z2266 u43 43),Z5659,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3326,(R Z6863 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),Z4846,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,Z5380,Z1718,Z1718⟩,⟨Z2459,Z5738,Z2459,Z2459⟩,⟨Z3611,(R Z6984 u88 88),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4111,Z7198,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,Z4986,Z1056,Z1056⟩,⟨Z1931,Z5472,Z1931,Z1931⟩,⟨Z2735,Z5830,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z4505,(R Z7415 u83 83),(R u65 Z415 65)⟩,⟨Z1288,Z5212,Z1288,Z1288⟩,⟨Z2073,Z5588,Z2073,Z2073⟩,⟨(R u121 Z2957 121),(R Z6757 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4774,(R Z7701 u88 88),Z599⟩,⟨Z1577,(R (R Z5318 u43 43) u107 107),Z1577,Z1577⟩,⟨Z2313,(R (R Z5676 u43 43) u107 107),Z2313,Z2313⟩,⟨Z3385,(R Z6888 u83 83),Z3385,Z3385⟩⟩,⟨⟨Z771,(R (R Z4868 u43 43) u107 107),Z771,Z771⟩,⟨Z1757,Z5396,Z1757,Z1757⟩,⟨(R u110 Z2495 110),(R (R Z5759 u43 43) u107 107),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3691,Z7048,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3939 u43 43) u107 107),(R Z7091 u82 82),(R u65 Z22 65)⟩,⟨Z805,Z4892,Z805,Z805⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨Z2560,Z5783,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z4316,Z7267,(R u7 Z306 7)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5011,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u7 Z1986 7),Z5494,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z5859,Z2836,Z2836⟩⟩,⟨⟨Z472,(R (R Z4595 u43 43) u107 107),Z7479,Z472⟩,⟨(R u92 Z1421 92),Z5258,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2136,(R (R Z5617 u43 43) u107 107),Z2136,Z2136⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6792 u68 68),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z657,Z4806,Z7804,Z657⟩,⟨Z1603,Z5351,Z1603,Z1603⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5700,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3469,(R Z6918 u82 82),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,Z7140,(R u1 Z40 1)⟩,⟨Z882,Z4940,Z882,Z882⟩,⟨(R u116 Z1850 116),Z5443,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2645 116),(R (R Z5799 u43 43) u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4364,Z7300,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5028 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5522,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2862,(R (R Z6718 u68 68) u83 83),Z2862,Z2862⟩⟩,⟨⟨(R Z518 u43 43),Z4644,(R Z7542 u82 82),(R Z518 u43 43)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5278 u43 43) u107 107),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2186 u122 122),Z5640,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6832 u68 68) u88 88),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u110 Z696 110),Z4834,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1692 65),Z5368,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,(R (R Z5720 u43 43) u107 107),Z2430,Z2430⟩,⟨Z3521,Z6941,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z4074,Z7167,Z159⟩,⟨Z1025,Z4960,Z1025,Z1025⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨(R u116 Z2704 116),(R (R Z5816 u43 43) u107 107),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4462,Z7373,(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5053,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2054,(R (R Z5557 u43 43) u107 107),Z2054,Z2054⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z6741 u68 68),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z557,Z4739,(R Z7611 u83 83),Z557⟩,⟨(R (R Z1497 u94 94) u125 125),Z5296,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2282,Z5664,Z2282,Z2282⟩,⟨Z3352,(R Z6868 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),Z4852,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1725,(R (R Z5384 u43 43) u107 107),Z1725,Z1725⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z5745,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3642,Z7009,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z265,Z4191,(R Z7210 u82 82),Z265⟩,⟨Z1064,Z4990,Z1064,Z1064⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5476 u43 43) u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z5835,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z424 65),Z4523,Z7427,(R u65 Z424 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5216,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2077,Z5592,Z2077,Z2077⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6764 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z618,Z4779,(R Z7708 u88 88),Z618⟩,⟨Z1581,Z5322,Z1581,Z1581⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z5680,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩,⟨⟨Z775,(R (R Z4874 u43 43) u107 107),Z775,Z775⟩,⟨Z1761,Z5401,Z1761,Z1761⟩,⟨(R u57 Z2509 57),Z5766,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3753,Z7060,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7070,(R u1 Z7 1)⟩,⟨Z783,Z4879,Z783,Z783⟩,⟨Z1768,Z5406,Z1768,Z1768⟩,⟨(R u57 Z2525 57),Z5772,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z285,Z4256,(R Z7223 u83 83),Z285⟩,⟨Z1074,Z4995,Z1074,Z1074⟩,⟨(R u110 Z1955 110),Z5481,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5841,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4559,Z7454,Z440⟩,⟨Z1352,Z5236,Z1352,Z1352⟩,⟨Z2082,(R (R Z5599 u43 43) u107 107),Z2082,Z2082⟩,⟨(R u57 Z3029 57),(R (R Z6779 u68 68) u82 82),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z631,(R (R Z4790 u43 43) u107 107),(R Z7727 u88 88),Z631⟩,⟨Z1588,Z5328,Z1588,Z1588⟩,⟨Z2332,Z5687,Z2332,Z2332⟩,⟨Z3422,Z6898,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3988,(R Z7103 u83 83),(R u65 Z28 65)⟩,⟨Z810,Z4901,Z810,Z810⟩,⟨Z1825,Z5425,Z1825,Z1825⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z5788,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4330,Z7274,(R u7 Z317 7)⟩,⟨Z1129,Z5017,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5502,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,Z5866,Z2848,Z2848⟩⟩,⟨⟨Z485,(R (R Z4613 u43 43) u107 107),(R (R Z7494 u82 82) u83 83),Z485⟩,⟨(R u92 Z1426 92),Z5266,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5622 u43 43) u107 107),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3211,(R (R Z6802 u68 68) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4812,Z7823,(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5356,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2401,(R (R Z5708 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3489,Z6925,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,Z7148,(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z4946,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1866 u68 68),Z5448,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u116 Z2693 116),(R (R Z5804 u43 43) u107 107),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z334,Z4416,(R Z7313 u82 82),Z334⟩,⟨Z1196,Z5037,Z1196,Z1196⟩,⟨Z2033,Z5527,Z2033,Z2033⟩,⟨Z2872,(R Z6725 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R Z541 u107 107),Z4666,(R Z7558 u82 82),(R Z541 u107 107)⟩,⟨Z1447,(R (R Z5283 u43 43) u107 107),Z1447,Z1447⟩,⟨Z2256,Z5648,Z2256,Z2256⟩,⟨Z3317,(R Z6851 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z4839,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R (R Z5373 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2448 u107 107),Z5726,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3547,(R Z6959 u83 83),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4087 u43 43) u107 107),Z7181,Z194⟩,⟨Z1041,Z4967,Z1041,Z1041⟩,⟨Z1920,Z5465,Z1920,Z1920⟩,⟨(R u116 Z2709 116),Z5821,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4478 u43 43) u107 107),(R (R Z7400 u82 82) u88 88),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5200,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,Z5576,Z2061,Z2061⟩,⟨(R u57 Z2941 57),(R Z6747 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u92 Z578 92),Z4746,(R Z7623 u83 83),(R u92 Z578 92)⟩,⟨Z1555,Z5308,Z1555,Z1555⟩,⟨(R Z2289 u107 107),Z5669,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,(R Z6877 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4860,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R (R Z5389 u43 43) u107 107),Z1734,Z1734⟩,⟨(R u110 Z2482 110),Z5752,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3651,Z7038,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7077,(R u1 Z15 1)⟩,⟨Z794,Z4884,Z794,Z794⟩,⟨(R Z1789 u43 43),Z5410,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2542 121),Z5776,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z4266,(R Z7241 u88 88),Z293⟩,⟨Z1079,Z4999,Z1079,Z1079⟩,⟨Z1963,Z5485,Z1963,Z1963⟩,⟨Z2825,Z5848,Z2825,Z2825⟩⟩,⟨⟨Z453,Z4581,Z7464,Z453⟩,⟨(R (R Z1363 u28 28) u155 155),Z5248,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2093 57),(R (R Z5608 u43 43) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R Z6784 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z646,Z4797,Z7778,Z646⟩,⟨Z1594,Z5342,Z1594,Z1594⟩,⟨(R Z2347 u125 125),Z5691,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R Z7119 u88 88),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4925,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5433,Z1833,Z1833⟩,⟨Z2632,(R (R Z5792 u43 43) u107 107),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4340,Z7284,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5021 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z5506,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2853,Z5871,Z2853,Z2853⟩⟩,⟨⟨Z489,(R (R Z4618 u43 43) u107 107),(R (R Z7513 u82 82) u88 88),Z489⟩,⟨(R u92 Z1430 92),Z5271,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u110 Z2167 110),Z5626,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z6813 u68 68) u83 83),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u110 Z682 110),Z4825,Z7841,(R u110 Z682 110)⟩,⟨(R u92 Z1638 92),Z5360,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2409,Z5713,Z2409,Z2409⟩,⟨Z3500,(R Z6932 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,Z7154,(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,Z4951,Z932,Z932⟩,⟨Z1876,Z5452,Z1876,Z1876⟩,⟨(R u116 Z2697 116),(R (R Z5808 u43 43) u107 107),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4431,(R Z7327 u83 83),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z5042,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,Z5544,Z2042,Z2042⟩,⟨Z2876,(R Z6732 u68 68),Z2876,Z2876⟩⟩,⟨⟨Z546,Z4683,(R (R Z7581 u83 83) u88 88),Z546⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5287,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2260,(R (R Z5654 u43 43) u107 107),Z2260,Z2260⟩,⟨Z3322,(R Z6858 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z4843,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1713,Z5377,Z1713,Z1713⟩,⟨(R Z2452 u107 107),Z5734,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3606,Z6973,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4099,Z7194,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R Z4982 u43 43) u107 107),Z1051,Z1051⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨(R u116 Z2713 116),Z5825,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4489,(R Z7406 u82 82),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5207,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z5584,Z2070,Z2070⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z6753 u68 68) u88 88),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u92 Z588 92),Z4750,(R Z7639 u88 88),(R u92 Z588 92)⟩,⟨Z1563,Z5315,Z1563,Z1563⟩,⟨Z2294,(R (R Z5673 u43 43) u107 107),Z2294,Z2294⟩,⟨Z3378,Z6885,Z3378,Z3378⟩⟩,⟨⟨Z761,Z4865,Z761,Z761⟩,⟨Z1746,Z5393,Z1746,Z1746⟩,⟨Z2489,(R (R Z5756 u43 43) u107 107),Z2489,Z2489⟩,⟨Z3668,Z7044,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3923,(R (R Z7084 u82 82) u88 88),(R u65 Z19 65)⟩,⟨Z800,Z4888,Z800,Z800⟩,⟨(R Z1815 u107 107),Z5414,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2550 121),Z5780,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z297,Z4306,Z7261,Z297⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5007,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z5489,Z1977,Z1977⟩,⟨Z2830,Z5855,Z2830,Z2830⟩⟩,⟨⟨Z460,Z4587,Z7470,Z460⟩,⟨(R u92 Z1373 92),Z5254,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 Z2117 121),Z5613,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u107 107),(R Z6788 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z652,Z4803,Z7798,Z652⟩,⟨Z1600,Z5347,Z1600,Z1600⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5695,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3445,Z6912,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4011,(R Z7123 u88 88),(R u1 Z37 1)⟩,⟨Z869,Z4931,Z869,Z869⟩,⟨Z1846,Z5438,Z1846,Z1846⟩,⟨(R u116 Z2640 116),(R (R Z5796 u43 43) u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4352,Z7295,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z5025 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5515,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,(R Z6715 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z499,Z4636,(R Z7535 u82 82),Z499⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5275,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u110 Z2175 110),Z5634,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3255,(R Z6822 u68 68),Z3255,Z3255⟩⟩,⟨⟨Z689,Z4831,Z689,Z689⟩,⟨(R u1 Z1666 1),(R (R Z5364 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,(R (R Z5717 u43 43) u107 107),Z2425,Z2425⟩,⟨Z3506,Z6938,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,Z7163,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z4955,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z5457,Z1893,Z1893⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5812 u43 43) u107 107),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4447,Z7365,(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5047,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2049,(R (R Z5552 u43 43) u107 107),Z2049,Z2049⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z6737 u68 68) u88 88),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z551,Z4729,(R Z7605 u83 83),Z551⟩,⟨Z1490,Z5293,Z1490,Z1490⟩,⟨Z2279,Z5660,Z2279,Z2279⟩,⟨Z3327,(R Z6864 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z733 71),Z4847,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,Z5381,Z1720,Z1720⟩,⟨Z2461,Z5739,Z2461,Z2461⟩,⟨Z3613,(R Z6985 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4113,(R Z7203 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,Z4987,Z1058,Z1058⟩,⟨Z1937,(R (R Z5473 u43 43) u107 107),Z1937,Z1937⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z5832,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R Z7416 u83 83),(R u65 Z418 65)⟩,⟨Z1296,(R (R Z5213 u43 43) u107 107),Z1296,Z1296⟩,⟨Z2074,(R (R Z5589 u43 43) u107 107),Z2074,Z2074⟩,⟨(R u121 Z2961 121),(R Z6758 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z606,(R (R Z4775 u43 43) u107 107),(R Z7704 u88 88),Z606⟩,⟨Z1578,Z5319,Z1578,Z1578⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5677 u43 43) u107 107),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨Z772,(R (R Z4869 u43 43) u107 107),Z772,Z772⟩,⟨Z1758,Z5397,Z1758,Z1758⟩,⟨Z2498,(R (R Z5760 u43 43) u107 107),Z2498,Z2498⟩,⟨Z3696,Z7049,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R (R Z7096 u83 83) u88 88),(R u65 Z23 65)⟩,⟨Z806,Z4893,Z806,Z806⟩,⟨Z1819,Z5419,Z1819,Z1819⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z5784,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z308 7),Z4318,Z7268,(R u7 Z308 7)⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R Z5012 u43 43) u107 107),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z5496,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2839,Z5860,Z2839,Z2839⟩⟩,⟨⟨Z476,(R (R Z4599 u43 43) u107 107),Z7480,Z476⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5259 u43 43) u107 107),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2138,(R (R Z5618 u43 43) u107 107),Z2138,Z2138⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z6794 u68 68) u82 82),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z663,Z4807,Z7808,Z663⟩,⟨Z1604,Z5352,Z1604,Z1604⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5703,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3470,(R Z6919 u83 83),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,Z7141,(R u1 Z41 1)⟩,⟨Z883,Z4941,Z883,Z883⟩,⟨(R u116 Z1852 116),Z5444,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2647 116),(R (R Z5800 u43 43) u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4371,Z7302,(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5030,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R (R Z5523 u43 43) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,(R Z6719 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R Z519 u43 43),Z4651,(R Z7547 u82 82),(R Z519 u43 43)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5279 u43 43) u107 107),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2242,Z5641,Z2242,Z2242⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6834 u68 68) u88 88),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4835,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),Z5369,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,(R (R Z5721 u43 43) u107 107),Z2435,Z2435⟩,⟨Z3522,Z6942,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4079,Z7173,(R Z162 u20 20)⟩,⟨Z1028,Z4962,Z1028,Z1028⟩,⟨Z1903,Z5461,Z1903,Z1903⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5817,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4464,Z7377,(R u71 Z364 71)⟩,⟨Z1256,Z5054,Z1256,Z1256⟩,⟨Z2055,(R (R Z5558 u43 43) u107 107),Z2055,Z2055⟩,⟨(R u116 Z2910 116),(R Z6742 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z559,Z4741,(R Z7612 u83 83),Z559⟩,⟨(R (R Z1498 u94 94) u125 125),Z5298,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2283,Z5665,Z2283,Z2283⟩,⟨Z3353,(R Z6869 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4853,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R (R Z5385 u43 43) u107 107),Z1726,Z1726⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z5747,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3644,Z7012,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z4203,(R Z7211 u82 82),Z267⟩,⟨Z1067,Z4991,Z1067,Z1067⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5477 u43 43) u107 107),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2757,Z5837,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z427 65),Z4542,(R Z7436 u88 88),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5218,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2078,Z5593,Z2078,Z2078⟩,⟨Z3018,(R Z6771 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z620,Z4781,(R Z7713 u88 88),Z620⟩,⟨Z1582,Z5323,Z1582,Z1582⟩,⟨(R u110 Z2323 110),Z5681,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨Z777,(R (R Z4875 u43 43) u107 107),Z777,Z777⟩,⟨Z1762,Z5402,Z1762,Z1762⟩,⟨(R u57 Z2512 57),Z5767,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,Z7063,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33536 ok33536)
