import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s15754 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117009263874310228) (lf 155653) (lf 155653)) (lf 1433647) (lf 1585320401457250336) (lf 83565836697611)) (node (node (lf 13758472325) (lf 82472767504396) (lf 13758472325) (lf 13758472325)) (lf 175926223028256) (lf 925803) (lf 100064618643510)) (node (node (lf 84022336846697872777953286) (lf 122055857782806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 128107132035209) (lf 16510730430) (lf 9060614244)) (node (node (lf 53330676293649) (lf 13557497930) (lf 53330676293649) (lf 53330676293649)) (lf 14295916691) (lf 3391803) (lf 7516717108))) (node (node (node (lf 1597603) (lf 1053965465221365856) (lf 1597603) (lf 1597603)) (lf 62126769446957) (lf 15772442819) (lf 83570400100363)) (node (node (lf 1695879) (lf 7674638245168773726220) (lf 1695879) (lf 1695879)) (lf 46734143692867) (lf 16040943791) (lf 117656804573248)) (node (node (lf 18143619768329) (lf 96767761055776) (lf 18143619768329) (lf 18143619768329)) (lf 5436448837) (lf 3195149) (lf 83569594957848)) (node (node (lf 11476983971) (lf 8560226107782356140102) (lf 11476983971) (lf 11476983971)) (lf 47834326425623) (lf 3539285) (lf 9150539923744552026166))) (node (node (node (lf 7231862348606289805445) (lf 828744803935240200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 34638307581975) (lf 9076870068535266394310) (lf 6711246855)) (node (node (lf 10805715085) (lf 96766955749396) (lf 10805715085) (lf 10805715085)) (lf 954875284410613892) (lf 135255098540210) (lf 1035940073541779532)) (node (node (lf 14698111123) (lf 96768029491236) (lf 14698111123) (lf 14698111123)) (lf 14027448519) (lf 3293463) (lf 100062269456428)) (node (lf 10847144912193109417990) (lf 1558297154224209946) (lf 3285391) (lf 7517012026))) (node (node (node (lf 13490135177) (lf 104462731952136) (lf 13490135177) (lf 13490135177)) (lf 16711622809) (lf 66528037642313) (lf 119855827861556)) (node (node (lf 14161240211) (lf 93468555034646) (lf 14161240211) (lf 14161240211)) (lf 8486466157489704943750) (lf 16577781943) (lf 117656804786262)) (node (node (lf 4228112407) (lf 96768432144426) (lf 4228112407) (lf 4228112407)) (lf 114912724066449) (lf 3195179) (lf 117654455762988)) (node (lf 1044936280432214152) (lf 12913153249393488019486) (lf 3219847) (lf 1035940071327170636)))) (node (node (node (node (lf 1106053) (lf 981902374027870294) (lf 1106053) (lf 1106053)) (lf 3154468903) (lf 15101313232) (lf 83571943882776)) (node (node (lf 385035) (lf 7453178237092054122508) (lf 385035) (lf 385035)) (lf 6644342851) (lf 925797) (lf 1116992772206690358)) (node (node (lf 100615985504407) (lf 6272640667264605274138) (lf 100615985504407) (lf 100615985504407)) (lf 1044945627757707400) (lf 3195139) (lf 136347495727115)) (node (node (lf 10805829785) (lf 107764890763326) (lf 10805829785) (lf 10805829785)) (lf 14698569875) (lf 3408193) (lf 1117009263874179124))) (node (node (node (lf 2483101701) (lf 128650377511012) (lf 2483101701) (lf 2483101701)) (lf 3691421747) (lf 7047258181) (lf 100064886702124)) (node (node (lf 7600842271574581133446) (lf 107761535320076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 97926681079912863791333380) (lf 62129856913457) (lf 9060515904)) (node (node (lf 101715094462613) (lf 999900283084193824) (lf 101715094462613) (lf 101715094462613)) (lf 114362968260804) (lf 3162383) (lf 83569595072536)) (node (node (lf 1351717) (lf 122059347443786) (lf 1351717) (lf 1351717)) (lf 12618104419007622332438) (lf 3490135) (lf 100063075139638))) (node (node (node (lf 319495) (lf 84671522357256) (lf 319495) (lf 319495)) (lf 105015777091751) (lf 9076870068535266164902) (lf 126453166161964)) (node (node (lf 14026940553) (lf 108861583835156) (lf 14026940553) (lf 14026940553)) (lf 56630151028807) (lf 8121147447) (lf 963886877550231636)) (node (node (lf 1269901) (lf 122056797306916) (lf 1269901) (lf 1269901)) (lf 14966972619) (lf 3244315) (lf 126450682773548)) (node (lf 12282355879) (lf 122610245066907) (lf 3391859) (lf 116555749425216))) (node (node (node (lf 221195) (lf 8560172030501967134728) (lf 221195) (lf 221195)) (lf 1414164371814629402) (lf 16712016073) (lf 7516618763)) (node (node (lf 46732801122309) (lf 936849887629803542) (lf 46732801122309) (lf 46732801122309)) (lf 40136939708425) (lf 206716307161192) (lf 1117012563415990362)) (node (node (lf 12819112095) (lf 12349472816) (lf 12819112095) (lf 12819112095)) (lf 1008921229322190992) (lf 3178801) (lf 123152013983788)) (node (lf 95668988559498) (lf 15101321423) (lf 9060057099) (lf 1035940071998275660)))) (node (node (node (node (lf 1597573) (lf 117655261184086) (lf 1597573) (lf 1597573)) (lf 11879702699) (lf 15101198496) (lf 954846692946640920)) (node (node (lf 1187975) (lf 87970325725196) (lf 1187975) (lf 1187975)) (lf 14161584323) (lf 827437) (lf 116553870163979)) (node (node (lf 6715326495144419672198) (lf 93468823470106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 129206375243971) (lf 3514795) (lf 126453166243942)) (node (node (lf 15100813457) (lf 7674737355146901635140) (lf 15100813457) (lf 15100813457)) (lf 1531270608053633044) (lf 3547567) (lf 126450683117620))) (node (node (node (lf 2483200005) (lf 5903588682303826657288) (lf 2483200005) (lf 2483200005)) (lf 12282388627) (lf 57731273482311) (lf 116553870049291)) (node (node (lf 5435957261) (lf 122055186694156) (lf 5435957261) (lf 5435957261)) (lf 117111747322053) (lf 679987) (lf 981894678989979720)) (node (node (lf 828750302635278484) (lf 8560181050895361425440) (lf 828750302635278484) (lf 828750302635278484)) (lf 114362968211596) (lf 3293455) (lf 83570400722968)) (node (node (lf 10773132750418740527108) (lf 130855843250256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1108007568553951382) (lf 3318163) (lf 1116992771199991862))) (node (node (node (lf 1368199) (lf 6272631650169745866760) (lf 1368199) (lf 1368199)) (lf 9076653869361651925158) (lf 66527500755045) (lf 136348502523948)) (node (node (lf 1812111379) (lf 127553281785876) (lf 1812111379) (lf 1812111379)) (lf 98531217785703672605851654) (lf 2040055) (lf 1035944471588290644)) (node (node (lf 1220749) (lf 12349390886) (lf 1220749) (lf 1220749)) (lf 16040845519) (lf 3277089) (lf 109957874253868)) (node (lf 15637733513) (lf 122060489179290) (lf 3375481) (lf 109958679789640))) (node (node (node (lf 1269899) (lf 111059801817096) (lf 1269899) (lf 1269899)) (lf 35738356244527) (lf 131407411962059) (lf 900819990092513334)) (node (node (lf 10268876933) (lf 104463671476246) (lf 10268876933) (lf 10268876933)) (lf 57729796874309) (lf 16712122600) (lf 123154362925152)) (node (node (lf 14966579355) (lf 122057602613296) (lf 14966579355) (lf 14966579355)) (lf 5839167571) (lf 3424565) (lf 128649974808620)) (node (lf 26941055131685) (lf 14967070879) (lf 116557292929035) (lf 963886875201421396)))) (node (node (node (node (lf 1335435) (lf 1117010363386036310) (lf 1335435) (lf 1335435)) (lf 12819226795) (lf 6913024035) (lf 83571944226840)) (node (node (lf 1433739) (lf 7453250294686092181516) (lf 1433739) (lf 1433739)) (lf 15235342531) (lf 16040943847) (lf 7516667915)) (node (node (lf 7896026205551422750854) (lf 127553684439066) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8634058124478226456714) (lf 3211529) (lf 136348502524016)) (node (node (lf 6644080675) (lf 8560226106682844512324) (lf 6644080675) (lf 6644080675)) (lf 14295908500) (lf 3408201) (lf 136347495825460))) (node (node (node (lf 13221568645) (lf 81372987424776) (lf 13221568645) (lf 13221568645)) (lf 169328347856916) (lf 61029808136231) (lf 119855827861548)) (node (node (lf 3288604689) (lf 87970862596116) (lf 3288604689) (lf 3288604689)) (lf 954875284611965122) (lf 2023603) (lf 109960223391816)) (node (node (lf 1269787) (lf 91270471270436) (lf 1269787) (lf 1269787)) (lf 5302214727) (lf 3162391) (lf 117653515960364)) (node (lf 56628540137507) (lf 1794139) (lf 3490145) (lf 117655261069370))) (node (node (node (lf 9740205138888510980100) (lf 96766150443016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653868811560468630) (lf 66527500755017) (lf 109960223064116)) (node (node (lf 10403111059) (lf 828750302432985110) (lf 10403111059) (lf 10403111059)) (lf 7896134315035445444742) (lf 2023655) (lf 1008923973335646294)) (node (node (lf 4228128799) (lf 114360350015526) (lf 4228128799) (lf 4228128799)) (lf 62128917192777) (lf 3227941) (lf 112157702848556)) (node (lf 828759099600830600) (lf 53332690034767) (lf 3473785) (lf 1117002666804641864))) (node (node (node (lf 9887652990688889487364) (lf 127552476479496) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12819292319) (lf 130857656139978) (lf 963870384875814966)) (node (node (lf 30238650343447) (lf 8191246163922941165590) (lf 30238650343447) (lf 30238650343447)) (lf 12101532530700077023300) (lf 16577847519) (lf 126450683117579)) (node (node (lf 1318945) (lf 1071961177267748926) (lf 1318945) (lf 1318945)) (lf 5839151123) (lf 3359031) (lf 128650377510956)) (node (lf 26941055082509) (lf 1843297) (lf 128651921014795) (lf 1008922871475208276))))) (node (node (node (node (node (lf 286725) (lf 1035944470044786772) (lf 286725) (lf 286725)) (lf 3288719403) (lf 1585320401457250336) (lf 83572212203544)) (node (node (lf 918813498284261508) (lf 6125012663782550487052) (lf 918813498284261508) (lf 918813498284261508)) (lf 1441187619047604256) (lf 876645) (lf 100062269456395)) (node (node (lf 84023517438318590189256710) (lf 127553416003606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1044949476249747652) (lf 16510599358) (lf 7517011979)) (node (node (lf 10625612834976808763408) (lf 13960151120) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 14698602707) (lf 3440955) (lf 112156897542196))) (node (node (node (lf 7158066364012550996100) (lf 123152819322976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11215908654132681342992) (lf 15772442787) (lf 1116976279532273688)) (node (node (lf 1433759) (lf 96766418878476) (lf 1433759) (lf 1433759)) (lf 46734412161093) (lf 16040911055) (lf 119855827861568)) (node (node (lf 18143619751945) (lf 891813892027105312) (lf 18143619751945) (lf 18143619751945)) (lf 114912724082885) (lf 3244301) (lf 83570400264216)) (node (node (lf 12013887651) (lf 122059079008326) (lf 12013887651) (lf 12013887651)) (lf 52232641372183) (lf 3359063) (lf 963870382527004726))) (node (node (node (lf 1105927) (lf 82472499068936) (lf 1105927) (lf 1105927)) (lf 11437512784544503578662) (lf 9076870068535266394278) (lf 9060515884)) (node (node (lf 11879456909) (lf 12349243412) (lf 11879456909) (lf 11879456909)) (lf 954875284611965060) (lf 2023543) (lf 112159246647372)) (node (node (lf 981871590588432522) (lf 107763145932836) (lf 981871590588432522) (lf 981871590588432522)) (lf 14966989007) (lf 3326231) (lf 100063074762796)) (node (lf 88859811120685952352403462) (lf 1558295504352788506) (lf 3309935) (lf 126451354222650))) (node (node (node (lf 7379382255801213173892) (lf 7305793433487435923464) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 136351858475160) (lf 136904835915977) (lf 9060515892)) (node (node (lf 1220629) (lf 96767089967126) (lf 1220629) (lf 1220629)) (lf 1646665) (lf 16577650871) (lf 117657073221718)) (node (node (lf 6375596055) (lf 1044936280029069354) (lf 6375596055) (lf 6375596055)) (lf 123709085556881) (lf 3244331) (lf 117655261069356)) (node (lf 1400875) (lf 123710025195735) (lf 3416479) (lf 1053954470105088076)))) (node (node (node (node (lf 1138821) (lf 1008923970986836054) (lf 1138821) (lf 1138821)) (lf 4228243499) (lf 123709957996704) (lf 83571943931928)) (node (node (lf 647179) (lf 8559982881516640485388) (lf 647179) (lf 647179)) (lf 5033746499) (lf 925773) (lf 9060220986)) (node (node (lf 118209782161559) (lf 6494019610548032061466) (lf 118209782161559) (lf 118209782161559)) (lf 1044949476249747592) (lf 3227907) (lf 136348770959460)) (node (node (lf 15100813471) (lf 108864402407486) (lf 15100813471) (lf 15100813471)) (lf 1744981) (lf 3440961) (lf 117654455762996))) (node (node (node (lf 4630585349) (lf 136347495825508) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 7047258149) (lf 9060171820)) (node (node (lf 1140957193) (lf 108861046964236) (lf 1140957193) (lf 1140957193)) (lf 112713432342723) (lf 7583965233) (lf 9060614208)) (node (node (lf 101715631349909) (lf 104464342564896) (lf 101715631349909) (lf 101715631349909)) (lf 936861435992506508) (lf 3211535) (lf 83570400378904)) (node (node (lf 55528894275619) (lf 127556905664586) (lf 55528894275619) (lf 55528894275619)) (lf 122609976631495) (lf 3391835) (lf 1116992771199893558))) (node (node (node (lf 581639) (lf 6125039683181291503624) (lf 581639) (lf 581639)) (lf 105015777091735) (lf 9076870067985174806694) (lf 7516553223)) (node (node (lf 14027071633) (lf 8560181044298291658772) (lf 14027071633) (lf 14027071633)) (lf 56630687899719) (lf 7986798679) (lf 1008922873824018516)) (node (node (lf 10805747853) (lf 8191147093527231856678) (lf 10805747853) (lf 10805747853)) (lf 16040714443) (lf 3277083) (lf 7516667948)) (node (lf 15503646887) (lf 122610245001371) (lf 3506547) (lf 117654455763008))) (node (node (node (lf 352267) (lf 7674737322161552801800) (lf 352267) (lf 352267)) (lf 1414162721943142426) (lf 136355080093896) (lf 136348502523956)) (node (node (lf 10182836929063844724740) (lf 12349259798) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 57729796874311) (lf 25233924214) (lf 123154362826848)) (node (node (lf 14966595743) (lf 107763951239216) (lf 14966595743) (lf 14966595743)) (lf 1008921229322158224) (lf 3260721) (lf 1035951066443415596)) (node (lf 1053937981793255562) (lf 15101321375) (lf 9060122635) (lf 9150621000632472748108)))) (node (node (node (node (lf 1204359) (lf 1117010363385938006) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 6913040483) (lf 963853892201398296)) (node (node (lf 1302673) (lf 828752500785184780) (lf 1302673) (lf 1302673)) (lf 15235326147) (lf 630829) (lf 117656804573242)) (node (node (lf 7895918115861830975622) (lf 8191120065332397817882) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 129207314784459) (lf 3547567) (lf 1117019160485757030)) (node (node (lf 1008894837821472912) (lf 108864805060676) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1531270608053633044) (lf 3178821) (lf 7517012020))) (node (node (node (lf 4630683653) (lf 7674476113383164837896) (lf 4630683653) (lf 4630683653)) (lf 100067571941522) (lf 61029942616103) (lf 117656804573228)) (node (node (lf 2214731785) (lf 828744804740546580) (lf 2214731785) (lf 2214731785)) (lf 112713432342661) (lf 1666396739890462770) (lf 1008916276754251848)) (node (node (lf 828746454143238280) (lf 114359947362336) (lf 828746454143238280) (lf 828746454143238280)) (lf 5436465223) (lf 3178773) (lf 1116976278525476888)) (node (node (lf 10773348923200854310916) (lf 127558247841886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1108003719927611542) (lf 3342687) (lf 112156897542202))) (node (node (node (lf 1630343) (lf 90169080578056) (lf 1630343) (lf 1630343)) (lf 9076653869361651925142) (lf 57731273498697) (lf 100064618266676)) (node (node (lf 1812127763) (lf 6272586621870053474326) (lf 1812127763) (lf 1812127763)) (lf 127007486189767) (lf 16712130791) (lf 116557293158484)) (node (node (lf 87971266199692) (lf 999900283486847014) (lf 87971266199692) (lf 87971266199692)) (lf 1712209) (lf 3326241) (lf 109958679560236)) (node (lf 15637880997) (lf 120410617757850) (lf 3408249) (lf 1117002666804543560))) (node (node (node (lf 1400971) (lf 114358336749576) (lf 1400971) (lf 1400971)) (lf 35738356211759) (lf 131407411962027) (lf 918834388602028086)) (node (node (lf 14295441557) (lf 107762206408726) (lf 14295441557) (lf 14295441557)) (lf 44535120437257) (lf 16712122552) (lf 123152819290123)) (node (node (lf 12819095703) (lf 127555160834096) (lf 12819095703) (lf 12819095703)) (lf 6107603027) (lf 3473717) (lf 7517012012)) (node (lf 26941055131661) (lf 14967038159) (lf 117656804573195) (lf 9150548947436481200212)))) (node (node (node (node (lf 1597579) (lf 1035947767908565082) (lf 1597579) (lf 1597579)) (lf 16040452267) (lf 15772475619) (lf 83572212662296)) (node (node (lf 1695883) (lf 93467883945996) (lf 1695883) (lf 1695883)) (lf 14161633475) (lf 131407411994831) (lf 136348502523962)) (node (node (lf 1253401) (lf 90170691190816) (lf 1253401) (lf 1253401)) (lf 8634058124478159274122) (lf 3227913) (lf 136347495825419)) (node (node (lf 2886000675) (lf 122058944790596) (lf 2886000675) (lf 2886000675)) (lf 117112082825364) (lf 3457353) (lf 100062269489206))) (node (node (node (lf 13221601413) (lf 6051207670890045292552) (lf 13221601413) (lf 13221601413)) (lf 1387137825643986964) (lf 108203214782563847118798886) (lf 119852807585803)) (node (node (lf 5436088337) (lf 90169885884436) (lf 5436088337) (lf 5436088337)) (lf 7822338331541218279556) (lf 1859795) (lf 1117002667811340360)) (node (node (lf 10404224882845061103626) (lf 828755800930730020) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 6375989319) (lf 3211543) (lf 6711312428)) (node (lf 56628540203047) (lf 52232909840411) (lf 3514795) (lf 123152013983802))) (node (node (node (lf 10268778629) (lf 891813890416492552) (lf 10268778629) (lf 10268778629)) (lf 12416639129) (lf 66528037642341) (lf 112159246352436)) (node (node (lf 12013723795) (lf 87970996813846) (lf 12013723795) (lf 12013723795)) (lf 8486430125394151096454) (lf 2023639) (lf 1008923970718318603)) (node (node (lf 6375612447) (lf 122056931524646) (lf 6375612447) (lf 6375612447)) (lf 53331750363153) (lf 3162407) (lf 116554944118828)) (node (lf 1044936280432230564) (lf 53332690001999) (lf 3506553) (lf 954875277900152908))) (node (node (node (lf 9887797105876965343236) (lf 130851011411976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 105015575691422) (lf 130857656139946) (lf 981884783385329718)) (node (node (lf 47832447000599) (lf 111060741341206) (lf 47832447000599) (lf 47832447000599)) (lf 12101532530700077006856) (lf 16577716415) (lf 126453166162020)) (node (node (lf 53328528793625) (lf 13154844740) (lf 53328528793625) (lf 53328528793625)) (lf 14430150867) (lf 3408183) (lf 136347495825452)) (node (lf 3288703013) (lf 53332689952801) (lf 9060614155) (lf 1008922872280514644))))) (node (node (node (node (node (lf 286739) (lf 9150621005030519259220) (lf 286739) (lf 286739)) (lf 3288719399) (lf 193520556703776) (lf 83571943833624)) (node (node (lf 139275) (lf 6272586616372495335436) (lf 139275) (lf 139275)) (lf 175926222913568) (lf 876621) (lf 1035927978913873974)) (node (node (lf 84023517546408279781031942) (lf 130851950936086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 936859236700815496) (lf 15973728446) (lf 9329049700)) (node (node (lf 10625756950164884619280) (lf 14899675230) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14430134467) (lf 3506491) (lf 112157702848564))) (node (node (node (lf 872488965) (lf 126451354222692) (lf 872488965) (lf 872488965)) (lf 11216124826914795126800) (lf 6778806341) (lf 9060122668)) (node (node (lf 1695903) (lf 909828289194442764) (lf 1695903) (lf 1695903)) (lf 55531042054213) (lf 16040911023) (lf 123154362794048)) (node (node (lf 1261025489527685128) (lf 936849888300892192) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 114912724082829) (lf 3260685) (lf 83569595023384)) (node (node (lf 15235113123) (lf 127556637229126) (lf 15235113123) (lf 15235113123)) (lf 12618104422856248672326) (lf 3408215) (lf 963870383332311094))) (node (node (node (lf 73735) (lf 8559964864919107715080) (lf 73735) (lf 73735)) (lf 11437512784544503578646) (lf 8781695141208057757862) (lf 6711246859)) (node (node (lf 14026940557) (lf 104463537258516) (lf 14026940557) (lf 14026940557)) (lf 47833655337027) (lf 8121147495) (lf 112159515082828)) (node (node (lf 1319067) (lf 108862657576996) (lf 1319067) (lf 1319067)) (lf 16040730831) (lf 3490073) (lf 117653516009516)) (node (lf 12282290339) (lf 12765570287405265141786) (lf 3482023) (lf 112156897542208))) (node (node (node (lf 1138699) (lf 7674728314962298044424) (lf 1138699) (lf 1138699)) (lf 34638576050203) (lf 16712016103) (lf 126452897726516)) (node (node (lf 46732801122323) (lf 855785094336987158) (lf 46732801122323) (lf 46732801122323)) (lf 44535120453701) (lf 2039929) (lf 1117010364392734806)) (node (node (lf 10805829787) (lf 107763548586026) (lf 10805829787) (lf 10805829787)) (lf 1008921229322191048) (lf 3260715) (lf 119853479051308)) (node (lf 90067113590792198824411146) (lf 15101321435) (lf 3383707) (lf 112157703045196)))) (node (node (node (node (lf 1204357) (lf 8486511197877514797142) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 15101313184) (lf 900803497418096664)) (node (node (lf 81605370723245044590002182) (lf 8781343810401557757964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 13356277955) (lf 925741) (lf 109955995090955)) (node (node (lf 118209782145171) (lf 828755800259641370) (lf 118209782145171) (lf 118209782145171)) (lf 1663051) (lf 3318163) (lf 126452897808486)) (node (node (lf 10805780625) (lf 114361960628286) (lf 10805780625) (lf 10805780625)) (lf 186922681647172) (lf 3506497) (lf 123152013983796))) (node (node (node (lf 1409392645) (lf 1053968764158951526) (lf 1409392645) (lf 1409392645)) (lf 3959873587) (lf 6778560549) (lf 3892674571)) (node (node (lf 2214731789) (lf 111060070252556) (lf 2214731789) (lf 2214731789)) (lf 117111478853827) (lf 974931) (lf 136348502523968)) (node (node (lf 6789122479188201341064) (lf 107762877497376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 114362968260748) (lf 3244303) (lf 918817893578801176)) (node (node (lf 29140078338053) (lf 122059750096976) (lf 29140078338053) (lf 29140078338053)) (lf 1108007568553951430) (lf 3440987) (lf 1035927977370370102))) (node (node (node (lf 1122439) (lf 828750301493461000) (lf 1122439) (lf 1122439)) (lf 105015642841239) (lf 1908841) (lf 7516553227)) (node (node (lf 14027202705) (lf 114359142055956) (lf 14027202705) (lf 14027202705)) (lf 56630687883331) (lf 7986798647) (lf 116557293060180)) (node (node (lf 1319061) (lf 8781442903887011250214) (lf 1319061) (lf 1319061)) (lf 14966972615) (lf 3293467) (lf 6711410732)) (node (lf 100617059360931) (lf 122060489244874) (lf 3539315) (lf 7517012032))) (node (node (node (lf 614411) (lf 108860778528776) (lf 614411) (lf 614411)) (lf 1564735) (lf 1925227) (lf 100064618299446)) (node (node (lf 10182981044251920580612) (lf 999900282413105174) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 44535120453641) (lf 25233924200) (lf 1035951068658057312)) (node (node (lf 10671579287) (lf 108863462883376) (lf 10671579287) (lf 10671579287)) (lf 1008921229187940496) (lf 3375413) (lf 123152819290156)) (node (lf 128654538793098) (lf 14967070935) (lf 9060171787) (lf 1053954470507790412)))) (node (node (node (node (lf 1335431) (lf 1035945569556414550) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 7181492323) (lf 981868290710913048)) (node (node (lf 1433745) (lf 90169349013516) (lf 1433745) (lf 1433745)) (lf 13624729795) (lf 62129856897071) (lf 117653516009483)) (node (node (lf 7896026202252887867526) (lf 108861986488346) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8043708269824413548682) (lf 3383707) (lf 128651921064042)) (node (node (lf 2617548835) (lf 8560181070686570725444) (lf 2617548835) (lf 2617548835)) (lf 186922681532436) (lf 3211591) (lf 136347495727156))) (node (node (node (lf 4630814725) (lf 76974940848136) (lf 4630814725) (lf 4630814725)) (lf 29140480991253) (lf 61029808365639) (lf 117653515894795)) (node (node (lf 3288473609) (lf 82473304375316) (lf 3288473609) (lf 3288473609)) (lf 117111478853765) (lf 2023651) (lf 109960223293512)) (node (node (lf 828750302635278472) (lf 122056528871456) (lf 828750302635278472) (lf 828750302635278472)) (lf 6376005711) (lf 3195157) (lf 1035911484695953432)) (node (lf 11074289796) (lf 1108007568553853078) (lf 3408225) (lf 116554944118842))) (node (node (node (lf 9739988966106397196292) (lf 91268592222216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 9076626847213796245654) (lf 66528037642343) (lf 9060171828)) (node (node (lf 10134659219) (lf 7305604289999667413014) (lf 10134659219) (lf 10134659219)) (lf 127008023060679) (lf 16712130775) (lf 1117009264881107028)) (node (node (lf 2214846491) (lf 107763280150566) (lf 2214846491) (lf 2214846491)) (lf 53331750412361) (lf 3178789) (lf 954875276826345516)) (node (lf 15637881009) (lf 1826911) (lf 3424633) (lf 1035937872975020104))) (node (node (node (lf 1663115) (lf 8560226073697495678984) (lf 1663115) (lf 1663115)) (lf 35738356211743) (lf 131407411765419) (lf 918834384642424843)) (node (node (lf 14295408773) (lf 8560172038198548529174) (lf 14295408773) (lf 14295408773)) (lf 57729259970569) (lf 136905708339384) (lf 1117015861950873696)) (node (node (lf 14966579351) (lf 891817192172601406) (lf 14966579351) (lf 14966579351)) (lf 6107619411) (lf 3506485) (lf 136347495727148)) (node (lf 24741897609229) (lf 14967038111) (lf 119855827861515) (lf 981901273710936148)))) (node (node (node (node (lf 1335443) (lf 119854284439642) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 15504007363) (lf 1035911486239457304)) (node (node (lf 1302663) (lf 8781415867995595816972) (lf 1302663) (lf 1302663)) (lf 15235375299) (lf 131407411994799) (lf 109960223064128)) (node (node (lf 18143619768341) (lf 828753601639006240) (lf 18143619768341) (lf 18143619768341)) (lf 1679437) (lf 3293449) (lf 136348770959472)) (node (node (lf 12013838499) (lf 127556503011396) (lf 12013838499) (lf 12013838499)) (lf 14295793812) (lf 3391829) (lf 918834386253217846))) (node (node (node (lf 13221666949) (lf 6124994647185017716744) (lf 13221666949) (lf 13221666949)) (lf 169328347742228) (lf 131407277777095) (lf 119856096297004)) (node (node (lf 5436219409) (lf 91269397528596) (lf 5436219409) (lf 5436219409)) (lf 918844288368394372) (lf 1859763) (lf 963882479503720524)) (node (node (lf 10404368998033136959498) (lf 93469494558756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 7449731143) (lf 3227927) (lf 126450682724396)) (node (lf 10846928735012479320070) (lf 1558297154224275530) (lf 3539297) (lf 123152819290170))) (node (node (node (lf 13490004101) (lf 12349145096) (lf 13490004101) (lf 13490004101)) (lf 16711622839) (lf 62129454227529) (lf 116557292929076)) (node (node (lf 14161207443) (lf 90170020102166) (lf 14161207443) (lf 14161207443)) (lf 8486466154191170060422) (lf 2023607) (lf 117656804687958)) (node (node (lf 2080595991) (lf 127554489745446) (lf 2080595991) (lf 2080595991)) (lf 123709085573325) (lf 3227943) (lf 116555749425196)) (node (lf 1044931881714614408) (lf 52232909938767) (lf 3539321) (lf 963882477154910284))) (node (node (node (lf 81000834017446539126980612) (lf 81373255860236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 35738356162593) (lf 130857655943338) (lf 1008906381149601846)) (node (node (lf 47832446984211) (lf 114359276273686) (lf 47832446984211) (lf 47832446984211)) (lf 114912455614661) (lf 16040845503) (lf 128651921014884)) (node (node (lf 53330676293663) (lf 13289062470) (lf 53330676293663) (lf 53330676293663)) (lf 14698586323) (lf 3522871) (lf 6711361588)) (node (lf 3288702989) (lf 193520556818512) (lf 136348502523915) (lf 1035944469373681748))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117009263874408532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4228259887) (lf 123710025113761) (lf 819738704125280280)) (node (node (lf 253963) (lf 7305604284502109274124) (lf 253963) (lf 253963)) (lf 4765294659) (lf 876589) (lf 100064618741814)) (node (node (lf 118207768879251) (lf 6272613645666841002010) (lf 118207768879251) (lf 118207768879251)) (lf 8560226109437932765320) (lf 3162371) (lf 136348502524004)) (node (node (lf 10625756967207516225552) (lf 15570763880) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14430134419) (lf 3350935) (lf 116554944118836))) (node (node (node (lf 1409359877) (lf 1117019159478976612) (lf 1409359877) (lf 1409359877)) (lf 11879694480) (lf 6778806309) (lf 3490021387)) (node (node (lf 1695919) (lf 12349177868) (lf 1695919) (lf 1695919)) (lf 55531042086981) (lf 1076488969238724782) (lf 123151745286155)) (node (node (lf 88520954929301) (lf 12349341728) (lf 88520954929301) (lf 88520954929301)) (lf 114912724033677) (lf 3293453) (lf 83570400329752)) (node (node (lf 8338730055520019054755) (lf 130855172161606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12618104422856248672278) (lf 3424599) (lf 1035927976699265078))) (node (node (node (lf 188423) (lf 6272586614173472079880) (lf 188423) (lf 188423)) (lf 11437512780695877238806) (lf 9076843046387410583718) (lf 9328951340)) (node (node (lf 10805715081) (lf 107762072190996) (lf 10805715081) (lf 10805715081)) (lf 47834058006599) (lf 8121147479) (lf 1117004866834595916)) (node (node (lf 1269909) (lf 114360215797796) (lf 1269909) (lf 1269909)) (lf 13893198023) (lf 3195163) (lf 6711361580)) (node (lf 15503515811) (lf 122610245066955) (lf 3359091) (lf 116554944118848))) (node (node (node (lf 106507) (lf 107761266884616) (lf 106507) (lf 106507)) (lf 1414164371814629418) (lf 15638257865) (lf 9060614196)) (node (node (lf 46732801155093) (lf 891813891356016662) (lf 46732801155093) (lf 46732801155093)) (lf 57729259987013) (lf 206716307161192) (lf 1035947770123173978)) (node (node (lf 10805829783) (lf 108863060230186) (lf 10805829783) (lf 10805829783)) (lf 941365585509941392) (lf 3309867) (lf 119854284357676)) (node (lf 90068884478223274941366282) (lf 15101321431) (lf 83571943604235) (lf 1117004865827799116)))) (node (node (node (node (lf 1335429) (lf 1035945568885309526) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 123709957996704) (lf 918817895927611416)) (node (node (lf 1187979) (lf 6272613637970259607564) (lf 1187979) (lf 1187979)) (lf 13624713411) (lf 827469) (lf 116557292929082)) (node (node (lf 118209782210711) (lf 7674611231267590848538) (lf 118209782210711) (lf 118209782210711)) (lf 129206509478091) (lf 3449251) (lf 126451354222603)) (node (node (lf 15100813465) (lf 127556100358206) (lf 15100813465) (lf 15100813465)) (lf 186922681647124) (lf 3522881) (lf 123152819290164))) (node (node (node (lf 2483134469) (lf 1117019159479058534) (lf 2483134469) (lf 2483134469)) (lf 12282388643) (lf 1892455) (lf 116557292929068)) (node (node (lf 3288473613) (lf 114358605185036) (lf 3288473613) (lf 3288473613)) (lf 117111747289283) (lf 974899) (lf 963880280480464968)) (node (node (lf 720660063086346376) (lf 108862389141536) (lf 720660063086346376) (lf 720660063086346376)) (lf 112713499443340) (lf 3260687) (lf 1035911484024848408)) (node (node (lf 55528894341157) (lf 127557308317776) (lf 55528894341157) (lf 55528894341157)) (lf 999917328870719638) (lf 3490139) (lf 1053942375879884854))) (node (node (node (lf 1237127) (lf 87970057289736) (lf 1237127) (lf 1237127)) (lf 7010591510958326464662) (lf 62129454243941) (lf 9329049644)) (node (node (lf 1543675923) (lf 122055723565076) (lf 1543675923) (lf 1543675923)) (lf 56630687948871) (lf 7986667575) (lf 116554944118795)) (node (node (lf 1319053) (lf 936849888703545382) (lf 1319053) (lf 1319053)) (lf 16040714439) (lf 3244321) (lf 7516717100)) (node (lf 15637880999) (lf 122060489244826) (lf 3252619) (lf 1035937872303915080))) (node (node (node (lf 1155211) (lf 8560181037701221892104) (lf 1155211) (lf 1155211)) (lf 35738356244535) (lf 7181459499) (lf 100064618348598)) (node (node (lf 14295408787) (lf 1071957876451164182) (lf 14295408787) (lf 14295408787)) (lf 57729259986953) (lf 136905775456441) (lf 1053965467167572064)) (node (node (lf 12819095707) (lf 114361021104176) (lf 12819095707) (lf 12819095707)) (lf 1728595) (lf 3391797) (lf 126450683117612)) (node (lf 128654337392778) (lf 14967070927) (lf 112159246352395) (lf 1117004865827897420)))) (node (node (node (node (lf 1597575) (lf 1053959968065929302) (lf 1597575) (lf 1597575)) (lf 11745452199) (lf 6913024067) (lf 1008889888475185176)) (node (node (lf 1695889) (lf 828755799320117260) (lf 1695889) (lf 1695889)) (lf 14161600707) (lf 13503521126143666798638) (lf 9060614202)) (node (node (lf 7896026205551489900678) (lf 111061009776666) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8634004080183119200394) (lf 3178761) (lf 128652189499498)) (node (node (lf 2885984291) (lf 114362363281476) (lf 2885984291) (lf 2885984291)) (lf 14295908548) (lf 3293511) (lf 126451354222644))) (node (node (node (lf 9463472261) (lf 828743704423596040) (lf 9463472261) (lf 9463472261)) (lf 169328347856932) (lf 56631493189671) (lf 117657073008684)) (node (node (lf 5435957257) (lf 828750302298767380) (lf 5435957257) (lf 5435957257)) (lf 117111747289221) (lf 2023635) (lf 1035937874518523976)) (node (node (lf 828750302635262088) (lf 127554087092256) (lf 828750302635262088) (lf 828750302635262088)) (lf 7449747535) (lf 3227925) (lf 1116976278525575192)) (node (lf 30239724199971) (lf 9076798001593970114710) (lf 3440993) (lf 117654455763002))) (node (node (node (lf 79791760533807327459983364) (lf 93467615510536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 9076653869361651826838) (lf 62129454243913) (lf 9060220980)) (node (node (lf 10403094675) (lf 84672461881366) (lf 10403094675) (lf 10403094675)) (lf 127008023044291) (lf 16712130743) (lf 981902375571374166)) (node (node (lf 2214846487) (lf 108862791794726) (lf 2214846487) (lf 2214846487)) (lf 62128917192783) (lf 3195173) (lf 112156897542188)) (node (lf 15637880969) (lf 53332690034775) (lf 3449251) (lf 9150620998433449492552))) (node (node (node (lf 1155085) (lf 122054918258696) (lf 1155085) (lf 1155085)) (lf 12819292335) (lf 129207851638955) (lf 954863185621057590)) (node (node (lf 954846693886673028) (lf 108861718052886) (lf 954846693886673028) (lf 954846693886673028)) (lf 57729796874249) (lf 16712007864) (lf 126452897726564)) (node (node (lf 14966841503) (lf 12752191550) (lf 14966841503) (lf 14966841503)) (lf 5839151171) (lf 3522869) (lf 126451354222636)) (node (lf 3020251173) (lf 8265145767599913156766) (lf 123154362793995) (lf 9150566961834990714964)))) (node (node (node (node (lf 1597587) (lf 1035951066443448416) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 15504007331) (lf 83571944325144)) (node (node (lf 1433735) (lf 828759097855049740) (lf 1433735) (lf 1433735)) (lf 1613893) (lf 16040943823) (lf 116557292929088)) (node (node (lf 13745439023113) (lf 91270202834976) (lf 13745439023113) (lf 13745439023113)) (lf 44535388921869) (lf 3178765) (lf 918817891967926296)) (node (node (lf 15235063971) (lf 114362497499206) (lf 15235063971) (lf 15235063971)) (lf 1761367) (lf 3490133) (lf 954863183272247350))) (node (node (node (lf 13221798021) (lf 6493929528659879837704) (lf 13221798021) (lf 13221798021)) (lf 1499191) (lf 131407143526599) (lf 123151745122315)) (node (node (lf 9731940489) (lf 93468420816916) (lf 9731940489) (lf 9731940489)) (lf 954873085387358340) (lf 1728691) (lf 112159246549068)) (node (node (lf 14698143899) (lf 828759099465662500) (lf 14698143899) (lf 14698143899)) (lf 14027448523) (lf 3277079) (lf 7516618796)) (node (lf 10847144907794593103878) (lf 1558297154224275482) (lf 3457383) (lf 126450683117626))) (node (node (node (lf 10268844169) (lf 999900281473581064) (lf 10268844169) (lf 10268844169)) (lf 136901614297241) (lf 66527500738633) (lf 117656804573236)) (node (node (lf 12013756563) (lf 91269531746326) (lf 12013756563) (lf 12013756563)) (lf 8486466157489772093574) (lf 16577781975) (lf 1035945571099918422)) (node (node (lf 6375596059) (lf 828759099868315690) (lf 6375596059) (lf 6375596059)) (lf 123709085556937) (lf 3309863) (lf 1117009263874179116)) (node (lf 1044936279761125512) (lf 12913153249393756454942) (lf 3187075) (lf 963882477960216652))) (node (node (node (lf 13758505101) (lf 6272568601973985820684) (lf 13758505101) (lf 13758505101)) (lf 175926223028272) (lf 129207784521898) (lf 1008906378532012043)) (node (node (lf 47832447049751) (lf 8560226081394077073430) (lf 47832447049751) (lf 47832447049751)) (lf 128107132035271) (lf 16510730462) (lf 128652189450340)) (node (node (lf 53330676293657) (lf 999907981276201030) (lf 53330676293657) (lf 53330676293657)) (lf 14295916739) (lf 3359035) (lf 6711410740)) (node (lf 3020201997) (lf 193520556818464) (lf 83571943768088) (lf 116555749556308))))))
set_option maxRecDepth 524288 in
private def p15754 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c3c37c4a5981ea0e6a52bc17906a6101252ac4c709d6294e5178280831706440c580a8878b0dd41e2470f89121c3a135c22b04d516b61df85ad14a3175427543c386e60f0a060c06f018202a2527c31906360a3c19848a1816e02ac05a88a0949b106c23c496b92da151e174896a830709f40ac81828203058412081008a7b0e0c1f183cc8533108c29e42138426089a14bc299052e1302105c06b0416151a525c34105b529261bd83968ab7065450d855b0379291e1a682e0948b101c0c94a4389b60f9c2814a3782ea044250ac215044d283e0bb827a84af065c0f382570365283620d847e94170dec2be4a09943e0612017c1f5005d179611f827a8bc716142d783bc8bc305e409745df80420af22e7c5cf04f5175e26884f08b9f087427f45cd814e09ea2e5c1730b8b035408845c389121c822d4c5a90b8d170628d8054852703141938082805f00bc0cb80791462079a148c293052213022acc4db07ce13fa12bc5590ac5093e12784b904ad165e2cb804a811b058c046452780ce149a28fc0670a3d1436024850c8b7f055c50541e580d607922ddc067146d169e0ab8a4285a3055c506405980ce178a022c04500b10156022805480af011402b413b80d204ea0dec049037901f6033807c83cf01ac0f3413d80d204f2025c04b05a101e60338078838701240e141c180920702081c04702050406023810080f7019c03d45918bae169a003c5cf000d15662e785588a6f173c29b45298bbe14a2283c5df0a0d163e2c8858e8aef16442bb45b98b7616e22d7c5bb0b5d16a62dd85a88b3f16ec2cf45b38b8a16fa2cdc5c50b35142e2f2850a8b0f161c2d945b18b62170a2a8c5c10aa114262f085088aaf17842ab44b38b9a12ca2e3c5cb0965142e2e384b2800f142c00345098a12001a283c507000d060e0598045030527ee0698047142915860aa856083d701cc0f549d580e6275218ac0750629020e0378082862f01d418b41e980e607a20f6c07303d9068603981a083df01cc0f742db80a60b6a088c04f0221045e02781168233013c08c4063809a018a08ac04f0229044e027811285bb014c16e42df80a60b7a16cc05305b1273614a89cc8307060c02a412782ce013c0938a0e8ac301a4068813a8a7b1084011452b864e0d9a1eec0b513f5088e26a84f0840f081c05c827d044502362b185610b9e178429e852b011a040a170c05305c102361ee808c8a3b058428e4527840a02bc50481f30a4d290e067811d0201290616a83b2938301cc4e041bf809206fa28fc51f00f928fe12d8250863301d418c452f811a14bc081431b80ea0c6a51ec2410a39178e012807c8b93147c03c45298a520232286c50d037d157e2f185c90965149e03c85270abd286e022802900a9283609080b3040a1476022851d0b62157c0de80050006283228ec0450a3a150450d4a11800e023450885088acf16c42b3451f8a3e023251dc52b0119151e132808d0a8e04ea51cca2f0509060e50f8182946f0114055807900ae28d628d852283cb09940f243bf86ea0f5c1df4a3380d607922c0c5e30b0128c62b385278b62149a517c5d50b1528b61b98a028a2314442cf4a2b86da0ffa2d5c5e30b5517562eb85d48b3b178c2ce4a29845608e24fcc9f9046d289e1158236944b0d140544a23809e05cc12581109443079c0468a110ac115762e7855c943f153c28dc5cf0a3527ee02489fa820b011c046852f020928764fc84e893f7009c02a456993f613a2290c5e10a4108962b482248a3f14a42ef851e8a5b14b404645978abe16c42cb4a1b80aa00040804a1980ea0cfc054419f833e023250bc5cf0a7914be29e85cf0a59067e297819f020114e62ef85389417011c01480b302420154503c08d140e145a2a5c5c10a95156e505855a942b05740804a138bbe156a2a3c547142317842954a0f81aa0442506c10100aa14e4505c5df0a2d14d62f085348a6301cc505450d8abe02342868530941708640f6414380e2050a504c19b0379050e06c81428ad302342b48a078bbe14a2502c0710285278e1a684088afb0ac41cb45138a2615f22bfc9e30afd118e23184f094070e3c500c59f09d6144628885da93ff042c12a49fd80fe0cc24edc9db0afd27ee11c89f98ba615be2f1856e8b47174c275450f8baa143c2c5827e8a2b168c28a85d109d527de1b8838e93eb132c16583a493e7038c11c49f18a2216e41ff49ef896208e24f6c0e3073127ae1b983be93d305fc14045798bca15e24f3c37b13cb03cc1cc49e38bca15b24f0c2290471277e07d824493bb134428045458a2215124edc5e50ba127662f285a28ae3175c2b841eb834a086c0f549d7899e03ec1d349d5843207a24e9c313065127461fe836d8baa175c2db436586ca025c1b649cf86e20e32454c8a903f225aa1dac29507691f863f087eb939e113c22d87ea939f1fbc22887e88fc31f9c3f284550fc114fe43982eb10d913d626884f4833f170429f419d833a067c26049cd80a60d1c16c49cb80a613c426984d505c1272625a84bb0761271e26884f2938b134426c846a876b01d41a38314875f0ed425b83ae938701d414789c285fb0d0402982fd051a0b6a4e1c323067e0c524e0c21b03d906860d081e8937f131c27549bd899213aa4ddc37f0702008a4dcc22d04de099a4dbc3d706ea0ef24dac2cb05f1) (q (ReplayFast.packedGroup 6 0x5c0048837132620f61fb8a67057d20ee2768511139d185e30b86a582561a7230bc3550c2e0b8c092805305e6264c00b800901e60afa30bc35506b21c5c30f454580a62322286c12111690f26189847886b70d54179812505c6014c00b8009132622dc15f4355824a05ee026805310d90496176804d10ba0d644c685670e320bac27685dd0b1e0bb41aa835b024a17ec028804f009a010c42188550e0207540e9825b0d4a199c42c88530d0e06bc1028241044a055c1404125931a159c1ac871905d613b42ed85450bf60bb41aa835b05c602740488051009a185c092885508d607540e9842f10b2214c10281950a1a055c0c9884e824b0144027804d107a04940bd846b03aa074c217883f107606541e4498d85d60bb4026887891cf02740098a04916f136c3f446518ca219ac0d7870691672a7c276487b813a024408d81930d651a9635283590d55216e12e84f490831224375481789121ad2359c04f009a1aca33ec6b509121ae22b3c7df102e159c41b89c704ba19f241bc053009a21dc17689a28cfb0274048819306a6216c029804f009a005c00484d109e2119430b87ed0e2e210c436884f05ca19f443380fb04820afc430884109fa20dc36f471780a6013c17688f7024224ba30bc61706b2187a2b3c81706a6216c3ef809d0122013c02680130012183438b825d0326159c33888db109e03ec08f84d10d5e22e43f480f690b7014c02684690615210626a87e8902f271c1308816906f014c026887b087221b2416c053009e23f44cf82410872263427e89b0902f134427889c701420274048805300a2013c026819308d207540e9846506d621cc47e8959133e251c499896f0242159c10285e70c3a0b242df480991ba214c090891a8fdb0144027804d10aa237c090891e8fd3014c027837b07651f7e13089c68f73013443b47af88d212b23d2c0a101220dac4d647178d8a046c04e8091009e23ac09086e38326249a362c04d10b91ace35986c5106e013c026811d10811b1602786b3009a2132359c6b30242048c45946b3916e047c46c469d813a02440c9467d8cfa05fc33745a9843e07722b3c6b30c1a05fc34e454d8482181a29ec053009e0134473885b0242248a292c61d0c1a0b2c30944af899616a44fa44ad814202441b5448581ce27da1e4c2050a19099625d84bf034d083e10781be840700dc05f806283cb0d3c16d413b89ba1402002c3c91409000e13281f3000604ec00080050405000e2a6854b0ace14940f2800300f1080e1018a30887f0a74260440f8122023c147803d0045099e52984ec8017099c5218559043a0f9c26284c9001610fc13c84850e221c34416849f0152062c20783630fd2124c3bb448584ce290c26484c50ab2002c21f82791486156410e84a309321c5438b80a907ce062c207836306331fb424987788017099c5218559043a0f9c005827b02d2103200dc48509061f92005c2670ab20f9c00583450811002e2618267049a290c13c846d095a156410e83e7063212bc005801b00de1214362840915360cba257c26714860f9c2ac821d04f212bc20482671486156410e853d01520f9c065840c8a7b121436144af88120d8c53d80a8863301d418d8319002e02a41b1840f0182293a256c26705fb156451a853d06960bf221fc7ad09321eba17eca430ab208741f38a8d14f6062a126c3e70ab2290c5308a8d15461024093824d06f60eb41cb82fd087e1302133c4c5098e132426187a50dc21b8c40a826710120f9428184ff04ee09e425184990152205c26384850fbe0d8c2044267898a131c40a8ab904da1ee455b83d509fa2ad420d84af095a099a55bc4c3156e13fa2f1c18b081d099e526847b061a078c2f182669573131c26184c5102a140455bc499156b205c2438762956704e41344ab189b213fa557c37b09c61302556c4d704ba13ca549c4ad095e2a4a555c313065d2aa603a807314192a9e0fc8896954b038c1c7409b8136023c03a806f15152a8e1bd83e709b60ec2550c35f08212a7603a806f0036002c54e45c78b8e167c1c64a9f8ba615bc514463d80ea01c41b7837307a618f254ec32f065a2a6e1af82be953308e42bbc5770bba13aa52dca5b07fd290626f8a40952f01d403883e507a12a561b9838e951f01d40388a8e93bf133c4ef4a93871e2a4611c85a18aee1682547c37d07a51bfe37f848909061c5a37fc6ff09021c12289c4c9048a13ac28985dc951b0f9c2064a8b86d60cb251ac07500e20e0c1e94059804a015c51a8058951314441c74a8789aa13ca542c03b010507fe2b781ff04792a0e0d181a509812a0602481950a0d29be537831a906302bc05c8830947705a405441c3869e0b7a082c0d302ba011c51d852d020a14242ae82cd03851f5622f845b0fa929fe22a845908a21f4253dc04f14f529f652989bc94f7014c1d74a79869e13fa518c1f3146128ce17988f2946301e45188a3294ef01cc10c80a881bf037c5024a758a121462297c0470a5d29ce1a682de85870d1c1614a7182de086413d45718ae2162a537c383079d29b6062836885870a5416d42b9857200441614a6b818a020a534c2290aee08da533c37d0731299627183b694c7018409b4a6186f60e622c1c5830ae228a252fc31307992976271810b0761296e2da85b70b3a17541c784ad09d51c3e0bf84048df3) (ReplayFast.packedGroup 6 0xbdc4ca40f981f2014c497412582c21e9207cc053009e055407c815711ed03e6029899f02f6000c09180b3004e049407c4525871603b2092c3f90249147e1ee8205140d145626385150749146e04f809d04f5055617180a10122014c027851b02ae05540ad88d511f2239c1f2836a8a370b8c050809106d605ec00181230166009c28d85c10a9d146e1fc817b0006048c0598184824b0fec092407b815a01ea205ca7b0dc90cde07685370a910cd6029805109be111a18ec2eb10c906d61e883bb0dad00a6174897a8007000c1ea831d036a0bec28f802902f6102404e8091153e0cda014c2fb0a36014c46288c707aa013c4cf896d11ee02dc19a820502c6074c4a2802908161a9449783fb0bee16fa205c0530086102c0a588ab00ce07e42e4451b87aa29ec028804f05da256447e896f0a4e10244fa41b580060f54027835b036a146c45a41b5800614941ad853f05de0f540da851b11a106d6001853f07460c7429281b506b615141ea8a7b0aae2304293812103a622e445d814f0c6607e443e455787aa146a2a2c3d500a2146c45e453f80060d6c1ea80530a362322293c33b0086058c1d185f3000302d410285290a5e145c0008054836b0c74028804d036a0762292c35b00060f5428d8a52863b013418e8839063a151417788d103aa230a28fc05314a61494464431d8006147c18e82fa8a3f0f5417180a101220dac28dc14d08190bee02986c512fa0bb44c142f985f20bea254c99305ea26921f1c2e905de267219bc3d514f6013c026884f10e6210c1fd83a30db10c7610f81d505f60be431542fb80a6013429f887885f30bb417789ae800706c4001407d816604840ab80f8805725ec0ea899c80070f8c19b85a907c60bec01582e9013e0274028804f029a000c49688f312aa151c059812102ae0b441028a3d047e09ec4c4400387c60bec015814d05de027c04e8051009e000c49b895d120625cc059812102ae0b441028a3d047e09ec4c7400387c60bec0a6804f00fa236c47588e30166074c46e8029009e0544440805111be081404f809d008600540a381e911ae23840aa8527000608fc13d88f080fb0f8c17d814d0c2e01f44b4892103a602cc090815705f2250203ec3e305f6053430b8051016a01f44a8891f0fda074c0ab893905f300a407cca0900a901f617d802b07c6054403e848d09221c0203ec2e3014202442f48367040a0c74191807d114e224445681d3067216fc44a407d840a02d40278043004a01f4291851b0aba015441b812103a6246c0ca851f01f206f2015c3e3066e16a419b82fb0d96014c028804f080e23dc4ab892f016604840ab802b134a06c44b68205147a262c27e8445134e10cc254870c8363027c048822680570bec027805311ee0cdc3658407125e048405986170362264c0158055009e014c47b8407125e055c09080b3141106c6226804f00a623dc19b82fb0d96101c4978121016601444ab897d06a60a7c0e982f9128a16640148195143615bc28c855703aa25b416889e103f606c2377c69f04421b4a376c49914991b2e02989a28c57014c46281d512d918964c289b303aa25c217dc33707c60bec2d4c14d08210bee026885d05c602840488367066e0f8c3dc840700a60144027804d00860c7417d81b510da210c42a884f10a6219c0ab803505ce21e40ea88590172147c0a888348a3f08140ca81f90a3e01f416485230aba06fa17dc2fb036b002400a81b485f7027c04882fb044e1b2a17dc2fb00a201342d44573943a278217dc327013e075400a81d3089a0a7c1a9804d0d9607a417d86ed0ddd0bee3158625145215cc2cd82fa8ddf013441a46ed83e607e442846eb8dc21a8411086328d97013442c45778aee28a22a6c8410de10cde19b861700a601442a686cb0dda28d426c844b09321bba365c2cb1199153619b82e30142024402686eb0a9a219c1728a308a9b185c2b386f50d96013437582e300a60a7c256853f0a991bae30b85670dea0cdc17482ef0d9615362a684ec866f185c2b386f50bee0f8c029804f009a263446386eb08be2694436897d134623dc0e980b7128a07544b682050d4a24bc38b81570b7e28f419b898b09fa269a54fc12b0325233e2e9856f13c1233645b86d8918f014c0288956918b267c17b89a48a9b174c2ce839487c7014c4648a5305c60f8c256852585da23321f1c2e314a60ba417683e3119e23340298051009e013420388c7117a22d445c812f024214941aa8399096e12ec25f844b09fa231412c854c87c7233c53083e3119a005c0048407118e0aec19388e702a52a6e273850b0ba1294e0268838949f013402785e0946b106c377c6eb09061bba30bc3f9024a185c51a486585ce219251ac2e3014202440268a3186d621ca41fc4bb096a0eca3d2c20d1479185e41f8617024a0b8c050809100a21e941b5895903a6251c014819503aa25bc05a820513ea01542ad8517105a284c0df49f5809e23f404e8091023604840c98932931b0b8c4c649b189be1fa24c6c0a10122014c4c6483f824a0b8c050809100a620fc4c6c36b133d20fe177812505c60284048836b135d11262b7823c888b112425a84448c2f049417180a10122185a41bc8eb0242249a30bc36b13050d6e17184ac86ab005c00482be824b014c092897d06aa0d6c092861705e60b8c050809d00a6))) (q (ReplayFast.packedGroup 6 0xeb21f1c44d09d9093627585d30ade167412643e181960daa1eec9f909d90d6e22485d286ab0e1c0868a6486730a1451784e885f70dc417d431d84d615fc513431986be102217dc4c714050be615983308593233c4de42c58006196215dc46708890a8e2688502851720642448812849b27bc1c74225817a089210bc2170902120c38042178dfa122438a40f986a603e2107c2ef0639082e1f184a883d711443ea4025804a16ea0e0c4db049906fe05a8830837b10e437c400582e200120dbc47303d5068610b81a0836b01a4035826a83630d4410d80a8833f14444df4183852e292a0bdc4bd088d057e25f8254820b0d2c10d8475094d040622d84550f7d006e00d8101091612243f141018632006e240801a81ff117422b8461104d03e6176815481c3113c22e845b0fad02ee3e98a7f0f9d0016070800480f3107c0114055887a0792016c421062211e2015c06901a60574508402981420244029804d002e002416083690609009e20984511535005621c820e8007013c17180f9002a00b417688fd095a013c028801501f2000c014802d11be0b8c02682ed11fa0ba447982ef120607544718055110202ac01380e300562404203812f11b6074c091818311ba23c403c825d0a3500ae1ea840d05c600b402782ed11fa0ba447983d514f6014446f82ef120607544718055110202ac07181bd11f6009c0e988dd03f200ac0a280790c66235c1e8846505960eec373402b809e014401688df05de240c17488f303a623740ca83d514f60b8c17688fd03aa238c1028055110202ac07181bd11f60a2c19c806d004e010c08d83dd0a2e14a4015815f14ce239c46b402d809e0134421402b8086284c0df842f059600b42f9850701ca00aa056c373071901f61dc83f680f7055c05c852e805b1b2416586d08057197c1658664802b000c067802901f2014400a82ed023e00ac17c895903aa25bc05a83dd040a145c29c8a1303a6251c2ad8195037e05ec41689ac805700b40018015023e03e406780e3009e0134056812f017601ec01583e70c2500ae0018015023e03e402680e3009e02b409785e705de0ba40288043058e01f44aa802b125a151c05981570a3d01f607c82c7059600b40018015023e0134071804f015a04bc2f382e305de00a4028804300aa01f44488937123e02ac0ea892107ba081428b8a130a5203fc0e0407d87f2009c03e407b85c603e4174800301c6266c0de805500f502ee1ea83a314f6184a056c0ad005a101c53d8003002a047c07c82ef05d201444aa899b0056149c2a340ad8006038c016840707f20b8c07c8015023e033c0de805500f6058c19d83a302f6150c2c383e080f703e41778003004e00a402889b312b622c44d4862500ce0a2c1ee85171502074c4a4402d8006005408f80f9005201ec05683d5074629ec0168612815b03e403d80ad002a000c08f82ed019e00a40718051009e01342b38623025e05e420185bd0b1e0d6c17c89590d5a07544b783dd0a2e14e40808280815b1bd4056856680f70b8c050809106d601ea056c3d5074629ec36c407b802a03e417682e905c6265c03d88b706a901ee07c801505da0ba44cb800301c60b8c050809d002e002403d83a3107a26b203dc003002a047c07c82ef05da038c027804d0db2184c276812f0bb605e42dc8404805b098437240158006033c07c80e305c6013c026802d002a213c0978157015a0ccc16482c7067221cc30e8613020621c44d8853b037a18442908867054600cc307807b064a20d2056c02d009a000c071804f002a04bc427805110aa00a407c80ad047e090428d8860815b179c0ab804d019e0b8c0218607020a067c05d80ad017221cc41a885900aa219c17381d510f10416028804d10aa081442c81d510f2187c12e84610c450056001804d020a21cc00a80f8820b00b407c82e301420244082836a82c316e42c64105809a101c53d88770746063c309402d809a03e400180e3013a024408d811d109e00b443382e510e6064c203839d14f621dc1d186c901ce197a058c4b7097e0962016c2e301f2013400180e3023a213c0b08873002b0ccc028804d10aa033c04f809d008600540a78145106a21240f48067005a02c40ae88570412066c10581050bca21820b0c04d037a21c4256840714f621dc1d18145036a2122014c003009a00a40b0811f10b9058602788ea80530134014885c80ab0284048852a805300a405580f905d20b8c050809105f60d9c453832712f500a6001802700aa0bec0148161009e23ac02680f90006038c171804f026612b42038a7b130a0e8c30941618a2e14e428c8003004e03e407182e300a2013c0268043025a179c0d8892711d625440de85a702ae033c4c08339051605820d8c04d0006038c027812d0bce145c29c851901f20bb4013805100862494474894f0b4e055c0678103058a0b1c0b0c1610a1105ee0b183a3020505860db8528805300a407cc053036225b417180f9000605ec01380170012058408f80cf118e0f7428c85350a4a0afa0dec01700120c8c4e18a6705750586029804f11ed01e60ca820500f2148c2ae81bd047e098a03cc1f900f103e607c817b02c2000a29bc221050905860d88053013e0274028804f12d623dc4ab811f019e0f7428b85390202262c0a289150bca27ea0aac15505e60bd44d041559322) (q (ReplayFast.packedGroup 6 0x1ec137865480f719541e7822d156500ae029804f11ca0e8c4ba401589ba13642a684c309d6176c2dc8003002a013c026802b058a19c41148a9901c617841ff404b8bba163c2ed85b90302100c05e82848067033c1bc83a68057153426184eb0bb616e40ca807b0ba227642ec85b30ba6167400a84b70056199401989e50cb900ce32985eb0236014c026804313ee0dc41ff89cf07fa0e9c1d2817d03020a7c019835301fa0b3c18380eb089a14cc33186670a52104c24a81bb087500ae03d854d098613ac2ed85b90ba227642e9859d0ade000c00a84b70086279419e802b0df21a14368852b06e2273c07280e907fa0e9414383330096165437b81ab0a1100ae015868109121a1a015c54d098601ec0ca84b7002a13ac2ed85b913ca0cf407185d113b215e42e9859d0ade014c028804f009a08a4295803101da0dc41ff89cf01ca0ff41d383a502f205f40c0829f050e0d4c167812d060e11340ea84150056090c13e894b09f2151421a894c805716ac02181bb037200ac4f58a110bea17ec2fc848b13a617ba076c4c300f6065425b801509d6279419e85d30ade14ac01882290ba215e408d85f106ae170412280fd01da14cc54086cd06ee009a1abc26f0d1d0cf627585d30b3a27dc54c82290ced065635484890d5501ee2a6801509ba136c26184eb0bba163c2ed85b90ba215e408d84b70be6197c350867904522a6426c86df0d5e1b241ff80e507fa065428985c104fe06ec03d83570dc106561378692802b139400a84dd04c6065443d823b89b6184a0cac01509ba130c07184db0cbe155c33c401589ba130c2a684e509d617442bc8263012202740c9805309b20054302860b0c3a181c1d084f909f6182413781ff12f210e44ba401589b2130c27284eb0ba227642bc85d30ade000c131804f0a7a1acc071885f074228a427c866d045203ec4eb823b11de091c1bb833d032a005242fc04f0cae1c5c32943a180a60144027804d11da25fc4a9885f12520e84090861d1152181a35ec6e109121b722f6c1b50bd91abe00186af0afa1af245ac60f091e1862456c22b04d11af635e848f0db922a621b85448cb715f432d4057943e015a38cc71909121c1a014c7130142027c028804f11be10e4482802914be129a451c29f11370d4c182482985d2266232dc65b091e198a2d1c3d514f5165e26d8053009e0e0c1f683b684ab014402784bd096a0952285c22b0a15011653a804489af2a2427341ff845a09bc121411d823a07fa12fc4d704bd0236023808c802b10e42cb801483ff055c41441fd83fa07fc2d1489589a213fc10e82a290e305a410e840901962892432c061021604ca428c8c310ba047c475484988f6068422542e780de01d4197420b8416219c1738878821b043441f4083817e020a420c4e1088d20f61be8381140920e6079818f081a054c0028398906f03cc533483183e209fa416c95f154e24ea10ac21512c2228c0fa8940842b08540f881f91135085644a81f312790846108821508f5143640c88b90a1a20e2414c0cf0205206640c88430246236a40cc11d023e213a14dc29b0629204e1a682da85cf0b9c436429389c21304024c22f009108c601d8292809308c40114001809200023f6c9bb004603bc1cc47e389c627fa3ebc10b049d1f564b4827d124d043e0878a64831306340c440db81b60eca160c009002e013402982c106111f4e1d98a3707591e5e228845b0f2d07660d481d88317102420883e903151f3e14682dc88a7114c41747a581f623aa3bcc8a912851dc612e8a868ebf1674552446389a6118a20fc36306ba02a203cc4df0982107403c41c7883e071a38bc17f01f6236238ac0610611120e248848909061de22a2c4c90a891bf60bf884f023e236a2ccc2210bd1121e2cc8481090e120c3b9425f84be13ca37ac2a5015915c64f48571047113d623484f48de327741a882a28dcf0ac42c646d986920fda365c17f0e411b1623485d68d770f5c1ff453f81ce14fa2d6c4c70b591a9616589a48cb313642804633814a0da2315c0030d7118960bf83fe8b270dd41eb89d68a73039c29c41c7838e111a154c5070b260aa230bc3d50a0517de27082d5088d17a60bf82848bcb132450080ac8b932744275450f8442143a2e0c2290992090a2dfc0030c1914760268134841b23ac4a8885d12d2230c4bb820d0482047c05a851c8b770d241a585348a2f145c19745a9865e03141b545a786de12c44f9839a8b47162414245998b32122424687708b3320a424887788b1b03cc1ce457f89c2107c260455d81020adc198455784522a622a7ca2b09d5152601e82bc8a1f143c274451f8a3e139a2a3c0e7071d1516114855f0b45150e073824c8a7f2a441ca44cd84521334285453b835e148e29189bc8a732a44242453589a213fa297c52f0ebd149e26285268a5f06bc295c229046d10fe14d843e849b2a4c1264317867e0c5a293c45109d114964f783928883137c2204039860600e41854523845227e2290c4db0981146e2b7851a8a3f174c2d589b68a3728a411c82290f35146626f844a86b70d6c275451786360cfc198436d87fe0db42734511803e0c6a256c2b714b112a61378a7c88e7000c35d416182c20a1222ec01f002203da22bca3909d511260738a2c831306240544415882a131454d4445870e008a217c4bb096a) (ReplayFast.packedGroup 6 0x111e0b886d8887705c4502432585ca0bcc436426984d2249a18bc2b107390876189847e83d7087451d40e1864a29ac0088316817702ec0f580e10fb10f3e238827d879e0c6a129c01100c5081e20d84750885061e084825282b3081c13e8159030d0b96172886705da265a172c2e505d221ca055c0ab0e42124c39640ab8922123c38f4059815601620b0c17f02c20ffa177c2ed05ca21a215fc00f00420afa03dc2ef00f610ec38284550df510ee21d807a888326f44ed89b88877114422d8710886b01d4037832c85df2aa437f407b80f610d20aac44d05de055204cc099011e089a21ac70b09121c720bdc4b902f5107603a807308fd08ce010801f0465105623389cc88171e5c3c884550f250f6e2648a1d0a550e9e39984890e6d0cce19987948743122439343798ff612243fc43779002201c227880486b71224413435784b621921a3c45508b61ff219ec7ff08a2200a199c4890f310c1e20d849908f50b8620d82d50932119c22042d788ca175a167c00f0bbd0b3626d83f50a050a5626c84990885020e1bd84e302160eca01bc03701050a461bd8a5c850f00f41cb4271894e0d44281426b86820b7a0c3c1870aa215aa134c85d024223aa122c8e30242216209ec0d30279090e54181e884772a0c4ea41ab801a06aa0f6c22d04d1076639f8a290e9506ee0ba8116837301ac03488848357007c15e41a58042007c1198290833f0c8c1b34197822e0454049800d00c506061a3829505c105f618983d282e70f941e741298252056e06a811481fb05cc08b40db833e273a067c04b00921f8a05ac0db098101ee22685d68097107416b8446808b12fc25c83b080870c94536403583da07a40d284788057087c0ec40098d7a002401585d70d3a159c001854d00f60fec01a80fb08d2183201ac04f0f5e23f2015c043001203ec11f80a1013a098c0158985006a0fda021c009047e013c13188ea80531b14131401384da185a004c54d01420274048802907aa0fdc2b38193006a013c02680130012206428680f706fa010c32d82c48087010c356869b02fe28a44f88574808726fc02585db0b72189434540358c0a188c01a8608805300a40228042813f11a442d40458a9a0274048809f008a195c0c9817f00f5027e2a6809d0122064c03d817f0d1501ee029804f00f501162a6802b013a0244029804f009a01140c9881900961ab40bf807b91b60e8c497404b898e15da022c2a304da011412e866e808b08ac2a6809d0122013c026857103261bf2021c54d00520f5c00186050c1a185430480350d8a188a01ac4c7137e15dc2e980e30ade16745338a270c22273c216861880670ac445a40298a9a027404885670052188c30289bf0ba617740c9860b0c1215bc2c7804b144e014402787b912b6240449a82d10ab609c413f4029813a024402787b9120204840c98934802b082423781f7084e095a003c4b70a9a001c00a80290ace19ac04f84dd0d12033c03d89e50daa00cc0bc83ff008a16d2019c567096e130c2a6801509b21c4c26e84730d12279436a8371059a0b3c17185fd00a20134021803302fa0604022857b0b4a02d41d380fd006902d62b384dd0d12130c0ff869a806b08a40dd81b9086e284425985c7006a29a2022c56f0b3a14ac4e7842d0e0d00ce1b8822907fe16d42db85bd0ade16742c8858f0a5608e44e783a700660a1414080350482212c2af80b5008901ee344854d013a0244027807a819f001c014856709ba12dc04e8091019e2794311819304c614f2067c0070052159c33584dd0d12027c26186d506e20e942d2856f0ca214aa04fc0070052159c26d86e48053001c1ea802909a2102a014c007002a153404e8091009e134426e8689005201ee311819304c61c5a014c4d1000e153426e847309b20f5c37483d5096e01ec1d189e50051011620c804480f7014c02788c711ee001c3448241013e0274029827b131500ae029804f12fa0e8c475401589a21ab2003c0070cae00541ea84c3005629ec35084dd0cde13ac2e9859d0452148c54c80e300f6299c34f407b939e10b4354402b87aa1534029804f0d460f5c1d786a0800f00541ea854d098612dc03d84eb0ba615bc2ce84dd0b46001c1eb80ed0a561abc36480ad085a1b72003c007002a153403d80030056033c2d184dd098613ac2ee858f0bb616e42e9859d096e013c02686d70cf61ac41148a9901c604bc2a68053009a05e414089e506ae03ae4e788a30809033e30a83d7047500ae26e84c30a9a01ec27585dd0b1e1394028804d023605fc142821f04c621ec07181d906b5001e261854d00f613ac2e98581002a0f5425b8053009e0f3c09c80cf02b605fc0c08007005603ac1d7869281d709bc456402b802a01ec25b83d5079e04e4067815b0a9a05fc0c08007047e139404f809d01d6098c13d860904de00aa075c54d002a01ec26184b707aa0f3c09c80cf02b605fc0c0800704522a640718a4e800f153425b83d5098613ac2e985810bda15bc02181ab07b6137430380eb13ca19b433b833d045622b4513827104d60dc407280e90a5a065c2af8417000d06ae26e80ed80a6013c1d7867881d7136434240cf8986153427585dd0b1e0a142ed85b9080a12ac26184eb0bba163c14084dd0d0e09bc34b407b802a0f542a684b709ba194c4de85d30b02136c32f83d70cc2)))) (q (q (ReplayFast.packedGroup 6 0x63c1b4830b089a0ce202bc4c90cba1b4c02b84e908b61b3202bc195009e01342e985dd0ade163c4f0828501c6178200bc0250236000c0ca80a1013a0244027804d002e02cc079883713ce1634373812f062a1bac542818f0a9a0da41fb8057044201641eb863881671bbc3174033891200ca02bc701091e1b0a019c48b0d7d0096019802b004a1534000826106e2014c027804d0e3226fc2e985db0b3a16e44fb838d01c60a7c0978a5706090096000826100a6013c026818f025e038c02b80b30cd61c4c4f084670aea0c2c2cf835f004902ce1b88053009a26fc2e9856f0b3a27841c88665053e119c1844057809a013c09780e3000209845508371099e015c335866708aa135a02bc9e10aea167c012c37105f600941c940338066015c38c403380561af4029804f075e0f542648053009e01341f384db0a9a0ecc2a7836f137a05e42e9875f025d00ae0198053009a00ac33c80570d121a1c05980b7061502ce34384c7089a13a405980b786be058a059c5d30b3a014c0268305053e273c33b82b102c5015e1308000805700cc1cf802a806700cc027804d025e038c02b80f30ced015e02b800113ee167c2ed89bf04c21a2202bc033009e013433c80ed07aa04bc2b380e30d120fcc33b824d0ca500ce2a68053009e05e4019867901da20fc1ea85670d12153c26283ff0d0a16dc19a85d507c500ce04e8001025605e42a680330d12159c00383d503d100ce029804d137e174c2ed859d0b721aec33d8a6701d619da015c0570cf100060158053009a09a405980b700020c141af88b4800309a4059802b000200cc30840b784d200040598611116e0024059c1330296153400080b302be1b244df85dd0b1e176c2dc819504d2014c028804f009a04d44be88eb10ba25440bc83a3080602dc092828082bf052c059854d02660004015805300a2013c02683af04ce090c1ea817901c6197400383b302be19dc264822913c215a42ba844d0b720c2c1a9840082c7122c3394133800213d436a80b381e6090a012c6c7054e1c1a000c4f5000200943354001804a09a4000860480af0f9c07640018002052c2a64001804a09a405983f9013a0244371804f00a20004127826d004a06540b18a550cbd000601280570266000432f816380a6013c1d7824307aa038c52d40018266015c1fc819504d20274048805300a2013c02685e70326181c46c8923123a213426489bd0482153c2ee833b02c6163c00082828267009413480b382f2099c3024057804a09a4027804d137e0dc42e9859d071e038c02b8179025a181202bc9bf0ba616744e7829f0bb616e40158053009a226c202402584d200ac27a8195009e013401280e300ae04cc003854d00a601440278623001202cc1ea81fd09921314303861d049e095427e851883fb172427585d30bb616742d585b90b2e18541b980ad053e0c841b6860e8167014c0278237076e181c1b78383099208a44de86150ba617942af84250c31015e07480e307f20b8c121862300ae15ec3094057809e013426389bf11d621742ee858f03fa055c0598057030907f6028804f009a115c140821f04da0832012c24d0049052e027804d058900960ca84f5005609a4171804f009a188c09a813302f2052c42e88a703fa0092162c18f026909a6027804d04d20534428423780a60144027815f14c900ae015823684cf013c28e402b89ea11cc0ca81790006099c015867084cf0144027824f04aa09b4001805300a20a04133858b089a175442084eb098a1ada015c02b058908de027804d026a09a42df402b899213ac2e9856f00a2013411482370056115a27ac4f50aff000c33e457b87ce29ea10bc0510372085a20bc0e307390aa620b82a885d71dcc24987e481f303e443a88291341090e026804f0265086e23c847f0436090a07cc0f905d621ba2b8c1f111251116033806d11110a6e1e3834905350e165208385088915ae208816b0811156e28188710819079e0cd820903cd06c603981b08aaf024c052836a896712cc4e44551817611ac4c345338eea12243bd44b9897212f422144af86ea0f5c25744238846069a18fc5a11529020e1bd80828523136c146831f05b5020e1cb80830a660a4229ec7bd09121eea299c28d102514b6024802308462aba294c7c709121f22009c5b50b1205fc00989e88a13141c2aa81b28027004c1ff44fb82d207a21a0c34113c512ce409883e859b05a4166444784de07b220cc4890f090b4648589071212234c168884687e7001c3f4431f87e629e202cc9a9135a22c443b831f00b10bbe06584b285d70bac177429582d629120dcc41b0529012e26f804a80870cfc021416d80ce06e20a1c16d0285009e2628026877b08bc2bf43258796111a0cfc33f033d057e25b815e85cb0b94192899286db0ff41de8353061a0ca2154c41308320aa212fc3d506d90466089825f023113de13084f689670d140f54325864a267a24ac359136911660358a2081ab0ecc06a87d288a708b42af43ed87da0e0c52f421d843a12ec0be41f3824220d203bc07703e620b214bc29705b107be232885a83d3173c28140ff876a0c1419f8314817702ec07f81e908be116441241e981fe20ac07f8452805b00840f481ef043600b21cdc2b707350fd616a82bb83960aea147c331065a0a3c18d410f87ea043a237c35f0661) (q (ReplayFast.packedGroup 6 0x106c23d81a108850336066821084e309c441a42ad848a089e24884890ed90846108822685330d0416f414b86620cbc2ab80c9029500b6210802d05310aae02f813680f301e424784910ea90a9e19e880685230a442e18722852f0a5c24584890fcd079616d81e50586029c01a429d8146024c1134299862211fa14bc7ef091e20aa14ac295091a122c2448756852b0bac24784910eb10a4e299848d092220aa148c48d09221cc2138c271115d0a06140884481f30ca416180f884d309a4027428791fa28cc421428390b225bc176896c83e722040f9889084d309a414182f105e621e2141c87305ea26ba140c8ff05e623d2138c2ed115509a64ce899705ee219a133c853128e0bb44a2415590aa2554174895681f3055407c41c394e6070c29a425986b2013a127c06f00ea0caa112c3d90449059e1ba84cc82b70f5c1b641178f5212343a040f1822e056c0b380f084830a443e741e18976078210fc0cb0529083e034844480ef087c03b4159817205620f0c29d079d0106040804083bf13ec28141dd8f8611443e0418b80361ea422887ac820f038c18b402389be0b5403d844d0e2a071c15582b30046041c0c541db898e13243d1418d899213143d34187944e14ac3cd415582aa083c43182f110d505ee1ba8514821f09e40c3410d82ea0962079c1e104920772078c85d1186048c49340cf89ba09e41f5850280f31d6c24987da80bb0dc4285403f89221daa01ac03508f900960128022807309dc0544025850e0e6200dc0390036009427280bb08a2116c272803f1006282c067403f88b6114401f87350a861e5a01fc35701c609343cb40398036117c0278025089a099c25d81cb05aa05ec1fa807b021a09a4252810f00f202a402e80390612033401f40258036114422d8281102a006c3cb801b08a2116c4df85d30ade00943e140cf891e1faa030c4910eed012e25f8049056a2962012c42b144d006e01284e3003601ec1f38194807f00fc0ee40258502012c408879300f6006c012881d137e17444ec83750016209426e819507aa0e94218850b0f81012e1408455101e006c27280bb004a206c025872f0f22115440784c709ca02ec22684490ffa122c3f082b106be15f4181840906fe291a012c4dd0049012e0c7825b00c204dc07180f305f61ff200dc01b10460904138401b85061e4c272804b01762094067873101e2139405d807b0a861ffc5058a4914c20ad415680ef0312006a078c283104a139405d80cf0e6220443e68825098a13ac2e987c10aee038c2ce84850ffe176c2dc817f0d76299c40e40cf85061f3426284eb0ba615bc030825b089a1f042bb8a2701c606a40f0821f08ae05e409b404b85061e4c0e5828300f611343e680cf0e6203c402580530a861ffc1bd83bd003604b6256812481e30a0c067873102fe204426389bf0ba6176c2ce85b9090a1aec3ff881d06fa1f044f68576819f072c03d844d04b603c440880cf0fae1f8c0c684b902f60d3c09a40f184b6072c270807b089a26fc2e985dd0ade163c3e08a270352076c0ef821f00be09fc1368a3f049e12e408484a5094602a2067c1cb09c201ec226810b019e03c402d812c85070a0422a848d0edd0a062268053090d09c6240882084d30b4c25182ba84cf072c2fb4255891a1d6a122c823091a1da20dcc1b9048706841834241889a208c22a8053103d08de24d849d015104864788861024224aa04ec09d1499085e1388500832b065427f420d82ce045a050c0ed014107f6122892083d713440ca853483630c4c376405984660a5a01dc83913ca03cc0c7839d0822103401d8327000a0162000c00103610656000855a831700041c24189800214b20b1c00105dd057e00085e280f3000403c40cf8002033a0a5c001143104d600081ea82670004149412b80020622092c0010fd903b6000841e8093000402440eb800229da060c001018102a600080a88047000401140b7800226ea059c6bb0b6e131c52840a18002062a04ec9cd08950246216842907b9015e20d8848809f013c24484910ea5014e0e581b8809f1f442468750809b0844061822680671304015c0010531009600083e5152e156c00bc3e509fd00261f2840c80070abc1cb4001800600040048017102e000c0008009002e119c02b40178d72119c3864009842e000438680030d6e0134029830b0bae00241af802480131c3400b861d032a0274048854d032605fc49b802b0ded000600485d700021c62004c0010e3211a42bf4007845214e2000c003000e1ad400380170c32131400387010002115427485dd0b1e00240ea8643032a013c0268221048a14da004c4c5000e1c0422a84e90ba61674029804d0612028400482b100650026029804d06120a7c18586cd05820d7c00440a1802e1862004c017013a0244027804d032620641ca40078912001c004405184de20c44dc4007891e149c2ee858f0ba616742b78007053e18ac33380510d860ac4369405181ce1492003c0030d72005c00084e504c6014c02683050d8612441af80068013005c30f4007802e014c028804f0a9a001c00483b3097e09641368017032a27a42ff405994d6054a00bc00104b6000c00b867c80af122437b402b88b6113c389402589161b0200bc00104c21c6400b802500560654050809100a6013c02684c900ae03cc373812f02f2) (ReplayFast.packedGroup 6 0x2984524814d02a2051c20889c3041d065610681af00ca01a403686350c5a06d40e8858501c616bc53383990c7612dc1e283d5032906be0d782d70d1a1a5403480670df20a6416588ab029224520d7c06900d60c740d78243891a1c0a11bc2370333066431342378426039c0e8862d091a1a62109c601091a1882106c06900d6077e3188691063a06bc36741d18b0606d20d9c70909121c6a0ccc48d0cd1063e07d822c8317002c14a418381ba28a40b0417382e604220bcc28d0a9103ce23580f281eb0e741cb826501e900fe01f881e82e728a429e41658316116c1604163854e0d1c1bb40d586f6035205ac3e7059a10bc05a83ae817b25ac42c40af914202f4057883282c31ca4244872a82bb09dc058413d863e2782098c4c70a3d027620d809c822b02942e6410b82ba04f2009c3d7002605842b781fb144d04263c784890f19005e4e980c515550026004801703220f942828503096e05cc0b28a9705a6121a00bca9707ca042400b84b7028a05ca084c163081103f60d2854881cb186c248860281bb0e84392409b813600e202ac40703bd007e06e801f00aa0eb2022c3af008a10f40c1402585960452001c0030049036e07e824281370d8c4fe405f862a1e4a011c48d09121cec3ad84870c82191402f87410992026c3b08023009e26f423085d30ae60f6c2ce80e901ca0fb43b28373015a151415081990a11008e244848d0c8a19043ad873b00be1d0404d8761090e0b84244848d00be1d04264820d0c8a19043ad873b01361d8401184e90ba616742b980e501d20b8c243848b0ede0fb43b28373015a0aa42a2402388aa008c3b7409b8992122424682fb06e203a4072854509d6148c0cc85d3036616742aa838d0512141a02fc48d09121cec3ad84870c82191410684e50916006c04d824d09da038c07480e50ba2176c2dc805f05c60d5c3b080db098e0dc4029876f0552142c0ee405f891212343b48487009e0d64202817900bd026e12d801b090e13940c7824d01c6298c02fc25b130e04dc098855100be0744084810b09c2026a106c20d0912123439d420d8912123414885430eb5036e3ba80db0ec106ae0f482770a05034606883370ac106162a98184833f134429a8a0f0a0105f650a8212828305041c4817c832705a40c9412981d6000428041238646270c0cf82cf057206ac2078a66822b08fc08d80fb0502045447b81d7041a04a4436892f0246232208ac2e3046e1f3c16e826b003e0454143428182360b8c15a82370f9e0b74135801f022a0a0215ac11b11ee083409481971262232c091886e81eb03d405b42b381ce004c11cc56f0b3a08e42588546850b0e8c4814133895a04ca13ac9cd04d61f3c194405980b20b62139c2b50f6105ae04a809304f505a60b4816b0545047e45f8857023e2382129c85712ce0ba44b2421f843e065211bc2df05ba025c12942358e9a1b2c3b4422f898e131440642258efe05fc392421185660204555419d845e07140ce8a83084504b60018125056e03d41ce409d884212ca01ac30f0069020e505808281372aa411b809c8123063c208407b81020be2005c48709ca002c03d813b01222aa4096407b80f60244158831702a211ba048c09b0017002c03d818f0011002e03d803b0122013c22f807b0912002c27385d30b3a0842048c07b031e2a8203dc091060601ec112812d090d089604d809108be013c1818023090e024402b83028277098c2a84091846a121c0488a8f04ad024627685dd0b1e176c2dc80910912124415d813b044e0a44325864d0ece05fc4f48285080a0ffc1398275044904b60168057060e13641bd8a83025908d6048809b8912124418a82910a861d72048c48701221b9c04d89e704ae015c11a425786fa0c4c256817d14be050401583c909f2086a11ac0910dce279c027848909220c5409d822700c21d9c1908762842312443b386f50eb9024627685d30b02121c04882bb042204ea048c4ed0ba616742b7848909220c5409d81d904ae024411a83da867b0d844fe40a7814e0c3c01a833b861e0d1419443398a22281207cc46b01f10cd605b8032865703244fe413f862604fc1e8421184220772190c229082612ba18ac48909221cfa185c3750ec504ee24884890e8500e606784dd05a613fc09d83e90071014e26e849900a6072c233809c8267106c099430388a2116c205818b0a761dda160c01b05810bce1798302861312642ac43038f2604462458782816b02d408842f781920d9a0f0c34b03c1000e1bf800285eb126432c42f3891e1062119c233087d0bc612d898684af1d740568766816b0e1c05a42098412095a05ac4db01690bbe0fc88aa85d7024c31941a78982069c05b426984f200e2105c04f0416292c134409d8836027216ac47d05a7128424f80a881db03b4196410f89ba043a109c21313b9094651b8250858b27042988500858709ec10b42519446140a121c1bb0a05072626e827703920942030c48900c1086626c849908362ac432c82430ab20fac221844b04f6119c4e6821914190b063d484550f4d07760ee848909221d2a108c447058226e20eec747091a1f02080c10103b9015e26c8499149a084420a8056845b08b4137851285770b0c24682ba85871d3c244874c8583078c09c821c857712443e642b589121eaa157c35b105d02ae28680aa8423))) (q (q (ReplayFast.packedGroup 6 0x132427585dd0b1e174c2c085d10012010c02881610f6e008c1ba80bf0f7d00c6230850e804708641848052802f0a940274015819e04b405081cd02b9003608d80f0801709543ff40078022174c2b7802300d5000614a800b001a062c00a8487000e0c4c0d8814107da063427585db0b7200c41ea83ef002e000423c847d097612f4039803301020844545400187de0fc425080a9000201c410e401783160c4c272807f002e0cb414f835306c20ff405d83791076202a018c007027e07a200ac4e5001a121c236818b006211340dc818d02ca058c2058101008613ac09e85230ba617442ee82bb01d20052018c00d0316121c236806b03ba0aec45984ed0456174c2e885dd07ba16042bc858f006201042648116808301e408b400d801a01043ae84910ffd01062448254801b01ac14a824d01c6150c02e81a90022174c2ce829104b6010414f838d00ca01cc0378099001a18f2032c0110ba6167414f838d06de096c14a8487000e019408781c9006a04ac15580a8806b127c01a40658022174c2ce829f015a12f402dc21b00930c4c0214041890e00b417380a700ca012402d804080cb0b9c12d810f039204ac054832b026d017600885d30ade008e51381dc802b16042bc858f00f1002e00a802300be002c0c587c10ee61ea43e6805d07b5008e02f800b090e11340dc8101031605943b980850f9900560118294801700442e985ab0ade033c0048295090e01ac0ee8a9d007228a404a809703220d8c03f80e302be03b40a983d500460c3409c83c100c9001e00382f3000e0304003802300bd001e14a800709ba136c00580150ec21e8c3e587b7010b148c02ec1f70881005600384dd052a002c00a80230f510056003805d09ba121c14a84c3001600544df85dd0b1e17442bc85d30b0211b4291808503ba01e62208051041207fa00ac74d091a1f32003c4d1052e001c26884db09b20abc02789c5017601e413a86a4800f134426e827300ba005403c84d1052e0d7c0038091074d02fe4ec85790452059c07d8247086e0ea203cc4d109b60a2a02ec4d109b20174157801500121fdc26e87a109b61fcc3c488010826059c2b6852e80bb01e426e800b0f0e1e7c29484c309d6148c2e985dd0b02163c3da80510eb5005626e84d909b6130c0618487031600541bc852909d6174c2e885db0ade16ac2bc89d90b7201743cf87fd0fe22784295803101ae02fc3fa83d70b261aec1df816706ea1454068843703fd035e061801509ba062c3ff818b09161f6a02ec0c3002a13740c58786802b1374061818b01ae017408880c309ba062c02e80d70916130c27585d10af2174c2b784dd09b61e743ee87c5010a0dc429587b308820054229405d80be030c26e818b0f9a030c26184eb0ba215e42e9856f049a03a426e818b09b2136c40888250f5214ac3e0844100ba005600a81fe81af1374061818b09b6130c06b80d906e613ac2e985db0b3a16ac2dc838d053e208c0ad881081b3121c05f881c81af008c061c4d1052503062688332817f12d425b83c909f2297a006c82d001a15c444f408d935626cc1dd89188113076c04484ea8117140c1a885008113174c28d806a810f1234411408581d20b2202ec4cb00b901de26e8279021a140a036c80f09122052012c39f004901ae18a873b091a017a002c005011901a61f4812880cf13445438a4307ce1564111824b008a1022021c04300cb1d9c248881c808712242468764806f039c11c400d905a01dc0fa893e800b001401b85d3002200dc2e98005137a010c006404d861e0cec23c4043800a002c3414037835e12443138581036a18b2008c01b09d9003633a848f0d0500160d9800d010a022c043806500d201ac26880110b76001401b82a30a6a22540f0806d02da244c033816b046604d4483804304fa0384537831b121e0ee41be83fb07be0de4084867f0db6161c0038184808705b4034806b00860134487890b07f61a9c31f82210de5019e13c806680db11d4162406780ca02a411f806900d605b448680c1017e030c125824905a100de0088005006e01a40358910806f16ec268806900ce0684162847708ea27740bb823b01d60a6c1e3807f07ee220c44683ab0a3206f444340058022134401b82c508ea14d44ee8005047500de00881490b76022c044806700d600dc1e5832502e200140a1843b01be0ce41cf852110fe035c236847110fa051444e888f023a15042d88497091a1224322403780ce01ac151889502de09ec12e8896802300440a4820c80231344036806700d6226410782c500220a8c4ee8005036e086a008c06700da01ac44c820f14e20974452400d83320654231818103a21034006814702e2004409783010bad004606c814305fa0462006c40d08c6077c0a88037046229ac0068011025e08340ba811905fa03fa106c06900da245a097c12f0a1a084a0efc6f900d2019c0358885041e06840828883111a10e4219888705fe222a0e8c065080e07aa0c0c6f900d2019c0358411081215ac0c8814f028a22141078001034222344418439110e060417e83b483330654550819106be15ac18c806900ce01ac0a78145065a22141a4800101d627720cac195033106be1218644832b065401d81af091a124438141af80d201b4318862d036a16142d783c3001218ea0cac23700d201ac0ca81df05fa) (ReplayFast.packedGroup 6 0xac02d402f8196031c04b8021057e00fc02b82da8023012c034836b057e01340178557012a00ec13d80c507c2003c023804301ee054c0088217009200c2026c069057e0084028805306d6032402640538042003c032836300a6018c014820a80a30bdc026c20b009a0142034c34506860152014c04d005e071a000c0290001019e3ef800080cb13dc00040038006000202fc19f000101760b4800080b3070c000405785ae000202ac5350001014e4e5800080a313c4000404f89de0002026c4d30001012e2688000808f13cc00040458bae0002021c261000101063628000802b00040e18015125d00ee55680008073271c000403580020454378403388d20002018c5a906c9009e0f480270b9a01f2017c4650001001e016800702460e5a006c00d0001008e0388022801301240168008804f022c03e40258002298426a8027004a1f7c06a8a4905ae0902013c7710001008e03a8006803f00b41cc401b85da013a00ac2cb009d00461dc8a04800f0f4c021400587e2010a001c00d0325000614984870002007c26e800280030a5400f8003002212ec20e800500020d8c01c4001800200ec14a84bb083a00041bd8381003e000c2b5811300290016000801106f6015c000801f0006006c011801106f60014272846b05e21f3c4d284bf052a0adc25d841d07020cd41be8043005e071403b883d022602c413b803507ee13fc4d9808d020a0a14003880a8023000400f8003033a0a54013812c800f007c00180110bba163c00d8007057607dc0fd89630bd2096c148402f800a008c14f82950002007c00180110bb616e42ec859b0036013c3b987690ede0d6424a80310ec2020c1484023800229240118295049e000400f8003072e157405b81c5097e12ec25b8487052a27f4198824f003e000c02784e5009a014c13480f9147e080a011c02f0046007c2ab8001003e000c272839706fa0dfc14a80330a2e0cbc029833f097612dc1fb8503035603340a580f2806700040a8839c805f009c00f82950006026c243402d86fa010a013c0050c8e123438240238352000400f80030022174c2b7806b082e08f200fc025000100261e68042800b124415d8483000a00040e084e500460a5401680090e8a007c3a4400980020704004804304561224030830b004d00b6272802300020a540e08739003e1cf2002c1dd000a010c2438041000100161138001031600442e9856f003612240038487052a0c5432781d9084e00b4002822b01c6013c017877703ca131401384af06de1d8c1cd808303121c8c1aa817f04bd00be016864f000204cc1bd8052804b001414a401f8382001413a804f08d602ec352400d801a1f7c02580470bae11344e3802f003e1b14027846504ba075402c803f004a01440628054804b1ddc3a18763004a1c8a017c7df005e007e362855907ce175c4e384d100ce1024022801f04a100be02585d700ba175c02c829506c605f41af804f0fbe012c2eb844d138e134405e8aad05ae036c0e780550b8600bc3148649004a18da017c04b06be013c0aa820506c600cc3ef80470012134410f850d02a206fc404850d01ea117412981f30a2e11b4017403389a201cc0194055809602f402384d100a201540378033806607aa02ec03f00b31b1423281c280ab015412981f11285015602a82e904a607c44a2405590a607c442b4051817a014442981f9106901463bc82e905de2512025c5d703ae271a023c9c703a6175a01fc2e5060a013a019c3eb00d100a626881c303de0162006c9c704ba098414a800d138e00a416b824109a2015405a800902d207a41f48191025206ec02785d703ae074c0ea8435029e0a3c0a680a908da08041488267050609c408f80af005d00364e3802908220a54193800909a20d8c1ae840d07d604a44e182d70482121c2eb89c703aa074c546840d03760fac014804f03ae0b5c1fc847d09fa0b4c0728215001a18dc1658648801b04840fe821502b224ba002c6c505620e7414980e3000a282c0c58088800b121c37382b1000a00341af83530022176c2dc85d30ade105c0c1817300631c3c15d400d85620b9c19e803914160ac400680050022174c2b785d100620424117803f0a7a169c2858413048900c600282b114160ca400689d300860c3400d813100da131401881dd020e15da018c73909221e2a006c2b105ce119c27081cb0652081c20d8311000a01ec02581a70352001a002c09f0525000e0c582bb022e1394243846d009e1324001800d04de13ac220822d0952174c2e885dd03c6011c0ab85810af2163c0f681ff04fe034c102819b03ce02e418385630aca116450b854b021604ec08d8103000a0b1c0bd400d8e8e000e26480330002000c4f384eb0bba163c2e985810ade046c243804f001a09bc0288031030e017a006c087071600340218041951e095c14a400d891a01ac40882c90a4606b405980d10b59000e14884e504c60004243800d000629842e585c5024e25dc14e87d48007136c1bd8a61072e035404e83b101de0a340bc841d0982204c00181a3060d003626484e5006613ac2ee858f04c600343d2880b0b322042006c197001900ce00081c1007600cc3c580dd031e1df2019c4c900020704243803b09d617442bc8009008608a401987210ec20dd44ef80bf04da0bd43b7403380020704243803b0a46)) (q (ReplayFast.packedGroup 4 0x3408480dd000e000c004801b044a05fc0104001804a000402c40098076003401a836a800f00ec006804b004a024c013802d072e012c01d808f034a001c01e800f0249001e025803b004a00340498027003d001602b8004800300ac0004005808a0094020801900ba0014033800d05220aec1568061091212440bf80150ec5001600880190076028c02f80a5094e001402e8041000e019c012800d0096008c14882bb03ba0ab42468013102100160028008804700343b4823500721dca00cc00d0076010400880250096009c0168023025a00645418031090d00e612c89328063012416a4007807600342ab80068023009401d804b0082019c06d801100b2003401880fd003e009c02e80aa806300ec006804b004a0e5c01f802d05d6009a017c04f0071006e00d89328057128c1a68054805317a4255870e802f005c29f402189121e0200ec03903ae011200cc045001e00460eb8038801f00ec04b802100ae0b6c0078011057a00fc0068364802300a400883630821004600880250126025402b801d0032003c025802a800f00940258027003e051c0034011812e008402b82db003a0afc01f800d00220d9200dc84f003624ba014c0cb018e025c04980950042007400c800f005e009416c8029007e0af4025800d007600ae01382c3005a) (ReplayFast.packedGroup 2 0x8a00ec00280010f5212443a1400180060014019802f00d600043e684910e9d000611480070922005c000875c800f00043ff800d0566208a002c48905760034000806b0016000c01b85890b6a123401487688007019c1484001808200740338001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15754 : (runProg 6 (evenMask 217) (s15754,get4 s15754 0) p15754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h94 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s15754 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5777 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R (R Z2478 u46 46) u64 64),(R Z3983 u86 86)⟩,⟨⟨(R u78 Z291 78),(R (R Z6913 u44 44) u108 108),(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 (R u54 Z2774 54) 62),(R Z4346 u114 114)⟩,⟨⟨Z514,(R (R Z7287 u44 44) u108 108),Z514,Z514⟩,Z1863,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z4682 u114 114) u120 120)⟩,⟨⟨Z778,(R (R (R Z7755 u28 28) u44 44) u108 108),Z778,Z778⟩,(R u121 Z2119 121),Z3591,(R (R (R Z5349 u90 90) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5839 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1197,(R u121 Z2550 121),(R Z4039 u120 120)⟩,⟨⟨(R u71 Z329 71),Z6987,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1714,(R u127 Z2866 127),(R Z4434 u96 96)⟩,⟨⟨Z551,(R (R Z7440 u44 44) u108 108),Z551,Z551⟩,(R u54 Z1936 54),Z3373,(R (R Z4778 u86 86) u114 114)⟩,⟨⟨(R u65 Z849 65),Z7825,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2204,Z3715,Z5471⟩⟩,⟨⟨⟨Z87,(R Z6754 u28 28),Z87,Z87⟩,Z1358,Z2660,(R (R Z4229 u86 86) u114 114)⟩,⟨⟨(R u71 Z362 71),(R (R Z7124 u44 44) u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1763 u114 114),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4534⟩,⟨⟨(R u78 Z632 78),(R (R Z7518 u44 44) u108 108),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u71 Z2010 71),Z3428,(R (R Z5216 u86 86) u114 114)⟩,⟨(R Z942 u20 20),(R (R Z2319 u46 46) u61 61),Z3823,(R (R (R Z5574 u93 93) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z6852 u44 44) u108 108),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1440 84),Z2683,(R Z4282 u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z7234 u44 44) u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1817,(R u121 Z3059 121),(R Z4610 u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z7639 u44 44) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2069,Z3519,(R (R Z5279 u86 86) u114 114)⟩,⟨(R u84 Z1022 84),(R Z2426 u63 63),Z3868,(R Z5738 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5793 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1141 7),(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z3994 u93 93)⟩,⟨⟨(R u7 Z309 7),Z6926,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u1 Z1669 1),(R u62 (R u54 Z2783 54) 62),Z4362⟩,⟨⟨Z525,Z7320,Z525,Z525⟩,(R Z1868 u108 108),Z3319,(R Z4687 u114 114)⟩,⟨⟨(R u78 Z785 78),(R (R Z7772 u44 44) u108 108),(R u78 Z785 78),(R u78 Z785 78)⟩,(R u121 Z2128 121),Z3615,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5857 u114 114) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1239 57),(R u54 Z2572 54),(R Z4196 u86 86)⟩,⟨⟨(R u71 Z333 71),(R (R Z7012 u44 44) u108 108),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1735,Z2885,(R (R Z4446 u96 96) u114 114)⟩,⟨⟨Z575,(R Z7450 u28 28),Z575,Z575⟩,(R (R Z1971 u110 110) u118 118),Z3382,(R (R Z4820 u93 93) u114 114)⟩,⟨⟨Z864,(R (R Z7837 u44 44) u108 108),Z864,Z864⟩,(R Z2213 u44 44),Z3722,(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6775 u44 44) u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1372,Z2664,(R Z4236 u86 86)⟩,⟨⟨(R u71 Z367 71),(R (R Z7154 u44 44) u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1771,(R u57 Z3022 57),Z4554⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z7561 u44 44) u108 108),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,(R u71 Z2018 71),Z3445,(R (R Z5230 u86 86) u93 93)⟩,⟨(R u84 Z948 84),Z2334,Z3835,(R (R Z5614 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1470 u30 30) u61 61),(R u84 Z2712 84),(R (R Z4303 u90 90) u120 120)⟩,⟨⟨Z460,(R Z7252 u28 28),Z460,Z460⟩,Z1822,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4642⟩,⟨⟨(R u71 Z739 71),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z2080 u120 120),Z3545,(R (R Z5292 u86 86) u114 114)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u127 Z2435 127),(R Z3907 u86 86),(R Z5744 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5804 u114 114) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1158 71),(R (R (R Z2506 u108 108) u110 110) u128 128),Z4010⟩,⟨⟨(R u71 Z319 71),(R (R Z6942 u44 44) u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1694 65),(R u62 (R u54 Z2790 54) 62),(R Z4383 u93 93)⟩,⟨⟨Z540,(R (R Z7339 u44 44) u108 108),Z540,Z540⟩,Z1903,Z3337,(R Z4700 u120 120)⟩,⟨⟨(R u78 Z799 78),Z7798,(R u78 Z799 78),(R u78 Z799 78)⟩,(R (R Z2160 u44 44) u58 58),Z3620,(R (R Z5403 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6716,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1277 121),Z2616,(R Z4215 u86 86)⟩,⟨⟨(R u7 Z338 7),(R (R Z7031 u44 44) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1749,(R u57 Z2947 57),Z4482⟩,⟨⟨(R Z595 u108 108),Z7472,(R Z595 u108 108),(R Z595 u108 108)⟩,(R (R Z1976 u110 110) u118 118),Z3388,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R Z885 u20 20),(R (R Z7845 u44 44) u108 108),(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z2238 u108 108),Z3756,(R Z5506 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6794,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1389,Z2668,(R Z4246 u86 86)⟩,⟨⟨(R u1 Z392 1),(R (R Z7168 u44 44) u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1788,(R u127 (R u121 Z3045 121) 127),Z4570⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,(R u71 Z2023 71),Z3472,(R (R Z5252 u86 86) u114 114)⟩,⟨(R u84 Z1006 84),(R (R Z2345 u110 110) u125 125),Z3858,(R (R Z5695 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6870 u44 44) u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1555,Z2757,Z4322⟩,⟨⟨(R u78 Z477 78),(R (R Z7261 u44 44) u108 108),(R u78 Z477 78),(R u78 Z477 78)⟩,Z1830,(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z4662 u120 120)⟩,⟨⟨(R u71 Z746 71),(R (R Z7727 u44 44) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u57 Z2086 57),Z3566,(R (R Z5299 u86 86) u114 114)⟩,⟨Z1077,(R u127 Z2443 127),Z3935,(R Z5755 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5814 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1169 71),(R u57 Z2522 57),(R Z4026 u114 114)⟩,⟨⟨(R u71 Z325 71),Z6976,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u65 Z1701 65),(R u127 Z2862 127),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨Z545,(R (R Z7393 u44 44) u108 108),Z545,Z545⟩,Z1921,Z3352,(R Z4722 u120 120)⟩,⟨⟨(R u1 Z821 1),Z7810,(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3653,(R (R Z5415 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6744 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2632,(R Z4222 u86 86)⟩,⟨⟨(R u7 Z342 7),(R (R Z7078 u44 44) u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1759 u114 114),(R u121 Z2957 121),(R Z4502 u120 120)⟩,⟨⟨Z599,(R (R Z7497 u44 44) u108 108),Z599,Z599⟩,(R u7 Z1990 7),Z3422,(R (R Z5199 u86 86) u90 90)⟩,⟨Z932,Z2295,Z3762,(R (R Z5556 u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6835 u44 44) u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1393,Z2674,(R Z4266 u90 90)⟩,⟨⟨(R u65 Z424 65),(R Z7192 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1813,(R u127 (R u121 Z3055 121) 127),Z4594⟩,⟨⟨(R u7 Z713 7),(R (R Z7623 u44 44) u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2047,Z3491,(R (R Z5265 u86 86) u120 120)⟩,⟨(R u84 Z1017 84),Z2403,Z3862,(R Z5705 u120 120)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z6879 u44 44) u108 108),(R Z268 u14 14),(R Z268 u14 14)⟩,(R u127 Z1598 127),(R (R Z2766 u118 118) u125 125),Z4334⟩,⟨⟨Z499,Z7275,Z499,Z499⟩,(R Z1839 u44 44),(R u127 Z3254 127),(R Z4675 u114 114)⟩,⟨⟨Z758,(R Z7740 u28 28),Z758,Z758⟩,(R u57 Z2099 57),Z3572,(R (R Z5307 u86 86) u120 120)⟩,⟨Z1088,Z2454,Z3959,(R Z5768 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5780 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1132 7),(R (R Z2479 u44 44) u64 64),(R Z3984 u86 86)⟩,⟨⟨(R Z296 u86 86),Z6919,(R Z296 u86 86),(R Z296 u86 86)⟩,(R (R Z1631 u28 28) u64 64),(R u62 (R u54 Z2777 54) 62),(R Z4347 u114 114)⟩,⟨⟨Z515,(R (R Z7288 u44 44) u108 108),Z515,Z515⟩,(R Z1865 u108 108),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R Z779 u14 14),(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z779 u14 14),(R Z779 u14 14)⟩,(R u121 Z2121 121),Z3593,(R (R Z5367 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5840 u114 114) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1203 u20 20),(R u121 Z2551 121),Z4042⟩,⟨⟨(R u71 Z330 71),(R (R Z6988 u44 44) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1723,(R u127 Z2868 127),(R Z4438 u96 96)⟩,⟨⟨Z557,(R Z7446 u28 28),Z557,Z557⟩,Z1951,Z3375,(R (R Z4781 u86 86) u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z7827 u44 44) u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2207,Z3716,(R Z5475 u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z6760 u44 44) u108 108),Z88,Z88⟩,(R Z1363 u28 28),Z2661,(R (R Z4230 u86 86) u114 114)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1764 u114 114),Z3018,(R Z4542 u120 120)⟩,⟨⟨(R Z651 u93 93),(R (R Z7542 u44 44) u108 108),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u71 Z2012 71),Z3430,(R (R Z5219 u86 86) u120 120)⟩,⟨Z943,(R (R Z2320 u46 46) u61 61),Z3824,(R (R Z5578 u93 93) u120 120)⟩⟩,⟨⟨⟨Z189,Z6856,Z189,Z189⟩,(R (R Z1443 u90 90) u96 96),Z2700,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨Z440,(R (R Z7244 u44 44) u108 108),Z440,Z440⟩,Z1818,(R u121 Z3060 121),(R Z4612 u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z7650 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2071,Z3521,(R (R Z5282 u86 86) u120 120)⟩,⟨Z1023,Z2428,Z3875,(R Z5739 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5796 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u7 Z1143 7),(R (R Z2502 u108 108) u110 110),(R Z3998 u96 96)⟩,⟨⟨(R u7 Z310 7),Z6930,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u1 Z1672 1),(R u62 (R u54 Z2786 54) 62),(R (R Z4370 u93 93) u96 96)⟩,⟨⟨Z529,Z7332,Z529,Z529⟩,(R Z1869 u108 108),Z3321,(R Z4688 u114 114)⟩,⟨⟨(R u78 Z788 78),(R (R Z7778 u44 44) u108 108),(R u78 Z788 78),(R u78 Z788 78)⟩,Z2136,Z3616,(R (R Z5384 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5860 u114 114) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),(R u54 Z2573 54),(R (R Z4198 u86 86) u93 93)⟩,⟨⟨(R u7 Z335 7),(R (R Z7018 u44 44) u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1739,(R u54 Z2894 54),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨Z584,(R (R Z7457 u44 44) u108 108),Z584,Z584⟩,(R Z1973 u118 118),Z3384,(R (R Z4823 u93 93) u120 120)⟩,⟨⟨Z873,(R (R Z7838 u44 44) u108 108),Z873,Z873⟩,Z2226,Z3735,(R Z5497 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1373,Z2665,(R (R Z4241 u86 86) u120 120)⟩,⟨⟨(R u71 Z369 71),Z7156,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1773,(R u57 Z3032 57),Z4562⟩,⟨⟨(R u78 Z689 78),Z7585,(R u78 Z689 78),(R u78 Z689 78)⟩,(R u71 Z2019 71),Z3446,(R (R (R Z5232 u86 86) u93 93) u120 120)⟩,⟨(R u84 Z952 84),Z2336,Z3840,(R (R Z5619 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6864,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1472 u30 30) u61 61),(R (R Z2713 u114 114) u120 120),(R Z4306 u90 90)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1824,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4650 u114 114)⟩,⟨⟨(R u71 Z740 71),(R (R Z7708 u44 44) u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z2081 u120 120),Z3548,(R Z5293 u86 86)⟩,⟨(R Z1072 u86 86),(R u127 Z2437 127),(R Z3911 u90 90),Z5745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5805 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1163 71),(R u57 Z2509 57),Z4014⟩,⟨⟨(R u71 Z320 71),(R Z6949 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1695 65),(R u62 (R u54 Z2792 54) 62),(R Z4386 u93 93)⟩,⟨⟨Z541,Z7340,Z541,Z541⟩,Z1905,Z3339,Z4702⟩,⟨⟨(R Z809 u96 96),(R (R Z7799 u44 44) u108 108),(R Z809 u96 96),(R Z809 u96 96)⟩,(R (R Z2161 u46 46) u58 58),Z3632,(R (R (R Z5405 u90 90) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6726,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1282 u90 90) u93 93),Z2620,(R Z4218 u86 86)⟩,⟨⟨(R u7 Z339 7),(R Z7043 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1751,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4486⟩,⟨⟨(R Z596 u108 108),(R (R Z7479 u44 44) u108 108),(R Z596 u108 108),(R Z596 u108 108)⟩,(R u7 Z1984 7),Z3412,(R Z4892 u114 114)⟩,⟨⟨(R Z887 u20 20),(R (R Z7849 u44 44) u108 108),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2239 u108 108),Z3757,(R (R Z5536 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6802 u44 44) u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1390,Z2669,(R Z4254 u90 90)⟩,⟨⟨(R u1 Z398 1),Z7176,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1797,(R u121 Z3046 121),(R Z4578 u120 120)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z7594 u28 28),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,Z2030,Z3475,(R (R Z5255 u86 86) u120 120)⟩,⟨(R u84 Z1011 84),(R (R Z2346 u110 110) u125 125),Z3859,(R Z5696 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6874 u44 44) u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1558,Z2758,Z4326⟩,⟨⟨(R u78 Z479 78),(R (R Z7268 u44 44) u108 108),(R u78 Z479 78),(R u78 Z479 78)⟩,Z1831,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4663 u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R Z7728 u44 44) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u57 Z2089 57),Z3568,(R (R (R Z5300 u86 86) u114 114) u120 120)⟩,⟨Z1079,(R u127 Z2444 127),Z3939,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5823 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1171 71),(R u121 Z2544 121),(R Z4028 u114 114)⟩,⟨⟨(R u71 Z326 71),(R (R Z6978 u44 44) u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u65 Z1703 65),Z2863,(R Z4414 u93 93)⟩,⟨⟨Z546,(R (R Z7407 u44 44) u108 108),Z546,Z546⟩,Z1923,Z3353,(R Z4723 u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z7812 u44 44) u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2187 u110 110) u122 122),Z3656,(R (R Z5425 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6750,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1312 u28 28) u58 58),Z2635,(R Z4223 u86 86)⟩,⟨⟨(R u7 Z343 7),(R (R Z7091 u44 44) u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1760,(R u121 Z2961 121),Z4506⟩,⟨⟨(R Z620 u14 14),(R Z7502 u28 28),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u7 Z1995 7),Z3424,(R (R (R Z5202 u86 86) u90 90) u114 114)⟩,⟨Z935,Z2310,Z3763,(R (R Z5566 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z6841 u28 28),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1428 84),Z2677,(R Z4270 u90 90)⟩,⟨⟨(R u65 Z427 65),(R (R Z7198 u44 44) u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1814,(R u127 (R u121 Z3056 121) 127),Z4595⟩,⟨⟨(R u7 Z714 7),(R (R Z7627 u44 44) u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2048,Z3498,(R (R Z5271 u86 86) u114 114)⟩,⟨(R u84 Z1018 84),Z2406,Z3863,(R Z5711 u114 114)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z6880 u44 44) u108 108),(R Z269 u14 14),(R Z269 u14 14)⟩,(R (R Z1600 u93 93) u96 96),(R (R Z2767 u118 118) u125 125),Z4338⟩,⟨⟨Z503,(R (R Z7279 u44 44) u108 108),Z503,Z503⟩,(R Z1844 u44 44),(R u127 Z3256 127),(R Z4676 u114 114)⟩,⟨⟨Z765,(R (R (R Z7744 u28 28) u44 44) u108 108),Z765,Z765⟩,(R u121 Z2112 121),Z3574,(R (R Z5310 u86 86) u120 120)⟩,⟨(R u54 Z1089 54),Z2463,(R Z3963 u120 120),(R Z5771 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5781,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z3986 u90 90)⟩,⟨⟨(R u7 Z302 7),Z6920,(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u54 Z2780 54) 62),Z4350⟩,⟨⟨Z519,(R (R Z7289 u44 44) u108 108),Z519,Z519⟩,(R Z1866 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z4684 u114 114) u120 120)⟩,⟨⟨(R Z780 u14 14),(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z780 u14 14),(R Z780 u14 14)⟩,(R u121 Z2123 121),Z3595,(R (R Z5370 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5854 u114 114) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1205 u20 20),(R u54 Z2566 54),(R (R Z4190 u86 86) u90 90)⟩,⟨⟨(R u71 Z331 71),(R Z6995 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1726,(R u127 Z2869 127),(R Z4442 u96 96)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z7448 u28 28),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1954,Z3376,(R (R Z4793 u90 90) u114 114)⟩,⟨⟨(R u65 Z856 65),(R (R Z7828 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2210 u44 44),Z3718,(R Z5478 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1364 u28 28),Z2662,(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R u71 Z364 71),(R (R Z7141 u44 44) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1767,(R u57 Z3020 57),(R Z4544 u120 120)⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z7548 u44 44) u108 108),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,(R u71 Z2013 71),Z3437,(R (R Z5226 u86 86) u93 93)⟩,⟨(R u84 Z945 84),(R Z2321 u61 61),Z3830,(R (R Z5602 u96 96) u114 114)⟩⟩,⟨⟨⟨Z194,Z6858,Z194,Z194⟩,Z1461,(R u84 Z2701 84),(R Z4294 u90 90)⟩,⟨⟨Z450,(R Z7248 u28 28),Z450,Z450⟩,Z1819,Z3071,Z4614⟩,⟨⟨(R u71 Z733 71),(R (R Z7663 u44 44) u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z2077 u120 120),Z3522,(R (R Z5286 u86 86) u114 114)⟩,⟨Z1044,(R u127 Z2430 127),Z3881,(R (R Z5740 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5797,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1146 7),(R (R (R Z2503 u108 108) u110 110) u128 128),Z4002⟩,⟨⟨(R u7 Z317 7),Z6931,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1689 65),(R u62 (R u54 Z2787 54) 62),(R Z4375 u93 93)⟩,⟨⟨Z535,(R Z7333 u28 28),Z535,Z535⟩,Z1871,Z3326,(R Z4698 u120 120)⟩,⟨⟨(R u78 Z795 78),(R (R Z7787 u44 44) u108 108),(R u78 Z795 78),(R u78 Z795 78)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3618,(R (R Z5397 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5863 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1248 57),(R u54 Z2579 54),(R (R Z4199 u86 86) u93 93)⟩,⟨⟨(R u7 Z336 7),(R (R Z7023 u44 44) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1740,(R u57 Z2940 57),(R Z4462 u96 96)⟩,⟨⟨Z593,(R (R Z7464 u44 44) u108 108),Z593,Z593⟩,(R (R Z1974 u110 110) u118 118),Z3385,(R Z4853 u114 114)⟩,⟨⟨Z881,(R (R Z7843 u44 44) u108 108),Z881,Z881⟩,(R Z2236 u108 108),Z3737,(R Z5500 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6783 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1379,Z2666,(R (R Z4243 u86 86) u120 120)⟩,⟨⟨(R u71 Z370 71),(R (R Z7163 u44 44) u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1779,(R u57 Z3033 57),(R Z4566 u114 114)⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z7587,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,(R u71 Z2021 71),Z3447,(R (R (R Z5241 u86 86) u96 96) u114 114)⟩,⟨Z954,(R (R Z2342 u110 110) u125 125),Z3841,(R (R (R Z5640 u96 96) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6865 u44 44) u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1553,Z2719,(R Z4314 u93 93)⟩,⟨⟨(R Z462 u14 14),(R Z7254 u28 28),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1825,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4654⟩,⟨⟨(R u71 Z742 71),(R (R Z7714 u44 44) u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2082 u120 120),Z3563,(R (R Z5295 u86 86) u120 120)⟩,⟨(R (R Z1073 u86 86) u93 93),(R u127 Z2439 127),(R Z3919 u93 93),(R Z5747 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5808 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1165 71),(R u57 Z2518 57),Z4018⟩,⟨⟨(R u71 Z321 71),(R (R Z6955 u44 44) u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1698 65),Z2832,(R Z4387 u93 93)⟩,⟨⟨Z543,(R (R Z7379 u44 44) u108 108),Z543,Z543⟩,Z1919,Z3341,(R Z4710 u120 120)⟩,⟨⟨(R u1 Z814 1),Z7801,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3644,(R (R Z5406 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6727 u44 44) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1296,Z2625,(R Z4219 u86 86)⟩,⟨⟨(R u7 Z340 7),(R (R Z7049 u44 44) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1753,(R u121 Z2955 121),(R Z4490 u114 114)⟩,⟨⟨(R Z597 u108 108),(R (R Z7483 u44 44) u108 108),(R Z597 u108 108),(R Z597 u108 108)⟩,(R u7 Z1986 7),Z3413,(R Z4895 u120 120)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z2240 u108 108),Z3759,(R (R Z5545 u93 93) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6814 u44 44) u108 108),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1391,Z2671,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u65 Z415 65),Z7181,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1799,(R u121 Z3047 121),Z4582⟩,⟨⟨(R u7 Z707 7),(R (R Z7608 u44 44) u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2035,Z3488,(R Z5258 u86 86)⟩,⟨(R u84 Z1014 84),Z2401,Z3860,(R Z5699 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1559,Z2761,Z4327⟩,⟨⟨(R u78 Z484 78),Z7270,(R u78 Z484 78),(R u78 Z484 78)⟩,Z1834,(R (R Z3121 u108 108) u122 122),Z4666⟩,⟨⟨(R u71 Z749 71),(R Z7734 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 Z2095 57),Z3569,(R (R Z5301 u86 86) u114 114)⟩,⟨Z1082,(R u127 Z2446 127),Z3943,(R Z5762 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5825 u114 114) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1175 71),(R u121 Z2547 121),Z4030⟩,⟨⟨(R u71 Z327 71),Z6981,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1704 65),Z2864,(R Z4422 u96 96)⟩,⟨⟨Z547,(R Z7413 u28 28),Z547,Z547⟩,Z1924,Z3357,(R Z4724 u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R Z7813 u44 44) u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3708,(R Z5458 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6751,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2645,(R Z4224 u86 86)⟩,⟨⟨(R u7 Z344 7),(R (R Z7103 u44 44) u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1761 u114 114),(R u121 Z2962 121),Z4518⟩,⟨⟨(R Z621 u14 14),(R (R Z7508 u44 44) u108 108),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u7 Z1996 7),Z3425,(R (R Z5203 u86 86) u90 90)⟩,⟨(R Z938 u20 20),(R (R Z2316 u46 46) u61 61),Z3764,(R (R Z5569 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1429 84),Z2678,(R Z4274 u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R Z7211 u44 44) u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1815,(R u127 (R u121 Z3057 121) 127),(R Z4598 u114 114)⟩,⟨⟨(R u7 Z716 7),(R (R Z7628 u44 44) u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2058,Z3501,(R (R Z5274 u86 86) u120 120)⟩,⟨(R u84 Z1019 84),Z2412,Z3864,(R Z5719 u114 114)⟩⟩,⟨⟨⟨Z270,(R (R Z6897 u44 44) u108 108),Z270,Z270⟩,Z1614,(R (R Z2769 u118 118) u125 125),Z4342⟩,⟨⟨Z509,(R (R Z7283 u44 44) u108 108),Z509,Z509⟩,Z1845,(R u127 Z3257 127),(R Z4678 u114 114)⟩,⟨⟨Z768,(R (R (R Z7750 u28 28) u44 44) u108 108),Z768,Z768⟩,(R u121 Z2115 121),Z3579,(R (R (R Z5334 u90 90) u93 93) u114 114)⟩,⟨(R u54 Z1092 54),(R (R (R Z2475 u44 44) u46 46) u64 64),Z3967,(R Z5774 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5786 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1137 7),Z2489,Z3990⟩,⟨⟨(R u7 Z308 7),Z6925,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u1 Z1663 1),(R u62 (R u54 Z2781 54) 62),(R Z4358 u120 120)⟩,⟨⟨Z523,Z7295,Z523,Z523⟩,Z1867,Z3317,(R Z4686 u114 114)⟩,⟨⟨(R Z782 u14 14),(R (R (R Z7764 u28 28) u44 44) u108 108),(R Z782 u14 14),(R Z782 u14 14)⟩,(R u121 Z2125 121),Z3613,(R (R Z5376 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5855 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1232 u86 86) u96 96) u120 120),(R u54 Z2567 54),(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1729,(R Z2874 u120 120),(R Z4443 u96 96)⟩,⟨⟨Z573,(R (R (R Z7449 u28 28) u44 44) u108 108),Z573,Z573⟩,Z1963,Z3378,(R (R Z4796 u90 90) u120 120)⟩,⟨⟨Z859,(R (R Z7829 u44 44) u108 108),Z859,Z859⟩,(R Z2212 u44 44),Z3719,(R Z5494 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6767,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1365 u28 28),Z2663,(R (R Z4232 u86 86) u114 114)⟩,⟨⟨(R u71 Z365 71),(R (R Z7148 u44 44) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1770,(R u57 Z3021 57),Z4546⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z7557 u44 44) u108 108),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,(R u71 Z2016 71),Z3443,(R (R (R Z5229 u86 86) u93 93) u114 114)⟩,⟨(R u84 Z947 84),Z2332,Z3833,(R (R Z5611 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6859 u44 44) u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1469 u30 30) u61 61),(R u84 Z2702 84),(R (R Z4302 u90 90) u120 120)⟩,⟨⟨Z456,(R Z7250 u28 28),Z456,Z456⟩,Z1821,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4630⟩,⟨⟨(R u71 Z736 71),(R (R Z7669 u44 44) u108 108),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z2079 u120 120),Z3524,(R (R Z5289 u86 86) u120 120)⟩,⟨Z1046,(R u127 Z2433 127),Z3895,(R Z5741 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5802 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1148 7),(R (R Z2504 u110 110) u128 128),Z4006⟩,⟨⟨(R u71 Z318 71),Z6934,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1692 65),(R u62 (R u54 Z2789 54) 62),(R Z4382 u93 93)⟩,⟨⟨Z538,Z7338,Z538,Z538⟩,Z1900,Z3333,(R Z4699 u120 120)⟩,⟨⟨(R u78 Z797 78),(R (R Z7792 u44 44) u108 108),(R u78 Z797 78),(R u78 Z797 78)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3619,(R (R Z5400 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5866 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1276 121),Z2613,(R Z4214 u86 86)⟩,⟨⟨(R u7 Z337 7),(R (R Z7027 u44 44) u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1743,(R u57 Z2941 57),Z4478⟩,⟨⟨(R Z594 u108 108),(R (R Z7470 u44 44) u108 108),(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R Z1975 u110 110) u118 118),Z3386,(R Z4889 u114 114)⟩,⟨⟨Z882,(R (R Z7844 u44 44) u108 108),Z882,Z882⟩,(R Z2237 u108 108),Z3739,(R Z5503 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6789 u44 44) u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1388,Z2667,(R (R Z4244 u86 86) u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z7167 u44 44) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1782,(R u57 Z3034 57),(R Z4567 u114 114)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z7592 u28 28),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,(R u71 Z2022 71),Z3471,(R (R (R Z5244 u86 86) u96 96) u120 120)⟩,⟨(R u84 Z1005 84),(R (R Z2344 u110 110) u125 125),Z3854,(R Z5693 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6867,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1554,(R u54 Z2726 54),(R Z4318 u96 96)⟩,⟨⟨(R u78 Z473 78),(R Z7256 u28 28),(R u78 Z473 78),(R u78 Z473 78)⟩,Z1828,Z3106,Z4658⟩,⟨⟨(R u71 Z745 71),(R (R Z7723 u44 44) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2083,Z3564,(R (R Z5298 u86 86) u114 114)⟩,⟨(R (R Z1074 u86 86) u93 93),(R u127 Z2441 127),Z3931,(R Z5750 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5811 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1167 71),(R u57 Z2521 57),Z4022⟩,⟨⟨(R u71 Z322 71),(R Z6972 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1700 65),(R Z2849 u63 63),(R (R Z4410 u93 93) u120 120)⟩,⟨⟨Z544,(R (R Z7384 u44 44) u108 108),Z544,Z544⟩,Z1920,Z3351,(R Z4712 u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z7808 u44 44) u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3649,(R (R Z5409 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6738 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2629,(R Z4220 u86 86)⟩,⟨⟨(R u7 Z341 7),(R Z7072 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1756,(R u121 Z2956 121),Z4494⟩,⟨⟨(R Z598 u108 108),(R (R Z7484 u44 44) u108 108),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u7 Z1987 7),Z3415,(R Z4901 u120 120)⟩,⟨Z928,Z2241,Z3760,(R (R Z5553 u93 93) u114 114)⟩⟩,⟨⟨⟨Z163,(R (R Z6825 u44 44) u108 108),Z163,Z163⟩,Z1392,Z2672,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u65 Z418 65),(R (R Z7184 u44 44) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1805,(R u121 Z3048 121),Z4590⟩,⟨⟨(R u7 Z710 7),(R (R Z7614 u44 44) u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2038,Z3489,(R (R Z5262 u86 86) u114 114)⟩,⟨(R u84 Z1016 84),Z2402,Z3861,Z5700⟩⟩,⟨⟨⟨Z247,(R (R Z6878 u44 44) u108 108),Z247,Z247⟩,(R u127 Z1597 127),Z2764,Z4330⟩,⟨⟨(R Z490 u90 90),(R (R Z7274 u44 44) u108 108),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1837,(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z4674 u114 114)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2097 57),Z3570,(R (R Z5304 u86 86) u120 120)⟩,⟨(R u54 Z1083 54),Z2449,Z3947,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5838 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u121 Z2548 121),(R Z4038 u120 120)⟩,⟨⟨(R u71 Z328 71),(R Z6982 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1712,(R u127 Z2865 127),(R Z4430 u96 96)⟩,⟨⟨Z548,(R (R Z7419 u44 44) u108 108),Z548,Z548⟩,Z1928,Z3372,(R Z4773 u86 86)⟩,⟨⟨(R u65 Z847 65),(R (R Z7823 u44 44) u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2189,Z3713,(R Z5467 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6753,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1341,Z2651,(R Z4227 u86 86)⟩,⟨⟨(R u71 Z361 71),(R (R Z7114 u44 44) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1762 u114 114),(R u121 Z2963 121),(R Z4530 u114 114)⟩,⟨⟨(R u78 Z629 78),(R Z7512 u28 28),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u71 Z2007 71),Z3427,(R (R (R Z5205 u86 86) u90 90) u120 120)⟩,⟨(R Z940 u20 20),(R (R Z2318 u46 46) u61 61),Z3789,(R (R Z5572 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z6845 u28 28),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1430,Z2680,(R Z4278 u90 90)⟩,⟨⟨(R u65 Z430 65),(R (R Z7223 u44 44) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1816,(R u121 Z3058 121),Z4602⟩,⟨⟨(R u7 Z720 7),(R Z7633 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2067,Z3505,(R Z5275 u86 86)⟩,⟨(R u84 Z1020 84),(R Z2425 u63 63),Z3866,(R Z5722 u120 120)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z6905,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2770 u118 118) u125 125),Z4343⟩,⟨⟨Z512,Z7285,Z512,Z512⟩,Z1850,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4680 u114 114)⟩,⟨⟨Z777,(R Z7751 u28 28),Z777,Z777⟩,(R u121 Z2117 121),Z3589,(R (R (R Z5346 u90 90) u96 96) u114 114)⟩,⟨(R u54 Z1095 54),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z3982 u86 86),(R (R Z5776 u114 114) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15754 ok15754)
