import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 8781325796003048243212) (lf 57349)) (node (lf 55528894275619) (lf 8043591149838238384156) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595545760) (lf 8412697182392592056374) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720846534) (lf 1080989262411546724) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293049477) (lf 10200743943) (lf 87970996813846) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 1026906485403975708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 1026922976736215098) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007251) (lf 138001058529300) (lf 2007251) (lf 2007251))) (node (node (lf 10256632912558071889926) (lf 1080969471201902603) (lf 855780692129726512) (lf 10256632912558071889926)) (node (lf 3691405331) (lf 963864885371519020) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 117661166649416) (lf 14430134419) (lf 14430134419)) (node (lf 17248952545) (lf 1130512369127571492) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 7084360455804573614104) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 8855401024664405458996) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 123159932829786) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 1130534361507938372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3391845) (lf 792710506137124876) (lf 1597587)) (node (lf 15369347237) (lf 7379535384781250838556) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 1035927978309894198) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 1130488177992351752) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 85770362912779) (lf 909828290133966874) (lf 2214731785)) (node (lf 97318390292621) (lf 6863008545114027376684) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 900825485704495168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1130514567211335702) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 123151745384459) (lf 107764890763326) (lf 48929945346069)) (node (lf 1387137825643986964) (lf 1035922480751755308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976533143) (lf 8855464086054305038408) (lf 122609976533143) (lf 122609976533143)) (node (lf 3482023) (lf 16845684774) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 8412580072309605793816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224218816401005428890) (lf 8043618185729653817398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018337) (lf 136354743648356) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 16443375696) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 82473304375316) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 8265042150715703230492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125357547602052) (lf 864793391492759610) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438291503) (lf 1103503963624030216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 900818886352863239) (lf 93469494558756) (lf 14161191059)) (node (lf 4228259887) (lf 837764097147093036) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 136352327729216) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 1130512368456482842) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954912905) (lf 16107044875) (lf 130855037943876) (lf 88520954912905)) (node (lf 65425170161687) (lf 7379535397975390371892) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426767385) (lf 16643981388) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 1130512369932877872) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732817) (lf 136349643374616) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956091) (lf 8855301946572114755638) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 981902374967394390) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 828743704423596040) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 855785094202769428) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 10469851164) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126457260597442) (lf 126456320278586) (lf 126457260597442) (lf 126457260597442)) (node (lf 132507057660081) (lf 1130507969470382092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190675) (lf 12482723847) (lf 792726998811541546) (lf 99516071190675)) (node (lf 11216124835161333678124) (lf 963864884029259820) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 101553310987325458780586000) (lf 8855473088855513284672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105589) (lf 1130511269347491872) (lf 2105589) (lf 2105589))) (node (node (lf 12550643867) (lf 131948912394247) (lf 12550643867) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 8855337974269622157364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 125351439925324) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490073) (lf 2056376) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454617) (lf 1080947480969691160) (lf 123708011454617) (lf 123708011454617)) (node (lf 105565935583414) (lf 100064014467126) (lf 105565935583414) (lf 105565935583414)) (node (lf 1099008066820260004) (lf 8855464095949909688410) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178821) (lf 7674728314962298044424) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548869) (lf 3408215) (lf 84671790792716) (lf 548869)) (node (lf 55528894275589) (lf 9150395794262824747036) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 9150566945342316298294) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 1080989263351119972) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11544002701) (lf 83571339624459) (lf 101165136805910) (lf 11544002701)) (node (lf 12483657899) (lf 85770363551772) (lf 12483657899) (lf 12483657899)) (node (lf 114362699792580) (lf 1035930177333149754) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023635) (lf 16845537300) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238889312262) (lf 109956263641095) (lf 12752191550) (lf 10256777044238889312262)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 126457259802696) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 16845668388) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 7084369463003828371480) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 8855419039062914973748) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026390) (lf 131956025983066) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3260711) (lf 1130525565549002822) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3359079) (lf 855760900920426508) (lf 872488965)) (node (lf 99517413499013) (lf 8264979100320919928860) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 62129856929839) (lf 1130496974085505032) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436088337) (lf 837764092583575563) (lf 999883785980543002) (lf 5436088337)) (node (lf 130303739125901) (lf 8043600165833586163756) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663170) (lf 12885524544) (lf 1663170) (lf 1663170)) (node (lf 8121147447) (lf 16442900502) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 8456339467) (lf 936853182003937342) (lf 18143619751945)) (node (lf 99517816152213) (lf 9150666019036560490540) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 1035937873914544200) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 1130507971483648042) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 7896107267041817853976) (lf 1564833) (lf 1564833)) (node (lf 12685107373) (lf 837769593363054646) (lf 12685107373) (lf 12685107373)) (node (lf 6510223393) (lf 136354877866086) (lf 6510223393) (lf 6510223393)) (node (lf 3260721) (lf 2056280) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 7010483405318030360596) (lf 11074183301)) (node (lf 127005875298467) (lf 10469605404) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 900822188511789114) (lf 56630151028807) (lf 56630151028807)) (node (lf 1966319) (lf 1130484879725854732) (lf 1966319) (lf 1966319))) (node (node (lf 7748434236364146507923) (lf 1080962874132037643) (lf 12349374500) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 8043645201829859950636) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 963875880487796800) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 1103503964831989786) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 720660063086346376) (lf 117654858416139) (lf 130855172161606) (lf 720660063086346376)) (node (lf 11437512780695877238806) (lf 7379562419573154644020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087635) (lf 1080981565829988428) (lf 6376087635) (lf 6376087635)) (node (lf 3178773) (lf 16443113520) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164750401552) (lf 8412679151501408124952) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638576148527) (lf 109963377180726) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 1008923972731666518) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 7010438362724686807048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13490004101) (lf 3359103) (lf 1071957876316946452) (lf 13490004101)) (node (lf 101166882275464) (lf 8043744272225569259548) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 12483280954) (lf 1646665) (lf 1646665)) (node (lf 1085498367919390896) (lf 16442818572) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99516339626117) (lf 1026922976333217803) (lf 855777393594843178) (lf 99516339626117)) (node (lf 12953460909) (lf 1116987273641558060) (lf 12953460909) (lf 12953460909)) (node (lf 16107839688) (lf 1116998268758081600) (lf 16107839688) (lf 16107839688)) (node (lf 2007229) (lf 137999447425056) (lf 2007229) (lf 2007229))) (node (node (lf 120409073885339) (lf 136347898544135) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526455) (lf 1008905279020564532) (lf 12953526455) (lf 12953526455)) (node (lf 794715) (lf 1117019159478976588) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 1130514569895690302) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 1116976278928293912) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028256) (lf 125356540198966) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 8855473103149164445786) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 891787498916200456) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3178845) (lf 8781388846397831544844) (lf 286739)) (node (lf 11611185315) (lf 7379517370382741323804) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 1008906380545622070) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 9150666050922397696102) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385041) (lf 864776894657298443) (lf 891795195497594902) (lf 385041)) (node (lf 26941055131685) (lf 6862999537914772619308) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362699776136) (lf 9150666026733141884986) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056371) (lf 1130493676490096662) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1008916274136809479) (lf 111063023157322) (lf 14429659287)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 13422805064) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 138001058676774) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 819738703521300504) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414162721943142426) (lf 1035926878798266420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 126458870415456) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 1130517869235929162) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 114358605185036) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 105563585773596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 864793388137316410) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69826572574799) (lf 1103489669972656136) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 11543085067) (lf 96767761055776) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 819749698637578284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 1116998268757835840) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 1130491477735243802) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454868) (lf 15033171975) (lf 130854635290686) (lf 10330573015638421454868)) (node (lf 9002857885867424759956) (lf 7379517383576880857140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 1080973870188331080) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 1130517867088445482) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 1116976278525280280) (lf 1826971) (lf 1826971)) (node (lf 12953559197) (lf 864791189114060854) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 1032298) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 1130534363252768862) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3539315) (lf 828752501322055700) (lf 73735)) (node (lf 11208532105) (lf 1080949679992700956) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 1035930175722324026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 1103469879031496716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465171) (lf 100060658843659) (lf 11006574628) (lf 29139004465171)) (node (lf 1450033) (lf 864785694911365164) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 8855419045659984740416) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 1130534358689366042) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635262088) (lf 119853881704459) (lf 13959364688) (lf 828750302635262088)) (node (lf 135802505339063) (lf 8486367063997741006900) (lf 135802505339063) (lf 135802505339063)) (node (lf 6107586587) (lf 1080983764853276748) (lf 6107586587) (lf 6107586587)) (node (lf 3162391) (lf 134702926594110) (lf 3162391) (lf 3162391))) (node (node (lf 12953329821) (lf 8265123213309972791320) (lf 12953329821) (lf 12953329821)) (node (lf 11732417495893935570990) (lf 9150485880549023481910) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007331) (lf 1080981565830152278) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 7010483398720960593928) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3473791) (lf 909808494495481876) (lf 221195)) (node (lf 58827026571307) (lf 8855419025868775440412) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933703852103) (lf 963872583295090746) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 1130491477332590612) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 105558217064459) (lf 882798991359115306) (lf 810731505810817156)) (node (lf 131954281685164) (lf 125355869110316) (lf 131954281685164) (lf 131954281685164)) (node (lf 6107619411) (lf 1116998269160849472) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 16845635616) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981886983818403986) (lf 702645113209454616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622839) (lf 119858847760436) (lf 16711622839) (lf 16711622839)) (node (lf 794653) (lf 119861129461846) (lf 794653) (lf 794653)) (node (lf 3178785) (lf 16443228222) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 136351656640566) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 1080983765792981082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 999873890375893000) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7453250294686092181516) (lf 1204357)) (node (lf 125905692565667) (lf 8486322014807327686684) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1026920779055136822) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 1117024657439916144) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 1008892084880637963) (lf 7010483408616565243930) (lf 1140957193)) (node (lf 1351106279510458404) (lf 8043591158634331406380) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829040083011) (lf 7896107289032050409536) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224480056518695862450) (lf 138001058545686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870386017198226) (lf 622603) (lf 1507416) (lf 963870386017198226)) (node (lf 1482805) (lf 1026915281496997932) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 9150566955237920948296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 1130517866820010022) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 9150422813661565763608) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 7379535399074901999670) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 15033417824) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 16845979722) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3539307) (lf 8781650055176219508748) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 864776898818342940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125357748953282) (lf 8412580091001303466042) (lf 125357748953282) (lf 125357748953282)) (node (lf 61030076833839) (lf 1103496267042521096) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570256915) (lf 94565113888779) (lf 10738139168) (lf 5570256915)) (node (lf 8707709974640019669132) (lf 8043618180232095678508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 125357211287616) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 1130500273828397082) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 15435874311) (lf 936856480538820676) (lf 101715094462613)) (node (lf 1499191) (lf 8486322028001467220020) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 15301640268) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 16845717546) (lf 3260685) (lf 3260685))) (node (node (lf 999903581619568790) (lf 125354526933016) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 7084401006900703232156) (lf 8265006136212335362102) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564843680) (lf 8412697199984778100822) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359031) (lf 5682227753418909384712) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3424633) (lf 93468420816916) (lf 1122313)) (node (lf 12416589989) (lf 119857237147676) (lf 12416589989) (lf 12416589989)) (node (lf 127007083520195) (lf 117660227125306) (lf 127007083520195) (lf 127007083520195)) (node (lf 202317723467824) (lf 1130494775330652172) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29139004465157) (lf 1080963973643681803) (lf 855775194571587622) (lf 29139004465157)) (node (lf 62126769446957) (lf 8265042159511796252716) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 8855464081656258527296) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056379) (lf 1130496975696117792) (lf 2056379) (lf 2056379))) (node (node (lf 10404224881745549475850) (lf 123153758814219) (lf 15972810840) (lf 10404224881745549475850)) (node (lf 9076653869361651925158) (lf 109963242962996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 123152416637004) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 138002266783818) (lf 3293463) (lf 3293463))) (node (node (lf 15101075617) (lf 1008889887871205400) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405495) (lf 1026920777310109750) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542244) (lf 1008926170412744794) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440961) (lf 101164197281800) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 819738698689216523) (lf 1071938082557329428) (lf 42334217805837)) (node (lf 58827831861283) (lf 8855446047466539712540) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120437257) (lf 8855419042361449857082) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 1130496974890811412) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238247673875) (lf 981890277923356679) (lf 11409227818) (lf 30238247673875)) (node (lf 3557187619) (lf 136350985551916) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 109958276939848) (lf 6107586579) (lf 6107586579)) (node (lf 1720444884026638398) (lf 1130500274499485732) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214830107) (lf 8412490000317058220056) (lf 2214830107) (lf 2214830107)) (node (lf 136902151184565) (lf 12080463924) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 14362165334) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 1103496271069052996) (lf 3178789) (lf 3178789))) (node (node (lf 15235113123) (lf 7379508363183486566428) (lf 15235113123) (lf 15235113123)) (node (lf 106115557171361) (lf 8855401025763917086774) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012120989734) (lf 1026943868799320160) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342667) (lf 81373255860236) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 6272586616372495335436) (lf 90117)) (node (lf 29140078338053) (lf 8264952078723155656732) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602264933595480224) (lf 8486484158687564480566) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 1117018059967381604) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 94568470126724) (lf 10200743947) (lf 7010501420816051503126) (lf 94568470126724)) (node (lf 102815948431523) (lf 9150620974244193681436) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 1026922978078392378) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007219) (lf 1130507970007253012) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 1116998268757737479) (lf 11811881008) (lf 10256777027746147745798)) (node (lf 3959840787) (lf 9150548925446248644652) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 119860189937736) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 1130514568150859812) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830101) (lf 98966247473176) (lf 2214830101) (lf 2214830101)) (node (lf 16711622809) (lf 963869284760207412) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 125358956118106) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 1130514570432561222) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3424613) (lf 96766418878476) (lf 1597603)) (node (lf 12148056197) (lf 837755297698627612) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 1080963973644107830) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 1130491476527284232) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 810742494416699403) (lf 101165405241370) (lf 3288473609)) (node (lf 103915460059301) (lf 7084369473998944649260) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385855918090) (lf 8855337980866691924032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 1130517865746268182) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 125351037075467) (lf 108864402407486) (lf 18143619768329)) (node (lf 169328347742228) (lf 1080958476085968940) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568553951430) (lf 1026930674659786824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3514795) (lf 1130534359494672422) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413179532) (lf 864774698452910104) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9224227823600260169882) (lf 8264979114614571089974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 15301853284) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 1130534362313244752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 7010456383720266088468) (lf 10000375941)) (node (lf 12282290339) (lf 900805694495195164) (lf 12282290339) (lf 12282290339)) (node (lf 125357748953220) (lf 900822185156345914) (lf 125357748953220) (lf 125357748953220)) (node (lf 110620845065368920025317422) (lf 1130525561388253192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 12080021511) (lf 792723700276658212) (lf 12013723795)) (node (lf 7449485359) (lf 7379562415175108132908) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 12885934144) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 1130514567479771162) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 16643981323) (lf 936857580050448454) (lf 101715094446217)) (node (lf 11437260579116744491030) (lf 102266661453876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210438467608) (lf 1032268) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260687) (lf 1130514568956166192) (lf 3260687) (lf 3260687))) (node (node (lf 35736342700049) (lf 10201579544) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211759) (lf 9150449851752004452406) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 8412724221582542372950) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 7010429355525432049672) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 101165002588180) (lf 9740205143286557491204)) (node (lf 101166882275492) (lf 131951865233436) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035945575462789314) (lf 12483117114) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141303419117745) (lf 1130514566540247052) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516339626131) (lf 12482723851) (lf 96768432144426) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 981879282807177260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353737) (lf 9150620994035402981440) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105581) (lf 1130512368859136032) (lf 2105581) (lf 2105581))) (node (node (lf 14698127515) (lf 131948912394251) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719541) (lf 900818889976905780) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331868826) (lf 1117018059967332428) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162395) (lf 138004682702958) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1116976278525526040) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 9150612001129799385178) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 882780299661443080) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3424599) (lf 7010483400919983849484) (lf 286727)) (node (lf 10773132750418740527108) (lf 810733703289798684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 981884782781349942) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1117018060370149476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 94568470126724) (lf 810733698323546123) (lf 12349259798) (lf 94568470126724)) (node (lf 102266125508770) (lf 9150666010240467468316) (lf 102266125508770) (lf 102266125508770)) (node (lf 936859236700815496) (lf 1080966172667363386) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023603) (lf 1130534358286712852) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 13422362631) (lf 1071961177267748926) (lf 10256777044238822162438)) (node (lf 12148170899) (lf 8486484153190006341676) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721043) (lf 13422641224) (lf 52232775721043) (lf 52232775721043)) (node (lf 3187075) (lf 1130534359360454692) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 100065759117336) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 9150566944242804670516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357932669026382) (lf 136354072559706) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3309863) (lf 16443293766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 891789697939456012) (lf 1409359877)) (node (lf 125906229502117) (lf 837755299711893532) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530236715075) (lf 1080963974583681078) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574823) (lf 1130500272620437512) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219409) (lf 900814488306286599) (lf 10335485978) (lf 5436219409)) (node (lf 97318390243469) (lf 8412535047308448284716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1786059) (lf 981890277923455040) (lf 1786059) (lf 1786059)) (node (lf 8523800679) (lf 16845553686) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233365) (lf 14362001415) (lf 114361960628286) (lf 48930482233365)) (node (lf 103916265447589) (lf 1116987274044571692) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 1080973869248757832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 1130511270018580522) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 8265042148516679974936) (lf 1826977) (lf 1826977)) (node (lf 12685107357) (lf 9150422830154240180278) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 15436071014) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 138004682096728) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 87970862596116) (lf 13221666949)) (node (lf 126456052375714) (lf 963856087936237596) (lf 126456052375714) (lf 126456052375714)) (node (lf 56630687899719) (lf 12482871354) (lf 56630687899719) (lf 56630687899719)) (node (lf 16108085478) (lf 1130485979237498892) (lf 16108085478) (lf 16108085478))) (node (node (lf 1220629) (lf 98964502642695) (lf 7305766427282834440228) (lf 1220629)) (node (lf 4228243495) (lf 8412580083304722071596) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 963875881829974080) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 1130525562596212762) (lf 25233924184) (lf 25233924184))) (node (node (lf 828750302635278484) (lf 1080981565829988363) (lf 999910174259609674) (lf 828750302635278484)) (node (lf 11437512784544503480342) (lf 105565196386356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376087627) (lf 1026940568519524428) (lf 6376087627) (lf 6376087627)) (node (lf 3195157) (lf 16845766704) (lf 3195157) (lf 3195157))) (node (node (lf 10625756967207516209168) (lf 963853890255241240) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823216705591) (lf 8043681236124437119030) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 8855464093750886432854) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 82472499068936) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490135177) (lf 3383707) (lf 855765298966937620) (lf 13490135177)) (node (lf 101166882259080) (lf 963856089278496796) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 8043744288718243676218) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445818464107209818288) (lf 1130534357749841932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6641530511650192507012) (lf 102261695397895) (lf 104465013653546) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 117659287601196) (lf 16174686381) (lf 16174686381)) (node (lf 16107962577) (lf 105561572851776) (lf 16107962577) (lf 16107962577)) (node (lf 1941693) (lf 1103503965234642976) (lf 1941693) (lf 1941693))) (node (node (lf 14698111123) (lf 136347898544139) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 1026919677798481972) (lf 106115288719513) (lf 106115288719513)) (node (lf 745549) (lf 136347495776332) (lf 745549) (lf 745549)) (node (lf 3391773) (lf 1130517868430622782) (lf 3391773) (lf 3391773))) (node (node (lf 3422871587) (lf 7379472334386467536924) (lf 3422871587) (lf 3422871587)) (node (lf 1441187619047604256) (lf 126456051843126) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808365607) (lf 1035947769519194202) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 108860778528776) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 8191102043237306908684) (lf 548883)) (node (lf 12148056227) (lf 819740899189112860) (lf 12148056227) (lf 12148056227)) (node (lf 5570650179) (lf 1026920777712959542) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545428901930) (lf 1117019159881777254) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385035) (lf 900805692213133323) (lf 999881586957287446) (lf 385035)) (node (lf 26941055131661) (lf 7084360466799689891884) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1116994970625966138) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1130494776001740822) (lf 1859795) (lf 1859795))) (node (node (lf 118209782161559) (lf 1080973869248479239) (lf 13557497930) (lf 118209782161559)) (node (lf 12550824099) (lf 8412724198492798189612) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 8265105225299742343240) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 1130507971215212582) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 102264782405656) (lf 88521223348365) (lf 88521223348365)) (node (lf 105016045559963) (lf 98964503085108) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321431) (lf 15033253984) (lf 15101321431) (lf 15101321431)) (node (lf 3244331) (lf 138002265997386) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 999876089399148556) (lf 2483134469)) (node (lf 1368103) (lf 7896071240443822080028) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 105565599039546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574767) (lf 1103490769484300296) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570207763) (lf 1008900880973791243) (lf 101165807894560) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 7084387488397454164012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448843) (lf 117660629778496) (lf 5436448843) (lf 5436448843)) (node (lf 7986798647) (lf 1130493676758532122) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 15033171979) (lf 7674737355146901635140) (lf 10330573011789929414664)) (node (lf 9002839869819446395028) (lf 100067638165556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 14362001484) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 138000118513706) (lf 3178765) (lf 3178765))) (node (node (lf 1564823) (lf 117657945423896) (lf 1564823) (lf 1564823)) (node (lf 12685058221) (lf 105565330604086) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 136355548954736) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 16443621486) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3252619) (lf 90169885884436) (lf 188423)) (node (lf 12416589991) (lf 1116978477548535836) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821732469624815622) (lf 102261695545402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 202317723713616) (lf 1130491476795719692) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 15944596496389) (lf 12214255623) (lf 130852890460196) (lf 15944596496389)) (node (lf 35737416622125) (lf 900814488574951468) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 981890280339488832) (lf 1712209) (lf 1712209)) (node (lf 136905708437688) (lf 1103472079396962336) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 1080983764853276683) (lf 130855843250256) (lf 1269787)) (node (lf 101717107859607) (lf 864790091615698996) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107521051) (lf 1117012562409111628) (lf 6107521051) (lf 6107521051)) (node (lf 3211543) (lf 138001461477438) (lf 3211543) (lf 3211543))) (node (node (lf 15100813469) (lf 981868288764755992) (lf 15100813469) (lf 15100813469)) (node (lf 11732696719620923932718) (lf 900819989488533558) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1035953273856082082) (lf 9150666042126304673878) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 87970057289736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3506559) (lf 114359142055956) (lf 352267)) (node (lf 58826892337187) (lf 9150566931048665137180) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453641) (lf 8265123232001670463546) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 1103472078591655956) (lf 974899) (lf 974899))) (node (node (lf 810733704834072708) (lf 12885426183) (lf 909820589123387434) (lf 810733704834072708)) (node (lf 1466419) (lf 126455380754476) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 13422395464) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 1130534359092019232) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1286173) (lf 7084324427007554584600) (lf 1286173) (lf 1286173)) (node (lf 136901614297241) (lf 123157382692916) (lf 136901614297241) (lf 136901614297241)) (node (lf 630813) (lf 123159664394326) (lf 630813) (lf 630813)) (node (lf 3211553) (lf 16845881406) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 8855211860285916020764) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389089) (lf 12214845494) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219142) (lf 1117012562812010586) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457353) (lf 9127526408) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 765688908372852748) (lf 1335429)) (node (lf 125906229436579) (lf 819740901202378780) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 1035927976967716918) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 1130480481410842632) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 1026906483658555403) (lf 828755800259641370) (lf 2214731789)) (node (lf 1351106279510458380) (lf 8486313016404165951532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979623499) (lf 8043681241621995257920) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 1130507970141470742) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 119852807847943) (lf 130854232637528) (lf 1253401)) (node (lf 29140480991253) (lf 1035922479409578028) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1008916274808094792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 137999850078246) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 837753102030815256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9224227824150620029098) (lf 837769591349788726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338137) (lf 126459138850916) (lf 6510338137) (lf 6510338137)) (node (lf 3391789) (lf 1130534361910591562) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 828744804740546580) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 900805692481929244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 109964384813188) (lf 864793390150582330) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826438324303) (lf 1130517864806744072) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 94566456066059) (lf 1071944679627096096) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 8264979109117012951084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448837) (lf 126456722931776) (lf 5436448837) (lf 5436448837)) (node (lf 16712130743) (lf 138001058578458) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929289) (lf 15435874315) (lf 114362363281476) (lf 88520954929289)) (node (lf 34638307680279) (lf 819754095341912116) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 15435874380) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 1130534359763107882) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 126454038577176) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 8412580088802280210486) (lf 1564735) (lf 1564735)) (node (lf 140752589553824) (lf 981902373625217110) (lf 140752589553824) (lf 140752589553824)) (node (lf 3408183) (lf 5903588682303826657288) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 828759098391920660) (lf 40133852274697)) (node (lf 11879620745) (lf 123155772080156) (lf 11879620745) (lf 11879620745)) (node (lf 127008023060679) (lf 119859250413626) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192107217) (lf 1130496974353940492) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83417800140907063963435012) (lf 864793387331960843) (lf 11140792358) (lf 83417800140907063963435012)) (node (lf 62125695672337) (lf 8855337969871575646252) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 9150611986836148224064) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105595) (lf 1130500274231050272) (lf 2105595) (lf 2105595))) (node (node (lf 10404368996933625331722) (lf 125351439925259) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9076653869361651925142) (lf 8043681235024925491252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1080987063388209228) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 16845832280) (lf 3326231) (lf 3326231))) (node (node (lf 106113677893785) (lf 8855464059666025971736) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575611) (lf 1035927976699068470) (lf 12953575611) (lf 12953575611)) (node (lf 1603336999258325028) (lf 9150593986731289870426) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473729) (lf 12349145096) (lf 3473729) (lf 3473729)))) (node (node (node (lf 80999653353768227677749252) (lf 837753097467133963) (lf 130851816718356) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 9150593952646429409308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166948361) (lf 981886981804605498) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023669) (lf 1103478675661520916) (lf 2023669) (lf 2023669))) (node (node (lf 47830433718291) (lf 1008911876090232843) (lf 1071950177185234986) (lf 47830433718291)) (node (lf 3557187603) (lf 11543756844) (lf 3557187603) (lf 3557187603)) (node (lf 12470404365078690807826) (lf 1080973869248512072) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018097) (lf 138001058660388) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 774702705905336344) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 131953475846196) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 131955757547606) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 134703328460868) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 810733699934355484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288670369) (lf 9150548930943806783542) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 9150666047623862812768) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 6124994649384040972300) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 7010456379322219577356) (lf 155653)) (node (lf 55528894341157) (lf 8412526031313100505116) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 981884781439172662) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071983720075411622) (lf 125352782151780) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10470137988) (lf 1026904284635267083) (lf 7010555464011580047382) (lf 10470137988)) (node (lf 102266125508770) (lf 1035913684658733084) (lf 102266125508770) (lf 102266125508770)) (node (lf 114912455614601) (lf 1035930175990972474) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056439) (lf 1130525562193559572) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044238889312274) (lf 1116998268757737483) (lf 130853695766576) (lf 10256777044238889312274)) (node (lf 12282405043) (lf 963864886713696300) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 123158724870216) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 1130525563267301412) (lf 17248821441) (lf 17248821441))) (node (node (lf 1946329101) (lf 810731502924365848) (lf 1946329101) (lf 1946329101)) (node (lf 9150449853405433594008) (lf 8265123228703135580212) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364418639) (lf 126458467762266) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 1130517868967493702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106663500726404) (lf 3457381) (lf 101164465717260) (lf 106663500726404)) (node (lf 15369412773) (lf 102265050841116) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 1116992771199942710) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574827) (lf 1130493675550572552) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 819749693805658123) (lf 12349292570) (lf 5435957257)) (node (lf 95119232770189) (lf 7379517379178834346028) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 9150485886046581620800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 137998776336406) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 7114162187) (lf 909831584239665214) (lf 48930482233367)) (node (lf 101716973740197) (lf 1116987273641803820) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917328870719638) (lf 1035937872572366920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 1130500274902138922) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 864774699795087384) (lf 1319067) (lf 1319067)) (node (lf 12953559227) (lf 8412553067204515938358) (lf 12953559227) (lf 12953559227)) (node (lf 6510288977) (lf 15435907174) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 138003608223832) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 693635712381304852) (lf 11074117765)) (node (lf 15503515811) (lf 8855337961075482624028) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 109963645616186) (lf 1630279) (lf 1630279)) (node (lf 16108085478) (lf 16442785800) (lf 16108085478) (lf 16108085478))) (node (node (lf 14161207443) (lf 12080021515) (lf 96768029491236) (lf 14161207443)) (node (lf 3154468903) (lf 105564659515436) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 8265105220901695832128) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 1130517866014703642) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715631349897) (lf 1032203) (lf 114362497499206) (lf 101715631349897)) (node (lf 11437512784544503578662) (lf 837768493851426868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987383320) (lf 981902372551442508) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293455) (lf 1103496269726875696) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293657) (lf 8043744270026546003992) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823350956087) (lf 864791192469504054) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1008923971389489238) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 81372987424776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143287027277830) (lf 3219847) (lf 999900282278887444) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 136349911810076) (lf 96768164659336) (lf 96768164659336)) (node (lf 126458200129735) (lf 131953878499386) (lf 126458200129735) (lf 126458200129735)) (node (lf 1153054011731837136) (lf 1103503963892465676) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 99516339658901) (lf 963872580610506763) (lf 101166478983210) (lf 99516339658901)) (node (lf 91882494649641645491191824) (lf 1008900880974053420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 131956429430984) (lf 1035933475868033088) (lf 131956429430984) (lf 131956429430984)) (node (lf 2105533) (lf 1130514567882424352) (lf 2105533) (lf 2105533))) (node (node (lf 102814874558611) (lf 8456585227) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 12080218164) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331803290) (lf 125352782102604) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195163) (lf 1130511271360757822) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 83571340296216) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 119858981978166) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 1026940570264436826) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 107761266884616) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 738667310608580620) (lf 155659)) (node (lf 10773348927599370608674) (lf 6863008536317934354460) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5033730115) (lf 8412724203990356328502) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1117019159479009382) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 819740897712504843) (lf 855766398478565398) (lf 139275)) (node (lf 12483649698) (lf 1080949680932519964) (lf 12483649698) (lf 12483649698)) (node (lf 110514207752328) (lf 1116994970223198266) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056419) (lf 1130488178931875862) (lf 2056419) (lf 2056419))) (node (node (lf 100615582834835) (lf 13422362635) (lf 108863999901766) (lf 100615582834835)) (node (lf 12550856883) (lf 981879283881033772) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 131954818023496) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 1130496976098770982) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 7896026202248525037592) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814629402) (lf 981883683269722164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357382577635406) (lf 14630764634) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3326247) (lf 16845946950) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 8191246158425383026700) (lf 2483101701)) (node (lf 125905692565637) (lf 7379562406379015110684) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505150531) (lf 1116992771602710582) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856897103) (lf 138001058430984) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 94563100622859) (lf 1071941381092212762) (lf 1204243)) (node (lf 103915460010125) (lf 819749697295401004) (lf 103915460010125) (lf 103915460010125)) (node (lf 14631395522) (lf 1008911876090331200) (lf 14631395522) (lf 14631395522)) (node (lf 8523800663) (lf 1130534358420930582) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945329673) (lf 14362001419) (lf 12751405118) (lf 48929945329673)) (node (lf 101716973625493) (lf 6863008549512073887796) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 109959619362888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 1130512369530224682) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 9150485864056349065240) (lf 1269911) (lf 1269911)) (node (lf 12953559221) (lf 837769594705231926) (lf 12953559221) (lf 12953559221)) (node (lf 123710025113761) (lf 16107044970) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 16443490398) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 6272631656766815633428) (lf 13221798021)) (node (lf 11879637157) (lf 1026906483658948636) (lf 11879637157) (lf 11879637157)) (node (lf 56630687948871) (lf 981886979388571706) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958118) (lf 1103466580496564236) (lf 1958118) (lf 1958118))) (node (node (lf 15944596496403) (lf 864791188308672519) (lf 855774095059959844) (lf 15944596496403)) (node (lf 7449468967) (lf 864785693569187884) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 8412697187890150195264) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477940) (lf 16442933274) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 828746454143238280) (lf 117656200593419) (lf 13556711498) (lf 828746454143238280)) (node (lf 105015777091751) (lf 7896071253637961613364) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087579) (lf 1035947767908483148) (lf 6376087579) (lf 6376087579)) (node (lf 3227925) (lf 1103512762401538096) (lf 3227925) (lf 3227925))) (node (node (lf 10625756967207516176400) (lf 9150548914451132366872) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 69823216705583) (lf 8265042165009354391606) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1026938371241181270) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 5903651732698609958920) (lf 3244351) (lf 3244351)))) (node (node (node (lf 109961364447364) (lf 3408255) (lf 104463537258516) (lf 109961364447364)) (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 8265105217603160948794) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153054011731607728) (lf 1130485979774369812) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 702645114753925252) (lf 102261695397899) (lf 8781505956480817807402) (lf 702645114753925252)) (node (lf 132504104607917) (lf 119858310889516) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430984) (lf 9150666030031676768320) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153058959936815292) (lf 1130525562998865952) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14698373275) (lf 85772107743256) (lf 14698373275) (lf 14698373275)) (node (lf 136902151184567) (lf 98964502839348) (lf 136902151184567) (lf 136902151184567)) (node (lf 745501) (lf 1117024657037197388) (lf 745501) (lf 745501)) (node (lf 3440925) (lf 138001460691006) (lf 3440925) (lf 3440925))) (node (node (lf 6644097059) (lf 774704902915325980) (lf 6644097059) (lf 6644097059)) (node (lf 175926222913568) (lf 12214681654) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 1080983764853407834) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 936823495189987336) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 828755799320117260) (lf 548899)) (node (lf 15369281699) (lf 100066027552796) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 8855464076158700388406) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 1117024657037197418) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647175) (lf 85767007469579) (lf 10067050518) (lf 647175)) (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 900825483691229248) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859763) (lf 1130496975025029142) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 1080973869248479243) (lf 114361558040656) (lf 118209782145171)) (node (lf 12550824083) (lf 1026915280154820652) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 9150548940839411433544) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 1130512369261789222) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 7896044216647034552344) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 1080962875072053300) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070935) (lf 131956428636256) (lf 14967070935) (lf 14967070935)) (node (lf 3260715) (lf 1130525565817438282) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 9395961868) (lf 2483200005)) (node (lf 56628540137507) (lf 8265006121918684200988) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907571876035) (lf 7896071256936496496698) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324327) (lf 1130512367248523272) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 1026915279751708679) (lf 1071957877122252832) (lf 1812127763)) (node (lf 8707655931444491223180) (lf 7379535393577343860780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 119859653066816) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 1130494776270176282) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421454856) (lf 15301640199) (lf 891820484265033796) (lf 10330573015638421454856)) (node (lf 9002857884217955877012) (lf 7896026217641687826484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 14630469708) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 1130525563669954602) (lf 3195149) (lf 3195149))) (node (node (lf 1826967) (lf 119856968712216) (lf 1826967) (lf 1826967)) (node (lf 12685058205) (lf 7896071254737473241142) (lf 12685058205) (lf 12685058205)) (node (lf 123709957996704) (lf 16107159664) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506485) (lf 16846274670) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3375481) (lf 6494019607249497178132) (lf 319495)) (node (lf 11879637129) (lf 85770363306012) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 1116994970222952506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713584) (lf 1103472078054785036) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 29139004497941) (lf 12214255627) (lf 101166210547750) (lf 29139004497941)) (node (lf 62126769446959) (lf 109962706092076) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 1008911876761583680) (lf 62127843434569) (lf 62127843434569)) (node (lf 140754200461496) (lf 1130493677161185312) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 50031738724379) (lf 1026943867054456843) (lf 14898937944) (lf 50031738724379)) (node (lf 105015642742935) (lf 864790092957876276) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 119855223881804) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 138001998348358) (lf 3227927) (lf 3227927))) (node (node (lf 12953329817) (lf 981868290106933272) (lf 12953329817) (lf 12953329817)) (node (lf 11732696719620923899950) (lf 12214435894) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1876069) (lf 1117010363788755030) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7453250292487068925960) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614411) (lf 3539327) (lf 999880487445659668) (lf 614411)) (node (lf 58827831877675) (lf 981870489130188828) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 8412697184591615311930) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 1130493676355878932) (lf 811059) (lf 811059))) (node (node (lf 810733705035423876) (lf 12885426187) (lf 111062083518506) (lf 810733705035423876)) (node (lf 3691421747) (lf 11543593004) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 981894675969966152) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 1130494776941264932) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236565) (lf 94568200896536) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 125356405981236) (lf 12953526453) (lf 12953526453)) (node (lf 1567305452923486236) (lf 125358687682646) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244321) (lf 1130534361105285182) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 106115691323553) (lf 8043744286519220420662) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 1026943867457142880) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 130851011411976) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8191120057635816423436) (lf 1597573)) (node (lf 12148121765) (lf 9150404801462079504412) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 1130484879457419272) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 85769020735499) (lf 7453250302382673575962) (lf 3288473613)) (node (lf 1351104630041640972) (lf 9150395803058917769260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979639883) (lf 8265042170506912530496) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 1130511268676403222) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 119852807847947) (lf 15973417070) (lf 18143619768341)) (node (lf 169328347856932) (lf 8855473077860397006892) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511405016791359471638) (lf 9150593976835685220424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 1130525563401519142) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413228692) (lf 105563317338136) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9224227824150620029082) (lf 102266795671606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338129) (lf 15301689444) (lf 6510338129) (lf 6510338129)) (node (lf 3440941) (lf 134704133767248) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 7010438369321756573716) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 109961632350236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026930679425286276) (lf 8855301948771138011194) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324271) (lf 134699301928968) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 837768490630152203) (lf 828755800930730020) (lf 10403094675)) (node (lf 3288719403) (lf 8486340038001930223660) (lf 3288719403) (lf 3288719403)) (node (lf 5167947789) (lf 12885770304) (lf 5167947789) (lf 5167947789)) (node (lf 16577781975) (lf 1130507970409906202) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715631349911) (lf 868363) (lf 8781587035567761784900) (lf 101715631349911)) (node (lf 30239992635415) (lf 819754096684089396) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 868428) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 138001058758704) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 10201415704) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356244535) (lf 8486367065097252634678) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 8855419057754612645974) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 5682263782215928414216) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 7010555462912068419604) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 125354795368476) (lf 12416491657) (lf 12416491657)) (node (lf 127008023044291) (lf 123157785346106) (lf 127008023044291) (lf 127008023044291)) (node (lf 141303419363505) (lf 1130500272888872972) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182728842672787832836) (lf 102259682131975) (lf 130853024677926) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 9150485875051465343020) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 1026926276613275712) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 138001058627616) (lf 2056429) (lf 2056429))) (node (node (lf 10404369013426366930954) (lf 1080989262411497483) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9076626847213796245654) (lf 8265042163909842763828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1117015860944044108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 138003608961118) (lf 3408153) (lf 3408153))) (node (node (lf 123705863938201) (lf 9150611964845915668504) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575607) (lf 100062672289846) (lf 12953575607) (lf 12953575607)) (node (lf 125909316706469) (lf 1008926171754922074) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 855758701897170952) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81000833945388945089052676) (lf 864774695634010123) (lf 828750302432985110) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1008892086894460956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 8412724206189379584058) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056437) (lf 1130500273425743892) (lf 2056437) (lf 2056437))) (node (node (lf 47832447000599) (lf 105560230330375) (lf 101166881636400) (lf 47832447000599)) (node (lf 3959873587) (lf 8043744281021662281772) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1117002666804346952) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 1130507971080994852) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946378261) (lf 9150359763266782461976) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 136353804124246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 1130525565414785092) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 963870384271835190) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941351) (lf 1117015861346893920) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 6272568601973985820684) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 7453178237092054122508) (lf 286725)) (node (lf 55528357404677) (lf 8486313007608072929308) (lf 55528357404677) (lf 55528357404677)) (node (lf 9445602263833815416992) (lf 8855419040162426601526) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108012517094375590) (lf 9150666049822886068324) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11543879812) (lf 1080947480969019403) (lf 96767089967126) (lf 11543879812)) (node (lf 11544125602) (lf 1116978477548781596) (lf 11544125602) (lf 11544125602)) (node (lf 114912455598217) (lf 8855473085556978401338) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 16442884116) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 105561572507659) (lf 104465953390654) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 8265123224305089069100) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 125357748158536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1157561459784024256) (lf 16443015204) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10477894764999764770828) (lf 6863008534118911098904) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1531963) (lf 8412697181293080428596) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756520526) (lf 14630600794) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227943) (lf 134703462678598) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3539301) (lf 12349177868) (lf 1089541)) (node (lf 15369281669) (lf 8043618171436002656284) (lf 15369281669) (lf 15369281669)) (node (lf 8338874188302428700867) (lf 100064014712886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929871) (lf 1130494775062216712) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288604689) (lf 837764092583575559) (lf 855768597501820954) (lf 3288604689)) (node (lf 103915460059277) (lf 100067101294636) (lf 103915460059277) (lf 103915460059277)) (node (lf 14631395522) (lf 900825487046672448) (lf 14631395522) (lf 14631395522)) (node (lf 8121147479) (lf 1130525562327777302) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 131948912148491) (lf 111063425695806) (lf 48929945346057)) (node (lf 101716973740181) (lf 94566456573996) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 8855473093253559795784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 138001058709546) (lf 3383707) (lf 3383707))) (node (node (lf 1319063) (lf 109961363914776) (lf 1319063) (lf 1319063)) (node (lf 12685107381) (lf 8486340043499488362550) (lf 12685107381) (lf 12685107381)) (node (lf 6510288929) (lf 131956831289446) (lf 6510288929) (lf 6510288929)) (node (lf 3244337) (lf 2007128) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 84672327663636) (lf 13221601413)) (node (lf 15503646887) (lf 9150485866255372320796) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 8265042167208377647162) (lf 47834058006599) (lf 47834058006599)) (node (lf 16108085478) (lf 1130534357481406472) (lf 16108085478) (lf 16108085478))) (node (node (lf 14161240211) (lf 1026919677798285323) (lf 101166076330020) (lf 14161240211)) (node (lf 4228243499) (lf 7896071249239915102252) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 8412679173491640680512) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 137999044771866) (lf 25233924214) (lf 25233924214))) (node (node (lf 6789122479188201341064) (lf 1026938369496236043) (lf 13288276038) (lf 6789122479188201341064)) (node (lf 11437512784544503578646) (lf 837768495193604148) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 117654858416204) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 1130525564072607792) (lf 3326223) (lf 3326223))) (node (node (lf 10625612834976674545680) (lf 8265105198911463276568) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 69823350956079) (lf 900819986133090358) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181459491) (lf 9150593984532266614870) (lf 7181459491) (lf 7181459491)) (node (lf 3440955) (lf 828744803935240200) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10268778629) (lf 3416479) (lf 12349243412) (lf 10268778629)) (node (lf 101166211170440) (lf 10470015004) (lf 101166211170440) (lf 101166211170440)) (node (lf 126458200121538) (lf 136351925076026) (lf 126458200121538) (lf 126458200121538)) (node (lf 1153054011731837104) (lf 1130525561656688652) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516071190661) (lf 981886979388424199) (lf 12349423658) (lf 99516071190661)) (node (lf 11216124835161333678096) (lf 94565114150956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15034097864) (lf 1080969471202246720) (lf 15034097864) (lf 15034097864)) (node (lf 2007277) (lf 1130517866417356832) (lf 2007277) (lf 2007277))) (node (node (lf 120407060603027) (lf 131949851967499) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107974297) (lf 981883680853688372) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126020317460381850) (lf 126450951569484) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 1130512370872401982) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 9150666008041444212760) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028272) (lf 123157516910646) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820014244) (lf 1035947768177016922) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342661) (lf 7674737322161552801800) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 90169349013516) (lf 286731)) (node (lf 10773348923200854310916) (lf 7084369465202851627036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5570601027) (lf 1008906379203444790) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098570) (lf 126452293779558) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 139271) (lf 837755296490422283) (lf 104463671476246) (lf 139271)) (node (lf 1417261) (lf 1116978477951549468) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 102263037968442) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056403) (lf 1130491477466808342) (lf 2056403) (lf 2056403))) (node (node (lf 12282175639) (lf 981894675969933323) (lf 13289062470) (lf 12282175639)) (node (lf 12282388643) (lf 8855419034664868462636) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 136352864600136) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 1130500274633703462) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 819738702179123224) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814563866) (lf 8855473082258443518004) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195735) (lf 125359358771296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 1130534361642156102) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 111060070252556) (lf 4630585349)) (node (lf 125906229436549) (lf 864776895462899740) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505183301) (lf 7379562422871689527354) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856897071) (lf 1130507969201946632) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 11543085063) (lf 7453250305681208459296) (lf 1543675923)) (node (lf 130303739076749) (lf 9150404810258172526636) (lf 130303739076749) (lf 130303739076749)) (node (lf 14631395522) (lf 1080969471202000960) (lf 14631395522) (lf 14631395522)) (node (lf 8523800631) (lf 1103469879971020826) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233353) (lf 14630469643) (lf 1071961172301512766) (lf 48930482233353)) (node (lf 9002857885867424759972) (lf 7084369478396991160372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 9150666034429723279432) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 1130514568553513002) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 10201169944) (lf 1564827) (lf 1564827)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 16643981418) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 16846143582) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 6493992585651732906004) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 1035913683047907356) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 1008908577555447866) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 1130488178260787212) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029715) (lf 864791188308672523) (lf 8191210142822503530532) (lf 29138736029715)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 981890278997311552) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 16845586458) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278472) (lf 1026940568519524363) (lf 1071967769371279434) (lf 828750302635278472)) (node (lf 105015777091735) (lf 8043645206227906461748) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586635) (lf 119853881704524) (lf 6107586635) (lf 6107586635)) (node (lf 3277077) (lf 1130534360165761072) (lf 3277077) (lf 3277077))) (node (node (lf 10805813401) (lf 963853891597418520) (lf 10805813401) (lf 10805813401)) (node (lf 69823216672815) (lf 8412616117599299239990) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 1035945570495938646) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 828750301493461000) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3441023) (lf 108861583835156) (lf 106507)) (node (lf 32438747504683) (lf 8486484144393913319452) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 963872581952913466) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011597390000) (lf 1130488178797658132) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 810733705035423890) (lf 1080966172666970123) (lf 7453367404769078444074) (lf 810733705035423890)) (node (lf 16174817457) (lf 123156845821996) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 1080969472141819968) (lf 1728595) (lf 1728595)) (node (lf 69826975096895) (lf 16442982432) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 120409073868947) (lf 9150287705672744402968) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 117659824472116) (lf 12416639129) (lf 12416639129)) (node (lf 794701) (lf 136347898544204) (lf 794701) (lf 794701)) (node (lf 3522845) (lf 1130525565012131902) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 131953610063926) (lf 106115691421857) (lf 106115691421857)) (node (lf 65428391780391) (lf 119855224012890) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 114358336749576) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7305676342096147333132) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8043600157037493141532) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 136347898544234) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9961593105863934033926) (lf 10469212171) (lf 1071939182068957206) (lf 9961593105863934033926)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 109964048269376) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 1130500273559961622) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 622599) (lf 13960151120) (lf 14429905047)) (node (lf 6863008549520194945170) (lf 9150611975841031946284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 8855419050058031251528) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 1130514568285077542) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 837753100688637976) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276699) (lf 7084387493895012302902) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373654) (lf 136354475212896) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309867) (lf 16443326538) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 1071933684510818316) (lf 4630683653)) (node (lf 56628540203047) (lf 8855301932278463594524) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 8043645209526441345082) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076833871) (lf 1130514566271811592) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570224147) (lf 1026915279751708683) (lf 108862389141536) (lf 5570224147)) (node (lf 8707709976289488486540) (lf 102266124582956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167996997) (lf 123158187999296) (lf 5167996997) (lf 5167996997)) (node (lf 16712130791) (lf 1130496975293464602) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 15301640203) (lf 108864805060676) (lf 84122774184073)) (node (lf 9002857885867424645268) (lf 8043600170231632674868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106505241) (lf 15033172044) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 16443064362) (lf 3244301) (lf 3244301))) (node (node (lf 1827007) (lf 123155503644696) (lf 1827007) (lf 1827007)) (node (lf 12684992669) (lf 8043645207327418089526) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668512) (lf 16644030584) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522869) (lf 5460866824533992112136) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3408249) (lf 7453250299084138692628) (lf 581639)) (node (lf 12416508041) (lf 117658213859356) (lf 12416508041) (lf 12416508041)) (node (lf 118210990497987) (lf 102263037722682) (lf 118210990497987) (lf 118210990497987)) (node (lf 1657386792661942320) (lf 1130493675819008012) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29138736029701) (lf 1026920777309929483) (lf 12349390886) (lf 29138736029701)) (node (lf 35737416605713) (lf 8043681230626878980140) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 1026926275271098432) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056411) (lf 1130494776672829472) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707987) (lf 123152416636939) (lf 1071978764487606360) (lf 50031738707987)) (node (lf 7010591510958326464662) (lf 900818886621462580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 1026943867054456908) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 134703731900490) (lf 3277079) (lf 3277079))) (node (node (lf 15100813465) (lf 9150593950447406153752) (lf 15100813465) (lf 15100813465)) (node (lf 11732696719070832541742) (lf 981884780365316150) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 195719848542276) (lf 8412724223781565628506) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408193) (lf 7010555456314998652936) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 774702701744422923) (lf 9932832788) (lf 1155085)) (node (lf 58827831894059) (lf 8412724189696705167388) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852101) (lf 981886980462428218) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 1130494775867523092) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 963875879145439243) (lf 999892582073565226) (lf 1237015)) (node (lf 3959857203) (lf 131952938975276) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1008916274136842312) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563509310) (lf 1130496975964553252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888236557) (lf 7895981166252251250712) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288703129) (lf 126455917625396) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 126458199326806) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 1103490773510832196) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 6715425576528734748700) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744817) (lf 8486466144289054965814) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400238163494748198) (lf 8855464099248444571744) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244363) (lf 7010429357724455305228) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 93467883945996) (lf 1335443)) (node (lf 11611185285) (lf 819740902544556060) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 9150620988537844842550) (lf 14161600707) (lf 14161600707)) (node (lf 131957302001836) (lf 1130485978969063432) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 5435957261) (lf 1080949679992307723) (lf 96767358402586) (lf 5435957261)) (node (lf 97318390292645) (lf 810742499382820908) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979607107) (lf 8412616123096857378880) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 1130512368188047382) (lf 2007221) (lf 2007221))) (node (node (lf 13745439023113) (lf 123151745384455) (lf 882809986475393086) (lf 13745439023113)) (node (lf 169328347856916) (lf 9150620983040286703660) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215052822) (lf 1026930673317609544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 16443031590) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228684) (lf 7896071238244798824472) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9224227824150619963546) (lf 7896044233139708969014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338081) (lf 131956697071716) (lf 6510338081) (lf 6510338081)) (node (lf 3457325) (lf 1130525566220091472) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 675621313871790100) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 8043681221830785957916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026930679425286276) (lf 9150449853951027707962) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438291535) (lf 137997836812296) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 864790088797028363) (lf 765702102512386084) (lf 12013707411)) (node (lf 3288719399) (lf 837764095804915756) (lf 3288719399) (lf 3288719399)) (node (lf 12248998395249496195084) (lf 131954281152576) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781943) (lf 1130511268944838682) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 16107044871) (lf 13154058308) (lf 101715094462601)) (node (lf 34638307581975) (lf 7084387492795500675124) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 16107044940) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 1130507971886301232) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 131951596797976) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356244527) (lf 864791191127326774) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 9150566962934502342742) (lf 6913040483) (lf 6913040483)) (node (lf 3473719) (lf 5903624711100845686792) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 96766955749396) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 126454307012636) (lf 12416589961) (lf 12416589961)) (node (lf 117661167575234) (lf 125356808634426) (lf 117661167575234) (lf 117661167575234)) (node (lf 132507191877809) (lf 138001058463756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86321931657363) (lf 102259682131979) (lf 828759099868315690) (lf 86321931657363)) (node (lf 11215908654132681342992) (lf 11543347244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 1035933474525855808) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056381) (lf 1130507970812559392) (lf 2056381) (lf 2056381))) (node (node (lf 10404369013426299748362) (lf 125352782102539) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9076653869361651826838) (lf 8486403092794760036404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 123153758814284) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 2007224) (lf 3424537) (lf 3424537))) (node (node (lf 123708011454621) (lf 1026904286380720152) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325111) (lf 1116992771199696950) (lf 12819325111) (lf 12819325111)) (node (lf 1099008066820260036) (lf 1026940568922259546) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017446539126980612) (lf 83567984181259) (lf 7010483406417541988374) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1026906484061798428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12101460473106039095364) (lf 1008908578226700346) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007267) (lf 134702523645972) (lf 2007267) (lf 2007267))) (node (node (lf 47832446984211) (lf 105560230330379) (lf 12349472816) (lf 47832446984211)) (node (lf 3691405347) (lf 8412679162496524402732) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 109959619117128) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 1130511269615927332) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378253) (lf 774702707247513624) (lf 1946378253) (lf 1946378253)) (node (lf 12953526425) (lf 12080627764) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701903) (lf 14362329174) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260709) (lf 16443277380) (lf 3260709) (lf 3260709))) (node (node (lf 55528357404707) (lf 7896017197248293535772) (lf 55528357404707) (lf 55528357404707)) (node (lf 9445602264933595545776) (lf 8265123229802647207990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 9150621013826612281444) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 7305586270103599759372) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p39010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c8fa524b85223c9a923c8630ea1490e36f86dd23d60acc1a781b7036606bc0d48f3900e60b249218ef91d223acc76a8f05014e1344923871702463bec12b8e24a48f05cc0ba8083008639d2921c34f23d63ce41648073035206cc0db92431db63a5c7a384d1248a491c715471780a61c5a923c2571e794916029802d0142048c8fdc05d012e47ec3945243869e47ac9218f3903ce0b2403981a9035e06cc0db86df0dba0acc36c86d70d1a1a141489245248e0d341f0824b07c60b7c30087a323461c2c3c7827d0c1a3a840299216a48b1b5c04780a7248a12ac77252499d323d7402984d1012d491e36b8e9900a649142558f58a48b0b2403986d709961834586827d0f221c3c39f8097014e3ac42ac8eeca487006c36f86dd23d648f615980869dff3bfc712846f1e01485e16480731e863c0c7728f950522029c2689200a3d71b6491f434f8dbe1b7436c834f23d6485c91e9241856648fe0f9828ca47b485c91c8f62887b120421e523b8bd2115291cc6d907e248de1a683e0a45f467416f52179e4648dc7a79239069e48bc1508f3b058a01cc02a86d9036e3ec48f980970e821c4c3c392030672485a91cd2371e9e06a477986d90142391c0d99239242f485c1f052398d221a1412f835ca46f47ac7858f2303ca0d3c14781af1da201c491b9235014e06a47795237a3e606dc7d85235857e015436c809724021d041f1871307c21e1c19c8238a3d748bc1a7828f0db20a941558f3b1e9e01cc15e81b7036606a47d88ead1de647cc02980a7012e1d04389878723d63c8c900920307c60ce41f051eba45e0d3c1528f3b00e60aac7a782bd036e3ec48f981b31d5a014c0d48ef3014e025c39e870b0f460a3c16f86d907c647ac1f05205a40247cc902523390c61e0a917ce6b069e48b40d48ef3013601bc36f86dd245e3cec15c81b7036606bc7d88ead1da205dc91a8123246548d602991f309aa025c162824d1e4548ce12d8e46a46321943b2522f9cd60d3c91681a91de6026c037828f0db21b5c14f828d1e16008c01981af1da205dc03d87330e161d8c0db81b3095e3ec47568f9b016a15640ad522d8dbe1b7436c82b724570aec914c1f10519489e43187e8a44b219439f434f869e3d8a8f4c7710391135605a805309a90d3e90a8f3b0db206a477991e91e9e0fc41f08339069e0d347568f2300a607a4162825904be08e47858e470f0600b4050812324471c2c394805ca3d3485479d91e905223c2c1498e6b008a3bcc12e8e47244605cc041522380a2029c15e8073036e06cc0d78fb11d5a3b448f981230e2f02d404b84d58e7a1cfc3a0870b0e1e1c4c3b887650eaa07240ad8579020511260538055038e1dc43ba87770e161c4c38b873d0f061cb43d480970476019402e82e70bd2112426a802f1f1e3e8c8bf8f80a44308e490fc75710761e2290ec10100ba486e3a888630e5148663b991f990ca1d2a8f4d1e90dae1a3c34281b7036606bc0d48fb11d5a47e47cd91a31f1e14b428b8afca42f0fc47b152158db20a22909c03b010d484638d878aa41f15642558f9aa41b468c296520b90da20ce4338832a4131e2c903c0970e361d12902c1ab1f61480e0f48238a4030b7c8ffc09723fb1e8c8fdc8630e7947e67688ef31d161b7c36b855913e247de0cf819d0086021a745c17302ea05dc7458e6b23eb010c04151f38dae133426491f19f1e468c7cd484590e21954390c721108947be35187270de947b611291a0a2d31a8c8b451eb869a3d8a8f4c1b7035e3ec42a68ed08f83193433347258e4a1f028e2d1c50f85479e8e787278e4e21a28f2c11306b9478e35186f6a37f46fc3e151e18d92477e18f91dd90ae1ebe43387aea3b31a7c8ec471f90b21c7c3ec83e68e4f1c9c42a86c8a3b71ac42258518a3b30c1419851d78d761a6c37f836d0da11b3e34d86fb0d9d475634d86fb0d99474e35186c8a3a31c9c3ea51cf8d5e1bda8e6c7270faa0fa28e5c3e9068e47263ea87b990d61ee23d8c7b107d21c7c3ec51c790d2471643587aca3870bd418f51c180d6123a426c0fd068d1d8642686788e471c8c3b051bf90d621528dec69b0d9946ee0ef85baa3731c7c3de8346900f21ac40351b78db20e741cf8313050d46d642d87b0a367007c01085d2a3630b740e183eca35f10c400b87e110c61c228d6c6f30ca646ae434886b107d46a635783c50689469e00c8021087546968cd82a383e20a1a142c1f105460a12075c329017e03aa8d1c41d095d468634f8375075a0cba36ac6fd0da9467e171919d8f06218c3d143a18db20ea41d0519b8db20e828ccc3af0dd9465e2388feaa32b0504036519390761d5a8c8c3a7060e0cba8c7c6870d26149a8c6c6ff0da9462e35b86d2a31306ac8c2481390c6204a8c3c69b0da931be36c8c8e8a571a142938c6e8a4b14ac34485248b6316c437651859c6e156472151838d3e08942f34c6f8db231ba8c0c417094d45fe240917d882a11828bdc48508c145e6243806ca2ef121422f517589fe140434b8681065e086e117821b004945ce0f98284a2e31b1c2ec916f90ae20864338820a2db1a5c34481ad035e0d6a8b5c0c1018e06728b4c6c70dea459e42a916590d621a28b1c6a90d91458616c8658a2bf0bf41de838aa2bb07cc1254bcd8a6214d45e6429985b20a628adc4db09be357223fc44b08fd) (ReplayFast.packedGroup 6 0x1a4434686dd065e4bba979cebb051e4bca978ccdf051e0f2c1de8ceb25e24bd675d92f384b23ae4149924f1c9d4bc633e86910d1a1b7475991a125df2e4c976c2050bc2381266fc3bb0cfa1a4434686dd19be0f2c1de8ceb25d646845c985e11c0a3c261028f08a5cb1b7c36d92e4a5d71b7c36d92e50dbe1b6c12c92e899bf06b41dd86df0d221a1436d8e0f0782337c973824f04b20d845df92e9834a100a973c1ad0dbe1a4434286db25cd337e0d686df0d221a1436d8cdf25cf0d6c5df92e5834a100266fc69119be0d948d08bbe99bf06b47078cdf17d94b8e10285e11825337e33e86910d1a1a1436e836106d20dc41238b5319d2178466f86a325c6335a707c67d0d221a3434286dd184e0d6c1b0837106ca093c1238e171726178470786a51c0a4b8e10285bf22e14b861c6838f06060bf417b826f0e954b5e0d6835a8e971d2c96b81af1c423aec96fc25f04ba3ae41488eb2a5af0a3c75e8e2f035a3a6c96b8e6124f64b640c58e831dbe04740d68e9b25b23a0c02981010ea21d5c431883b0e921e2496e9203006a3c4c1288efca5af0a541498efd04b63cfa3a5d2d71d7a1d2c0d28ede8e9706b474d80a102464b6c028828f00ba1ca4395886310ca1e0c3a592031e264b74730829505263bf41268f3ea5bb1b5c36c92d91d06036c0b981710032020a96cc6d70db24b6296dc6d70db200a40158e611d064b6605e818f02e14b5e0288073035e06cc0db81a91d1a3b2c75880a1024604043ab883b0e86025c96ac4c924d23b0a969c36906ea2cea968c2fd07960e32434c86b10d2478a967c74b10ca1caa966c2f7071a1f0c43588550d8d4b2e75b860d1d8546168c28e20a59319bc3245285a50a0b4436f86db0db24b2495d83e0a5934a1495286910d0a4b1e0d9835ca58b1a3434292c38c0e1932960c2bd057e3c32952c2d107e61b7c36d92a5257706a420352a58db20f84123864ca50b4854168928507e606a40d981af036e193432492510c9e4a9412b85ff0bde4b0474a8e1f1d4e0af402892bb23fd4b062f792bf80a63ce415e91ff257b3ebc95dc4cd09924ae69348f82a54b1b5c34686851d263c3476b8f1d0c0e014c15e80a7234647fc2648f169cdf133426492a49c934ae47378e4902ea393a737c18102ee39ba95cce711d6205ec72952858e164a12958c0a71ca54a1695d92b1035208cc90a868d0d0a4ae404e80ab014e19347298ee7250a181a73ace75023a3a4295dd2b1035248542f792b9857e08cc02a868d0d0a06dc32686490c9e06bc3039251088a4ae48ff92b509923cd295cc2bf00aa193432485e90c9e467c93652b185a20fca94fd2b1253e396a95bc12300b94ad636b8f2f23463cb2959c8530f0d4ac614b82931ded4abe3ba92ad90a61cb2955c6d71c6e468c71a529d80aa4a72954c6d70996133c952cf1723463c5294dc053012e495c08543f387e6499e9348f98a48721ac3e152358db21b5c3874ce1a42a3cba387c28d004612ba2f7c0a70146388a1f9cf4b248617bc053870f07e63bc2387c5ef2536499c0f4834f0c1a015403a8f4b05861b7436d86d907c20ce490187850e1e1e4413e82d705b6199c67345ef869e499c30692a524864a6c26580750bde3d2a389ccdf19c218ac675470b8db20dfc1b783e08bdf07a402a82c30db248d404b82910e7a1d0438587130f461e1c93692030bde0ce419e83e107c60e041ba82e70c562e4c70b831d254f47743635267a4ce3ce4147929b069e132c03a8f4b0db20a340d481e3246a029c77852a583663aaa951c79124920b8a921c095036606a492152a18a1e36ea94fc2911cad465601e91949847309c611862b18354a76015805ca3bf477c363529b812a3c8294ccf170be23e0a94bc8650e6947fe8ff82e2a52b17c47c652938dae3ad476185f123463b02948c0a703563b5a947c73d012d4a368b2881ea5170114041528980e601540f4926d04fa4a1e3c288650f214a1601d848500d9495692a8786a507077c203528180aa49b293fc177012e01f493ec73d10c61cca93dc03b010549e636c8c890c4a321209dc6df24ee01b409d8137033949de36f8b21807600f40d04b1d9642189458e471b8996133c7c140098f061e2c385871b0e521fbc00452758e82025a004c00900c149ce3c588190fdd49c602a80571e2949be0f1828ca4db07a411d52698dae12aa921c6df0db61b64348868506ba101c1f052178822145c22a434d8dae132c2678f4323463d0204ac34f24d2490c0d48f61059201cc91692150db2093c1a6825707c20f8c0db81b3012a49b490b8e531c96395c9228e1aa4db3b6c77c8e2b248a3a5a90bc073052602743c740958dae025426584d1099e485c935d1a31f1149a6921922d24cf485479c52658eaa0402931c4d103563cd2930c05d000a0402172c2e5012d497e03d82df0e6a492643287a4a487490c127924323d60d3c36f86db0db206dc0d981af0352101c1f0833904a23a649248f3ca4bb495c04b5249a4a2492292dc8530ea933866778ce70c6a338292cc6dd0db6199a92bc75524ab214c3a052499c5a014c16180a31dba3aec9248123016a1d0c8c9810085cb1d1417292538e361eaa004c00908a11e3e16186d705be48043d1800b00a6015c3858e951d3e1e3c8d1827d0c1a3a82928c07100e63ada927c045010d492e9258efaa49b)) (q (ReplayFast.packedGroup 6 0x4c1e05081a51dad4c1605880af1d6a06b474953039e4a0e2479f52378db248da72fc17302ee4bb472f53018db20a7c14552f1823e4bc2774d2af038d3a967748ea4a5ff02d408052fd80e609ea97dc1a503454be61e083e6a5ef1d1404b84c924d23b9297ac86d0f8b219c3e252f380a202840e3810124b61dd23cac83b0f294bc60948e8e96a71a1436d868f16a51cee40c873aa5db0aac94552eb83c216ea974c8590fb14b9e4de80d514c14b962378ebea5bf1e5c00b92d390321c62952c1ad0362192475386f11d59473641d87429dd33ba4747812f1c3d3ba609381251c453a967528ee9024638fa0a0c6df0db605040a184009e13197c3244dc58db20fc41f04b938d461b1a5a9c5a10a1e15dc29385b71b891f0e8e687c290b3216c42c48738e8a025a40ecebd035a3a6a406c80d103a21ca4f2c11d063d0cf617b831e84df09bc19e8f09172627947b94acd851a3ca24f2c1ad0dbe1b6c4f28acd25d2467a566c6df0d221a1436e836106b647ac127836905662b324f2c6df0d221a1436e83e3159a2cec1b0835b23d6279259dc3e30db22d4c59d8c6ea33f1b649694acd8db22afc59383c115992e4e7848ebd067a09bc36f86db17263ad48cf83ff08060da49524b939d7a1b7c36d86d923d62e4c96f8abf164e0f04566836907fd4b7e36f86dd25bd2e4e75e86df0dba2e4c96fc2b3049e3aea969cb5318752e4e36c8b93157d4a9636b81a7035607647468ecb067e309c602857b181d467e78492a5233e069c75852a59d6a3af434886850db23a341b0833f23a32d4c5d4519f9d6a015419e8eb91e123af4160826f0dae1a4434286d907ca029c61d88ff199e33ac5a9920106c2160c0da8eca9e130cf413786d907e606bc75c8f091d6a015415f91d107c2193419c81a90bd21924758823f0c9e029c8cf51d1867a09bc0d78eb91e120fcc1f18eb5057e015436b81a9036e3ac49628ecb014e468c761807509924802784d2850dbe1b748f592a513cb093c159433d84de0cf40d78ece867b3b3c19e86910d0a06b44f2825306c23dcc5a982e917272c9c1e58aac96a72d4c1de83cb19d52d4e61383c1177d2d161f391d10f8527960d6833d0d221a141ad89e505d22c9c5a28aac93cb1a44342835b067a27945df8ceb168b0f2c7a949e58d221a141ad833d1ea60f041de8c26867b1a4434286d918de2afc1748c3b067a3b3c0d689e506b62d4a4f2c6d918de1a44342825306c22ea41e28f728e971924301433d835e1d2a137c33d035e0cf44f2826f0e973aec0d48eb10db21c2c12f81b30e96265a19ec9e504de31bc33e86910d1a1b7436c833d1d7a3aec12c8eb30bc232041028b4523420d9461d8b3b878a2ea219ecc6f0d221a1436c81ad067a0d6c5d492e5167630ea19ec1ad05a231bc33e86910d1a1a1436e86d904a609641b085e11752320419e8c3b06ea3c245a2433d851e48540d683c507ce3a6c7948f130fae0b1419e87af172527961378c6f0cfa1a4434686850dba1b644f28ecf035a4b7c9698f3f25ce30ec1e28ba906c20d941278b451df217841028c80a5cf1b7c36d92e8a5a71b6436f86db25a64ba461d52e1a3ba0c72969d2df035a31bc34886850db61b7436c82d919164b4c1e28ba906c2091c3e052d385ae0b4c1479215035a1b6447688eb1d363ca4969829105263c4c77e8e6103d2097496c82811c5e3a0c3c992db023e214c396805ca5bf06b463786df0d221a1436d86d907fe0d6c61d8b5397522cee1e28f5293cb0a3c36c9215035e3adc75d870b035206cc96f89971d621d2e74681231c4109be3a581af04de3aea4e9c6ad0afa1bda137c74b051e48545a992e10f8621ac3d686d70e1606a40d981af036e3ac47468eb724a23b2c13792df1c42048c4f2898f13a60d942c18985248a4b8a3a5cb5316764b843e1886b0faa1d2c79f92e704b23bf41f392f6a5cf2cec7a9474b96a62cec75e81ad1d360a3c90a8f2904de4b843e1886b0f5a0a441498e6125b23a0c057874b25c70bdc18e4b5396764b843e1886b0f5a0a3c17e8b53035e4854794826f17263c4c96ecf5325a7093c1298efd05223cfa5c9c1af051e48547948073035a3a6c7a98b9305223cfc12f8e2f036206947b78edf248a4a762648e0fa4d23da25c9cf53051e1b6477e831d04ba09647178f3f172639841498f2919bf07c41454b9381464b6c0d68e9b25b23a0c057811f253a4b3c96e4b5385fa0ce459d92e10f8621ac3d6828f0db23af490a83e11d6e06cc0d48e8d1d623aec385837507e24b7c75c8e210522048c18e898496770a3c36c8cdf16760f2c1de8ceb25de0eec14786910db24bac8d08b93051219f434686dd25da3bda59dccdf25c21f0c43587ad051e1b6459d8e0f07822d4c1448f269c1f337c1dd8e0f035a4bc25a9c67d0d1a1b74969836906ca2d4c18e81fd0bc24bca969c67d0d1a1b745df92d3063a07f49714b3b99be0eec348868516754b86348868525c20eec66f839105fa2cee17b92f1035a383c1e08b3b25ce093c9698361177d2cee348868525ea4b4c8d0835b16754bd636f867d0d222d4c5df8365065d4bc614786d925df0a2475b4cdf851e337c97892ef07824bd47598ebb25ef19f434686dd0bc24bcc5df8c13040a4b4a979c36906ca2d4c1028cd6a5df19f434686dd184e4bcc75992f706ca4bba97bc6df0cfa) (q (ReplayFast.packedGroup 6 0x3c04911805123f5488e16382bd1e7d3c06049807d02a609bc0d281b1035e06b402886850db61b6434784530fd2025c16382c904ee3b7c7ba864d0c92197c2ff85b91ed614b47b385a30a2e31b23f4c05124451cd672992d91ce1114e0a9826f034a02840528ee724d23c047724093a3d603fc03e81a5036206bc0288f6f1dda3cd40508073058e114c04b873d0e82218c42987710eaa024c1f28f5d04a63d1a229c1b1256e49a47ca40ff80fa003c0d281b1035e014436b83390e6a3c747b78eed23d602840918f351eba01cc163824f1e0a00b40f3924500ba1ca443187e90e124adc7ca91a3095e3e240118409082e092c00b8f7d0bd203fc2378452a56f131c2658f891f621fb62ff864c8e6b01f400781a5035e014436b86d90fda4c1c7898ed7024639bc7c1926f1e1a4854146828f003e008c0b884af02e63c5c03a92b710ca1cd403d8e5905423c3c1f282c124014ade39f8773012e0f0c0e3526f801e3e0c737807d034a3b5c09181af1e264c1c0288073058e47ea7c1c0290056396496c8e769cdf1b5c73747ed8dae1fb474ec4c909a213348f9864d0bfe12ac7c147ed80fa06940d780511d3a1fa443187290fda00b493792b71dbd49be3f6802d1d3a1fa4431872923d601f40d2805124de3b6495bc0a1256d49be74e87eb10a61d040d2805100b201cc163926f012e02842f792bf84a63b6a780c60d1e123bca3f6ce9d0fd6214c3a081a5035e01443f6824f26523bf476a8073058e3c023f6ce9d0fd6214c3a091eb034a06bc79387ed00e649bc77e47ed835e01f48f58f271d3a1fb441d87570fd6214c3a0833902a609bc0d281b103de092c12692691eb201d4306931d0c9217fc327926f1dbe4c5479f80a104e24afa937c051058e3b74780c0a1012d3bfe1f282e69d3b01f474e926f1dfe093c7b04eff80a2016436b8f03234612bc7808409082e145c77f844ea65347ac793824f1ded49be03e8051035e0ce474e923b23d649bc79c523b8dae3da48d184af1ece008c20485172476092a937c07300fa069416392451de13a768f5807d02a609bc0d281af00ea3a743068f291db20b3c793824f248a3bda74ec33900fa014474e926f0bd2485c98e85ff1e02093c7aa531d9e16093c7b1526f849619340f78f0a9d3b01d48f5807d034a06bc937864d00ea47ac02885e9242e17fc7b38ee31d3a3cb2937cf751de63cec74ec2c7248939b602886d7234612bc74f80230812105c1258e9d0bd202b6237845080fb06b4755400f834a06c40d781ad00a201f40078e8f1d363a9c05082cb263202b498e80970e82214c3c386d9240608e49378e94815b06b40d7800f1d360b2c0d28e8f014201f4348868504660d840a9826f00a21b7c36d84031d2e0f944678e6c801f069402c800f015a4bde05085ef1db502b603e81a5036206b402880ad0596042497881231ce23bb496c8e5300de4c9c3c5881925ed4c9e36c9203047248769378ed88213014493088190f1608e400880072439003e03e81a50362014436c80ad059604240078eed0246498440c878b240608e4992d26f1e69498602887310eb24982084c0ad059601f40d280510142026472992d9054239c476c811f015e480c90f8100801f02b4165807d00a2042441d87430f1208e411f800f0bd2025c326931789a247ca084c07d02124c7c98b5255a4aa08fa98bc1a51de104263bb8757015a01f40d681af0d221a141198361034a1b5c60593230de22edc04982ef0c923bca056c07d035a06bc348868504660d840d281b100a21b5c36c92db1dbe3dbc050812300ba1ca4396872f10c6214c41d87510eea4c7c0808109181602b42be9316a6471b5c36c8c0b07822e82990cee523463b8a98fc7770eae014436b86d90246040408480ad0af24c5e0b8817303914a9604b83d50e8620ec3e748db9db24c0476a409380a21b5c36c81230202071c056931680fb024c0a9826f034a06bc0d680510dbe1b6c36c8e8f1d360284165807d08064c4c1f28e6d11b60f2c4834e6d835a069474781af1d360f940d88ea726321b6404b92010e7a0a3c43192150f463a5417382750c9e4a94620407d835a06c47539319035e3a6c16581a51d1e02840a9826f00a21b5c36c931d012e1cf44318733263e392c014932125e239b405e817102e601f403d828f095648547508e95096a18347518f091d594c860d6931f1c9600a40d88ea7263206bc74d82cb034a3a3c0508051263a47ea911d2230e794c7e0d681b11d4e4c640d78e9b0596069474780a100a24c7404b873d10c61ca496c8e6d005604a402e531d80e601bc74a931b8542392a98cc6d70992133475091a31d3d024e0d281af00a21b5c36c833f25b63b7c050812300ba1ca4395886310ca1cf43a88735262a024c15f82c51e7e3ca490a82a1051a0a3c730801f00f64c5e0b98170a62b06bc0d28edf024602840d88f6f00a21b5c98a8e83015e040c28b8f6723463da403a84c9012d4c560d781a51dbe02840d88f6f00a24b64730806f253a025a989cf3f067e3a5a988c0b500e60e2419f815925fe4c3e92d8766a61b2cec61d5225802e025c912870ca6171d1413d879790321e5a984c6d91df248a479252cfa59e3b42980c1f126014b3e1c48f3a8fcb214c3f247f18fa61fc2150c6d905420a2293ed27d012d036e0158051014205d402f92cf01b5) (ReplayFast.packedGroup 6 0x1ea402e812300a20014081850902460284028806508d2000c9848f47058a49b428b85e908ca3d02001c029000e000c01380a100a20afc26a82e7012e08ec0b9864f0c5a192422440938792048c0508051038e05cc04987510eae218c41d87290f461d0c3c4805d004e000c0038029079a135615f82df05ce025c11d828f0c9e18b404186491cd50f360428e5c8127028409181c702e6073422386db0db2024c19c83e10dbe06ec1e48407036e003c02884d5016a05dc08183cd1cce3c14288c0450109135676585a11d8d111e36d86d901260ce41f086df03760f2420381230142003c02883410e521cb443188530ea21dd43d381cd038e111c75c82bf05be0a3c14892ee888f05cc0db80b502ea05dc08183cd1e8e399c74282bf05be0a3c8fa43cd8dae15e42be870b13a90f260498339036e048c050800f00a2371475d8f5d016a0f2477d83410e52218c3a881030a1e3d6a1e4c00f1d7601c409180a100a24c0472f8f2709aa0b1404b84c924d23d621a0c0511ce10cee03e81230142003c028833b06820f341e48ebd1e7e02d497f92f30ea205cc0bb88630a223984394805f25da00b477e43c986760d0409180a1059604221a0c33b037603dc00781b900fa048c05080511d6a3c4c05a92ff0e724bcc3aa8e5902e605d44298e770f9a47d46368f0d058e0e241e8433b837603dc00781b90aee01f409180a100a2111c75a8f1300e202d41a0833b0e7239641e4817302ea39dc8fa828f18da3c3416383891d064bb477a802d03ce3c6c13d87930f22214c432872d0eaa1dcc02f81030a5e0732741c00f1d6a3c4c7868389058e0a3c73b8f1100e2014436f86db0dba1b64787840305660cb459f831f0f6e1f7c43a86d91882480495486f298db0a3c02882a1054a3c3c77a82c1005a0b7c02e85aba55a1e9a1e4c7391cb2003c75a807d0246028402886d9038e16ac3bb83c9071220ec78687a905120a8414782df1e1d1ce60078eb500e201f409180a100a21b640bb81c70b561ddc1c4883b1e1a1ce4144828f005201ea2d5c0b500e23a740ac44478376003c09180a100a21b7c36d833f1d7a3d4c5668071016a31b40b9819f0b56071c20187750eee0a84429883b1e521c4439687550e860b1408180970a123a0c02f801708d2111c204845f1ecd3a0e01682591df931b619f8e8280fb1b641f1807d06720f84636833f0b563a0e288800f1d7a02d40dd80f70372048c05080510dae3d9402f872910c61d4408185090b2e16647414f65804e00a40428e609d07003c75e80a100a2017c39688530eea3a0c0e44acd8db2078c0f48acc8a2311a47c18f6b0a223d9423d8f6c9f0711f47b64511801e3af405a81230142014428881030ea2218c3b88e83039216642734e8382ea05dc74180ff1cc114462848f6d0a2247ec7b345ab801e1b6419c83e1067e3af405a8123014201440b985ab03921dd4429872d0eaa3e0c08184690a123db4288847b1ece3d948fdc41508bd16ae0dd800f0db20ce41f0833f1d7a02d407b81b90246014436b85990b2e1424081875110c61ca47c18f6d08d216642d584e71ed53e0e0918f01814201440324e9d8dae1d9c3b2885310ca1d543b98103039214242cc859698db0f8c36c807d06720f8478983bd078a31a207fc043010901f609180a101ee003c028807d01263ad403892ff0ea21d5c431883b0e521d0c07f809718da3bd4738c02d00b931b6050805100ba009c0148e5925da020c78782a525810efe0148c6c81ff1b5c348868d0d0a4aa47378f231e3a19340db83611e264c8c59d849d1e2e468c30340938246028400783cd01263ae41df8eb3260203fc75b43bf82460284007805103ca042493082cd10323b443c58e7081270f3404981230142014497f875110c61ca41df8e5d005201721e6c12301420afc08443bf80a2048c97f875710761e243a888630e5202841df810900ba0b34003802d079a39c611e8dc98bd21932636c17700f50f3679d93011e150efe09180a101ff0b14084407d80fa1b7c0dd800f033e024e028812301264bfc3a888630e521d5c41d878902460284028810900ba0afc16282cd000e00b4984823d054217a43268f3a8127048c050800f02120afc1628eb905423ada03ec00f02e6048c05080f700a21b5c75a8071016a4bfc3ab87551076214c3a1876702b2056c03e84ab1e2d01f603886910d0a156478e81b706c23c4c59d83bf093a025a007c6d70d221a1436c81ad035e06c40d2800f00fa03fc0498361260e3c4c78e8ed71f0649bc7869215051a0a3c00f802302e212bc0b98f1700ea0f341f293231e1e4c7c150883b1cb21ce403d43cd82463e0c98381c725e61ddc982883b1cee1ce496c807b1cb1024e36b91eb01261fa474e83cc8fd301cc03a8453a4d23cba1e6c09323d603fc03e81a5036206bc0d6805108a63ca476c80a102460f3404b87410fd2214c0029264879b47ac76c86850db61b6434782cf05823cec792864d0c92197c2ff85b91e6214b479685a30a2e37241e68c6c8fd301f40d291eb1db2048c05087e888a701f40d281af035a014436b86d908a63c0497881231dba3b7c39a8e71058e00a405e809702e21cf40b988630e6601ec14992be9e03114c07f807d035e0144780800525b60404163925c88a7069402c80a10bde114c76d4f01834a016478092f7035e)))) (q (q (ReplayFast.packedGroup 6 0x69c0d980510db201c404b873d0e821d0c431885310761ca43f58787102e004c26a83bf1dae3b7c7728ed911b61bc42ac828d0682163400f93270236142419c8118877f1344224805100e2025c3a088530fd6004c26a87431076205c39e88630e521ccc00281b30db2397c3788c6d0ab23cbc14482a1051e0efc7314e5f80e21b64794828905420a3c1df8e6098db112400281a70b1616846368f329caf180c2324c6d801e1b7c36b82a12602067c53a81bf02ee0d0472b4c118dae3ca479786f10ab237aa26ac0510dae1b6424984af0046102420b828d1e563c3426a92b480271344224805100e2025c39f88650fea1d9400281a703661b5c255801289ab17c4056401380e2134419d84d51ed21564306801289ab1b5c36c86f10712153463d433b8dae1b6419d8ede894b183463b4449800a069c0d98059001e1b5c36c80a1014602647588edf1dda3bcc76d8e53054249a476c833b9dca0e24306855918ed001602c8003001e014436c8e8d1d263a9c038800526320cec74a828d0046112475682cd094a111c051809926363a5a252c6850d1e17a42f88e9f0a4e119a224c003001e3a3402c8ea70db20cec74a8e9305124c64002807100a2193432485e90792111c15f82eb1d2d111e904823a8677000c02c8ea726323a4c002800f1d1a01c402882c506763ab432686490bd208ec3c588190e8a025c1e4c0a3014a3a5c32f8ea28677000c74982c500b23a9c98c800f1d1a01c402886d724d23a842ac860d1bde1bc474d81a91d1e028404b873f10ca1d943fa8013894a004c0bc815a80b3000c0da8eaa800b1b640f181e9051a3a52001c6910d0a03dc00180050676111c1dd836118da0164608809908920cfc1dd80f7001e06e426a80b5067e0b2c02886d907920e241ea823f047217a40f181e50c9a0a349848ef71e76396c37892ed03a22f121eac6d70f161e1c40c88530eb21f3408583d50afa160404981d917fd304619f8c6d016a01c416583bb01ee003c02884490372135460881e504721e2c3c3881910a61d143ac87cd012e042c2c283d48e5b1b5c26584cf264113561dd800f0db206e47ae8f4707f6024c26a8b9680b3000c002833b088e0cfc07b86910d0a0eec1b08c6d05960144051873b00b211243968fb088931124636472d80e20b2c36b86d91cbe3cd41c48ba1175a1cb45d44e5f8dae1b64146828900460a3c257920109963e5202cc05105960cfc051873b18da01c400780590792397c37884d12549397e36c9205259e371614782888e77193432485e90c9e1cec11f4c6d801e3b3a608c3c907124c2460883fb01262f140aa857b141e074c5dc4c119e4e4c0477d43c98dae1b641e48ba0888f111c7b9484b859a014405180970e7a1d0443188530f461e1c173823b0f13193c31185e90e251dce15f864d0c9217a4327823b0e774674173444780060cec002800f03523ac4223873b057e0b141668edb1db23bcc90a82ed0c911cee02886d91dba0fc476d80a30e763bcc32686490bd2193c17387a710a61e1c11d926d24391d5e1468ed88e7718841f9433b8006003c19d873b1d7a06a47584751835606dc76f473b86760f8c2238f728e73118423480608e17219c4258678888f001400186d903520f8419c8059057e0b141668edb1db23bcc90a82eb0c91016602880f700b2111a19dc005000603dc00780510dbe1a4434286dd0db20eec165833f06c24c8c59d833b079a01c422481b90e163d1c0518109023e3a143968bad0712055479a8a1f051a0a240c981f105751cb636b872d047e1e2c40c8745012e127431d8f951f62468c962470b867e0b2c02886d909aa2eb438588190f1608fc396c5e90c6a19347d8470b80a21d6497f81271f49135603882cb00a21b641c481551e6a0a3414482a103c60a3c7338239013200a403d873b0f15112619f82cb01ee014402c81ab088f3a9497f875710761e2499343cd9d9606ac758433b867e4c8c07b86850db21a3c2bb8447079a0f0419d43cd801e0f342878ec6879b15dc07b86850d1e0f32223c3bb01ee003c2bb81b926461a1434783c90782055450f81d3182215e41e6c52717f90f262bb80f70d0a1b643478bad067716042938b9e800b000c07b800f0dae1a4434286d90d1e3ad476b81a903560d847898f1d000a01942ac8f17234612bc78a852d0046145c1468f0d07122e7c1e28c7080cb1b5c36c9323077a0f1463d400580063b5c0d58f1d1cde03dc0d48f130d221a141b0800f1d6a01c402886d70db2001479186490c9e0194786828d0512008c14784af1e2e156404982ed1e1e028c16082e481271b5c36c8bb719a60f2c61b406580063b5c0d58f1d01ee06a4789800f1d6a1b5c34286d90d1e0e240328c41186e15642c08f17241a30d2032c0031dae06a478982c7000a3c8c324864f03563c7473781d100ca3c3c03ec3fb1e2101960078eb500e2014405182e5051e0a4c1488e5925163bd2002c0031dae06ac78e80f703523c4c348868506c2003c75a86d70db21a3c37880051e1a0e245d68c4118f607542ac899b1e2e03f48d1852d18e100160018ed703563c740d48f130de20b3c737800f1d6a01c402886d70db20a341448023051e12bc78b855919a63c441fd8f0f01464802001c33b00fa3c840db8123014201441e4844701261dd43bb885310761cb43aa87870e86) (q (ReplayFast.packedGroup 6 0x6ac7568fb1016a47cc04b873f0e82219442987650fd6057c2ac8f9b234612bc7c78409082e145c227846f1f0109fe028800f0006001404a91eb00b218c492886d704fe1c4c306858d012e1d0442987eb015a0f5c75883cd1d86069c8d184af1d1a3b0420484170a2e4b9422740ad8b1a014436b86f10c6a02b40d58ee5234612bc7718409082e11442378ee0815b014436b8f95234612bc7c48409082e02b22c6c6d70e5a13442c643d787121b6436b8c7b000a003c00191eb24a2014404b873f0e821d0c432885310761d943f587cf07ae0ce43a881a70e3602d42b681588ea347ac36f86dd0db23b741278ed505660a44560471b800639b47504713a4a21b5c34286d90d1e3b6475b9263034e06ac04b8e951e6a1cfc3a08743016a1bc4432885310761d943aa88170e263cbc95a91a30a2e14b408583bd18e11c4e37880b50ab2056c2b8858a84ff494436b826f16760ce413f8ed924c6069c0d58e951e6a02d494d86f10a2e37bc2ac92b484ff1b5c1c48c6f0de21c4c13f879110ca1cfc04b872d0b1b133c0d5858c84ff1b6c36e86d904fe0b643338c8a8e271b5c36c855318ed18c68f5925109471d4476f8ebd1eea3ca47b781a7253a3a6c04b80b50e7e21943b287f50c6218342ac815b0ae6128a318d29d012e1d0442987eb0dae3da491d91a306723d9c28b929a800b000c0028649012a18c41f28f728c6300140018649012a1b6c36f81bb08061c6c38991eb00b2003c92880510dae1b644258631259e30dc61d9201093a49a47cd4631801e000c8f5925100a218c2425c00f000647ac92880511eea18c690086270c6233aa389cf7305b2192400191eb001e1b644258c3b233e4b3c123871290970b64324800323d61b644258c410c4a3cec148931c9097000c8f582751e711c6e36d86df0376000c0028649012a100c8f5800f0dae1b6438d884b19de334461e8ce704ea3cec75b8f290de2055c0aa83cb1e6a06d474a812325e5212e8f583e525ba3ca238dc00323d60014324809500b21b6c36f81bb0806003c028871b24a21b641728cef187a339c31d92cf1ee91c6e1f28f750e36132c707471b801e000c8f5925100a247fa002c6db0dba001433344498e363e3c2638f9a800b000c32685ff0c9e003c8f5925100a23e3400284c724cd06fe1f283891565016691182c11e51004e8f58f38800b47ac79c82bd012e1cf443187a31dfe0b9c7b983e3246e3d82001cf210892004c32685e9000a069c02c800f00a21b6400181bf1d963bb403880a111b62b347a383e50ee6078c0f4884a959b192432686d70d1a1a1432f86071f3e468c2608f9491b7025c3a088530f0e1b64223926d2649212e1468f34837f1124009864d0bd200140d3800f00a21b5c36c81bf1d62028496a881d051a008c0f184af088e01d4761481da4a23adc0f48446837f1124009864d0bd2192400281a700a21b5c03881bf0e721d5c22384c9099a4c823abc0a3014a3b6c32f8ee68e731b640f181e90ead06fe03880030892004c32685e90c92014436b868d0d0a1b640508607088a468c39c81e30022001c0f4828d256a13242ac80970e7a1cfc3a0874310c62194429883b0e521d943c3881700ba057c0ad823f079606fc2c547398c9e111c11d84c509921e0c7c888630cbe1e8c77f8f4289ab025c1f291fd05cd000e22480130c9a17a400281a7036601640018051103a3b7c5668f6f00e2028494e84468893004c324800503661b6422482cb057e0b1479482cf1e7d11260098649000a06cc36c8f13058e0b047868f0f059f0bac1444013800a06cc009815d82ba0b341678f1282bb3c8c1658f748027112400281a70366016400780510db2004c7918ed11de63dd47d891f300e2025c39e88630e52057479d828d03e23c2c1a0812f1f550efe177840282bb003c768807100a247cc04b873f10ca1e443b286d7071207a413d828f1d16483c0ae4013889200140d98059001e1b5c0098f1d1ede3b2c1df8f350712135426584cf0b1b49ac7ca44d5877e3cd40f4800f1d9601c402886d7012e1cfc3a0886510a61e443f582810c1a3e548d184af1f12102420b85f1015b02b47be43bf801e3b2c03880510dae1b64146802303c607c42578f051f2a00b42658447012e17a42f8873d1f12218c39c4013889200140d381b300a21b7c36b86db09a20efc201801311b601c404b874110a61fac26a858d1dae3c4c78b8f0f0de2212a2c6c58d0db61b7c0d981a708061b5c36c81e303ca2b3414693090de23b64797884b87ca1564669458d89a2014403880970e8620ec40b874110a61e1c39e88630f461b6c36f81b3034e100c22382390be20ce42c686f118da212c772855900c916362f484d10db23da47b38f291e7e1564146828900460a3c23382e30a1218ac2c64c6d8de2212c1f2890700c9212e03884d10dae334c42589078ab23d0a46dc6db0dbe00140d981a70806134400786d91d6a3af47588eb91d6e1bc41f2828d120e078c42540138db61b7c00281b3034e0efc20184d1001e01cc0098eb51d7a3ac475c81e907ca212a1dfc4d10892003c02886d7077e09bc75a88db24a23adc96580970c1a468c257874125263b04204841710a63afc3f580ac91b7003c02886d9051a0a8401181e31c9e01bc0148097088e1cf42f485f110c63b0439cc7290e710efe2688449000a) (ReplayFast.packedGroup 6 0x3ec436d8e849d070084220458d87121b64741860d191e1bc42c64e839f6215647414e858b723a147d14c8b8c1a241c6454e8b8aa61292742c6d70db20e246378c730b463bca741cc6f1f6939de12f83589ce302a42234e6f8006388c0548e3a98233cec34686851e5a182c7078c109be337c416382c51e2537c66f88f289cdb0ce40018093230a097c7ac8e638ab23d72008c27b002207a40af8f170ab23c723a7c83b0e9d397e72f8eac9cc3138c3374059a44601647924e5f8c1a3a52707cf3b0be23c326f8c2cb1e19370691387289b770f9461b4cef85262ae2049c065012532361f2809299130dbc1ac434d869a3d3a643c389067e2e82642c5f30e1620aa63fc6f10be237aa63dc6db0dba4b22638c6d71be237b431a8de898df1b5c36c83890de231ea636c0970fea1cfa252c6d70db23e2479a8fb123460e242528f9498af1b5c36c8c7b18e615f46354c53a4aa025a628c2c5240530f61768288815b05dc05647f590ca1fd2546cf0d05423962544c09724ae040a4cbc6d7095d241e32786d9191e18ac36c9279190d236e25a86d918a6315c31a8c5090970cfc3e7c60d17511e3e79d82a11cd51c4e1dd86df0db61b647a081ab1dc6100c1f28c3a82130cfc08440058e2600147964713888a131c0028f2e8cbf0b041658f0e8b1b3c747d8868d0d0a1b647c4860b0a5717c46424497869e3dd21ebca8d1512188c54243d39f361a3434286d90c164a64644433ba55a1e4a04ac4c100a2104423984508123398c15b800f852606fa002c68d0d0a47ac9614003801e001405180a500063ae476292691e120f4a001c005014a028c00186d70db20cec0d481ab012249a404a83d70a56125c7b78f951f620e2425244978a560254934833b03521b5c36c865f18ee31ec24b86f10b19125e04a86d90dae197c00180050146029404883d70676069c756849718d6143c7d5465f8a56000c00280a3014a02441eb809524d20cec0d581a9034e1b5c342868f07123a6c7ba8f690c1a149c9508f6c8a57000c00280a3014a02441eb8095067606ac0d481a723d61b5c7948e951e6a3cec37884971b82143c7994497867606ac0d386850d1e149a1ebc6490fda3d0432f8f84812b0014052809124d20cec0d581a9034e028c00191eb0d0a1b6434787130c62125c1c480950e360f5c7ca86f10a4e3e4c2878c7087af024419d81ab0006001405180a5012a1c6c8f5863103521c4c1c481a7092e1a4434286d90d1e15643068fa50a56049c4cb81d503ae30ec63f8b3b0a620d6c1b98c8c812b19243f687571f09024619d81ab0352069c00191eb0dae1a1436c868f088a14b404a80910f1e1f3c1c48c7718d61fac306926907ad1fae7d885171d591f3e3478685088a14b436b8f6f1d363dd428b92690b1a36ea3c7c68f0d0a111429686d71e523a5479a8f3b0a2e1bc46e04091812a0cec0d581a703520014051800323d60f243e7838924d20f5c2ac80911e8d0f5e7cd8f950de20f5a048c00323d6001419d81ab079206a43e78389034e125c05a80950122003c92884110ab23ec4306878f049a3c123e7cf6f0ab2383a24bd2690ea10f2679a855908a50256347833b03561a140d384450a5a06a400280a50146000c8f586d70db219241e48497012a1fac32f93030f9e3d1a3f5c6d70db23dac7cf83890f9f145c6354095800a028c324833b035602543abc65f1e8e49a44834095867600140d580a50dae3e7c2ac8094892f3c9432f8f308677001405180a100063b6c19d92391db90cee00280a124d23b9400191eb1db21d5c779860d0dae1b6476f833b071231dc24b8c528677001405092691dca000c8f58ed90eae3bcc30680a31db6024400792511dbe0cec1c48eed036a3a3c05a878f049a3b523c7c051005a079c96f82808eaf001405087570c911d1e3a380968ea33a9c2ac8ea08e373ec42ac871a8e5b214c388471b8dae47c2389c6d71ece3dbc8d185591ed118c695a85591e6916363068f688947025c39e88630e520182002c003000a11561298f6087af1a3c2bb8685088a14b436b86d918f631c42ac85171d410f4e00191eb001e09fe13792cb1da102b636b86f10ab229d204ac4ab1f2100167a5800f000647ac92880510dae025432685e90bfe02b41608005034e06ac95e80970e82214c3f5827f1f5e3aac90b85171f32115420484ae84ff003c00191eb24a20b0402880970e7e21943b28ec11f123cb474f8389016a057c2ac92b8800b001477840ad800a3bc40d48f72812b0014007800323d64944028809500b2128c13f800323d6025402c8005001e494402886df0db61b6431883d7012e0f4c3a08eb11db2100c4298389188230ec3f5860d01590f5e265858c87a706ac0028003012a47ac02c827f0c62003c9288051012e1cf443187a307a61bc479a8f5d049e0f5c78243d3801e000c8f59251012a016402880970e8620ec3e781a704fe0f4c3898e9507123a32389c00f000647ac928809500b2014404b874310761f3c13f83d30e7a218c3d18729034e001431886df0dba1c4c7939329049e00b415982df00ba4a7c08f924d1cf11c4e007800323d649441c4826f04ea1e3a318c00f000647ac92880511de63cec0d58fb123e6025c39e88630f464c741ebc29105bd09fe00191eb012a0164002800f24a2014436b863104fe3b4477992cf034e))) (q (ReplayFast.packedGroup 6 0x1f475e8ec31d6a01d402a82cb015a09fc768930105420a242658eb31c9e0a3c019813b1dbe026c1e68eb10aee1bc40d383611d1a3b1c293833f0a1e2ff209dc0031c4212e425a8ebf1d8a121c17584e8815b3ad416580551d8601d436c8f090c9a3b142f484c102760a841468e4f03c602b209dcec31e123b14260864d0bd24b1475a80031c421a44346868f02b2027c0548e4f1d6200ec09d81a7028105661658055103901f603e852a8283073c0c9806d04b6032422c81fb004904ee5098648815b027c223407d80fa000c71b825f1eb101f603e815d07a61b7c348868d0d0a1b640568361027606ac0ac930105420a340cf80230282163403880030dae389c70f8e471c46389470d8055067e132c01981770136286c93f849b142d050636c8159051a007c00d8289051e1b7c09d81ab0542067c980826d0d221a14056836100fa01c434686db0dba38d433286031f6a2f6c0a08751067e3c6446d8a8c82831b7c0cf83cb07ae05547248093028203b20acc13b03561a4434280ad06c201f41e986df0cfa1a3436d86d91096056424284a50076096c03686030236097c8bd832f080200840a580f302e63c9c1c486310e37183498646319e463ab402a9310894b1a44342836110961b7c36d86d9033e12941c486310c1a2cec5668c3a8c631b647918ef31cd63ab419f85a382ee2832252c6d71e1a396c74a8ed9067e05dc2a98a1682b31a3434286db0dba1b6433286031e720e246458f231d5a0cfc396413b8d221a14056836100fa0f4c222868d0db206e409d826d05420a340118159094a1636301917a894b000c36b8e271c3e391c8c28e43067e3a920acc4450d1a1a14301878e827704ec1c48eb90b4504ee79d8f0d1d2a0cfc75340ad80fa0f4c22286d9034e06d40ac858d090a04ec252801b00760a3405644a58d1a1a1403681111cad02b636b86d9015a0e2431884a518de289c74d8ef28c631b642ac871b1dda399c30681771455168e36b86d917522e84306871a815b3cec72d8ed9015a3cd22c6c0030dbe391c8c28e431c4631bc71482a1033e02b470d4159836a069c03e83d3088a1b7c36d858d0b4618c4150819f04be100473681588c632864745855918de3a122d1c6910d0a39da2c6c6db0b72000c36b8e47230a390c71d8e230de2168c6ee407d80fa3e62167c33f016a0b2c02a86d70db20e240f48ba1175a09042c08ecb0f1501f632486d9059e01f20acc0930e5a0554507407d8d221a142c683610c9a17a43248f0900e237c403e81ab0c621f3c1c487eb1d263c6476b8053016a130405480970e7e21943b2815902e6284e17580888fd7000c396833f1d82387a3e7c1ab00e23cc476c8f0d1d2a13040548055067e314a318c6df0db2067c31883890e5a1d4419f8f191dae1fac72c47518db23a3c75187eb1c9518c67988ed91e1a396c74a84b502ee0cfc509407d8d221a142c683611e120f4c22281b900fa1d4404986311d560e2439647518c920744176808880fb1d443e783890e5a3aac19f807c8f9f1b5c7988f0d1cb618c425a833f17ad163632486d9059e06d478481a707a611140388df10b1a28641c487cf17363c740f48a849737069c36f86db0ab2024c566c25f08012a1602a81b5034e19342f48f09159a3bb47388f9e94331b6c2dc86d70db23cc476c86311e6a168c5ff8ddd079631ca3f5c177096a288a3e7c6db0b72000c36b86d9230a390c71d8e230b4631ca396c6d70db22ea45cd8ba08b1b06d478486db034e16e43488685022e0d6412f8003230a390c714838918ad0f4e1e9852b80063a721e9c685258a1a3430586910db214ac78b8f9b2532306c9628f9b25321a14346860b0dbe1b5c0d381b51f2a1bc41e98deb071205547978a850542067a295d2c502ba1a14346860b089249c403886df0d221b6461183610b1a06ac7da852b04da4c041508289051a067c14781e30f9e1fac78a8e931dae2a3477a8411016a05dc019809b002e1cb403d47eb867e3a7c7478e4b0be2026c22347cf9e424a5436b86d9174e300c0aa8a188a571a14346860b0f9e14ac790458d8d221a146118361258a1b642c68c110fd60a22611c685258a1b7c34886db034e06d463f825f06b21004731809298370d84750833f174e306c6108389078218947978bbd187a3072295c33f0a560e2474a47cf8db2383c1c487ce9097000c7148389109501f603e80929823304479a478f8db61b7433287510f1e2f6c19f8f2097b72f6c61186350c4630aa3c7cf23067e1b5c7d1878f0e3612d45eb4e358006391c2658e2700aa3b825edc6d71806306c24d8bda8fd71fac7558ee28fd71a14346860b1e421a3c342852d0dae154c6018bf5252a1fac7c74a0f8db2287c50683c1141d31fe342868d0c16000c36b8e271c8e38d48c28c7f1c853b8e17480928e5b1cb439b47518dae1b643a88ea31c9612d46268d5507962f5a770c0031c4e38ec7128e1b059600cc25a809f1dbf49f403f4ecb90321d640854ec184be3a6275cceab094a024c63783fb1ec53aae2ac8751067e3c7274ece9d1c5d14ae36c833f1d3e3ab472f852a9097000c36c8e271c3e212c7234ea78dae3cd43188ea58de2302a707c6d70d1a1a14796860b1c1e154c6014e9d84be3d4a5cdc49b1735321e348868506c2000c36b86d91c4e387c7179185190d3a6e0bb8e6a9d0b) (q (ReplayFast.packedGroup 6 0x100c00786dd02ba001403e81bf090a199c27441bf801e06e436d86df08060574002801307120a048f580590dba11240df827b84a248f211fc10d019106fe1c491eb24a21a34342825704a21804172827b0dbe1b7415b86d91e9e3bcc94f81be80fb001400781b90db61b7c201815d23d61b7411f83890502094415982cf010e01f2167c4c109963e8a03ec00f23d606e436d86df0806001411f83890dae1b6403e88e711d6126c46e407d8dbe003c8f581b90db6100c0ae8251000a08fc1c4805924a20b3c123807d1f690b3e7da827b859e1834483423f8db61b7433586d71e4a3cec76c8f3107ca19442a98cd0800b003c0dc86db0dbe100c0ae91eb00b2494436e87ed047e1924326864f04f600141c48281048e095c128809305660b941a68087059f0b3c1e48edb013a394a1e4c0a7013639721a6c4c7093a1c4a172c0571ea90b3e04b873d10c61ccc1678edb1df239740bb8033052a01ea167d29f23fd0a0636b86d9007a00ec93b8e49144e28ac24d8a2284ff044429440059e4a3b640028f2d014e015c26a427b8c92193436d86df080647ac36c8247012615641e487571dda0e2413f423f837231ea0aed1eb00061b5c36c8e291c560574711423b88b614a20dcc455001f003c7674159803601b2008c04122f1003e7b980110356003a09dc72d07822f8203ec6d907121c6a007cf9900fa003c7da868d0d0a1b6c36e86670c063ebc36b85590de231c46f786231bd502b61488ab88023003c03e865f00e21b7c34886850db61b6420180111e2e3d0c7cd8ee500aa0f9405381591f2a06d41b08ea1233e0cfc5cb8bc5071218ec3128f2f1b8a0b92008c07d002206d4348868506c21b6c36f84030275004636d86df00fa100c0078003015a38ac7878edb069a3d3c7a38055002105667728f9b00e21b5c36c93170de2025c6698c410e7a05544318771039616847c9413b8aa6024a056c6db0dbe01f4201800f0dae04ec77883e5015a3c8c9548f1d0ab223e400840ad8db61b7c20186d707ca02b42a98ccf19a6189492c8cd0815b029c02a865f00e23ec498b8559012e02b464687410672214c3c3825d04720794785413b80061b5c7238e23230a390c1f286f119a5041602a823a80cb1b7c36e86d924560a22008c65f00e21b5c34886850ab21bc4056809319a60d8409f89d5038a070c2c58097239a205a007c6dd00fa003c36c828d0022078c011865f0d221a3434286db0d1e069c0d5864d0c920d842f480650cde181c293917680cb06ac0d380031c4e46147218e1f00aa019411d80b5067e0f52008c00f0db20a340f1807d020a004478b41058db601f436e800f0db20a2414681e300460a3c34686850c9a192409d81b5020a05643378607090a45dc2c984e682b3000c7138e230bde01541f28772820b17a40f180230036197c001868d0d0a1b6c36e8e2b1e1e3a5c9898055016a090433786070f1612148bb881900da14243ac811b020904ee36d86df0806008c00d865f00e21a3434286dd0372056409d866f0c0e12148bb811100d904ee0018e43099204ea0acc02300061a3434286db0dba38ac7a385590cde181c049811722ed04ee0018e271c4617bc02a83e52401003e03e86910d0a19342f4800f1e2e3cbc09d81a703560d8475082cf1f2904ee79781e9002301547a18ee507ca029c3b9400f8c92193403e86910d1a1a1436d86dd0db21a3c00781a703560d84008813b0712321c01d866f0c0e12148ea852700da07540eb80930ab23aac7d28bab179a2e7a09dc1ab034e17a432f8f0d1e6a3a5402a8559016a0cfc03283d5047d004603e801102760f32008c6df0dba0adc348868506c2000c36b8e291e4a3c3479a8e950ab20cfc0568aa904ba4a7a007c6490c9e19342f4807d0cbe01c436f86910d1a1a1436d86dd0db2100c00881b506c2024c007815907120f4c01d866f0c0e1214036811b07ae09ec76b92911d260f9477f805318761eac24e920684f70e24038805503d249b43c587871032214c3a28793050209ec24e828f012e49ec053817326223a3a1ebc65f1e1e3a5c989805524da487c97f43d380061b647138e2b1c46387c1f2833f172d05660da8158801f1b6c36f807d08061a44342864d002206d41b080930bd2197c03886dd0db20adc0cf815907120f4c1eb8ed7001e39621ebc05524da07a402a878b0f0e206442987450f260a0413d849d05264ac404b43d38d221a141b086d91e1e3b6c98985a31cb9056632f8f251e1a3b6474a805507ca029c19f873a802301f41e9838900223d2c78e855902b10f4e0088f0c81233cbc7a186df0dba1b64048413b871201f432f80710dbe1b5c36e86d9056e0f4c09d8293013a2ae44538abf0ab2127478e809703d24c2a1e9c0030dae1b648c28cef1c350f361c486d70356000c36f86dd0db238ac7a38559015a09741598ef915720a549098e5c82bb0e241f28c3b02ba30da13fc3e51876057624d8c3082831d0c04b401180aa1b6c36f807d0806197c03886d902823ce41c48f4b02b2156477683e5014e30ec24e80970e7e21943b2879100220a44782825d1eb9056636d86df08061b5c36c8c3707ca3bc20a0c0030dae1b647148e2b1c4646141c48dba82771b7c36e82b70dae1b6472e8e670ab22ae494f825d015b1b7c34886850db60d641ff809280fb1a4434286d90d1e) (ReplayFast.packedGroup 6 0x2fc19747ed8816113a3f5c78f087d0906014817704811f9e95781c88fc7004c0ad47df85ee0e2a3eec31d0f5e1f5c1f347d38206464c2f047d1882a10ea3e7c73f23d11f36071821300491f2e081930f02b51ef606e87b78e9e17823d5c41508cd1e8e95680608f431a7c34d8384856b103c2eb42b1856a1bac158479f857a4a8c13e479b8ffa13820cbc045055a065c0414795882a10fa19dc33b00c11e4639e83e88f1f106c20c86988f17017490d81008f0f0d143c1c7b90f591e0637d91868efb1d0c3c9477b813a00cc14b87708eef0cb41afc04901e10d5e1ab868b06bd1dce9398450801f0154007477180de497a223c055088d1dbe35492cc8ed700f4078400980ae002206dc0b101b51da616292888ecb11f48cb406180a2018202ec05100b9018e028806280bf014402f423980aa08e203fc06f00fd09f6039827c82b701c40ad415f80e2057a228c05708a1113e02b844e847b015411e410b80a6042a081c0530205041e0298106894301d425041b98d3606e23b0c85b0ec11d8e42d882c8ebf216c405475990b61ef23abc85b0ebd1d5642d88228ea3219c3fd474d90ce1e6a3a2c8670ed5177e42985de8e87214c3be474190a61d3239fc863251d1636431858c8e7b1f7c3ee473b8fbe1f2a39cc7df0f6d1cd63ef87a08e671f7c3b7472d908e20da38ec847105d1c6e42387f28e33211c41245e790d6179a38ac86b10611c4e435882889f71f4c27d47118fa6206a386c7d310011c263e987e68dab206441e46d390321e022f2c83b0bc91b4641d88168d9b20ec407467d90761dda2d1c8650b4519e643287e28cbf21943bd463190a219e22f7c84f0cf1179e42486788aeb20442ba44fb900a13ea2f2c80309f5005e38e80168bc71c6400b45e18e2a005a2efc711002d168e38680168b1b1c2400b424181420144120456780aa3142080c0b500a604022b2c0470109158e34d86d48ac31a6c8c540eb809203aa295c69b2319135634e85e086671a7c19943358d3e0cd21cec6d9073912d636b8562894b1b5c2b2449f8dae159a24ec6d70ac1115634e85de88931a742f344058d3a178a1fec69d0bc90cc634f8330866f1a7c19b432f8d3e0cba1ebc69b0da50f5634d86d087471b641d1439f8db20e7a1cdc6d90735000e00192aa87a71adc8ea43cd8d3e46421e4c0031c850d360018e3e85cb000c71542cf800638a215bc0031c450a860018e1e8503000c70d427b800638ba137c12f03910906774805c83c70a743d981bf908e1e7a0dcc6b90d99057616080a707ca0b7a09dd2490f2102b601d80848137064c07f40978f2a1da2049c8190fa101f63c388530f9901ee20286e507f901663e987f88027218c3b14005802600147ac400fa40609d49174005801e0694002400f80263d4c002800f0026024403a81530d221a140d6835b04de1b6c36f83ff0126127403d91eb04a2016403e80591e7a3b7402980a707ca492c900407d80ea06b47478e9703720f940ae407b800a054c3488685035a004c1ad826f0db6003c36f83ff00f9004e00281a500250196037809d052e00cc03d4013800a003c00980031c6e095c78b825d1e0607947b4865f035a3a84029833f04721e0c43187a30d221a141b08f4302a609bc36f86db0db2100c77280a707ca2e5c16f8275051e3382009c13b04ae09740d28f730db61b7c20181ad00261a443428361027601d40a9826f0cbe024c24e849f093606e40328edb1dae3b5419f8739264e1e2c40c87450e32025c04e8735015e026a032c65f035a004c03292d9015a029c1f2809724021cf41478863242a49ec3b88173037d01961e4806503c60f9494f920083c7397477c8f25052a00cc76f41c7802e4b4c3c541bf838e047473a82911cf102b60098f0f1cfa3be498981e5244202b20dcc1ad1d1e3a5c74880a707ca48041478291242a3a5209dc07502a609bc0d680030dbe1a4434286db1c5e38ac70f81a50582014c20185ef1c4604ec1f2921523d60a3c1b09201093a32320aed1eb00ae23f474f87ed1cbd04ee03a81ad000638ac2f78e1f1c46014c1f2813b1c3a02bc08e81b11c86132404b873d0e82218c42987710eaa07340808103067215e4049413b800638a471586df0dae1b7496c8e1b056e0a4c56481b10a96390a056c0af023a0402007c003001e094c12a8e2c813700d400b400f800a06940074091800638b2007c003001e3a7203ec07d0125003e00281ad0d221a141b0800f04be1b7c36d8401000a06b4348868506c23d6404981ad02a609bc03ec49b1d3201f419f8f1080fb04ec5d8401380a60154749400f82a609bc0d680030dae389c71b8e231c3e01541658075067e003c72384cb0c1a38a490a930105420a3c7128e1b013600cc76f849b0362302c3788e42801f01d402a80030db23c2471d8e6f0982025c3a088530f0e372412081e303d20a3471440058006003c0028e2104ae3aea002c00f000601f4002800f23d61b7c36e81b90026024412b825105663d640d583890dae1b6479e8f5d0ab22ae41488efa8123004c1c481b9000a003c8f58003012202b41278e2c815b000c71586df0dae1b7436c8e25056602b2048c0032311004e009800e800b0014007800300fb38bc12b8f52800b1b6c36f81b90806003c8f58003000a38dc7728091007647ac36f86dd04f5001636d86df0372))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0044f83809203ca7c0d113223a18348734e5d9cba429a358c6b10d4e1ab47094f7d936a15b44b64f759e6234a43118d2c9e6318ac3128d249e3b172430047659e3a3fbc3b28ff29e3b3cc478e4f7383ca0b2c11c4f6f807a02ec09b80ec9edb174401247278d461c9a7b5c40d096212820f9c1f3050d3c961db87011e493da60f7824a9ecf18ac37a886f0eb21d8c1a286750be930c62df8c3d0c5630c27b2c65f0f093d7603880b524493d6e29985391b2d3b0635285bf1d821b1a78dcf1b0d8d1ffe2f887fe8e6f1cdc3a1820e8e4f1c9c3794f598f0a04127aac0a7151138ae97e87971c553d3e16c83ec9e97096426a4f4780e607a42d1407f852e01fa7a1c85d0d951d6e2c387118e221d6a7a0c1e504713cfe13a915e9e7b18ac2f94f3b8c560f147124f39a26e11ec8a34f3588de11d489f4f3383d2111a798c47508e64542797c2c525013cb6014878a9e5721a45c94f298cbe1e92793cfeb08da3f92792c61b0dd93c8e95391c28fcf05a4186839c86831f9c1a04f2190ae1ebc8e14f1da28a11f48a341ed83da07ac2f34f1b8bce215278cc5c909a93c5e34986870a51042616581088c131c0c75f46058c121a1c3024f158d461bca789c1e51dd931b663684a09e230f048f14f0f8f5e0c7240cc5bf0bad19e633c8fbf1f6e05dc7de46798cf23eec0bd8fcc8cf306040ba8fb8802b1ec419e4007802a001c40c4433886619e43954f0d8c3a1bb23eec2f50fb93c2e5468c3c9e1316ac1714f058d563c0e31591ac9dff3f640928fc69dfb0f148e78efb87ce3be639e88749def0eac0b4819c9deb0e9c3764ef38c3a1122778c5c90c0d3bb615f8446801300240824ee78d261a5c0fd4ee5861a3b8e1d4839c9dc307943ffc2cd02091e8e27087a30ffd00ee01d806c8fcb130425884a108621f943fb4edf80660b240f382950bbe1e4c13e4edd8ab2057a085c0b502153b6e27f866d884a1a62334c6690dc619b23e5c0b502ea04743e54ed9838a3b5e41b86ca9dab10942544ed1835a149a767cd890ad634fa765c36908013b1e0a9838c98af0e9462b4ec596ea297406a89b89d83215c41085d69d7f1b641d286ec9d7b1a943624ebb8d821a6275cc70523313ad635d837107a90c8633a83209d6717042eb4eb18d82149a643c367190d2ec627e849d176214b2756c42f0bad3aae37591f69d4f172422a4b3b89aa11540268b3a9d4b1b042914ba78b822e9c3074ea38b82207c38a860e9d43188c2e2860e9d3f10d421b80249d0700647414e9d878a0fa2045c04701153a6e3aa88429d331adc71b4e978b821764546ca8d104d3a5610e82b09d27087419b4e91a1ce409c14990fe9d1f0eb41974e8d852e4052745c4db0ca53a160f084069cfb01ac0a74e79a2ca1bd2637c3cb18dd39de30c86ec9ceb176438c87b29ce30bd406a831e84771af411d4e6f879645a2736c8570f5e4b8a735c5c10bb1399e35a884c9cc703dc1a34e5f8e42194a727c72d0f9138d61a38e4f0d8d38be7178e349ca71aa47294e5da0d605ec8144e2f9c5e41240bd900a9cb71f143dd4e59a37221ba71ace352131395e72783469ca70d1c3648e4f8e4a218246ec69f11b9392e0ed84009c9307740cf4e478d520bf41de91ca9c871ae41ea4e3f8ec221ba71dc6b91c6f1bfc1ea4e35a08606048024e2f82ea05dc7fb41f783ee07e434c4e2d8d3207e48cd4e2b80e60af44394e29810e0edc0424e27859649d2712c6ab0de90a7e14f8cde8063409c01890669c4700fc036486990d22152710d15921b617c48a34e1f8b8245c270ed16f0d8d386e27e885a9c1f17042ed4df19b0e37be2b58d3c9bd720943084ddd8caa3726390885c869720dc8b14343868619cc1a54dc58be23ffa6ddc03701b92a260298a8899df1ae4670c6fd237933462e78c8d8d7e1a6209dc2bd05be04ec97e4c8b857a079c148827c990f0c141da833098ff184463dc3bb04da0e6a638d1b50fb131be13a862521d90abe15781930669315e1ec830d0735314e2c1863b0de531461e591e6987b16fc2ec4c318bea308e389881e98370e042954c1181ca0cc25ffc21d065d2f6e37f86ec81eb13f425a40ef81ea00640774bcd8c4a1bd25d8c41d08c12eb62db81b708012e9e2eb875510692e6e37d86ec888718643374439887200742214b97808e2cee20b843a959b46f434384d4951b1ce418e4a85837616da1c7c3c1071d28ae03780731061289e115833494330ddc19b4a178d820d6a509c70305de199a507c3ad044a0cda483c1ab0b6523f638086ec91f31c0427185ba91d70bd41e2834691cf1a4c26a8455009a106421d48dd875a1bb246dc3050665229e1d6833090d707742da48678d82044c1ad46138c4a184a432c1df0801218e36081130a4d216e0b484b490a71bac372866490a301ac248484f8e060bbc203484b90ae1b22424c5cd0b960092423c07500e6184a41ec3a90dd920ee0e985b8906f4ba41f4483185b20a6a417c3bb07d120b617b8390905301d4039881a904b216441a482385d20ffa40ec8590d91206e2e08614903311446e08060902f13f42c7849c8f3f0a440f3879e9023011c043441f8842107c34c480f876a0cba405c047100b1e3c21d48038d0e0f52400c305065d1fee90885668cc3198c33086ec8ff30114155c2ab010d1df60f3827d0efa083a3f9c0ed01ea) (ReplayFast.packedGroup 6 0x36066c0857114b14b6e38f86c6a5b332d42b58ca8a5ab36142b58d3aa59f3634965c56b1a854b166c1856b1a714b0618683a28fbb0f143ee4e1d9c3a3aca95fc56b1a81426684c856b0ad234da955cd3b0ade364284ccd350ade36027dfcd830ad2363a7d8d09925353e665b88e758ad62d920b6c16d0955212e31a86ab0de5209e17a870b10950db61238f9884e719ec33f860082db05b430d8fb124d24b2c0b6861b1f6209cc53384930c32297430d89ef040a1704524856f14b64b0451e842f0bb6207c41387150e724a6c30792a114be188495f8a1484e74aac965816d0c323efc2498735259e15cc10285c10c36350c6a0827319520db45ea82f522ee4b144d780d51cea0c7a139c2050b821b8c75a8bd505ea4a841e287b30f5a1f7439687b905ae4a6c40d860f235209cc31d8eeca5574b2c0b68619259e15cc39a92ab1a854b4e2718668a59f186c966c57315bd4b2e0b6861b1f624b265b2857313f94b1637192a486db0c3462b83d90d760db40f98358a58715f43794fb19f763ec2960c6e324fd4afe9329222a573112c29a92b90d914af63898854a573217495bc71d0be520be0dd882ea56b16fc3529170a2f7171431a917aa5630bbc1ff52ad9df648aa752c4fd1d4949de35f9276a4af02bc7aa50cf840a432e92b9162a1071bec75a4e1f8d7a116c2914c89848e32225edce7525411cd62b98d38872b3eec7d743938d4a1b1a0b6d28f0e6a3ebc865816d14ce27f44f792690db229742e082050726315c1d28bdb142a29943579170872705b439a8faf219627bc4fe8a5d040a299c93492650db228c470f8a650d362e6c2548023003a108c212823123d212d452b8393072a1a6435d90831429432e947816d0e6a45dc38085731a862d9456f8faf24d2499436c8d39040a4ab46a0869b17363afc94084a9004600742118425046247a425a8d3307260e5434c86bb17aa420e0d683c52106433c28b90caa55b34e4955c2051c3f1a8c70f52a985a219a2952c1e10b6d4a8e10292a185ea0c727d7c3ab1f5d19b6211866ca53f07f478c529d874a2f6a94dc5c50c6a183a94cc4e30cc94a563a1820aa31706ec8c5473582da124c136928f25324a547dd8a6113de292452e8205103620d441c87550e6a383c25e829ca53305cc2b9926915be2d9469c85c11036081441a87550bb14a560b68fbb13f94a4e1d2830d07b20e727ccc6bf1f314a4600f8286a51f483c2545263a2ee29242b78a5aa2ef15c42b98d3682db0ea48bb816d1f5545de931849304da1b641d48b9b24d245dc944ca650ae63502940cca90ae628c2934cd3d0ae629828bbd177149215bc52d870124d21a7452e85c1103620d43aa8ead147a49fe27185b2a2ef15c42b98d371a8649a434e8d39103645dc41a527d85d60aca93cc2d1056549de1238606a4e70bac92f51f7878a47da938c635245549be21285d2a4db09ac05682baa4d7054c07a52698e0220f2933c6bd0c01499620e84a8a4c705a4930c4b5084612a23c8c79110e9497e11082b2a4bb2f941e28d8ca4b30e840d7839aa4af0bd4970500980de01c4804483d8db220f2305c6b70c15495633a8614a4a315f46dc524d8f8e2076351881ca4970da41ab5249906a1d547595245834a16da1a5c3bd069548f61e2834aa477008400e80f0a4731a6c37e86eca46f13fc01252358e0216ca917c1130a4948ae35783c50de9488e1238604a4431c142d984d30ca5487635e85229e3717143528f1aa437134c2dc51c5a38a1f7a90bc3c1172646fc3ef51dd867a47745c9520f884a105c22a41f983f207c426a4f8d8d4a3e34750520da3e248268bb886ea40f1a4c3438522a40b18ac8f7520381ee14928fed2e10d9547de3d891c2a3e720cc4208652a3e31aac31586f2a39b47346d651e98d72148a8f3c6b70c0147363158da4a39746d419151b996920f145984d278c4a18d4693519f8c4a18d46d3519d8c4a18d45c751998a6214ec68051978a021a628c8c63523dd463697486c697371a6c5cd518b8e0216e28c4c3c10de92f6e34d8bdaa30f20b48e292e2a30b188c6d5486990d21b228bdc44b0be5185e2e286350c2d3cc631287269a573cc469551798c4a47ba790cf2122c541a639688710de941968b39162a0c3418483486f120c945de42c8b92a22718ac71250ed85a20aea84cc8251d7941261108448a0531a8c8b8500b904a184a802c06b02913ffe29889b29fef0f2c9688fcda5ea1bd27a3d1d322c62cf23d1c0a50f453b7e0378ede9db314fc76c4c518d5e31423e6c2230f991dc604e87709e7b1aac79e47e5881a1f92157c3b7055d389e02a8e2684df02841374b5381ee2d4a03fc03300fd3ce602a8f469e6b3cd479c4e618e02398206dc12901b53dae2608f6a98230ed46084ec3878a473a507c375141d3ade03880751d8601cc91a8eb682e31b5c36c8171004212bc0d780049f230c1c7c84c8781ca321a7dbc2a91f6d3efe7df861b1f9a01bc039901e9f9b12a401182869f7f186c7dec4a9003a021a7dbcfb7010d3eee25584a90046108c42d828a9f73097c3344fb780360a1a7dac16909493ec63758faf82d23eae25a869723353e96038807310593e8e37185b29f3f081414e4f9b917218744ad4f99861a0d627cac383230d3e4e35686f29f230e9c1cd4f8d904a1b227c4c6950c0d3e16148815c8013)) (q (ReplayFast.packedGroup 6 0x4e069fd8fbb2701502631282d928114e0696792d91be23b3c8e9885d0e42215c41985c11e62189432a860f0a964e02a08c56b1969503e9e9832ea81b0f141f3471f878a1c7aa05c625281337748e9530b85224c2a38fc71f22c5501e0ef940582d23aaa9fdd3fb280a4e949f754058d1633841ca540390de48aa70dc58f1c354ffe35793f9878a4fe29fdd3fb27fd50060b493eea6430e540ef83ab25ee4c840cf53ff9f764fba9fdc16127f54ff62b58d32a7f70e541d586d924724dce9b9839c98a70eac0b08c52a7f318949fbc2d926192fee35686af17f54fd677c86f4a7e70f143c8922aa7e31adc67053efa57e362a8c5c57723154fb629f89b8a7d714c46ba45c78b82209c79885550b8d4fa62b78bd4951b2a342ec53e78d7a1a647b6c5cf1ed94f961d5816107394d5e2e89356a7af05a41ce480d8d460eac0b4839d23360eec13693d68a37203428d53e3a4124c4a9f0d3cb15ed4f7e2e083870c1e206c13682c907360eec99a81e925fa1e4c95985df1e5e082461e53dda7962dea434c6a310d13d0e7a185d8a7b70b040559200a7b30da4958c703256120764e9881d10dd4f5e364885710aa20cc8b2881b23c6124c2bb84a4a7ab14c457541e385ea078a9e9c213044600929e8c6bf048e173c22c8606a0cb2b1455390651d854f3e2b78d42a79b0bd43578760a7970dfc42753a58d2e4e929e4c74d0fad4f1e27f8cd0a78b18949b3920b0c21358e2b58d62a787469419a53c180d612327a1c7191e85492692493a69c570af471553bf858647fa413c6a9104d4ef626584a0a2df1b148b78e6aa77715bc4d74e799cf220fa956c3c50c4a4ab2404c31f1012146a9dcc1410da2161a77dc2d91df5344e1d5801f1a254ede2ca8e1aa76b189483453b385ea1ad43b0539b840a4e6a9d8c15303393a661c08e98a75f4e9c90586f8a75b0df41eb534985b24d229d5c56915d94ea676191c725412cd635686af1669078e10281e2938b15ec2be89c4a0d341a49d3c5c10c211e76102879d053938b636c8e2d25ed4e960b483ab18a6216a7ddc16907563eea1b9c37307a94e8e17a8e97840a3a5a9d0d38f07cd31c6638831e8ebb1ebc3ae539f85e209929cec56f1a714e6e17a8f0aa7332fa44dc80fd1ae94e5e30f86eca72b06740cf804301e14ca63539328a72705a47ddd19b18a63eec25253918a7a343a9c7c7210fb503160628118a71b0eec1368f9098230dec608538b86ee30429c4c22508094e1e27f8698a70b1894983538381d208bc19a53819b120b64576537fa68e4df602381a0872b0eac84c816918a60e529bdce9f08a94de6312922aa6ef0dc41eb5375883e181a9b9c1a91d554dc616c8654a6df10dc20247138e2620fa9b6c2d705a605029b5c56f16c94da69b28d96a6cf189435786f2a6cb15bc6a053638952127a1cac169072a12929b0c56f1a794d7e31282d9260d4d761368610a6b71724933535988b6123a9abc2450c0d4d56303825109194d4e2e48404a4cf116c933535185ea0d1a9a7c6191e314d3630c8448a6970dfc0a85349838a0fb294fc619253d4d1e04381a0a68b189432953438036008c21d534180820992646c69d0b92323299fccf30ade341299ec57710954cee11384489bd737ac36341e383c60c7299ccd990a76344299bcd990a7e270a7b3c6af1ecd4cd617a86a906894cae9958cb6a6671a945c8533196fa2dcc29d8b58a65714ec64b53298b8a188c95c5199a6564664994532f86260e6a996c1db033a06b40a5532b9ae6365c29a8d04a65335f42978d0e98431a8c35486a518414c9e2e6821507f94c962e286230c214c8e3248600a643006c0434b6996d215bc2b48b66a63f0c4c1ce49a98a7e14c429d89a89a27059497b49ab935614e42a08d12935726ac29a89c686270c4c18a8024a63b17340fd531b8d521a9c5da531985b20f9a98bc2270809486606e921903914c5620b84a8a627189478a520fa41e12a263fc5c50c6a31fc71253118d7e091c2e48602a61f18645cd4c898d7e3222986cefb0de9397e42e84db1cbd3e4e2c08f92a617189442b885510664594309854b1e294c262c08f14a60f37745c951b78c56194a22fc45f0c0d314e0db91b68b8f18943578b9322d2215c42e8855079e20cc39091650c26183c32a865318a6171c0558e2aa39716043794b07960e15ac572479da3961e72982cd930ae22982981c4d309114c0610286a31e1d20263d788089e1f2e4c6ecd17110ae19d47874a8d8ce62a326accd590ade15a46a74d599bb215ac6ac52ff8c3620f2928c56f19f147de2bd92509a9715bc2b48d4a9abb03540de91f69aa7354c2b585691ab9354e6ed856f1aa52e162c0857b1b8d2da65b4856b17094bde143919a9b8716046e152f3a2de1b12978c5cd042a1352753c6191d4d4bbe35e869894f709142e881fa94a74bbc529856f14f54bbe2b985711ab9357e0538f1294ef0f1453b85a70b360fa477c91ce94ef0f148b1923d10aa167c8b291ce949b29dc2b785711499355e6ab8cad0ae628d26abc56f0ae228ba53bcd570ae629da53ed2ef1abe15cc53e52ef8ade15c452a4d659bf215bc6b252ed93f62dae5b48573140527ee2b7857113f528165b585731409483e30c920ea5cb18d494d920b1c494b865f2856917cd4b7e2b58a48a5bb2f542b58be49b0336042b4856d14b5) (q (ReplayFast.packedGroup 6 0x1d9499f54b789ce1992a5ac6bf0c0d52ce34e86192963465c1ca548ba9162fc2a57c5cd043213520fcc1f90519376e273945c9b7f012c0784b85970a36fc6ed54ada6c60092a55c4e7295319343325487a90e33c2a53c1dd11fa067c36b81af279d52962738668a8f3173485e5387804a059498f4dcf8d824e1a358c6b11b9d08be1179478a9470c1466854a18a7e34da0c8c04b032210ec20c849e831b163c942818d0b6d4a162c780f485cb4324813829521cd0a06172928505014f3e2558004a32f1b641d588fc98e70a441f34c4d989a31cc2b58c4e989b15a42b78c4ca1c31af48cb50df8dca068a85ec61909a93a3686f8e8d2179430e87290fd0526409285fd3cf1b3140860db839ca0371b94333500da01a43848108295218540368068291052e406a806d00d052642fa550c3c507822a82a4fc3c1071950ee2b78ca8967b0ef459e416782ce50ea75dc4fd1d7552761dd9168a18f431c812829721f9526e0268454a50b48549428293059d52661838330a92f4dcc0cd5495860e4e2aa49c417004951d6a3a8c5ca92315dc795548f895a172c20b83fca91b02bc0814997804606bc4cb8004a9172f9c29d8bc88f631ec418e54898f8a1c2c2ab838ca8f30ed4a3c546fa8de2caa475c6af11d5521e64983bd185952162929198a9070f041f453638a0a059c9b1548189521272a3fc0b51ea91e0e950878311d551f60b184b4a8f7139c3374e578d46395c8e954798436519ca3c54578d7e517c34c5447a88e515aa3cc0e3066151de1e08b98991f0ef464749ab882a519a4d4c9a9135551d629d8c44a8e74404866829121d151c666083c118cd51be70b8275192551b63609196a8d7135434a85cb0b9a0cd4a34c0e30049519e184830b0049517e187945ea8cb06d40a75463821a0522a30d159225a1bc48aa545f86220092a2ec64d0cd1516e38087c0a8b3269c29f8d04a8af30fc1e58bc29b7f15f46df539193824e446cb52c7a58e0d62a2ac1a928a706bc0ce545182c6073c0ce5425a84a3302a27c6c10a020c4434c51db89e216048ed5339a67236da431c11310c6149427f8460a3cb1b048f2544d98d24b8c5bf544b82260d5a995c0e5066d2e7e1e083c5173d2eae9958cc093a348ac5d586f488ff136c23f49c787820e2a4cdc3bd133527164e289d10b02271a4eac9d50af2273aa24cc3307962ecaa23c3c517570f045d5544582c6127aa21c3c107164bd437c54418eb221ba05fc0bf01821a625fdc6a317f5471697183c1238950fe17b82f5174539b67368b92a87b0f04889543b8a0a12d2a1cc593022e14b26e7c6a51b9d4cce3638b93266548261e09168965f2cbc1e58b3e9e2b482478a4fab82d23eac0db839ea86f35fc4e185371a2150d66598c970a6e2672a19c1dd11f150c629c942f8ad626baa16c85b1f6a140c254542b8c4a46b2a0ed41d179939f60ee811306de39f2a14c2dd1c55509e29c89bea84b32cc29c899ca84726d429c8d70a8431894a0fc3c522d1505e4108eb2a82b2b542a08974a823342c2a089bca80f15044d953fb95d614e44ba53e19af214e44de53df95d614d456a53dd9a1614d46bc53a5992e14d465953819ae214d468153758d7a180a9b9c1ad02914c866bc89bd0a6e342a93fcd7d138214dc687506588ae123a557c0fd155d3d1e29481b50a452b5e569856b15ad3c3e5ad8ecb8ad62d5a689c5c11d592b9e573856b161930ae35186a918552db61028f0e916305a424f480d8ad62db23e6c6fd1d691c7e0ee85ba8b8f074c2dd45558b82183a1dfc2691c46098a1cbc71f0aaa0efc9b98397283e4fea2aac71f1d960e5c9fd927f283d13e661086c4872f0e5438f93fb09f2155418a83070db21c141d586830dda501c0ef864f061a1f349f082ef272a0e5c20145558db20e5438f8705075613e4341939689f30e5438f870503be4fec1d593732642171c1df880d15f61a8c2e08aed115e22c454b8aa7104e13dc27c86c905de215c42a8403104220cc8b287b907764f7c2aa86f6901b4c8468983950f9b1c140ef83ab101a1f321dfc3950e0a077c1d583be901b508432781df0756433c9ee816127291f363e683bf87b20efa2e3c71f26e64c849fd83871d9620345768af7115e2a5c55385c715f520367a3880c9d970e5438281df07560f647654f479e8e2ccc9ba8bf29e8f1aa48678b7b16fe41947a35375840a1a8c8b7532182d24c829b9c3950e3e077c1d5927f26170dd4427527f8e3e0e5436c90cb8e0a187c46e5065a8164c2c8b74fbb81fa422238fc71f061a0c1c9fd8fbb274a1f345764fbba196505a38fc71f1f7637c238fd38127f61c7c7dd94190b824fec40694151ce920362e0941516e11f365b890cf17c91c7e1ca870107561b6434f86ed101a4dcc38f869f07561b6496786a30d92215c42a836510664594197833118fe1f3496a85cf0d7e091c9ba471f8e021704a08871f15f62a9c56f906522c615dc42b88211d5a49fc56a471f8e3e50862b58bd48e3f17048b192cf10ae215438f883322ca3b0c2a5881b05223d0aa08c5c11b1a34d45f291630e3e215c42a82d110424594756922b1a0618849695373875605a49b9480d998632a44069410a83f2de457a90cf17d9432e2b58b65040a432c5ea541d98f64e9aa0dcaf5260236c2a0ccaed282f15ac56f5415840a3d0aa09c6bf0c05) (ReplayFast.packedGroup 6 0x54e603c897c871b0bf41c6435386aa0d4c03d500380e601c48014f3983ce0a4409d4b03858a3ce2557c97d155e2c0a900c073057a0a4490053778d764ddaa9bc6fd0b75119e08c801900d9107620e846681f303e440a55358c32284a7b5c05300aa0d227acc6531ed6155279ccf391eb154ce375866eaa63496c2ef84f3291954be09c952d81760462a95c3a5093e105c1ed931e9bb3044c0a74a8d9bb219c45464dd99bb21b1aa94c1bb11f13c260518f0900c1549e0ed83b127955496026823090070df41129525065e1bac372880309a95496345869507aa548e37184d4aa170deca85481d8a622072a90d467004a0384198551f882a1102a8ec3ad26160dd40d492b0aa370e9c19a551986ca545e18295158d7e544e12392c6aa2308942e4950f865e1bac26a550d8b9e1174303550b8c320894978918309aa0ccc20d804b01c20092a84c6a50c6a1bca76ac6931daa127a71fce3f0ded541e34b868b0a4d54164ba853f15dd540e9fd8af8a9471a7ca5148158b0e056c9188814aa0318ac73754ff89b610bc74dc6531d36175aa7ec86d10e220cc3908ea10966195aa7dd169295e4c1aa7cc6251c3a15542588652a95f0eeca5754f78c5630f474d8654a7b713149ed54f587ba01ea1acc3bb04660d62a79c71d10e1537e1d694dea9e30eb411294dea9df0f3ca6e54ed86d20ebc1ff54eb85de1c0ca74d34f0f81539e2808528a9cb444c9468c3ca9c717fc24654e186d6076c03d51d986c64762a6fc3631001537605584c5240152e62e087190e5a52e42ec549d8c4a527420182d1260d47ce8f9860ea9b70134a4947838d5e1e0a887c5f1221d39663578e59239d536620680390bc1128e02884a2889f131c208844ea9af168413744a7810a007425354c9a9921f5aa6ac0a300c1534e0b4869707393cb604c8f2ca9a3471c19e54cf9df2520a763c2fd1d8d533611b85f4a99705a43b9c3ab0739133e26781e50ee553263e294c785ee0e32a62c15325a1530e1bf814e9b93372436354c1823a0fa2a5fc11f023a3f4aa5ec2f70bcd52ee17e83bd068952e69d381fd04da0acaa5bc61b0e060bb433354b5810a0aeaa57c2d107fd071e0f281c71ee530c63558c3096a706ec5a95499823a5232995c3b526554c2e1d6930aa7070ed49c14f8f8c3a412203fc09d00fd1ffe30e94ae86e70e9ca4c434f8d761bf41b942778dae3e3c1a791a30009003e13b800e8e2f01c438b434181420d023b9c5f10ee61ffaa59c04b234e03b2a53c03d00d92ffe1d98bfea92f11549788e9ea90b0ecc376547b809610ea41bc8370d8d478617b80d523c12f7650d857317b931c66389482a62f0c4418785c927a23a7c98b945ea8db342c29d8d92a86f418c7ec811f211150c614682b8a66315ec8e741918c3206441da822509aa1a549c1946aa6433cd47f952fb822a11842945025a8be51b273ac10d06b9202e3b3925b0215064630c869d03220edc11082eb0892135415d868d0d2a1a1c4054ddb8b921afc123845e96770ec40ef884e8fa3112426a85cb08751d960d480048bbb094c1b042c786ae093426a81958d2a1a1c1ad41918c3206447538195264e4cec22a85cb28b60b1a0cac6190322115434386950892093412c92c70bba0bbc1688619032211542e5868d089207f4753933b264e1a74163870111fa1d943e880cb01e202ec0ca93630b6e11842bb8f17264249fca1a943718424e0477e8e75286218d45fb47d18c32064422a93272676172c1638701010e40923b2c6190322112412c91188bbb18640c8933b0892096412d84550b964c9c59d82c7a95a42620c8c619058e1c043e8866703221d943264191858e1c0430c87d10cde204433394b3241e469c473869d032236fc0088ddb07c20e14002826904d607bc2ee83170c9a17f434c4ddb8762077c0d14191858e1c0430c87d11022199c31094b3241e469c473869d294e077436f85b70aee376c02581910876008c2e583170d321a8496786f310de21645c993ee9ceb1bcc43687af06464fbc73a93809bb707743808ddaa22315dc2db50fd878a430e1e08b9c8fa30b1c8d387d11022430c6df8701204943961f68cc2a18718641b790c30876172c26a825b1675430e0ee80410096043c0a347d190220b1c38091a70fa2096c12c8b3b1b7e40960e98ddb8b6e06c40cd4b3b8e0207740a78987836a16da429c3c1130d1f4640882ef058e186434e8f1909aa1a3434a86870b9a201412580410096099c1c281dd292d139e36081130a510b1e16384e70eca376a273c2c70eca204427347658c323c642e48247296a089c3e844e78c32239c273822704b210ec20a911923321b0408b852889cf186434e84d50d1a1a5434388050096193427388530cbb4bec0d042c7a34e186447394b30d3a1974a3d83e1296e07f411385dd042a10ec59d8317082a001434c86a1058e4cc45d5933929164ea43c1857701ee5212163c6190cba52cca5b85dd167651ec1f08215044e10ec20a828b0c9e1d94888910d21ca441c03a8057098e0b1c87e881109ce430c8129115013e47fa3b2c25d09ce1d92a5bc69d0c323c6426a868d0d2a1a1c2e68805008252ae1258264a8f71c0ca3d465d8c32239c32e85dd16764264331c49d0362127a32ec6190d3a3c6426a868d0d2a1a1c2e588050082198c32e94aa8cc752dc33184610ecb)))) (q (q (ReplayFast.packedGroup 6 0x1a2c7c44823875e208a8c0c6870d16543a7bcc02300420c5a0acc24705d6098c132836f00760ac40ac828c9e8b08749954b9b8c362e6a4eac4f109364ecc41a860e910728942b88c5c8fc34bcc7594795835e466a2d2cc5b0ada28922cdc59b0b4a46b20b7c3a902de0a0c997416f804a05bc98f458d8ade15cc51444fb87660874159443f87824fd4a4140d185f6034418f442d87825324a41423d9c8a08f47d0431b8dc21b9c337423d88e63e2a0f5c1a9142d029605280a31e89041e0578106830b07940f5831c81af1aa495392a0819b19d418e406782d24a4a01bc0370d3a1a6c34f806713062dbc5be8b750a7e15045b98b5913aa559c5bf8b7b019a2dda033c067006e4eec033853f0d364d94033c067006e35cc34d8d97136e1504a2c95671b22035c067839310ae1a746c78d370b7e1a6c6cb86a5126224cc7609171085a0c6c10085e10e1615ac2f24067806e061403389a70d3a26e44d78439085e3dfa033c12d0242019c01b80cb047a00ec722423d8dd2068c0d38ea8830b00dc34e869b13aa06144d989b9138226fcab389bb138603362df80cd17250616090812b1d52069c77740d983be16da069c40f0b1a005c3f084fb0ad610c2066c85522ca217438e867b0d023cf48f884450aee148a033c0370d3a19ec34f86811d8a019c3ca80d9025655ac2a0853f019a035451e8a5b2ace275452f8a6714c616fc1c9862b10ba3c5438e85771e7a111429140cdaad60ce434f869d1d8a23144fe88c316b22dcc06980cd2ace3d7c5bb836916fe4ccc35285bf1696215c42e886110421c7439e83e913aa2dec3158c3d1e7a3b042fa840b038d036601b869f130600dc033896d0f2a3de4ab389a7048e220c440956b01a2036419c869f0d3a3b1454682010bd21a7433d950d1e3e08f43c285a308563dfc21f8047030a39a27bcc03712da220c440956b01a2036434f869d1d8a26ec35285bf0d8e215c4108c3d1d820c6c100870b0ada276620784fb002d241e75689ae8f2b00dc34f86830dd2241c3ca8983166604840958ea91dde06a40d6839d1ee22dfc1e58b42920f25b4090812b142a1a0c3748ea91dde06b40d4839d1ee2299c1e58a248f2b00dc06a813c8a8710e47bf413d8ae626ba033c69f1366295c06a8b6e80c7105c2204037806e0dfc7af4037806e04f403380630f2a1a7421f84171ebe046c12f814504ae04fc7c58f971e923bbc78f8ea900ea131c15f925680c704f448380631efe11dc2748fa080c700dc09e8d01192e3d7c33d868104be051409f8f492afa3bba01bc13d023600dc722958113b23ddc031872f0d9a3e842d285429eef11ec23e8f7893b304f4722958113b23d3623d8f7e93b304f47228907006e046c031872f0d9a150c2cc84ec8f470b3415f8f4c8e6f130c270444f88ea10e47bb40378d3a00ac01b8e30827b04f42278736898313043d1444f80d6032c0a48eef089e05d40d68ecc8a431594246444f823611a40358e450056018c397867d0e52489c0658149279627642908f8b091a113c7cb91810ac9276606589d914ad1cde0358e45027a11a408d802b00c61cbc33e94d70e6e3b34015846900c61cac8fc80b101b9535e0d88eef1cd206049e5cfad29ae3bba844c4811efd04f603580cb211204f28c0c69d0dd2105c8c084410aba4df209ec69b0d3a1a7c6be8d7516de2a3401a806b08d2046c7228f5f00c604f43948ea9248e5232483c6e90dc255e49e589072aed4f2e0f093caaaef55e4abb95852af21a0c37486e12af60e740eb9588aaf7561cabd5589836216daac3cd7f2b0a561c1b78f5eab0f4e945cf8f70ab0b55e437081d72b0706dc2db55818d3a10e2abdc69b1af955e6abd9578aaff1aa441b55798d36466406586e92ae64f2c7778bab0cf61a04abc81111e9255f629383e5036e3dc2abdc11b08d201ac722802b00c61ca4923957b034e5234754557b80d63bbc0658149022206d47d685a11ae555e608890892ae6097c0a555778dc255be0eb956eaaeb16cc0d585baaae355ccab847958d3a1e52718c4391c6155ce33d86810356069c29355718dc255be2c985b6a7db4fb46c7556d9b2214fc4dd556b8d361a7cab4cb7d1382035453255678cf61a0422d8f46a697076c9a55565a73a363a844c67b0d02044429381ab029109fe22d827e93b34dcc84449d58dc2241e271890711f127164e289d513b1558e35f8360aac30bdc13a83909bd717143118deaaabf0e044115279877a457c1f3826d24f1156e16894b8895f108c2ad84aeaabb0814546555b85060e82aacc61d04563c62aabc2212aab187426a5025a04a0092aa9c6190cc95546131826500d60e12810c1b120411dee1f282c10ef5553e36b86ec8a371ab428d86f6aa9b15ac5255219815e4862aa5c6a31c3955261e582fd0715551e3128610aa8b3ce49d34e2986ca20020cdc19b1c520672844c6e9033912e635e93572a1a0092219c02f081a12e42198099813201825a2d15f077a2d12757c3691ca3091c131475f8eb21d7c1a38e4d8cee14726e4cef91d391cde39b8eaf0302393239bc17b02ea394203fcdc90cb100ce01982970e6e01fa0e5c1cb0f5319f43d44eff9dfe04bc0919088aa8748c40ad49f18ad627c2081c0b50205550605a815aaa7f0ec40cf553d85260af416f4451890247ea208c411098e1142a9dc4930939) (q (ReplayFast.packedGroup 6 0xd828f0c6a323c15346a688f10a8fb163caee477d857a1df2a35c17529054b0e8bf8f1695470f044344aa195422a8a952d2850b1e4912916c3c1298d487e1c6838b0206487c79751eb8d161a4434b81f68a3313c42c08518a0070f2c4e94f698796473a5fec6a90d462ff26f9cb851be53d16355947c8c5f07143174b538d5a4b0a04ec09d2a791b6e1d7955e8d631864a7543978baa0e5a231c67f08c51a1638292a481b31c1406c466589863da21e4c6bd2b350a069168280859f0dec7a240998052026215bc6bd2a190a8636186b084ef01bc80140038d1a1a1430086dd0db6199424286030dae12ac00281b309c6116c2cb83c90eca0adc222800304ee47ac167860d069a2d4c1505439876a51aa9c3c3ab270d501e27e8662a4ff0ebca1852738d4e4ae27aec0531eb90636372818c9d771b5c75d46b18d461ac289ac6c1287144cea03927e9fd31874939475b8eb652324c8c99104d13f9e2428fde9fc3075403d4fdf8286529a66ecfdf19ba11d4238846d1fc13f7e7f48fdf08f611dc7f34fdfa26611f47ef4fe99fd244d2231c6870d2a1a34231443d882a10f2317d48325d2571216ac2d50c5e1952afcc621262157de1de95eeab3b03f4ace4e778d3a39daafac3b71735392e1d88e4aabe7172499155f1849207ea1eac6fd07a957be17e8e66abdb06dc4324ddd9bba1b1a9d8c0cb2761450e2359142abd7091c92555e98c564fcaaf3c62b0d5639e2af2c3830ac5578e39e940c9e1b1a747864fbb8a723eeaaf0d2e92905450e2df85f29fd33fa48a155df8c3a0ebc174925eabbb13a42d9484585b218ac42291f0abb708147854a8f9be6055454755d9abb2384431a8e14abb318943158e0cabaf384c70c86231c2d51f62e286350be916562ca947c8ba3174414655d585760ac41d4828c909f0ebc95881a9109d53ce2df91f129e63cf246ec70511b939e673c86529d3718ac74d5407abaa14d4a0355d5934e14e468055d38c56444ca7985f4aba303f41a455cfa3ae2b0a569c56f15a557361d5816925ed2c0e0f48b02ab970cbc34583d4a39347241a255c98c564c1aae3c2fd0e15033610288210f5e03342ec405180a6014409a55c58a7e474a37bc3c10d46571437b886910ea169c39e94828f97396443688750f5e1f1439e87cb067957162bb859f01ea054c21647cba9061f2ca4f55c3825636eaae0c0d514614cbe37d932eab7f006c00f80ecab7b03a40718f6cab77297c4dd80d516ed56e63828ebeab6f18949d34e4b86d6392aadacb9f196556ce62381c5185d329e1de83cb194d56c61c48f388087067c021819cab5f09d49925237818248da727c6111c9e0e2a3aec0d502621d748e14463883e118a10dc5050a06086a6fecb851bf956b62c8947cab5701ac13555a986f64caaad3c4dd0ca50c8641087af06421762114c0e90451525e0749486a677525c97888491d3e4cea8e3d2a1238e48aaad2c7030c360bb433755a38766519c19a4a19875a28629b7c5c926dd47661d694df009247621b3c30506ce039c1994867860a0d9c43355a1837a3b5aacfc3b70339567636581310e46217aab7c6e52add566e2e7845d0c01200626a86eb10014796182836723c956663518d8cab2f116c77853a1a7421952acac3b3043a38a2114c229290d4b9e0d98524a18309d4873503b94c603545bd501f94b203545b84f5b9eb640ec29f8d72930b4b9c4c2500fa182408c8078291203d50de37186eb07fd40ee7ad8d7c9fff0e942004fc79ffe27027e0d4371f8240ec0968fc69f83049c0908fc09fff3ffc4db55938d121a5c1ad5591889617e2432c705076221927f4ccdd08f23fa27e7c61b09d13a6e2df8e9a9e670b147994eff9dfe3f3a513c3b30616038c51354858d3e5212ac7c6230ca5563630e83fcab0b0eacac2558b814e47faac4c3470a1e473a04bd54925a209f404b815a9caf0f2c17e80fd0a72395aac3c2752a914aa68e983c510c247bc39e862125520f9aac2d02110b555ee30e82211e314e46262873ea1c7029c9c8477b83021dea862c3b10805430686090e3052a4312860c29705264302a8dc3ad23b1521e183951aa8b348cc11c5391858649d283ec36f00f53fb61468ee3050d3f8e050812f00bd3da623587ec83ef07dc14644af895e05b2799c0731e65072e0ae83e50395337666e8fe308e644e266ec46b08de3fb2669d39128b2150429d89b69473334c2b68a38974b186c17584fa87270e4c95e957a956732e41e08c5e9547306466e83bd19052a865508bbb079630e2550c3c507822e924cdc99b15462acc1e58ad093372a8455883bd1581214e42990fd133626924c8cf6904d5214e42989909f9f42cc7e7812720f9511ea239486aafb458c60c50fda1fa5122abdc5bf0bed49661d49258aaf3541457c557782220532758c97513de035454b479f822e3ac23c5c0a3024e1e2a3bfc0a70f3d1d3e3a7877eaad73ecc7c585f11e3d559e02380638d3a018a079c04b01e526260eb85b690a7214c4c4550f93ca0fa25d1c3c1078a2e8a7cac6fb1f2951de1e29476a9af2fcc63483bd1985532646e83b101dd52ae5e3857314214fd62b98d3aa797120422a53b3a69e52aa9b2c2d9168946fe8b191bf22bd4cce0558f389b933724761504f852a0a4c827532f85d6199a98fc68b0d2a180292bc275168931c617b8c709f13) (ReplayFast.packedGroup 6 0x420484783e5210d302e2788cb498131b5c34c8b8b8a0a2e2a5dbc1dd2b3d2e2e28180248847108ca514b6b8ae634fa253c4a70a4d2cf63638857106637741488610858b20844198eb3096e3a8213ec6a51bd507a60f482c504f92cde1d98e92965b1a4c9039265093929e653c8a510ae2356a547c50f020529f66e18df894e712c43074a39a2c6459c91548259d7a20949924a3580821102511c3550495285e88e910f21ad28362b98d42941715cc69949f793162f8c29c8bf0935b1414076480ba09e3fe2299c5091352347429989ac8e3f1b8c38f47c3abb2575a3c8c07300de405a1c4c61d07121ffc74f478b8f22444a2c6c9a9139a345429e8dc68b131a2c34a8602871b07f497142a78b7e3ab20e6d1c907d105ee17583b70dd608844fb904882eb0ef43e195c482ab51dc624410787821c42013c0270b1a0edc6c040278b1a14241db83b30b32041c2c48cef02f60a9c1de8027039a05d43c58a0d0f8a0e340aa8a59077a28343e2838d01621ebc950803505fa202c2a68dc890171b940dd812b0b6e03742bb87491cb2491ca4c478b839a299c28481752ade288a0bacb7f077a166450687c5071a27f40aac6a902aa05d480f843f1b9254f472341cd8dca14244058db72ad2046c0e6842d1b921e2c2a68a72839b0ef417e8599037616dc2bb8ec31dfa396443680a729321f1492d838d0eea1e2c0e4402782f6162415383bd05fa0ea4083802719de163428483b707660734405831f0f5a1ebc8b287b924861f5c8af838d1f4a2a3c3578c7113a23b0c47592f909a20b24092947e839b05ec2c482a70b1a1b941db83b3039a282a506c6e50fae21b41f48aa31e21282e35483bd2afe1b1c0dd885710aa16dc3e291650aee0e347888a0b02aa2e32504d21f068d280e11082eb269a27de3ff85652ba9073635482fd23bd05ee2c483b3004e0ea41db858d19de07340bd8a090aee27dc50194d1143a15b46044a0393ee28545018bf102ea4bd2504c6e50b6e06ec4fb8a1514072f940aa842c93ef2cdc2b689f693f7164c3cf49859f86049c81e47a98dca54ca013d56f004d1e2e0aa8d8a8e230fa49748b9287130e2422a40278b1a009c96746ef946a299a1c9c9c314ce03545bf402787660edc0838589054e1bbc01395690d460e4c2bb83c123c621d439e94830256060c4b64393876e0eccab486c10dca16dc08b81a90a4a541c8c78361088a08cc12395572b760e4c7624027854e16241e083b3076e163408386ef01de1b0419c86e50e2215dc2db89fb022e06a43cf9507142e410c81e83610a0213fc12b8253048600947e1905d004e1e2a388c7a913061c444fe480b971615b450447a9a9a22704a688c71037a2992388c3c1037a15b45c594cf23c51bbe3728e428b130ebc1db858d0ab328c42b68573195511862308f16894f069c2db4389909208b422442ad8ffe4dea083d56f020d0a9e2c683a9076e16920e6cba10ada28320bdcc0b0ada287a0afc0a705be1ea40e6410ba34e03ca083c59307660edc077810b14fa163428483a9075e1ba436f86e513f616cc2db81a70352057c2c48071020e423472e8053016a040c25382a7055a15948c9912521d2433488f81e729b1041e36f86e9075e0ea408589fb0dca16cc1db85b7034e06a41d9858d14fa057c2c4918f2a0e1494077885306721b041b08dcf0ab2041c8ab907502f640cc25382a7229643dc3068984820f163428483b70de241e484b817b015e041c81b8753094e0a9c918914f21f60e2476e4589a31e541c29290a9214e1bc442990ad0d820d846e785598bfe1184271864a82bf1b942db81a9037603bc0af90a9214e411437786f101aa162421f8b4a82bf1b942db81a70a4a06a4077850902be055480f906b07820f2c5db8e431405057e2c4906b207e156405a8c3702be0f14405458981aa2d0a2acd0750ab2468c838410b94fa16642c68509076e0ecc1d483af0dca2cb42c989fb0b6e069c0d489c301aa03bc51c904520d640fc83a85a5077a055408587110b112cb653e858d076615b45c64a7d876e0ecc4fe83a90b1a0edc1d783b314ce25b45188a7d19de2992551c1bb222129f62d286a30d92215c3d7833d249a2a8c2a6901e946b15b46c64a2f8ada362a514d2df14b1280e518899d169630cc8f08cc093f71b94922458d8dca4a942c647cb878a0f0459646f7967a2d1a2c6ced1075e0ea41db83b30b1a29f44fd857114a6289437b8a308b1b0ecc1db8b6b07520edc2c68a030d820ebc76883a9076e29f42a38509196e365c5f38ba30f9615dc07a81530edd288e06a89c294075774af08a03075e0edc6ab4a0394060edc1d992ec94070ea41db8a030ae2288a501c4fd140612d42bb83b714523c441e082f725ea21b443a87af0e7a0c7c1f4817514b528a61db83a90b1b16346274a0382a657f42bb95e12bba0ebc1d483b70766280c2b88573145e28a465b4a2f87662dca514d2f5189d280e5178a03145228d497acf1125ea48b2517c56f145e27f4511c56f0dee288aafec1ad2bf713f429355e19da20edc52955dd876e29f253cc56f0ae629e2ae2c3bd07193b46ae286b909fa4a142c78ed0ab8b0edc931559ba2ca3892825d04b297e4202721c3711c85557e65d863519794936926922caa7b13443ad47cb9b321f2c5f3550dabc2474a3e5c3bd05fa1f2c76154eb84ae))) (q (ReplayFast.packedGroup 6 0x346a48ac1c11a22245499f4a45a666194a48ac2e9218a0eec99749138c4a569a487c37f26f5242e30f95b891630dfc3b74893860e0dd45ff41c1979222c44878d110d522e4c42a886122ca1cf44858893122a244c6518b61148a0f149158ec316da3a741f384d103824efa449cc971726218439e88550f72459442b87af0d520f149158ec31e762f3438883e709a22de406b91c3266a060c4498d5e921734844858c9e921f22c49528717179222c46888cfb1726218439e83c522d21894388940d05b22b5452181bd2376269a485c3c522d2189468f48b19216341c6888bc90e2e243c0b483ab0d522e4c42b88331932328c64d83bb11620e7c249826d1036328264dcb9310aa45945e68ca0993321548b2885710661ebc1d58ec30aee216c7d78fb50d2e09b424993d7103651540658c51a3862de2487c17318a22e4c42a87b922ca1aa41e2922b1d86134464c8d1716b6243c79d80d725b64cd416e8f12993334347658b9310aa45941e293310f72215c3d786a9151a4b6c8e188eb0e22082416e811d2431242e6838717221e05a44854c519d7a326a485c81d276e4f541cb481d87563f1c0db82288e2f15ec68746c98b1e57ea319c7010b6d15ee2bd91c88b4f08cc31093748af74cfc2bd86331792344462295270b4e44cc2c980d88b4f41c462845a183ba068c792924e8af72f2435481551a22311448585a11756327462886c9103a15dc2bd88571932326c3e28ec701e916860b98d050c5e207438b8d010b42169c6e445a18aee16842bd817524d6340a7a8c26d0c360edc93e490b988a18cc1f0815517923444683890b192d24362db858f25b1242e48587010b320bf40b98b59121a046c0ee85b70aee396477e8dc929a24ea40538209243124365ac8385134e3d447a98f2515aa08148678783024a1ec238bc2fd22c6314451c950d1ca6215c43084d10f8a1cf4aa4949f25f20af438b490b8e0205cc8f18c970b320bf4486890b1a16269c2e0947f293239640928dc8a933395c38085990d5215dc2db81bb19e610fc72381750ad6134407c547f9cae0bf4354916318a228e4a86885709a218f40e194892771478e1da81dd01ca06740a992d10e7621d488891e2a8ef1894a34c27520d1504e07e85811cb11c5e0538716a71f502c14895b6a18b1c140ef90c49d0b0dd459b46339a1e18cc8e4476f8e0a3a12319cc45271e05cc6888d07179234345ac83cb17261dbc546930123ba39bc79588570a9a080405886330c4a1f1404b47698ed24cd29c7d38f1a1d4f561da919928d244ca9c7d38f23913cce1e582fd0d4628e48b1834b10ae21544308c510f8a1ee439e84d12a920d1497c80a71e654e3e1da910f282651dc9c793d519a6076c07283770346484c0a85477a82631140b9910f0a8e055468886a31792325c17e957f1cde2e4c79585a709a2215c42a87c522ca1ee49689589102a0d1aa34c0e503ba0672a09cc45221e504c68891d310ae21543e2916517920f2c96891cf02a615dc07a84b51a021a5c72b938b134d504e0aa8d0d1a2245e4685455b8c4a156a9ead38f059e334a9c7d37b01b20ddc2c79132a6fb21b45e6537babda0362997d0711e55205605a881497a71b1c5c986a917a54bd66888d0d192e2b54653c2d9281905560aa8baf02aa329c617415582aa0ef4a3b8bd28ebb06f43ae415b877a056a892c1b1073928ee8928a3aa5d309d49d352df8aa6206a67dccfb148928fe0de8f4e947728fc2b58a3a99ef16f46044c4384ea206a5e5ca110ada2f2a520ca410ae615c467b4a41948215bc51d4a21944215cc6214cfb8ae633ea523c573148d4a9651692998ae63252941c56b1a313af62b58c94988f3af462348098d6a20225aecc950ade327256ccb5d2aba2b6292dcb5d0ade2d5a773c2451dcd49360e78150a48b0b646ee5231ab7e0cd290fc1d1218947867928396a39328f42b98cf2a3770c1c1bd8bfea34713f4ad64015837a035400a519383fa39aa8b3c2fd0b82056e13a8e4e80270bf4ae283bd1ca60fa405a817902b6004c2ba5157a1062a928a7d0831731452e0fe95a88ab71c842ad8654a24f186c99751258ae615b467a510f99e615ac68148b18756534c45850fb8d2e22c287bc8e7093943ae4209370845308a4858458d9e9e4e3c9b845338a661632866c6eb299142c67d7885b05062e2a856c0e928d1429e380929884930924a094e5f9cbe1b127fdc705237537166e28ffaa13f14e4ace509786ee0eb4843c70503c21002221c703088541d638283b1250541c62bb80d8a09f03548ef480981fa0bd440450458e0239da821c1532b8940fe31193708fcf0eac3f3503da4661ca4a6a4bb18b1e2ec281bc2f50d5e0f14915886d10de4fcc3d7875913ca0d1a812c69d0c3a16c2811c4b3174d31ce1de8c7322bd407e29c81bd2b39406635286231bb9405e30e9278a00f0edc30e92389f8f0c1c9eb4f5b8e023d6a7e1c1fd07993d6e30d94849dbb09b45d24ed180964df275ec56f1885031e06393469d27188c539ca730ca5397689891270c1a43aa0f7c5cd03de1352721d3d515dd37ae37085b280f301e47fc4dc3a27e451c23591509b2f01bc03a900682ef42c48118177213d362e1d4839a8d1f1b042948f170d1e1a5c6384bfd8d4e2ff26adc07300de01d480c4d158c363982638cdcf2049313e7ad8fc69893) (q (ReplayFast.packedGroup 6 0x3cfc57d563b935e14e46994525a50a205c2c78524aa43074c2db540faa42007ca0756398aee387a832c2ff1dd92146035885120ca1102b1bcdad1b6a2bdcac38c64a9930894b18837b06660cbc07094c8ac6b18d451c563392c620a44ae56318d2a0c241858e9f271158be1ba83ad0d3e0874174889317fe47ac159562d927e549c6da562b88b2123278bd3231e2e06d4903562983c2425c0d994c2ac4f17241bd961d2712544421a9466ac4b088c0738a18ac470a0c0fd52eb8e0a4baab10d60119855876113936ea84f13f42c78e1ea6b3509c6bd4a35a6b21af422d961d1469587e5f3853f131528a651485730ada34d20a8c1e102a156961d782e911612fe635386a917f155460a880bb029d550e344869326453b9e1418ee6a3ef3cbc1a38179016a550c3c2504988b612e253ed1f714f93fa6175861b2af608848248fe92aa24574ad2848704c9587620c8f46aaa355448ae82b2ac37123c2488459088149069208264a96b006c10894b4ac33165484c561798be58565f48d9d15e23cfc65c4bf78d4a2fda9f5c4e327d53fc699d80211fe1584694092a92bf94dae18a83a7044a4bdc05e9486a49b0c1c63f499185de2642292c1ad24ca1492665d36b16e53106035837b01ca49324d2cbf329ae269457d8db11e7e31a24d2cbc519963104af789a4a187512495490c2a7d32fa49548cb897734fa45f34ba3973e088c109833096a742fc5a986f12c224fa45d18bb8ac27074484c56119d865802b07c1df11f1583627f8f46ac170ed4b03833501d2582691b8f46ac0f1a5c7a34b9f876a203c19b80e928cd2d4ea248b9f16a62e8a198c3b5215a519c19852e7836e4b9a95dc70325764ac213fc6bd04fd58165068a66ac03580456256038d7a116c9ab92f7035a06c429255ff860e56261d383cd2b1257fab00cc332b0e32f2affc307074e0f34151839aa4630c2491855ab86fe56aaafecbd50ae62852acbc6bd2b2d35461129439217a1a549c14caf8766186c5d2821d05d6457415d826504c60dec01d4bf78d4e1aa45fb4a038c36280a538c0810fa115962b282ba8f2b1e541cd4a51995e29442b58a70995f15cc2b68d50946f32bc2b98a36abf70894ad44be18076099250fcbe10ae6287a5eccbd90ad6300261ccacb19ae561c61c55ed882a57ca5b5cb6b14c557869a183b5060e57760b092f6abb30dd49bd4ef9878a503477c8bccabaf0f145e655d589a621aaadcc0ef1ff1569e3d687b92351567629a8a0b9416295aac5cbe70ae228527c8c3a71f2256260d791a4aadf06448e45527878a28e4a938868aa7f0f14834553d8a6a35d22d0c69f18220ed407295a90d221682883c3e11542441aa9dc275237d54ce4dc8d751cae317aa93c63d2a4d0f2632483c8aa4f458c430873d1472134491e958b281946ee34f821d23760dec5d291eb065d54361f081d5261553661bd869f0db20c1c1e683730426088c0708f6d13d5534e2a089b8a9a315ac57654cf876e3c329d5d21303452c1e9d58b069a0b043468282510299011602280490345117e2e48ef1082a117a838c2f120e135266ca853b1a1929b66a4857314d95326375933aa9472e2c24e53118c924c42a4fc2251c5152661749074a8ff0c341d58c7e9a43205c9328d20a8c7365429f89bea8b70e54931542f844e085401254058aee54ea9facf190dc64d4c2dd84812be50ab630e82aca7d71c04a5453d9876a23f2854c56d0ae63532849c1a7130d40ce035836f04d53fc69b190989e5b3bfc4e290331fe2424c79690a8a7af31642988c5ca7ab037ca3152fb8d824bea859c1a502953f667ec9063025242ca230c5cb08c14efe2b58d82a36746cc05f538d85d6186ca2d53418db2478268bcd171ae91cd639a8a5ca67b35dc29c89baa383138c38095748f57138c8e087ab10a14cc69fa8a5ea5df46cca274ea59d4a1f9a952c04b088149f61d283d927b129f653e8dd683a307441d8816324d7010c043953e8b2b13f42ca525183a21002927d3eb1b1d406e375901aa43342b40d151e38ae615ac52c42499eda092401250cfa85e26d2542ca8507d141c602693409fff260c29c8b6e9a2b0e5c6d1496d85d6345209ec13d12d93d4e6bf853913853c4e0d9814e9d974eec4db4ec78f4e0b8a75ecd950ade34fa752c82f1ded39d618683d925ae4a4a56dc24715b6099a690c58f1d49347e1ec8ffe9a3716442db4d178a7226e2682c3111ce933ee1b48ca387ba2192650c1ad06c1327e99e849c993b0f048f7436d87b20da41b64b619eda302256dd3d1048e1afc034945f258d2b6618292c686cf088c1b34ad386ea0dcc18391a10426088c449869f0db248dc4f593e72b7a038464c49eba46e4bba48ac70503c2527246ec26d2a8d12c627f93e6838312c46838d1111ba070456d930116c1070646e8d110962341c0e0891513d615cc56a930116ad24565699301122a496a569c91515a62b624f5c9f9260227aa64dc85522ca215c41995b7271a2f3264cc307074a46841ba8223234a0dcc5e9c0bd01d9237699f84b10e2e07048e486d911ba077ca02910e922b077c38286a3265e16ec1dd84d3218a0b4403f44b1922a33ec48a8d1117a621743908857106620841478d070e2e0e1c2588a4399f215cc52144b18d4618949f18e1d1cd656dc2aa86550ca613140f380ab096224247154b6da4a2) (ReplayFast.packedGroup 6 0xc1435f8365048e0d7434f8115278e4f4a0bfc97b0bd21b0c0e0855317fa05fc31788a7075a22c4a4a898d0d8a263c48a9268931f293464d9304931b0eb44c68c409163229c1d6862f17fa263c362885d0e4222c44cac3ad06f6498c072932c931f2c1c4c6c91527b9229e4538307182247da453c62f114e36324bbd66917d9229e29a8d5717c518be5fe88a70c5e0eb414d86c510ae2174410872112ee22c638288b103c2425c1688659036e486a4bbcd6524c636c4485d1932b51229e1bd83cd03fa0a6c3628857104236c47358da28c5f33ac14dc5351afd05fe2a9897b0d86070434f85e90c5e05fc14d88a712162ff43628ab110c21cf44bb8bbf131e304c55683971e9e06f450d497790ba1c843128c9b17764dc455548a78d86070414d8a3f2bb2326214dcbfd0a6a15044e789c91396326c5c9417f97fa1b0c0e089770d8a21543dc817f114e0eb41ba870526f60a6c5688bdc914f2ff44bb86c510c21cf465389a312ee329cb34417f92ee33ac1ba8db117e60eb45fe86c510ae1f143a688a702fd0a6e8bc94af281505fe3828dcd13be2c6464180fd05fa09d47298391077621941ff8a8105a205fc14d49778a6a15044e78995131a25dc4e489cb05fa0f2c13a86250b82393a317c55312f617a44d4862f072a326451f8ab12b1518be5fe86c510aa1ee442b883314ee18bc1f18abb17da2fa4a0595b722de0a445534abb95762b46b2d89bc95772914a994a7799d60eb41ba8d651b622fcc453cbfd22de35fc4e181fd1f7654b419b462f97fa1b14430873d10aa459465388a7181e263c5df862f1751229e4538cd51992400c61d48a79e6629dc6478aba8aa7229c56885529b1b3c5c5f68ca7a3a6215c41986a322f21894a058aa113364e9c16d916f05b209d479c4ad195a2536465386a31aae2fa45ce8aa717da2ecc1e094769aaf1a8c6ab8cbd15ea46346474d578d4618946ab941f18662b14a2494689aaf2a848b44ca7a9b231a46d88afb17e609d49b28cc315a30eb4b1290971aae11749734553914e25ec36181c10bd2154c5698ad1147e2ac45f483971cad2ac68e986a31562326c8e988610e7a21743908cbd15ea50848b04ab1a3a6218439e8ab1162a329c66b4a3f97e61aa436288610e7a368c1cb89c3147e330a568c541282a50444e1899d13160b643518ef88aa72b447b083ad06ea154c8e9937b10ae20844198d8d17ba2a9c5f4938f1cd536368e988570f8a4dec38283e31b1a29146318a6125a215b40a992851b0d3636a7d86251b39154e5f986a90d8a215c3e288331b4636c46348afb05fa09d440d83910926154c40b8d8c9ec333ac8e988610e7a3d8470289a39752268c5564f6199d63c5e8e988572cca59a2675cbf30d521b1442b88612cca1cf45938c8f19d5395e5ee8e05acc22a9a568c541282a534ca08898b1326270c13a86a907964ed2453c97b0d86070434f88a724c60ed460880e52b521a4418593d308ba2b440ed81a309ca10e49098cdc95a31b0c5684b078d864ce429d9475291651b431283cb1b1e459c57748a78d7a498c58383751746008c22e88a6960f498c1ca83b512f61b0c669869f0e0e597c5834c399e6630e26acc22300960cda620c6c3233130665f2856d14292c1e86592e1160e1aa4362885710c21f14419873d1832356496f8c3313264d2462e4c19997246fc60c4c2788ba583260ccc7d0ad231d24bdd51912f5036e85590772172036c7f94b018b76313a4bdcf6112f65764580806b160b03949a54b0186ea1b0cb2b911892f73d84620897a95a31c1c9cb497b9ec21b0c4bd84b917fa2b444fb839718322eec555940918252b4656893fb072e2c6458a964115952b4656893e1072e1b147028cd710c20b64af14ad1a7f20e5cb214ab1ac8232e225cc307076a116cb258223234a3e440b281f3097125ee3618f1712f627dc568899b155a45e45584ad197fa1b0c4fb86c510c21cf4b308c271752268e5df897f85b24be24bdcbfd1346266c9fd86c510aa1ee44bf917916022afc72b897a92ff2b44560897f2bee2c124d1cbfd2cce4f8436288610e7a323c61d89a31992395c6754c8f85b20f9ca068c8eacd336c46318f331979599e5fe93f90d8a215cb32c7c52c7a5904b1053f98d8650949fc8f52acc70f048bc566197664d7c5f9565f8dae4e5a96fc2fd1e7e09d41c892df196959765628ab715d657dc4ba50cb960e356413a8c4c948b1aa4362885d0e42215c419916f0b8245e4312940b2a8e0f2c5224f61a3ee0dd49318f612195596e6318d792cb30f2caf75657989e595622d86bd26ae229ab29ccbd1936330a9e1c307074e446484a952f035a4f0a51fca67147e2beaa10d40d0ca228e2726c0fd1c9a399aa07cd7901fa26f28fbd5fd24d24a04a1096049817302c6594f178d7a116c78b4d5786f6519ca074883ab1636046ab88830d52151c1de82fd0d8e55fc42b88550f8a1ee48af95c523ee52eab28c4eb0911593e11082e904d5031e36e8699017e031ab26c593231d592e22d86bd26ae582ab11c2452c455926a208bccac8f2fb45998aa72ac22e72b22c5952589590e65c9609ac82368a453d60706ea468445382232c1159063128a38a6c34d846c9563fa15a091414481faab2f58c41128f190dd60cd436e961d0b921a74acb824513d53aae2db81b11d5558f66d88c691986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b3c96c8821060210a496285d71c3a19d45f68d79137a0f14a098d8686031164ade84ab0662109c3448606852b039caca821d02fe521c34f830701fe525c07195bd059654b436c83b32af61b0c8999095052a186c1758f25057620742cb803b013645547f990b90246271214ac4390d8644cc89f81c1273210bc14a8bd485971b644f58ee727cd03fe073821d02fe521c1d982cb0c360bac07f42cb81ce05fc449959504fd03fe07f82ba852b26bc07e8d3282ff039c10e83b30d3e05fcb1783751d0a468417486e323d63a5404d840682ff039caca829502fe2ffc18482cb060209fa193cc4f22310c065ff830117450a560bf80e7043a0a5435e845b26ae3d1c3498607247e094c12b8e952c161482165c28d17490a5614a817f01ce565410e828f063217a436183e1064e12245d2896d247e313c165448981ce08741d983352b2a2ff414783190bd21b1c13f885522ca0fac19882ca87d72ff436193591ea627dc9f095d728490cc612282572c5642b2193c0e72b2a2ff41f0829502fe0874147869f063217a436191eb174a1b1c13f885522ca0c9c2c482cb0c423d4c4fb922b28490c9e193821d04a63a5404095a306031164157c649263d0a5607395952af63a0c08c842902fe1b0c5fe8295174a25b491f8c4f07d50a56073959517fa55ec7418119085205fc10e83b30d861b1c13f885710aa20848b28295066a012c2208459055e0fac3028f5313ee5094310941e855f08741d983350096110420b84192b2a0f847418119085248fc12984fb1d2a1b8c157818f093e4b3c96c9099189216dc9cc85771d663b0c5f64295ab2a09fc34f91eb0c920a52165d0db225a434489f81e5059600e41058f65020905fe0739595076608741808489166e05fc5ff8309079209fc074833082ff1b0c0bf45c7885e26ba244c0e72af60ecc10e830108725654361857b12f61b2c13f88550f7212242e3833501d2038cade83c9004a091432493748b8f087434f91eb064e0f24a338081009e097c74a448987c210e489f912d10a62a84a6b842f2b6a512462595f717a90fae1f0909521b644b419f8aa10fc24742180c61b05d6490401d82ba852b1a5434586030c02094c4d580811d29039e07385c9044a4e2478c86eb052a0dec8c083372c4e51ec20a8f1d269e192214ac0e7044a17249c48295290e012c18091a72bc203b2180c0e7044a4d3c14a830723da521c78c86eb293e1b8c2e49389086a09fc1ca90ad048a192430284810b8d0a560738225269e17249c4829506ea283c8f69181009626acaf9429581ce089478c86eb293e0f84361934f0b924e241809343051609fc1f5913321a244b487c899b052a204481a43eb9e321bac9a786bd2bda51ec21d80470cb90c060738225269e3c64375949f04fe17249c48435044a3c6437596312c7e0cd213fd1f716d505fe899911881cf54640bf830106f6039c1d692b107b60dec1d6950d2561039e180837b2bfe0c041bd817f01ce16840e7c3e12c0a4a041f595fc81cf0c041f085e90d86039c5fe88832b5207f40e79199225a2a848b78976839f56a411180e5076a0dec0359347035a073c0a340e786020dec2f480e70d8615ec1f08439217e2ee41f58bab1319039e035837b2aee1af422d935701ce48dc13f43eb878a4422180c17f2a3a05fc34f85e90d8622c438083eb0db20e9c2448bfd0dda269427186610cb644cc88191590d8a21a4161885710aa4f0c41088330f724e648f09269250257f48e4863b078a0c0491e49a58db21c044e5886927d24784b0848699a2a5812244c8b102fe0fac36c869f091219a45c98857104221a448389a323c249a494085c1027a3ab452495fd078a56824d1c7351a724edc9df4907a822534c2a085c1120d21a68e493b7221d19a6b0293b7259d0fae0bf88b10bd227241f08bfd0d860fac27191330af610e4362912d131a215c4d18aa087d72ff438089cb0d8a215c43087c50e7a269486191ef0c42273c43486690aee0b442dc81bb07d62eca4e7d2a92c01269642a87b910ae1f144d249cb8d8650947a989f70b660f14a4849c98bd21224361857b087225ec4c68bf317d2474c42b89a390422f542178eb317d926361f086a90d8a215c3e2963d131a58041e28f332242263e2178c4a931b30e462f497b87c2534c2a08853135e10bc890448988b6138c51a84888603029c7358eb3105200e46af842b068a0d0c17f830100a64892458d45b0bd21b0c4419619189e2ff41f086c5225a215c42a87c522ca2d4a25cd0b907ca44b20bfc8b10972321c0bf8b6a922b425c0db8684916312e40bf891517f20dec6cf8dad0b821b1c8b8885703fa1f141e688b0922b12e40bf94d912f512e6a8c817f0bd230ac25c93590d8a215c3e2891511623264aec898c922b30ac9ac86c510ae20ccb1988610e7a21543dc8915131e0e5c7048e01182a33644ed8dcb147248f41e2940d01fa18ec0e18e6720ca0d0a4c7d359114e28da48acc2b26b2245225cc17f18561b0c25c8ad32caa07042a98915922a1b1225cc17f0d8625ec1d38307131e12e40e08553072e367a4c7c6c3146e580c0e08553114f298c5f788a7078a36d24c6c39514f125ee61586c7122b215c3e288b1ac6e2fba453d5a1137d18be65f8bef1b5a2bdca9d8c648aa715044df429b853634420bfd51902fd0d762a089c2822b) (ReplayFast.packedGroup 6 0x36c6ce89bd197a35e46d28c3d2bee07f46318397290e2984065901e81b7014407d89bd281e18dc06d40fb80a218040738cbd08d22fdc362885f0e4621543dc885d0e421c7442b8821043a367449e89bd1af23694afb85bf18c6521c065829512da36b416a8819187a00e4099844d0c5a17ca06dc9bd083a35e2028c0db00a2180407380fb0a3e1b0c0c895fc81f71804073805101b6147c65784cb17ee1b1442a880710ba1c7442b88211316234c46a8be317d22fac553916f0b8210ac939844b040e07fc31c85f704721e142d184f501f61472265c4cb2955147e5e48be317d64ca45f744cb8af60e5c5e7420d96662fa4aae8aa6823f0894061c61d09aa1a5410640518186458c42e872110ae20cc41080db0c02039c02884fb0cb61ea2028c60101b61fbc0288619044a162485e91190b9604f43e8947b0c6e010483b811f1fe5014606184cb0fde180407380db22c6215442b88610e7a217c3918807106620843548735027a4cc48e49263145245bc689842b0a3e151c02847ef81b61b0c0c884cb0c02039c34f80c322c6215440387b910ae1f1435480db10761fbc4dc8d751b36585462f92c5089625ec1dd8e4c8fdf1aa43f787e0907715ec6839341267d132e30080e701b60ecc10e861b05d62e9415d826d00760d342658f5b24c5132e1d9861b057600ec1a6916310ae20cc26592ab0b8a184431a90be8fdf458c42a87b910ae1f1436183970e2e597479f898e8baf175c5ac40db8186180407380db2bfa2fac2e28bf70d8a2174390885710661fbc5f7903f154e18345f48bd51d261f823f7cbf7076a1b1442b883317aa1fbc553856b17722f9438086d71cee2fa43f08397096e310c5ce47ef92da15bc5f342df8c4a2fca06dc0db0186458c42e872110ae20cc410860101ce0b7c27d46d384161b4c3f744fb9af635dc2e2903f04fa4064575826d05a213ec699861d1d263acc6ba4813a6d64cea16fc6010186036c505883b18b20c1c40982df1ae9204e41d8c59102634ca41dd53b237e3b7457548138d3e1b648f0856f1ae50d2e5b78aeb1ce23cfcaae8a5718b235d430c919681b7030c8b1885d0e42215c41988210c02039c06d834b0f5326ec4df85c5207e09f480c897504da0b4427d89af0c3a3a4c75989b8869726ec09e834b0c320894b18820c86970ed4354916310ba1c742c585750b8a21548b28857106626e41a58f1b2b8e0bcc4c98c7f13850d2e35487e122de00e48b188610e7a21543dc88570f8a13bc33b84f309e226d43d48993077a57141a591bf04f20f9c1a380a71eb91ea61839584897331944bd8d8881b703f43008319018611a488c9095035a06cca9781a70972036c12f91028b1318648c140c38d86030c3d48589175e2ed498d86c510ba1c745de85c508964ae42fb862104661194710458981ce16223d4ccb3133a030c32dc0fd083a18de84a952f08ce069c83b8ff3025242e220ec41d08ce3eea061c0c317650b7e1128619041b4e0ca1c40c38cb632cc30080c326360b7c65d82250baa0c6498d86c510ba1c8438e8cbf041a434216fccbb197e32e4362885d0e3a171431185f500aa1c84ac79019015609f42c5920122dd08362e2857504fa188c80c958f03ce2cf405582df1e52083220ecfbb2a5a069c7ec40c38c6e25b427180c3083a089430c90bd0d1a4a04265c69f27b1030e380931b0d8a215c3d786c3070a3d7c265861925e2204c061899c89971b0c1c284cb01862b1c663955d1699132e4c089a12aba25ca061c0fd211604640d681b3036a54b406184cb0746419c41d95c1134918de3619119070a10741128619230610dc3d49095139650e431b47a9844a42f434a861923060c6423481ad2a5e069c06d8335090e097c3d449c9940618365138388883b4c6c3628857104232ec20e84291d6632e220eccb30d8644641c2913f26361b1442e871d0aea0b842e289c9088a10742f9914d0c1a43e42659095139703f44ce49c9891a097c12e92132206434481a829715890b8618c864f051e08741758ba521a2440c8ae803905c2436c3d382352529204e5638813232e30d414590c0938b188c75084b30ca526965bc898115262cfc07e82752116132c87346378c6e28ca4cfc99f0ae615b46a2499faa9a29a2409c99f169a39c451946378ae23312099c0fd213e04cc0e184a28b17171431b844d0be515d62e286392999132e948811880a307f441481bd2b420fb402883c30996266ca4389a515c1147e2e285991496112c07e92730a3e147431a86370a92162c409857489970b5c148881b274e132c63649a58196427a4c6c6232286563a230c5c908c1070636181c08af71b0c2bd45198d5a1462434c6df10d125ee1d58fc68db71bfc36d497780424d8a458c0711b2d224e31194fc910702dca9841c780aa071a3afc6b50ebd072e05381ca90d31b948664811a67a36a2244c48915f108be1178b9e8baf344c5b2442b8856170c2eb465b81ce18063618589870a4462290c70125fd122656a853b15dd0cc652d853114ad0c064ce8541192d0a566c98bed137a071484f40ff932614e462c40e781ce03fc14a82cb876646ea14ac0e701fe0b3c14a95a524c50a56073959501fe0b3c13f417f837a3a7207fc0e72af608740bf948701fe0c1cade9623215a0a5434f949701c60b2c1e688932b2a20745fe86c710ae)) (q (ReplayFast.packedGroup 6 0x10764e4819080071aa41f5879700a220ec3db85410d8e21548b286c30d3e000c290841d1b3e575c6d140038e2e31a41e2922b179a188431a8c6518c2000c792441d8f2e1aa470e86c710ae20cc2e083eb00a220ec3db885522ca2174390869f076e0c1c29080e7083a36ac8cf922a8f6f014429f8c5d060e014429f86c710aa459442b8833076e039c6c88c7f1b311e5e4ce86c300a20faca1283010a7e32dc332860d1971199635486c710ae330c2e0866518665124ae38e6f1e5613bcb1c955e8ccb1a7c2909653197d0fae3cb89830cca1e5c35486c710c21cf442a87b910ae1f143d783b702e60bd495091c31ed607f43d489b90c3a49e44c980510f2e1aa436388570f5e470c0b982f5254221543dc8f6b0f5226e434e8ecb22ca14841f58e1b219d1ea601a86c710ae20cc2e088291c3a080438580b3081e1edc6dd47978d52199436388550f72215c3d780511076204c3cb869d00a2199435486c710ae1ebc42a87b90f52459429083eb1c36229c5bf95d716f5229e35486c710aa1ee442b87af10bf470c09088eb259d1ea629f8b73238604844758d988f2f0144332883b0d521b1c42a87b910ae1ebc36183850f2e1ea4409c813168520ee35486c710aa1ee417e83bd068e0494abf4813a386048409588eb1c8e31a23d4c6a90d8e21548b286d90f523ffc70d8b7116fe0f147618bcd0aee2dec5b2816d1e4a126c7ab47a98d521b1c430873d10aa1ee442b87af05ea4a848e181fd024204ac1a483ed04660b4413147978a7e14e435486c710ae1ebc9f68b73126624c42e08e1d22e20bd48e1803904021c2c06794a10ad62762332c66513390b8617a82e08ccb014429f828f0d520c0447a88f3196e25b465f8cc30d8e189442e93071e2a45a439086648cb71b5c7ad460188ba3d1a27cc97702d24e5208fd5c11339034e9628e1b18bd01460698bed01a657f40698051023e38145f7411f80a2180407380d3023e0a3c27c885d0e4221548b287971842196c5f78beb173a50f45f94797919a233c5e086d31789196e5f78be919362fca028c7970c020ed438080511f5239da028c0d30c021e5c3f7805101ce2a9c5f58be9173a1b2c13a885710664e9c31a8bf280a3014430087970fde034c32d87a88fdf1a7c79285210dae1f961f093ce8f530e5c70d8bd88f2f034c5dc46d38c4a502c8bc93130ccb4f6c32940d38cca034c934466581a601442ca8df08cb7089485e85cb0c324bc48c1881328f6521a31cd1b301d9034e30080e701a6132c06992808aa32724657444da07626fa069c0d30d521b1442e87210aa21804073811f089a59042f1444d889a154430080e70b1118de6d58d110c463a2c6a1462d93ca23aa2f1cafb207e36aa2c4cdb52c6a369a2a8c6a90d8a21548b2885710661f14069860101ce0ed408f8cc32c42493465d454f958a32fc65d95af1865147e322911a889b034c30c8d510c010b8617e8b3e85ab00e4311827d2b1e17cc0f386d30cc9034e02882d522c6215c3e280d32c2a268c62f40d381a6039c16a82e1089a133e07384cbac0a58d4998444da2c6215c3e28397089a58d4b1e444d95e63cfc63042e199721aa4362885705c20e5c94042e18f8a588216ac0d301ce1aa416a844d22c6217438e87210e6a1f8417084cb099e229cb20898d1b55133e8b18857106620a442e83b3051e193c175861b2972581431a89392a4d0b868b180e70d5245bc3f082e104fd113616a80d301ce1aa465c8a310d8a215c410844d08af325c6898ca8889b215c4108e6b1d6600e442e8721197611a41708cbf1f1a563c2b687e485ab034c073805105aa113426584cf1372115c6c791a32589133e8b1885d0e421c7442b882107661aa43f08d131a76263469f82eb0c3652e431a8d4289973424b1a8d10889b034c07382d5089a26e422b8d8f12da58246cf44579db20f146d1444da2c62174390885710660a3c07386a90b8220a48b787e105c258b4b208d431d2636aa20ecc7f1a863a4c6da42e188d2215c419885d043a0ecc1758ba50c3609b48ae94b91036098c1328621081a3ee424290db099e451a16ac6a9197232ec2e086c510ae217441088330e3a1c84759857519520b847498cbe81b71a2cb03845728cd034e35480510d8a215c42a88610f5e1ee439e80d301b60b545ba89b92386368c475811d1d390b5635486c510aa1ee442b88330f8a1ebc41085091d6639ac14a8983152e3cfc5a1839713fa06f491e8b7e852b4a8c09940db99722b149518b4a81a71aa436288570f5e014406d80d3052a2dd48e196451d890a5628486a90d8a215c4108e6b1d660a3c42a87b910661f143d785d7026700e441485c10d520bd48e18201104e3dac20780b30bc617843cb85e50a9e15442aa881b2b8a0b2497e40d381b61aa436288570f5e1b0c1c280d316ea470c762939d258a363c70d910681a711a435486c510aa1ee442b88330f5e208428485c110523acc73580d3199625b407dcb7b2c822dfa069c0390d520bd48e18201104e3dac05980d281b71aa43628857104232e46548d13192e036c4b68cbf148a330a06dc56f196d014606d805117d9036e0288d7900a218040738bf70d8a215406d91650f7208944de8cbd1b4a57dc63194870196427c0de8a6101c6525c42490bd1b5a3cec6d840db8c02039c5fb80510d8a21543dc88571042) (q (ReplayFast.packedGroup 6 0x1b0c1db8295099710740c842958d863fa48cc40fb814e1f3a05ac0b5259202d413f820d01ae07f405a80d1269e132a05ac003041a034414a80b501f61b0c218d433032102d614a800303ba05cc2cc80d10baa1aa410686c710ae1ebc08d91c30196107421884fb0aa202d4054c6a90d8e21543dc82f51ed6218439e885d0e42215c3a68a2b1e9e4dc48b080a90c52189c3e740b58d521b1c42b87af2386032c0b980b515be3bdca6845519a7e18bc2b58ef71b1113ee35486c710ae1ebc8e180cb083a2174390957b0b12590431b4295852a083475e9641217d0a5614a9262816b02d455b42959996034406b81fd28f210c484c8977052912f662e856f18950a5674f934c816b035c35486c710ae1ebc8e1803505ea21543dc87c52a760ef4ae291bf068e02d40f3820f0e9e0372068c20d0006034414a84b98d521b1c42a916525922dbc29a8b59097250cc5bd937916fd12e65b7853116e50a5635486c710ae1ebc08d80172386493c0658133083a1cd2099d53d1a0d03461068003097212f496480138236166439a86a90d8e215c3d791c301ae00d442a87b905ea3dac430873d10661f142e087e110520a549d18201104e15cc068856d030604cc27980131dae177c1e187930fee4bf49d393bd103512f625e8b75097a12e4001820d09f650cc07d44fb8d521b1c42b88210bad12f600184b90d52083436388570f5e470c065811b02e60a5400181dd0d52083436388570f8a4b1425e8ef7176e410c62f44bd8d521b1c42b87c5258a3bdcb0b44b989724bb425c820d0006046c5269177052912e6ab28173041a000c08d8ccb052b1aa48b787e100721b1c42b88331052170442a87b90f8a1ebc17a91c30402209c7b5829509e613d43de445798be54ec578420d841a4a021f5d50b044a1a5485e420d8326000c1f595fb0d5208342188ca9274a325c65f8cc30c4a397a218c6c303210836354841d041a2d2a1f5c00303261aa41f5841d274a4bcc22b8cb8883b077480281ad033a1b944c343eb8d52032c0728f2316950d2e1e5917885ab1f8c3a4422babf6000a0c9d43b196d014635486c510ae2084485400380062fb400189bd0006014465e8a61037a55fc1e28db080a3064c028853f000632f46c9883b18c6386c6f8420d81963c8a0c9c0510a7235e4001c0031316000c02886c30a8208344fb8bb32c3e2f2460c858f09fa2fcc70f819317d5083602880030d8627dc2ca92dc83272e4c42a916510ae20cc31a929b109645a4249854b102e4972069cb9317d21a8c70e885d0e4208345ea896d09764d145f7400381a604f406980030d5201440c986c710ae21543e2916505aa08ac4ba8f3f1326229c36c83ab208908ae028800301a6064c35486c710c21cf442b8833104225d44dc80171c3a39ac115898285ab1aa436388570f8a1b0cabc83951e7e264a115c4bd135d064e4ce80d380a2150406981930456472435486c710c21cf4b02827f2a523a72115c6a90d8e218439e853f14b606f474e8d9883274a04069c0510a82000c35486c30d8e218439e80d30326064497a419385aa014400186a90d8e21548b2853f10761074069819310c21cf4115834b189631a41f0856b078a3a745e6952909710d2e70d8669245618d4310935b25a908ae35486c710aa1ee442b87af00a220ec4098e1b10be10c20c9c0d30d3a000c028853f05aa20ec20e86a90d8e218439e853901fe064c183938307562bac699856b284625dc4bd816910920eec8d290bd07ce0b649ac41938a722bac35486c710c21cf442b87c50f5e3ffc1a591c304564d62069c0510d52000c29c853f05aa20ec0c9841d07d61aa436388610e7a21548b2885710662084069955d1c3a39ac21884bd1a86312c91586351c36039c96a44bd8ad612dc40d829107ce50341dd94d712f64972218cb65168615ac70d8b70883b0e5462e43ebaa0a2adc70d941883271b1c42e872110ae20cc41086c322662bac6b98d1701fe557470e8e6b07562dbc0fe8d3301ce0c1c19a84bb097a13ec27188f9032640c216ac0510a7e000c35486c3284a32dc36388570f8a588470d92d8845704ac7a740038456000c09e422b87d60b5420e80510a8214e400186a90d8e215c42e8855104220cc3909165250220ec21880e70aa213ec1158d091a1a3cec68844318d521b1c430873d144a06f4abf8e9d29ad08ae115861d290e4cecaab80bb2c990b56028854100061aa436388610e7a10c416a8a3d02fe344216ac05108621aa436388610e7a107429c83eb00060b540de8e9d14190b56363885d0e421c7418c828f14ba170470e917101ce25b452f82d514c510c620e805107d61b0c18094250cca32e220ec0510a7e000c52d857329410fae00183eb0279005e35486c710ae1ebc8e180d7006a21543dc82f51ed620cc2e088291c3a08043d4870b01a215cc2b6840f0bc2005c2f287090a6a10c21f5c00300a20fac35486c710c21cf420e89fd037a3a745bf441d8d521b1c42a87b910ae1ebc17a91df1ce204844758a6687d71aa45a58a3105ea413a001c6a90d860fac3cb86c710aa459400187b7083a229a3dbc7b70d521b1c42b882100a20fac46687ef120e0702466c7b700061e5c35486c710aa45944b688a79386575c4df47b79d96000e3cb86a90d8e21548b286c300a20fac2a08003083a183468695d71a21) (ReplayFast.packedGroup 6 0x4c2a299c5c9191a1b7422a452f8a5e14ca2a0d159099f1504267452f935214ba332c705175916ae8ad8db285cf42e47f981232129017605182e70b56017231bd3dd1b5d0de61bc86c30c6e179689985e48c7b1194990463b8042007407642df90ba1c7416f463786f20ddc3619119122a4662317cea31cd500a601580291ff115067ba85408b433cd4793447388e6454a29ec6251cf114be2d0853d0a5e27322d0c9d70a6e371a298d159220619448a844278d2a109a1bcc5310b42179489983790ac518a66be80fd17e117961ba91188bc30de429545a186ea14ac52945419a4e34c2298c5310a824a222c4c27515f1156e5178a648a830eb41bb876f0e0a572c12d96288a6314c452944d989b235b2298c3770a55149627291148a3f3694a728db089f71f0c28f44cf9a5634b2265c6c102261b2222bcf7d0a8228ea218c6d71e190fae95e86c685bf28ec16f84570862132c1f5917b0ada2952265cd450ada292a22bc56b0ae629d4534917b14dd10c68548a4e87d7355467a917b1a990ef696689ee8663171431a884b0a1a17ca170c2e10ae627c2170c9ed0ada2b8a16fc6a72b3215b4aa642d599a23db4a2b40d38d4a1a8c6d540178c36005a028d29b280a212a00bc2eb048e2f8415d4013a45a51ac19e40038006004c5f640038026014400180d3002e57f496e81dd0b1e205c59685b7262a1b8c22a42cb8b1e205c27e84ca852b07f414e40d3802657f400b805100061b0c21880030026014400b8bb301a62f8c5f78aa70d4e0b6416f8ddc81a74b7436b869d1e4a2ff45f986c710ba2154390916517de009e31282952625005e001801300a2009c00b80d3143e306440b84931726215c419929b01ce2faa069c2cf0661005e00995fd00262fa400b8027804e004c5f440278006004c02880d30b82046cafe817303ba2fcc3518b9322e2215c42e87af0f8a20cc96e85471c360b2c013858f102e13f42db849324ca1b8c380929b243a156c60e40d380a2004c5ea8be30d4e38742178bc901a62fca00bc003002e17048a5917085972a9c5998b9d2c8e080c19e80b105aa037207dc1fd151901460098bb8802f039c5fb4013802e014400986a9000632f436388570f8a49a40ee80e5076a0b2c821819c802f004c5bc82f50d52477c0658051002e17540018cbd01f649a4165c1dd1be209fe77b8c6281f71aa436388570f5e4a84430873d0f8a31cc07d4017802649a413f800300a2005c198427f802e004c5bc941b1b3908ae1e5911281f71aa436388610e7a215c3e280d705ea477c01a83bd22be1df41f34017802e004c9344017802634f400b86a90d8e215c001805100261ebc07d8bb70d521b1c42b87c502a65714009818d8ad6318c0b48d8681f7032c0728c5080a3004c9b04017997a004e115801300a2000c00b833104fd014611580030026005c2d084fb07d6115a009c01304fe004c11580510006046c07d822b00a2000c00b92d903ba1aa470d818d102e0b847de81a30196477c5a5401380a2000c11586a9099e149427d86c710aa459400992c905964a7c06b44fba502133e115870100a2000c35481dd0b6e15dc2c784fb0d8e21548b285308597478c6a192711a75005e00b827f002e133c028822b0006046c07dc1730d521b1c430873d10aa459442b87c50b320b2c96783c524564de4a0687110c7a18ec4a080fa802f005c001822b0d8610c450140178b1209fc00182cf002d162600b822b0cb61c0430d869f290a14843f24017899e08ac00180130006014411584cf002e046c0b986a90d8e218439e885522ca215c41987c50b320b2c96292cf10520f149159379281a1c4431e863b01f724fc07d42cb9c364a1482182ca802f133c115805100061624009c11b0e6a4b2400b80128b131c0435486c710aa45940ee85b70aee163c298cec3259d133e940822b00a24b6440b92650b1e000c27e921d09261aa427d86c710ae20cc65f8ea1099e339227dc1dd0e022432267c85522ca21743908625052a4d9a265d265243912e62178c96852b15dcaea8652815302a484c422ba4c6586402840a992ee0e22028c22b000602a40288331052a0fac13f420d947614d44cf405184560144354820d0d8e215c3e28e431e7e498c1ca93d6852b08ac02880a9041a000c14a833108af0dec35486c710ae1f1439a85c122e207f41e684570ae62b7c79f8c4a88af27bc79f8a248663077407283b503460cc40ce42958d52493c2e0917103fa56a4931422b84560a5413f42cb98ca4de4634422b81520b2c001405180a202a4267820c80a302a41da805100060774072819d035a068c14a921306f6051a028d26300a208ac05440518152083400184b924c60e54028845689730a549314331a4264dca14ac003059e02a205acb590a6a2dba054c0a9016a083425c800281a3311429a8c58815302a413f800301a202d4054829506621076ace91c88663035c0fe934f0f550a5619885731a6e14c469940a9852a05cc354820d0d8e215c3d791c30196035c0fe80b501a2000c08d84cb0b32107427d855101524f7a2a8cd7b0a6a343227dc41d03ba18741db8a710345132e35486c710ae1f14265839509f5132e361861d1fe2466214ac6a9041a1b1c42b87af2386032c05a80d100061b0c14a84cb0c321a74a5886a90d8e215c3e284fb9c863cfc9eb42958196)))) (q (q (ReplayFast.packedGroup 6 0xdec1be83ad076a000c2f0944707c20624413833501d2038c8248119084e0bc48969503284a073c16c86292109109e22e842717f627a2413c0db1f121164178946700d20992401c6bd08b63d1c246804b246d1f8ea398aaf211917863fb87e289ff000c27f85e11c0e2c5c60b8e0b19b63bec91547f7874e0c1c1ca81d30efa008c3fb8709290e0c1c1d38fe7204216d23fbc0db273d1f8e06d83a7060e1df4011837b290e1e5c0c447ab8b824f123cbd5bf25ee2f4c034939e8f271e4c09781251f911e4e7e8812720fd1df60f987948477116caa1823a8e931a2c22d96068e2b198c51446cfa1b241ac8808fdd21d200ac81e8f2e8d23074c0cf41898312008c1bd869100760eb41da94a703a6068a1d6c02301b60df41d64691887213a4011837d0f261df22f0ccdb182e0f1470544ff89fe381a2bcca1d0ae62f7a276c9e308ba41a44ee445d93c6279c31289e88313008c1bd837d01b613b412f825d0af20ed42f083e100761a7c6698fdf066a1a5c348868b08ba4344881903503120a5c4cd457981b6008c1be837b09da09742f083e119a615e489645e1a94e521a2d5c7970e923f12276c02306fa0dec27645a18fc61eaa2c4d1c124c5158600895748a8312a433141cfa6b236ca011c023076a0e9c0e7451f8006156a22eccd322590f5e1eb8c548047178422e830717fe0f3406d80230ac6000c1098471ab9a4fba22ec0db07c21f84884442793c626644ee89e928d225f220dc00327dd008e2f08023060e2ffc1ca40238bc22e8c011882701b60f8420d883b0d9e1adc88590bf255618d49b043d799622f7c5748f3f1ad50cbe2df85f318461762194cdaf0b12319a08ac7f7233e4732011c0db07c20f5c20d8023043a0cbc2a040238046045420a84212712036c41383e105160ca406d83d70836000c9b4832f03fa200a20dc0db0fc10f5e08a8421082a4e2406d83e108b2117427280030ac21c5c8cc94470b5644a208ac83b022a0f5c5ff411588e217844138427083620ec01080231d3e1064214811501b60f8414593ad0d16203c0fe87e10a3e39746ce451f8a3e207c8b28715217e4aac9b080512131147e707851f1b59106e213841b01b6000c41391e726d1109e08a842717fe209c011828b0b41200e85f8ebd29ca4aaa2d0cf8126c111c606d83e1022a00142f08003104e168420d884b10a2200cafd94470f8611c2428c4390b41212e06d869f23ce4c7ca88870717fe4e5a2d0c0db09ca0f843f085a1267d109e34b842688e3334c8974115822a11c2194c3291b3d11c620b84e508e24cfa2d0d1230b4244aa41dc0db10250f5e34593ac865f0cbc34583d6904f036c40987810ac2192a409c00326d11fde6da91851b6111c66e187f7227611c489b47f788ee11b48a247ef85b253da3f5c3c517e11f966d986251b6d19963328da08f57138c42887aa8fc701ac271961a839f036c0e747e1a1fa535a3dbc0030f86384c671922b183d19a60da8e1e8ccb10bc6a044dda2b613722f0d2630ac61782300c0db0005178606d83ac8a83000c32285408b7329f46f285691bf1168623591208af34a04a6b83c52bf915063e1910a875b000c944437593e615b458740db81b60dd41d69097022201ac0f08f1289ff382c3128e02875b265406d437987fe09341ab434d8e6a2dac99894e52c09036e06d83ad06ea07643324329a73a0ca206dc0db043a584c93143379ac6378a167c4590f1e4d52155d3ed256a55b2117cd690ae62a0a0fbcb851bfa37cc2bc8dd481b70dd4747868b1c6e036c1934115882e594206dc375075a044419b8e8f24c603a406d4111822a04441bc83ad06ea07dc3b7825b26f60cdc7478f6f0b26541a0fbce2300da00f419b411586ea04520c4c1f7056104569318111075a04540ed80e5059e4eaa08acba3003a01b4088c3750b724dec08885b9190e04548eb834c822b16e40888375060a0de4360869f022a546c5d1930b09fe3b6c0c4849f2131045608894f10222476418283790d8216e41ba869f0fd6537c6438ba3022a107c8eb864519a616842a041118b720dd49bd85b906ea044411783ad06f245d41ba8379055608943db42ab8d7a1802088c375075a0aac95d85b906ea0de42f081db01ca04440a345e186ea0de471d84ed99a61782155c2ef055616e41ba938b06f238ec669911885570aac3344329981a31f46fa8b1318de37e2155c329060e1a2c2dc837506f20eb41118e3709da076c15581a28cd30bbc33447a9885e2b7a3a7c42f1a6d19a61ba85b9101e1a2c1d6837926560f3471b84ed8d161a5c38b8cd31e8e13b43d4874e8b73498c33492630e0a0dd41d685b903b2101a2dcc37906ea498c3f083f50e0a16e23f0c705075a1f822dcc4e90b2616e23f0c1d9080111ce8a484731fe91ede74782670612092a3d4cd5913550d36669834c8cc316ec33084e880bb0b0402e4797a09604a409190408b43168499045e189ca10e42f044b1a1c212c401247938e9e1e4c23d84771fdd1e4e7f2847d22751796a0a8af88bc31d3c3be43798bca0dd42f08379075a0cdc12d8793080e01ec86f81b3029600ea3c9c1db1c4517962f0837901ca03a403645e18bc20de458285e48efb0704687474fa27e454423c8ff289bb34bc67e84dd1a391d26a5f8fca8e13192430246c9a5260f640d6835685bf0b7c362466983b2) (q (ReplayFast.packedGroup 6 0x32f207cc11526e22adc579943d15f503d643381b7035e03d2074c3650c01030e39a92b52661021606d80850186008c1be8003288d0216300822f00461804042837d17e10216042802307920eb41be860102e604640f2859902fe0bf407c81bb01d218cc2bb858f1cb203f46be40f985fa1abc1f481751b9210fc3ec854d09a21d64af780f9068d05fe01180c306fa1804633411980460dec1be86011381038e09283e88187036c01186d9010a0df434f8003075a030c792881d1aa5030e04283ad072a1c040e98c530b6d0216011837b06fa036c07182250006021470a89e719da30a470c86af0186324408c87c3245610fc4368875037a1f1439e8a8b2b0e0ed480b8b288233324461486af0b9255ec59495870f8e1cec3ac88752bee52ec4e885a71ba5030e08c80c3055e0c9208cc0e3044a521c18383a700460df406d8003010a33b470c8c2906f6279c70a86450f86384491585c510da20cc08c935d0615046691588750e7a21b441983c51c2a2ca430893f304da0f9c0de919b05220a4c545818f2021030e184820a810b036c071802306fa05fc061827b010a07ec08c4085844a0ecc30e860d1f1e1ffc21b8085286109ee06d800300460df407180c302fe511cabd811904f6565c19a8bfb15f23bec4e840c381b6008c1be817f01c608941d6832d01860462196c0db02fe038c112802306fa0cdc1d680c303f7000ca23827b065a444c43a873d03f60f9a19bc0e301b6008c1be800302fe511cabd811904f60cd46d78af905b20f9c3eb87db0faa1f14390916507ae195c9bc84db17a10cd63128dae84f7000c6748bc3096218943578fcc82ff036c001802306fa038c0f2817f04f6183415787c31b6e0c1c1d380031b521fac35586f510da21d4419873d26322c94574932525ca09b424d919b02d22c42157c0e3044a18343fb427b81b6000c011837d1b6e036c001802306fa05fc15780db00460df40f2817f0612000c3e1832d0fd6036c001837d04f50cb60018c1f0f6e2c7c1e28efa8613038c1128307074e4d4cabd93432bb905fe0bf80db000608be011837d1b6d05fe117832501c607941129487060e0e9c011837b06fa036c918817f049610dc184432581c60894a438307074e008c1bd80db2af61df43cb422f83ca038c1129487060e0e9c06d802306f60df41058325009605fe0018bd3073a466c1dd826d045e444c436887510661cf49928c2513c605fc54343258046082c1d380e3044a0dec918824b0613008c1bd83a701c60894a43830701b61a7c9c491830d261a1c30e8e2d17a600f49cf427b8d56444c73c88710e424dc456e84db15d108be001822e8417038c112948700460deca59935283cb036c011800306fa3302071c0e301b6000c011837d0f8607941f094470c8a44c20f2c0e301b6000c011837d0f860dec13d830b04da079470a8e111c0e33b46148e190d5654fa0f2c0db00460df41bd80e304f60c2c136828f00061f0c18c83091c2e384c4b58e0b12d233c461685c5274e4924359883510661d543b18841187a15d42f985f52b1e195401c84c303ca0b74105873f0ef10c2606d802306fa0dec071827b061609b41478307074e000c3e18309064a0cd4157832d078a15e2196c6ab20d213b4196878a866b307c70686af2a7d0c967018dff182e17149bc920b2a8d0c2e183925886130e1c0018ce919c6336c5e18903120a0c244368871104220cc3908c3d264a563c9998654861331fc88991f110660f3c420958f29ba195213dc307074e000c3e184ff04f6385470889e719da30a470c86ab27e60f140de9069151609b4a00919a84f713fc001827b1c2e384c5958cf1207e21041628d6e84f70c1c1d380030f8608ec001827b27264fba13dc22f04f62a1c50e89f526f246ac81f427b95f227040de858c8477000c660421da3564dc20fdc2d915f10626998862b16d503a6011837d27dd038e06d802306fa000c6db8189075a038c1e480e90d161a54184830b26460ecc22c80250102074c90c40e9875a038c10e83b3066a03a41e4823b03f6110420c95ac83f707ec0118189091a095c384423b81b6008c1be841a83f7036c0c4802306fa0c941d680e3043a0ecc19a95bd0792000ca23823b08b242b412281fb04da0cdcad6827a8793008c1be883a866f1a4c344923f0e950cb60de8a86864b038c06d800300460df41d682af903a4fba13dc33717f636bc83486251b6508ee07183b3043a062435e845b26ae09ec19a83c9047509ee22d82ae84770624071821d0766116c35e935704761d2419a8f6f1005038e06d80030312008c1be837b01c611741f0944704f6109c06d837d06f611a42f4832d04ba09641278cdf064912c60018ce917862b3cac38c3e864b176c367427b81b6008c1be800308ba511c071825d07c209ec08c8325049e088c10981fd09fe12c40c445dbaa0650940e782d90c3e4172258c69f08b6412425886050a0216f4310845b243a12342bb84290df24a342ed445d8046038c192832b05461e521e4c3c9215904660018b2b192638646788c2d28de4d92071c3ad076a036c011837d00061784a2383e103120dec22e824504a6095c0f980e3066a0c2c3a48119084e1f8ca819425039e261416c861f825a3f5a071c27b076a1a7c07190ad1006046422c84270fc6123c62787930c3e16c222ec0db0046) (ReplayFast.packedGroup 6 0x42620c6c4e91ff501fe109823f031a1aa40018ffb09a63b3c03f82d1218a0eec99792ce831b063411f821300060ec438281df01b2163c48793e103d24d620c6c23f0d3a063430e82810006523c75c80050c920b7e17483f28503063410983b70c3a1a7407a8002831b084c00181df0e0a0ec411f86a90d8a215c3e287af00460abc76782812386063406592cf298a06720c6c3b110ae1ebc8e180cb259e0674a4e818d1a790a061d88b790502527440642af84260744001423f842608fc1d88002855718742e68849010249fa0b7c1691daa563421b8435216206dc0b74281971252745c6427ba93a2d8a11fc6190d3a23f434690bc81e75544079422f9a86552462542258776398a111c0f51451084e0018213269a42f4a3c82ef0886172c9d98041090e10ea109d26316d6000cb0292690c4a2e4c78a885d0aee1c84910420d80464b22105c29115c9057e16083e502bd07ee0e985b483d71bb40d181dd0e0d05d62a98d0c823336c466185e31b6903e6365885522ca217439088571066046407c817483d352747a941e58e02553a0bfd1d310aa45945149269193e4cc208bc35d1a2103d6382954e81d3212460440e58c323982070c567250e07a206dc56f15bd03061da80e503b60ddc50c84070ff2068a042c6a905fa38d2028ca5709e22962011c0e10046545c042402381c203a402880e100460c1c5ff83cd042611c4060402381c2008c9bb80e10046014406d93691a424fba06dc05126d21a7c06d805101c2008caca830501820ed4a4f8c871c52084c66f80f52382330427d95031b66204416c8c671a8236bc6db8893287903d607a93ef03f64da207ac4392266039c19490f081db1aec1ea40e9a6ee008a073c6651a1d0306070802326ee0302070c36501090306944805180a2036caca800280a3039c02882250c020d94a4f86eb01820ff43438693060a203c5148ed501ea4b5a060c051044a18041b288db293e1b7c182880f0d3e030407094c9009620149a1868929261c52060c051044a18041b288db00960c1440791f5293e1b9437583cd06721b0c06d863b29662f4cadf80ed0516030405d8541230220041ad81a90c9a03a4a5490a7090e4b0c627817e81d30bc4135900f0ac2121cabc853106e9030e405904c80a3039c074860100a20c14ac440518d3e1804182811703fa084c11180510186321c0f281fb03d507960f2956d27da426461e8ebb295a207c85f93610842481c8b285772a11079636081e503f609ec96241fb9d7649bc40b41e5a132559485f86a303f5030e3008051022e07f406180e92516082c9318d212382115c934873503ca4cc2105c2130d3e219c8f28113049a09440d48281028e4bbc16f4051822e088c10981fd0c02030c36180db0416321c106870100a244cc27186c3284a540c40880ff27c23d4c68b85b3078218d413a8577275d0146150822f258a0a84362885710aa20cc8b2822f1b36368c0288d9c841b0a843618c4f2aca45bc9b0420b8542045c0fe86c304160834899926922de1cd2106c5890185082e06d811703fa498c1508223018616841058133274a0a6c9ee8e6b103e4cc48b286352312034208bc601060a030c07486c301b61a7c46d8e29101e1b9436f820d0d824bbc56c8243055e0b7c2c482e1022e334a106c6011c521b94375830501d2203c061823f24c60c24106423f8c0203a4182880f0616107418584390c020c14074880f11b6472415584930cc608fc4d6803d0c7908fe30080e911b60c14407830b23920aac24986630d122b64121843906ce08fc31e81372b250c2e30080e9060a203c71486e50dd6030c931830989c652a2170c5a50ab21bbc1e086ef24d2464496a42df8d820c1434f836710ce044c0db8c71246e0094210852c855f3aec9379406841b083415082df24d10aae93493311f62581211fcb8b01e905fe2cb8f2c81eb06bc0db84b48187180418280e92a2a082c300830501d2036c34f80c301ea1b040bf86d9074e0f341b991a50446058431c417f8c02036c074820b018603d4182817f101e07f411f4293a9ca0d64618423f855634840f5d2c5256a4b520bfc0db01d2180410580c301ea05fc0fe82ab1a420aba0bfc0db0c0203a410580c301ea0c1434f88db1c5256fc31d86e50ba63aec6c081178b2616dc08b81ea81eb08747e1832c8187180407a80e9079a321c06140f58c020d9c322830501d2036c34f80f50d82219c8f2811306660bc4121868f004a0fcc20f40f581b6180464380f50612036c3008c8701ea360471486e514a205fc26985b30aee58142ac830b05c105fe15096050b4a156493483c10a7903d60bf821303fa180407a8367041603a45c5823f0cc6124ca6d926527824f7414d8133233e18ba11fc305047d05fe3008367190e036c07482931716198c24992812c0a49a49988b6b25364b9441983c1108205fa199c30501c23414199432d8d863d4c68b94252a064d643f78810818707f406143258d2627ea185c845266108763618f5301fe5094a819359102250f4315821c861307f4157c5a50ab21bbc1e0834c8527090c1788262847f038408690b3047d01465c5805084f708bc3388f42845f1b148b78857104230f46d2420b81d244620fdc6c510ae208467b85d883cb1a948b7417f956e30cc6348c610c564dc20bacdb5022a327463241198a9e))) (q (ReplayFast.packedGroup 6 0x1b1c42a916510ae20cc03f830d022e031c9ee829b18fe4b52063c0f51de6027c07a807f061a045c1db814d008e0a843638855100e459442e871b10ae20cc21492d5259e03cc63f80c682a345a40af9306822f0edc0b48ed50742563414182af1da22e2a07ac08b029a011c15086c710ba1c8408b80f90116053402382a10d8e21743908117013e01fc18683ab01ea054208bc551274a04549b893de81eb0f7c3f340478116053404f807f008e0454690817f0c3a0edc07a941102ea045c98382d10566084c96a417f9a4204540bf88630aee3c549674047808e01fc0a6809f0116008c07c861d076e0634ac686930b9a172ca18808125f600920c6c3b7234e03d46df865d010210ec20c8415226903d607a9554831356342e68849010250c2023c07f0d82053404f86d9061a0eac023861d031204540c6958d0d26172c07a92fb02ea045c424808121da4c1a0c6c61d029a027c045869d0d861e3c402947b01020aec0f582d1282205d49c281168313011c03f86c11de6022c0a686cb10c21cf430e809f0db2533c1d5807f061a191434e878f100a51ec0408ed105720aec0d1839905a206ec2d7946121c9011e04f8e1b01160eac03f830d029a011c0a8817f01ea10120a8d2cf0d9621548b2885710664b5463f8df0808f053404f8e1b075601fc18686d90d82022c34e878f100a51ec02381a3037607740a8817fa8220c040ba811726be50520a8c6cb10ae2154430883322ca1cf476792d925aa4b3c7a78c7f15cd053604f86c30c324fac0c840f38ad63b3c887847f1ae1031e67c8d671a9e476c6a3409f818e0a84363885d10aa1c748b2809f141649a499883312c09027e06382a1011603cc363885d0e421c7442b88330f5e027c147802314164a04964926916d64cc4b02832d138a598c4128f450b160b7448b81851c55043e085814881e7280c04fc08b0046027c07980ef250249a45b593310c46406416c86451d6241ea079d263018e027c36180f3238244ca079c6190116008c03f869d24d24cc451486cb03ca215c42e885507725814419871d22ca0c3431a8f45253654248f78233092615dc1dd817f094a1a2465040c780fe498c6908a28813f498c04f807f018e19149348b6b2c0a18941b7911c818f18649f5409fa4c6022c03f80c7013e1b040898bb11451031e9a68023021601fc063861928f20dbc3e8804104ce288c0a640c7811601fc063809f24c6044c1b7959313f5031e9a6808b00fe031c1b7809f0226564c0f4409f8d860a8404f93a50c6e4f7c14d85510c4a4912063c07f0d3a186485e868d0d2a1a1c402804106de09ac08782c6813f0a84362885d0e424a045b5960503124dc41de408b80fe022c04f83b101e617249a9936f1e321afcaaa8151072a0a2418784350d3a517c0638e9e82a31afc9a781df27e903ce04f808b00fe03cc30e8f8f2bbe1ffc0fc816f051503ce03f83dd013e01fc1b48865011603cc0c682d107624ac40a88334831b0da41d8826b286e01a426a933b032a02ec0d6934682a3034ca3181151bb903ce04f808b00fe0dac0ed806b206603ccaa88e4b0dc64cea04fd26300fe0f7404f40f387ea0fc403594c306aa099a04fc09f05d2008c03f808b01e602240a8828906d203bc172818c813f01fc38294ed004601fc14080ef01160f8c1b4826b0112098ca1b81f309aa11248078195090e3ac40d68ff920be4164839904720a641b404f95b081cb0bbc07241518e0a315c0f983692496069c68f40f38e0a0dac0f092eb0556121c0798150831b3ac4833408b81160c2411186c30322063403f83b10d863524a368cd323324ce411f836b03b60954a2583f729390c26045807f0d860ccc30e83af0566088c1848cd303f25382199c08b00fe1b0c111830928da334c244839528ea08fc1b5827524260a2474643098762431406c8309077615dc79581168447498c358807f01160ccc36191331a42115a045c6c30446064404582d100fe33ec19a433783be0ec493543359d7a4d84a0590be866713a4975432da4d22daca0596048557100437584488447498c0ec82230dd60aaa111c08b0e0a1a7411186dd0cc10aae1558a28855f4c5424f408b80fe022c1578e50861f0c3caf8430b835a558a145c7ff05190986121931c83f30f640fc408b8d860a2c157819101160984a1b83bb1d7a4d848bc90be84c30abc13042e187b20a32157c36900fd0a2e045926284c309ac3e88041089107a68be84e6811701fc045836920e9022e03f802301161bac30c861d061203bc15782890112191417040f582261182045c44900fe008c8d3808b0762077c8628309035e4e52045c08b0c3a07a2045c02302164d0c03f808b01ea1bac157828b201e0984184c36b0edd0abe1ec8369286d03d607a8a2884c33ac483b40f58d62022c011810b268601fc34e80f50c8a0e9414582af00820984170d00d1d6241e40c4960484c3078413042afa34e4d0c21d94930832198a130c36904c20d4c0a342ab8fa2239c00e85408503078483e423f99a646640ed836b1bb107a61d7856480ff01fc0f48bb8842709b413e41e980fe084c00183b10e0a077c11f8bef17e652745f6416f886e10d49c3407f80fe42640f4821312ee000c0b782ab2aa905be1db816902de3b54ac68ed108761064a9541e9855e07a2105d01904fa271410541e980fe) (q (ReplayFast.packedGroup 6 0x170431294fe85733fe4405829720a9039e66980e708720874272913883970bbc0e582b7a562193480d42ab8cda12b2145c6e30dd6101a130d37b251108fe1d883dd24a108be34b92c6844b08141974223885e1d3c6a18d3309be15f4782421d89ba37ec26c8d2e841727fc50085810a324c248f884450c42488c5034049809208c20fdd19d16f107a61db945083b710bc65441cb80f6069caf541c18f5e1f140904085804602120c6c4b71035048619e93b1298d02160f490bf172621543dc885d0e42215c35181fb05d2072c0f481650baa082c04281210a7e14ec0e081db031a26bc48989bc831b01ac9a580cb031a07f419041dba8c62fbc1bf81db00d60bd403d8225298504866ca8d371b262e4c42e872110ae20cc35194f8810b021410581fb03d20e1c14781cb07c6048410e856f1a7a2e4c42a916510ba1c8442b88330d464e148b788292b6e0804369808f027508760e58ebc82432e4c42a87b90d460a3c1f18be705ea3dac6ca8b9310aa459442e872112661b4c6c94085841607ec17481cb03d20594042837f03b601ec1dd8165039602140ed811b172621543dc916510ae1f1435183b10242274c75e8bb90ade444c17a93351412312a090cb9310ae1ebc0b28be72386032ca294085843a587c042853f277502165c988570f5e470c4db8c5d0242021210ecb9310aa1ee442b87c5051e0f8c10e8ebd177215bc1178c4b07960d2ca808768843b2e4c42a87b922ca217439088570f8a1a8c5f3943f1ed63af44998c5d0da60f2ca8087692a91082e0f48cca83f707a40fd41eb862a4e520f4c1e902ca0ba486281b701b205920f4c165066e06c406c41cb82ca072c0f594b70c4207a41dd9169217d07ae176870303be560c86241cb839607ac0fdcccb2aba036e06d8aee83f3557455b41ebac1e05920e5c2ef0396034c0b283950baa15ec5dc81eb1cde1884a5241eb8d46318c4c78e1c8397059417781ca81a7034c5bf41e985de1c0c90f41cba18a06bc19b418d85d256aa0c4c921123e1d1a0b2c02302c905fe61e959b103d03ee07d801682cb005c0afc1fd151a4b2207cc85710c21ebc3e2873d0025005e0af802324c658140bf816501f22e4c42b885510664594964928124d2557454683bd040206241c3830d075231fc9988917002e2dac31293e3270a56dc2aa84c92851005e1d4852112da3d7c1b7801683132e4c430873d10ae1f143d78a490026312a0bfc0230ae64b24b0292632aba2e4c1de885710ba2084419872124d217047598d1301be28f44b68b6a82eb0dbc56d416f969655745624165800603e607c926282bf022c39a415183c20dfc03594650d0905369fd8d172aba3ffa07cc0f9145104665ba91c317d103e638280f8822f1c140ec85b682271acc2ba410d80a6220a07cc1d91a3503ce1bf8fe0810b0f2c04240df8c4a29ca069d55d15f503263158e8a8153134440a409f885e3442045c0472af601fe03f80470d7e4d3c2e4808b013e4d4c123860709064e7a04fc07f008e1afc9a7808b048e4d4c22f82b720e210ea03bd4932945011e023809f00ee02a4045804701924d3404f83950c8a03e406986c71d7a4d8408a92ab217e215c42e859b10661c8410590d28193011c84c807f013e011c03b8395086e10d44bb945f1d3e0a24130407781161b0c023809f03221c1c03b83b70862426203bc39501f21b0c2448d49175604540699244808f0534045807f0d86032403b80df008e03cc9f080ff26b250947a98625241103ce1929554808f027c03b804700fe3e3c1c4801f07be05ba06fc0771f1e053403f809f008e077421b80df109225dc9ea848710d615dc07940dfaaaa01de064808b029a01fc03b80df043a348496c92cf25aa3b3c351862b1bba45a416c83c1156d037e045814d008e027c03f81dd021a0a84363885d10aa1c848b281130aee21ac2db84d30dc6037c1fe86930b9612a424e92cf25aa3b3c32986f12225037e43581dd086e037c24393d51091044e15086c710ba1c8408c81151e29037e0ee80de821b0774690811301e615dc435922f0b6e463c37193ca81e74b3c96a920d1d9d01de0a680c9008e027c045807f0d8603cc03b8117064a101203bc1dd1cfa01dc15085770d8e21ac42e84d30e4250b496792d5236e3b3a079c14d0192022c36180f3021a045e9f09359284a540c9af8f52821b011c21b809f075601fc186869d0d820434349884902ca38b2086c07f01e6027c1d586d900461a74a278dbf02c24dfa079c047086e022c04f814d00fe077406388491cfa01dc2bb80dfaa4616da03bc2a10d8e215c42a916500ee4b3c96a91f11d9d01de3a683ab061a1f9c0b483bb2336067c795826d00ee330c57d88311b6903260a68645022a4562063c3ab061a059406f810d22d60322023c08b029a011c15086c710aa459406380f327ba15449d2829b179a03d61e080d081e7031c04f80f5076e1874147814d008e1664079811702a25634993868d08c650c401d815f204a3374887415f8c8a05cc76792d5259e18ac9029307039642ea0a8c023029a045c04f80f5234e36fc0a881d32b3d054627481b103f5045e04f81dd023601fc0a680f5018e03cc14786450b323b3c1b792d5259e18ac0a890b481e70edc30e897701e64d0ca188081172e2e2ca2240f3876e18740c440c7813e03d41db80470542) (ReplayFast.packedGroup 6 0xf7c960433b8d3e3bd2197c1690c4a56dc2aa826d09260c5e87d919a85e3186434e860885bf55a4adc428381aa2cca0e8c19f00860742137c03b049908ce9f88040845f070442b422d8d4a0fac2fa42298146322c016833a844757dc72d8f3e818b06b40da80c50969087e6278fa68433511c88441d19f9e021a0c9c02b1fc64abc1374137805e3f8a078c0bb007a04dc078415b85ea569c8e140f1804603c203fce891d0e1bb2020c04103a2064c0ad8ebd05b201fc5dc828f24c60e549b092570979056e0118ccb03a2064c03f8bb905ea0104147926300060e549b0821926d212f413a8e970f8e1bec5a29565236a0b4430c92a10cce07f431090bd0b7a056a10cc1d1032601041479263072a4d8479f84bc84231acc1e2862b261901fe02081d10326008c665807f26d2420c75e82d906e20a3c17890fe80ff07440c9909900820a3c93186c32aba0844ab2885710c201fc3d7873d03fa0c8c97180cb1d4a12f20fac27503d318941c58e4f0e7619c443a8bcc83a342649318041051e0742089c6452239036e74c82a10db6191416f40418082036c85f926321321b5c08995f51d7a4d841d886ff1e1a55942e08e990db60e0417492ab07760cbc19081fd0466098a089c02326d2044c10888570f5e07d425e8ccb067a032c84c92630b2a07a40234113810a044a0fad09924c6019c0428bb92aca022c01181fd01ae332a020d2630082036c9b4909903ea084442a916504321f9c85f83bb26c21a8c7958bcd0aee3af442d8fb5045212ba10cc04101b6084442b819326d2498c1db84bd217e0f0408381bb038208ba108d369172642fa0fac041102506260118b7482270b84ab240418082036a074c86d03760702027c069009d010684c83590081026610c822d01d101661db8169061a466c4bb8ed5050603a41168ed12b19010675e936101324aac2e293771772008c66582f5217e498c4bb81150a8e010499f83892aca0d742bb81f50e321c74396872110323cf40898f592b1e19544e284c300b21674055818883eb1abc93188710bde2f34277885b07960f14619404188d20264322811524c64d8495584e50b8a1654955846908ca07d430e8f8f04421f44020847283eb11a4ab28439044653fc89e84df1a6d0266abd86b726ee07d404c923f0ba21d2a04cd263076e05a410890b110b6010c34b8098842309b42bb93612aca3af45dc87ab217d07d693183b71f564ddc011926303ea084434b8f7929010846931937703ea059c35b869b04220c5c10f8b60862f0844931937703ea55ec35b80230dae1a6c9b095651d7a2ee466590bf0b821abc17a8625062e1a6460484ef01021c2c3b082b1108221b441a82d10cae4de437985550b3a12cc65643178d26173ca4041f583ea0c5c108c21114f50c5e35b869b06ca058c76a41f5804607d44bb831683eb1a5435b81f50e950d9660483b7010206ac0d8819e86bb559475e8bb9217e4aac78291f110da21d4410873d103212ec69b8ca90b523a721adc5c120d219cc727435981b6498cafa86d721310d5e9c8879a86a71ab431291ca869b46e45b1434b80462de215cc46908ca046c84881a72a5e119c85b906f02523faa061c2b9018502860508ee91e0105861d283d900460da40b09087008e1b0473a4161a5260584931433581fa399c72c87590aee1f6454243338d5e0d14a2091ce865f18d40bf432d83fa035a187c26701ad0b86110808a85430e04427429f819a43aa142c6570966183a133c1fd0115098635796490689065628685172129004e39e87390e76004a0bbc6c717261a94694405d8d0e1a542ee8194805300a44b7872712e100a6717867902ee00a402e425b857e3d02126c1a3033e02f43b5423f810a000a0fbc1f7010a16e2117c0231995087609281271fa5082e0f880230461072e0dd9482829b0f8400240e59a46027c67f409983523b8a041c1bd2bd101460d381a92b25011e1b4814d047e1b240288469065e1c1407283090416072c04c8069008e096c83a80ef01060ccc1c9844d065a3ac4748828529f502661b490d7067209a41338fdb053e439c2b392330e520262105c36929320b820e5c36906120cd204cc0990ff2409a028c369047e053411786c923ae072c10e824d26220a84899937b21aa1b1407788550666459440395bb07261134902920d077615dc2328357221a06b42f690a3096a05f4028820b297a1692126c6b105de388c134421d86d2475c297911883970da48eb81cb22664dec077956920c5072e8eb83690a5e072c8eb8369043908fe0a691d706d2091c11f8251008e09848eb9368847f08fc8eb836901de4dec193421d843a149211fc247029a475c1b4964f066a419c1938705047e0da48eb83270e0a091c7588047049a0c3c66f928b1d210cd68eb836904c2475c1b48c4f039613ea0a6c32f0e0a0da40a6823f01dd05361ee814c8667418c07f8f5323ba3ffa0a6c70506d2208c199814d22310cce1b4886523ae55a4833432f86d2475c193422f8d1208ba196c44d072618acadd43258aee46b2190c6ab2ba50b8630e8705075e0ba4aef8823296a0b8218ac577285509c6138897c861f4a4c1ec83a5035a0de2138c9b101de55a4044807912dd01f67a2932504e201f42b34271ab5e4c9413883d083970f740e543098d7e4c5ca8942ed8d7e3a9c123845e85cb))))) (q (q (q (ReplayFast.packedGroup 6 0x31c02286c30c9e009c6ce863702ea04546d285bf02d503fe0638045008200646d1829b1afe08fca1986a71b6a36c46a186c70b82215c8b882c503fa05d46d540c78082006402281dd004257ec04581fd018e2dfc06b8bf301fe35fc35392a7289903fe1d58169061a067c8cd82a52349031e04581fd0082011400c95fb000a07740108b9310ae1ebc07580c716f60c8c97180cb1dee3192075cb7906464b8c065827e818f010400c8b9310aa459442e8721004e0116020802100321b0c9f0963b1ea61a8c5c9885522ca011468b800526b218945e6814b0776000ca1287e7241203fa022c0411ea62e4c42e872110ae20cc35186c322664f842e08e1d085212dc25d80df0aaa073c31084e325a6124412f91168043010400c802103c25664a1180eb1b0e1b1c0ee885710ba1ebc41987210502508c6439381258a022c7678f990d3a07f4971831d05e634d462d89c50db20eac06392d5008a0b5435f82cf0a0d0a06001870501824b1404592dd065a3e620f0c0211bde15ac02092c503c200143538d3f0d8e21548b28353259d00866f885c1003201040f086a70d8e387442b885d10aa20cc390916500424b3a0f0d3fd1ae1008629c853500423b3c075856b135e50cc67940eba84650cc9c0402186a6037c69a4019945200640108a430a6a29ac2b98d468043006401085c10536076481440218032008c02086c3053644cc09980b50d4600142a8802100061c1497581e109a60c542db4021853604cc00285510c4a1b0c8998339172645a49c28f1510ae217442a83bb05a215dc419872122ca0a0432980eb09a60c342d986e51912016463f85351aed0066b0280210a7201040b292690e6a04f40028b6b0c4a0ab45c980191e2a2174998850d0e3a171479e42ad82a2000a00cc5c90d3a1afc156801f00320c44604416b8d4e2e4c78a885d0a1a4ada03ec1751b4d008601081651ae90086020800502d60abc00c80210a0a29b400b92692c0a07f431280231f1e4b241de80d72bfa517c5c99169270a14cc03e42af80820014156d2692c0a2dac312801703fa0abc2e582ad077a008c96480d72bfa2e4c8b493d1270a01f642b885d26620b64419871d00f905ae21a816b055f50bc00b416b8a0a05ac157431782d20c5a1bace6b16f10dce0118b7686d70bd43c391c286cf008c1c24325864a444a1b2c9750542420c2ea8439134e171c34d852110a60f84890435d8c4a0f149bc82f50d5e21b443a87af10661c2c39e91c30c1e104c05983e903061ef2195cb930c4a4e1442e857122d23c5416085730e420cac32943598d524d4209bc47b026d0cc636c929c859f173c16742bf8d560cc20c2c4690bc905de37e947c80b32f24683835926ee05dc34e91c9030a33f415f856b1a3205a4157868900b10afe67e830d268657349414185861a472404582e1042a06120bbcd0717920d641868177080a555c10a91c9030b57348874177a6ee0d6418685cd2ade05dc0458ef319fa15ac68c95cd148d05de2e48645099e4ddc1108177223a096488241778c8a133c686911d06d20974127835d02ee45047fa90dd10ae00bca6a82bf0f5e1ca40c2945886bb329416c8adc86b34ddc6888d0f011607f47368c4486af099c971433b84ce39b2195c0ab098a0d5a192c5bf0c5621b4437887110421d8c39088191e7a11ac32942ed8d6618ac175c3c527ed0b1e1e581f48573112c15c428786d2213a138c8191042210440f91650c56444c74d91f11e7653bc32a4227a85e022a10cd56902ca3b120ecc1fd002d065e06b8982832333bc020417b8e26194a0a5cffb01b2134c192410f99c20102085c6fd008103d636c83ab24720e52079c005008101760b08084800b017447c80050c32239c9078591093900a6a4d84d4800b001402e8632800b001402e88f8800b1864380800503221e0456683d304b21f02002c4ab0e0218642c981b7000a06c401492f10046017434e8a03050e03cc32680f50cce19847a583b90d2a0e8a07ac7810c321c049788a03050e008c02e869d036206dc0da864d000a199c33082c70772000c1d18695217a03d422a40f38b26280c014802300ba4d3c75383d305da000c0da80f301eb042c0a58e2322663f6413840f380460e1412e810e8053164c30c80230aee017432783e318360bbc3588a13032214441138621036206dc0da864d01e601b475391a71f0644cc2d5802881d74e9407a829a80bb06ac30c9235251e03ac0d4805c81d7186434e87650b61017630c805d03ba0784075802325e205ec1b240eb80ba07840ee86190e0216cc27182eb06b2147a02ec1d900ba088407581d300460ee2075c05d0e0216cc2718e230432065c907800506b2186434e919706764bfc15181a5034e0e8c96080eb00063f041ae82de84331c042d984e306b2017430c832b07f208641c292f102f606441b2c2870772069496042198c321c042d984e305d60fe41ac836f000608621acc6190e020f4c1ac85631e961f021acc7010d0e46f202ec6190e022b3402e42eba51e43da02ec1d700b908660ee855a80bb186434e836700ba0fec011838505d642f497882870d1a0d9427185b1034a06441ac83b880bb0dac1b386190116135434a85cd0352069c0d28fed00ba0e8c10c43658e020d94aa9436b85de0d9e30c870129d10d969a7864c86bb26c4a9c896e86b3) (ReplayFast.packedGroup 6 0x360068896807f00fc00688970ada15cc48e403f807e01942b9892880cb00fc00688a08093008c462403f851e250c028803f0092019405688ed11fe258c1e0857112ae001432d91c112b62de400a8f9506c902b601f804900ca014405680b5018615c406040c380e201cc477838f12010306038807301820e3c47d865b117d030645e865b008102d6056803f009201947d2857311bd02b601f804900ca250c03a80730f921cb441486171276030405a80ad07a623ba060d55912ba15c432d8954816b232407988c6815b250c35b80ad0ae233844aa40ad80e201cc30e8f1903fa461a032c00d00e201d4039888f113a227c056861b0f921cb44148617113624ec78c955903fa461c4454049807e01d403980490c2620e439d80650ae602b6006805100e201cc447838f11210196032805111e1019603a80730c2620e439d807100c9012600680b4807f00340568049007e02d44a1800d00ea01cc30988390e5a1ccc4389379018215cc44c87cd111903064a1800d00e201bc44a892111a20d3c43f8023037a231406a8186816b22742b9892480930ea44a1869b016a01244908521124d01264a1800d00922e6c2b9889e816b003401f40ad801a014444880918ae623c2006c943001a010203dc06f00e601ea046c9590ade24a2032c38f11bd00360b98051011a0034038807500e6166437e8065076e0274afa9239015a0aa405a909d031e062c82b90af012243cc2dd84690256064c0e48fd50eea121c3a095c321dd02d625585910182062c05a40c18dfa16da056c09d2bea401c0378073015a09dc6ad92650f2203040b4855f0aba47a480e81ad1ffa145c47b894711ca25344a58949078218941ad40c18956356a056c6fd2a4202b40d888b0815b0edc0568690816b498425540ad815a05a425540ad8e1e157c2ae81ad013a49948f495f50c9248fc932806f09521094305893b015a24b405a8dc5200102d6037850f0a2e40aa056d013207217c4816409d9d6e265c36c828d0fd1019603a807300ca4854229406580a2008c0324091831613a4a9b4065813a024405688c5037616b4375807100ca23d44a2842d11c502b637e8eaa81231bf491c81d30b6e06c437e85b7075640240cc9213036a05242d580911305027637e9574812301bc039887d10ee21ec7d287c9037e3e7c418807d910a0014443407b90624f247a74065a47224642b5892f02d23ebc7db900880a3306c4a1404982e23ada01fc5710ade2252013c0231695004600883a507b64ac200fc0ef018d004602482ef00a2213c29587030236030c33780111d4e009c13183bf007e138c118801f20920c9a013c0510236009a028c04905de046c13582690122030c50985fd0bf60144958807b0dd2069c7e080bf06bd01460d981a91dfd0126177805104d226440328355048609ac427864d2a6a01247e0406585de0ada028c2ef023601941f182ef0a56213c144807d2426014412882ef28ba12143268a1680fb046c711811b05de0196013826280a336a487f902721ce3a4415e809d157a2c6c3d387a504f24acc94b810521ae0944864806502e6005a023c6d9029900f601283132ab500c6173821d00f9009e12a802700621c0c0d4825707fd009e0188251004e537c1fc805103561e7c0234031804e0da4a7a402784ae009c05a82552575009e01880b5007a095412b8251048a009c06080ad28aa50da056d37b24263c64056808527da431c57840ada6f6306c78c80e724262be486380ad189d0306128803101823c6400b825504ae008c01e80b5004e484c60d80eb04320b7c82d906320a20a5cabc40eb84a200c478c80b5007a095c0118c1b0e0a031e10c8e7f1d021bb2060c25504ae030a013c027018649b2056c0ad0d7a309a056c6bd00d2116c01285010cd2539a018c0b5007a095412b825122ba00c415982b1286e51540564031818e095c1288031010a005c9bd80c08063457401e825504ae008c1288c1b07c6484c833900f204e43fc873803112fa2a7415e80d50ee1031e125825504ae4bc4061d43703520a2a060d3ed223102d605a824b07621bac01e82570046306c0f7821920cd02d601e83af074a45cc12a82570046094405a86eb1e320ebc1d8927b074a306c10c80c320c60614abc87171cc2192205ac2510dd63c641d783a522e600f412a8257004602d41f783af076249ec60d8219018606ac1d780c1010a418458c40c1a0c22caa05ac25504a21bac78c83af074a45cc1d8927b0dca00f412b8023183601ec10c80c3036e16dcabc9062807b21a412b803d04a2009c3f9407d9f9604bc840404593160a0c50a4027a6f60102010c02316f50066020801901fe2e4c42a916510ba1c8442b8821018e01140ee802103fa01f46bc8d751a66009c6898d7b11f23402010c041003203fc5c9885522ca217439088570f5e2084063804503ba008405a8c8701d639ac01381332866367a05ac003047e2fa438280c101ae2dd203ec0450082006403e890f000501f6020801901fe2e4c42a916510ba1c840228c8700fa02d45bc9433004e2dea03ec5350082006407f8b9310aa459442e871d008a1b0c0a5816b057e056403e8d0c82b303fc0638041003201140ee80210e0223e42db81331a1215dcaae8f2b27be0eec3f3815882d718dca198dac8297010400c80ff172621548b2885d0e42)) (q (ReplayFast.packedGroup 6 0x226119823a80f3330c062816f198201e4aab8687021d01e65d9809d197e008c0b78cc1158a32f43128195038e0eec0208ac500462d2c9f88ce12bca33bc65d868b1966171465489d5196a532c51880ef023e022403c41c7813a32fc65e862500462ecc3578b4b05ea05bc66086f510de01043ac95e519de26747338cb2832b027465f8bb316960bd461987e103e905be0628bb301a3022c0fe802301ae2d2a062ccb9018a08fc66040c5818a08cc65d40c5998603140c88cb2818b2ecc0118b4b05ea027465f862b197216fc359850900e2267407e80410dfa0344a798c851816142c062909481a323cc04e8cbf176632e40118b4b00820bd422295db212600fc0ca842926063c1204ec04101a202749c640d1800a32e45628023169608140688cc1013a32ec8418bb325461ecc38c8c3c81a3008c0b78cb8813b008c1e98cc10082001465c8b4b013a06fc42b80cd12da2b1204ecc9707a6330402080051972330c65e81db2a9501de63992a08057091c1854029805600a436c830d0d3a1afc1238ddb083e3bc2014c02b005206fc42b87af00ee0d5c068407780ee00a40df88570f5e022c0fe92e3189501de01481bf10ae1ebc04581fd25c600ac020831d000a311463286732bf2397a015d57b005206fc42b87af011607f419183090baa1afc00c809d048e587412e80411de216640158469229a3fcc89f8433010e40d2015c46908a245347f99151005612cc26040298082008c5bf81bf000a022c7cc92c916f62174390801916f24d1479884d30aee3e8c4bb85c908aa00a410a80768127024c06041bf8d9600645c981bf00820b2c96741bf8d8e1a945c98daa833f317c0ccc1f91685064e86e824f22390036006835c831f0034195418b801a1f4a0c2c00d235d05d600686d282e300343e7416b801a357a0acc00d21c505360069390829700349dc410d801a04320a4c00d038d0506006922482670034251412f801a5372082c00d26d903fe0068f5481d7003477640e9801a389a073c00d1511035600685a2818f00340a040c3801a49d2060c00d10e502fe00685de816b003422340ad801a47fa04ec5c924ca49da04ccb59085e2d92048c20517b502360118b6880fb2e24587955d1bc1013e040804e80f7008c7cc40758376134ca9b4073875648e2038d5e5008101be1b48d1e80cb1b8437484030f4101769ca80ee80a319dc28d40498d5e3fda01fc00d04e10096074843e801b24f40068025009220a2012c00d004a0f8c001803f00e201cc4b28b9310ae1f141c788ed061a256c34e808b00a2258c30c800512ae15a42b88951113a05a43f38977296242941a8809880a3003401f895b011600944b28b9310ae1d3403780731062088445c403f801a00fc024c83510b2012201fc00d004a0f8c00180511276017401f88472bf2257a02ec0511276017449b800d004a0f8c00186bf00ea01bc039869d269e01ec36c830d00ca0aac87a902f054a0a8a03dc07500e648a490790f480cb1b5c30c85c900523a9c9a7869d001a00941f180030d7e01d4039830d0f1e302425481f121e90176006802507c6000c028893b00ea01cc4ae892712ce1a742e4808b172607f430a88570cea1f142b580c312a61b641868ebb191a006410d91fd1191014603a80730b8a1852012c00d004a01265c98944804b23d442b80250092008c3e2893700a20174006405191c63e9446240498046014442b88330f5e0124178800d119201f446c4049a4fa23244b1804903fa01d403992550639014602880f311dd014601188570f8a3e940798b7a804b23d4012885700a20194006808500f6256a03ec267254101ee00682e100a101961d7800d010a20cc03a80730c26257c03287050119019604e8f0c80a300340428857106601d403980510c26257c006808b03fa20cc03980750c2622ec3a6806f00e60a72028c00d010a014445b8f9b114a1a7442b87c500e622b42b788b30e0a3afc45d954911510146032802300a10196006808510ae1d340378073053a07f4032807b0e9a01cc037829d03fa1f147d2800d010a1ebc00b808b0762235c4748923238605a42b780cb033a077c4aa407b801a022c4a74065801a15ac045892280a3003404288570e9a01bc03988c7052a0126045800c804b003442b883311ea012441480252aba0d2a012c85711ea01243e2805102c2215c01287c51f4a238a012c85700922084462809d00e201d434f91d906c60c14a6f951b042e07f461e85d9127616f435f8699004a45b485040258d7e1a7c05f8423004901462ea800d00e201bc039805d11523e9445191d906c6537ca8d820b202a426c0c791f48093008c42b804900a22de442b81610f8a3e94476405190660034039827d108e57e449d40498f8a008c4638fa502c223a201fc00d00ea01cc8058b92801b014401f8091001900fe01f804900ca008c4514065809200fc00680650ae222ca032c049001a00fc4a1807100de019443b81bd01aa061c3b691b51ce21f344524065abca250a024c04112860194af280490f9a21e2024c94300de0124039806500f620c4af293f112761e648b28f3b111101ee03d80ad2bca01f2056c06f00e6078a03dc07b11b23e5443c407ba1060d3c4434065809200344a1807100de01cc0de80d500f61e740c3876d236a39c40329083000a235a032c7cd11b1) (q (ReplayFast.packedGroup 6 0xbe440f882104724594420921123e2194c087865481db03b41e380550b7e18ac355820904023dcc3c2878d25661fc406182dd0caa2104421883f10421d8c8b288191e7a47c420587ed01aa144c17d876081db16fc31586ab01da53cc2f984c502f503b626184cd1e0903162df862b1c4a1e2c9d095e710da21bc43880a7018a16a441087630f1a206479e870d09761cda013c5bf0c560044355800d01ca1a6c19085f5078e20ac38e8763104221c4421881923e2194c32a84bb0b3a131416e84e10ffa053448888ab0dfa20f2008c0270022343431580ed01ea0034072817f066203b40088d0d004e2ebc18680e50d7601641b88205052505fe07680111a1a009c07280592bb6081417982f717321aec1b8829281eb0a7c02c40ed8046009c074c0ed1661004601380e52106008c7ca89a700220a3c0798d0701d22cc2013c17f01ea341c01180e52736009a0c2c4bb030905fe01180f51a0e16fc048817f0c6a2de20bfc0f51a0e16fc048802301ca0bb46868f95134e0f14355800d0d3648ac9f9930d02fe21b40de82910f8a01044fc9549232e2d0207ac28f0d5603cc686862b05d603940798d0d03c21c9443a822b001a063c94c8c2f01ea28b20f0c0e501d6063c0f089a7253228b40f781911a0107be17a80e50672003473380f502a9078603880e481d70394011802798362d22006c02303c203940758d0d01e6341c3758027001a063c5b18b5716f22d7c31a86ab0ad62d6c841834d25ca41a4249857304da0c5c4fc41e181ca03ac1e98d0c81d7008c00680eb01db03941b880ed24b503ae0068b79001a2cc40c78b490dd61b8c36e80eb1a0e3c3454a82d9255a00345b140eb801a2cc40c7800d16922d8c9bc886d1066009c3758b571e1e15cc19789f8804f00340c786eb0dba03940138b9b0c3a3434683802316922d045b18b7916ae07bc0f08b31255a0b7431283c10d5e0bf49bc906904c221b40f38833058a03ac24a855483df009c30e800d00462d8c0c78b4916820f0437580e50dba2e6c6838d0d29ca2d7c9f8925a804f009c0c7800d01ca008c5a48b41152a2d8c0f7908316f22cc467795e51a02088c4d341ef831e00340118b490782039468682d907ce1f548b2943d27e22d7a013c02324b600360068d07031e07bc37586e30dba3c3401341ef8dd61b740068d070dc63c3456a8d110dd61b740068d0701ca4c3c68682d900b208449568b6d27e23492006c00d1a21078637181dc802750f40098874804b0f04012943c83bb3ad4072400d801a063c07281dd1a1a420c7ca89a701d3039456a804101d22f241028cef0f0603f468041dd83ba1b8c0728eb503c1078e315829e83c3003456a82d9040a1f745e441dd831e325a006c00d008105de07e81d0801b00343e680e4801b1bac07286dd173634340c78177178e33fc67c8909192a0bd431285c126f20f148e381d110da21d410482010f5e1cf4a87800c83a34de4a2088ea82ef342c0bb8d110dd6039436e8b9b1a1a15ac8e48bc91a061c7c0ee81d102de05a462241779a22269c37580e50dba2e6c5e4818f01ca03a417a80e503c215ac68081771a05078637181db878a0cd20ecc0ab001d063e60d80e59a1e008c0c78d07037e215c41080e50bae2de207dc019072d0396687818f1a0e039407d8a8d2aba2b5435181fd1a0e06fc42e872110ae20cc4108d0b1d6633cca7c84b71a1a3d4440d40e59a0e06fc42b88211a5a0394759418f9a1e01040c785d5061e01620c7c0051a1a008c4608b7903b227e40c78b6283b3008c5bc80051a1a076438283b103be09ea0ecc02305c22a545bc80051a1a2d2416c938516c5071e31281748243041c0dd83c10241065679d80c882eb20d4437941c82df1abc1e581c126f900ae0158b0a82d73e6496280cd283103466cf8d9b264a3672067c1d925c503269158ec309a20f1417a873d0e721c941f383e9254205ac8d440118702004204ec0c91976009cabd8079a502010465c8ca901d233040df885d0e42215c419809d197e01e465986a7197a53e466140799972008c04e8cbf195201e40748cc1037e21548b2885d0e42215c3a887c50f5e2084013828f019232ec4798b4b25b2386c2659285102e509c6618c33133a0c040a98493192e12e4736833d019e05d44168e8b09b610ac76f84be804f01e49bb80d119722b14660955d004d03460648cbb00f21a742e480e9198200a406886d9061a047ea278dcf044d03460748cc1037e215c3d78c330046034404540c9813a32fc3c480c881d34ddc03c40c980f203a4064411384da497a087c0ab098a0302074ccc300f20ce404e8cbf11e606fc8b4885d07761c840748387061a024c5628d8b042632f2049d20d2b9246dc16082db098a024c1e840e99866330c0748cb900460cec5a540e9998601e404e8cbf011203269bb8cc0818b1aac31585bf0e321c7461e825b0be9022631585bf067206fc11695c9256a45a442e825b0e3a1c849598f3d236e130c05580e880f301046548089197601e464b809d197e330c5d984db2bce18ac0628cc101920cfcaf28cef133a32cca1a82b9022503266548089197601e464b809d197e330c06488430ec61d645d986b309b63c0c2bb862b2b2217d42fc8cb30cea1114901834881a30e345a540c580f2325c0448cbb17661acc3638857104232a415380d11971) (ReplayFast.packedGroup 6 0x3dea016c69d0d36368200cc69d0091001e0048fa10012001c00c846900710066003805d1c8a007c7a48f07005a191c7d940079c8a007c0048007003217a437486e71f4201647d985ff1f1608f40258f5f049e00c2003c0190012391400385ff1f423ecc02cc0591e0e01761278f5e80b31a74016846908f2150a016c02d0d3e19445bd82c30d3a3c241028d9e800f007c0048e45014a091400c85e90d3a1a7c7d08f8b04e608f402584c30c4210a4a9280071e0e00b4a6a87290e56489c32f84111f2e559c0f98f37201e08a45d3820e809708f4245800c80630aec7839567005a53547cb8dc10129006600f8f4880133e9c722804b00320024234801f1e923c1c051802d00c21ca492381b7036606a40d78fad1d5200c45478ecc809739147d3803f00b100660048f071c8a012c7c5802d1f4e007c04b8f491ee2028c160801900e6017204bc04b091a012c031c69d001a018c71e8f8708de10e47bd4063801a1a7402c8e3308da38c202cc00d0d3a11ec227404b80b20024025405f8fca36ba025c01f1c8a3d247b88fa7007e11a4240845b0096025cad5826500c6538c77781ab00bd012e02580b90b5a069c7d6850f1d5102e600f8f491ee21ba437080b88097007c7a48f710dd21b84373803700fe012c04d80b98806018c777404b9e0e007c7a486e90dce0aec734829715d500fe37486e10dce00347a691fb007e142402580a1806e01fa02cc05900123eb47b88e451e0e00b400f8f490582028c7d380731f1645fc7a6864b00bd01ce23a84cd0265017e00f8e451e923c1c7b88fad1f66028c01682c109a204ca02cc05f003e39140048f0700b23dfc77780a10e62494c0398264814304dc7d34073803e3d247b886830dd23e140ae8f37051e44948b9406387ca027202fc5ad008101668bf80091e0e3dc47c581ab00333914016801f1e920b0434e86e90dc21b9c7778019098e3e5cab384171cd24a943bd807e8033391400f8f49014604cc23a8fa680133d7c00c824f0cf619fc026803f0c0e018c00f869d0c8a3e2c7cb8e451e923c7c7d987a3098e028c2f88009009311a421c402f8dc216dc0204019809211a47af81fd003e1ba4370869b0dce1a7c02c90891c8a3d247d3802f003201fca6a8729248e017c3bb80bb017a3aa476681270202065c4e0405fa48e007c7a481391d52093c78f80a3023604247b8805f020606bc766405f8a1e06dc7d64019809211a402c8e45211200bc00f8f4901463e9c096805f0e5e1b3401b850909d6166400c854480bb06ac7d64059891a012600680491c8900fe34e843c803f00fc722869d003e10e400680499e9a3e9a01fc25f1ebd007e039801f1ebe097c01f86e90dc21b9c34f8eef1c8a017402c403f84be1a7c02486e90dc21b9c01f8eef1c8a02840b980ef030601fa050c0970b320d0200fc0730142007c0e98040814301cc129869b07f60d9c33d8683034e06a41b040978d36087a00cc0191f4d01ce04b804100e601ac37081d7131206d40a7836f0005025e02086e10d36075c68d93ee80e701ac23486e90dc20dfc0ea840107ba05441bf82e907c6046c02486e90dc21a040ea8401036e06cc0d78147096a01cc7758e411d920284120817323ea3992039c69d0d3607da02ec12304be391200fc69d0dd21b8434d86e70d3e007a02cc1291d5201fc05d81ad00b90126ab88040807f3c1c12c8f5e80733e84722800d047a45f423c8f7e806b1ab41e5884c801b003411980e4801b0034684402795460fa200ac3c50f761f5c43691a91cce0f9c761922b059a029c2c281708027145407f400d801a3442008c6d900e500360068013004603a2006c01300220034072869b002a008c54a8b41021620f200ac0130022003400a80f31a1a18ac115804910da21d401187c50e7a2a540759483044249e40bc83b713f100561e582fd0026004435580e51a0e009c00a8d0100463e5454a89a7224e03f4310834728823892013c5bf079600443558d0d0c5608aca728f672bce01244368055046a571c01f840f017200e40c2401583220392009c01101ca004c00a802701e61bec6838f95134e00d40dc8d00806b16fc1e582f50d5657bca0987bb0e4a1ebc3e295c710ea4a8473887df09ea389410082c90c6a025a013c013002a0f2c1c382f50672004435585e91a1a18ac115804910da21bc3d787c510661d64950833d0fbe3dac1a28347006a05f405881e7046e010401385472a82025c3b385c51d4202fc20995c6804f28ec0138ad6802b004456a8013001a039400a86d9075248e4020401594420054686862b067217a46238027876e003407292390c8a036c0aa8496802b17a40728f950542449c4d38c2f0c424fcc9c695b28027039401380131a1a453c00880270026343402c80e50d56420c7ca82a1224e269c5d781550c4210fc7128015037621b450883b7038101668ab80e4802700440728013154a573c008802700262ad41e080c500b1004e315864f004e17a400680e50d3603b400983b70dda191424b8f6306e2039406d815480270034072869b148207745cc8a111796004c36b8eb9175d03b607286fd1482009c07286ff0dfa1b946238b5d004b18ac3558024804f004400680e50d360cc40768d0d004e2b0c41e86fd16b903b6072869b0df64bfc56a40278c5601640138055018a0f1c0768f0b187a)))) (q (q (ReplayFast.packedGroup 6 0x2e6a023c00d259e011c1e28c0717ae0b946024047801a4b3c0238049180e2f5c6028bf509b61ab429e404980521bf496789b505ea012419a8dbc80930bd496789b500520c9437e833527e235da023ccef005100fe01492cf136a377c600803f0c3637840bb8cef1b7100fe014801f076e0f8c91c803b8956011a01cc029003e010437e8aed299e1a34aab4037814e052a01ac6251bcd00b69bb802880571f34014c029259d009e01392a280534fbc0158029260201ea014c02901e600ac6c3803504ea4fbc0168ccd0046485c5c3403580560a3c014801f006a00149624035872a3132015c023003e2bb41db803516e24fbc0df88570f8a1ebc015801e806b316c5768007003e00a430d9197008100ae016812125b100a69f7802905c200ac01a8023170d00d69f792cf0d4600ac0df885d0e42215c419803500462e24a7c8b66806b0d2c015cecf1b0e00b49f78003037e216400f8029076e4b3c351802b006a4e1416e92c500524fbc96793850d4606fc42a916510ba1c849a29313098a0a3c42b8833151a0804a7c95b7123638aa01acccd199e30dc312830d02e900ae9f792cf0d4600b400f8029076e06fc42e872110ae20cc3e287af0242333466794f9195500a69f7802d005200e401a803715922c349678625241200aa01bd3ef005a557466680371bbd00d601d92cf00524fbc0df88570f5e00e4971803f006a4e1201fd3ef005a000c0df88610e7a215c3a6801f199e2c3463b931905320eac1868c7a806b4fbc351802d000606fc42b87af00724b8c18c802910aa4594419801f00560b646678035063a2f341d5830d0cea0eec46e839a80574fbc351802d000606fc42a916510ae20cc00f8b0d15722f341d5830d077631fc01587728077099c9f7403980524fbc0168023169e2de454c803785b24e1496740298052008c5c44029a7de0c6403e826727de37b40df885522ca215c41987af003e0c7497182f318f20eac0148de918fe4b3a014c00727de00b400181bf10ae1ebc9718c790db20c74179831900fa172408f8028806b00b45a792e3186d00b601680371f7e00e4174802d006a00dc63a8023170e4fbc967801f0762077c86283bb045e2e4a01cc02d006a00dc63a8023170e4fbc967801f07622c2401d8dd703be00e201dc02d006e352a01cc0391bbd00de9f7801f010a0da46518040806b05849f78085258a00b601b93ef003e0b842ea8023259e0ec401a80050e0a077c5c48b0f1bda00e4016806f061e301a01ccb9310ae1f148ee93b12ac100de02093ef259e007c01183b10e0a077ca4e8b79006e0cec63b403780462de4037830f180900d69f792cf003e0b841ca808b03fa02347368c4c80631abc1e58f69006a4b4437a80a9068d009e1e287ad0f5e45943eb80271d8500be430873d10ae1f14a4192f90efe271a016cc79000a31d200fcd350ae6296200cc02302ca005c0fe80d71409002605380ac800f1a0437386e10dd219ec0038fa70032007c242802f0032001c00f8009090a09cc035802c803f0064003806b1f4e002433f86e10d361a7c01b80ef003e499c0188b00803f00247d98009003e1b84373866b022900de003801900d61a6c3708fa7006e1424aba8c4e806f3e9c37486e10dce0282017c5090a5200dc01f402d9f4e1a6c408956b04ae3d7a00cc69d08723d7c0038fdf001a3e9c004867f0cf61ba437086e71efe01fc23680371f16142423282570c05002600c8fa7006e1424017869b0d3e00244e09569189e04ac0e98eee80333e9c00386e90d361a7c0048019007203bc126802d0063074c627402d800e1ba434f80ef2ae6093200cc69b005e00244e080070dd21b84373807f013603c477781251d5100260048f5f000e1ba437086e70062050c03f80311ebe0124373801f0dd200b41bf836f056609b401d802f0c421a0c370869b0d3e2df45f8809d05ea3e9c00c85b70aee40846db944318cd012612e8006805b001c90980071ebe00c40a1803b005e1ba434d81a30092012c0168ed31caa0604532402d805e00b4024869b0d3e08145be404b803e39cc73d82971ff1012634d8af8806300ec0178f5f000e1ba434d869f04de55a40188038807700bc7af80070dd21a6c34f8145232a01b401c9569034a2c8201cc6e70dd21b8403f402f9ebe001c00f86e90dce00bc0a2825d009200e401d82bb1cd23d24783829715f500e60038f5f005e0514024803900963e9c37085b3266d012e003867b0d0212147d385231ea501267d380391ebe001c01781450c421ba437086e717262174390804100923f7c006804b00fd0126003867b0d361a046f584d309c612142918653039d00e60d5802f8c421ba434f802f0aee01240658f15009a0e4c0ce81ad007101360048049001a3e9c025c535006d01267af80070dd21b8437380490096050c03f404b800e1ba434f825d04de005a024cf5f000e012409f81432009012601780070dd21b843738039007f03c403f40399ebe001c00f867b0d0606dca7580648063001c34f814301dd00260358007800e00c400480388063018c7d38e45000e00fc0184039800e00c600f831a80331a6c8cc8509006d00262718040800f007c003826500120064006869d0922123c026951e80331a7423480191c62002400c8e3908ee38f200cc009006200647bb8f9c806311f423c84692b02) (q (ReplayFast.packedGroup 6 0x6ec0b8811b09f205aa01dc02f000e06fc42b87af004600c465c8da30f8a21548b28063033e0eec3f3816a806300c40208007066e058c9624031800e1cd2017c20d00462dfc020802300620b8454b802f16f62de4312938522d20b4416c83bb218a0272018c023000e2dd2017c007008200140c44017800e368c03c8b7514ba03e462f400f814e01aa003c23f000e06fc42e872110ae20cc007828f002e34fc48b8d43005e312c69e938527c64d1431295b7057a4824097402f9a861a8c0df8859001e0ea418681c71a79005e0b28017001e0edc0df88610e7a15ac00f806702d21f9c04e83bb005e36c4795857707d242c40dd8042805f0c3400783b702d2466c13681bf10ae20cc410818d1d65005e0078165000e06fc42a916510ba1c8442b88330f8a1ebc14780230082017404e8031151a005c100802f11c231a40378c62805f06fc42b87af0f8a21548b2800702ca008c007804100ba02740188a8d002e07f41db856b003e00bc19e8121019606fc42e872110ae208400789771b623acc21484bb013e013c32993d10c420922018c1bf10ae001c011885d0e422dec5bf804b16f100be0b2800f005e0174020402f801e05941db81bf10ae1f143d7809d005e31846d5812106e500be0b28023037e215c003804110aa459442e87210f8a1ebc76084bb002e0224ac78db0802f2dec63280631b69001e01181bf10ae208400381fd1cd600bc007861b0f8a1ebc020809d002e0edc01d944d06ea0484631401782be001e020802f037e215c003801f013a008c0078017076e186c3e287af007615ac5b28d430242312a003c00f002e0edc30d8007008100be143800f801e00bc042803100ca0104011836924fa06fc42b87af16762de40678abe80cb008c01881bf10ae03345bc40318082003c01782ef010a0da40df8857104239ac0fe9075002d003e0328af700ca00bc04285d5001e2c9c018806d06da2afa007c02f00ca02140df885d0e42003c038865905a2194c42b88211cd62c740fe8eae801f00bc0328085037e215c41083e30baa17a461e800f006101c6032807515f601b6036802f010a06fc42b87af25c60824032833d06d21f14410885506721754351807100fa01cc018407d8d4606fc42b883310aa170431293e3297a15542bb854b09de124c03dc49d003d01d6017808500ca06fc42b883310420f8c0b08ac1157e39acadb9333270901ce12390d701c220b43ef80b1029101b6017808506d2008c0328a9f01122a6c123836d21ae2a445bc8085037e2174390885710660ce41f193452b6e07649c24065805e02140df885710661f1441080cd00ca01b4011836916f20dd475986250c4e188c10381ff11962e44123836d21ae2d1c7708c4304ea1e1425b840d0fea0354250830302ae0e42036c1bf10ae03340104065837e215c0668021005e008c0df885d0e42195432980ab10ae0334419882107c62de41ba92e92a8900be032955d005e01b2032cac5005e01b4032802301a501c62e182b529790196032804102ca06fc42b87af0f8a21548b28063156d01be9c293e3268a56dc16e84c51c55018e08381211e2206ec3729110805f01c40328ab700e2010404e802f00c62bea017c073037e01c4011809d1042138c006806f0f523acc017407180e60104066807080c70f04031402f8f5e193c17b92e3005e2bea039c857037d01c6011806f96ca2dfc04e806f0fb221640df406f952e193c03281bf10ae215441091650332230c1e08f1125f2482403184d105ae0b4c27180c1001a1b541538d130c8501b603281bf10c21cf40118b7b16fe02740cc897f152d01ae16180ac80cb01040b2806b1c360192035c0fb02c9019601181bf10ae17540b540638e22462c7954061a382010202ec2e9218a06dc06c40599dee007a026c62507ce4c343eb87db0ce220cc3908284809720cc41085c101be3aca003c00703c901260038520808f001c9a0403f800e3c9201dc007232d00e600392fe806b1ad4ae8400f8b8a06fc42e8721067209f4311958f2032079c11680ab001d00c658d8b23162a0224593400f801e04ea016c2f5078a215c42a88610f5e45943dc873d019248ac1ac940d07d218fc32089e505ae05c2014c029000500ae2688170805300340888029005602146d1808513720214a69802d010a4b12016c085005a215c3d7803502e621543dc91650f8a151c020859903be2fa417a8f210062032c77b8c5e806b3b1408c402da3a655f2015c02b121e0102015c029010a005c0fe80d717d100a6042811116e9007e0148c1b003e4b62013c2fd058d007e0118f99003e01c4014401f804e007c0798d82803f007c01c8040803f00b400f92cf1b1236141768be4804f007c967802900821bf401a8039004e4ddc0154039a7e200a201ad2cf003e00a437e802721064b72015c01f259e301c0f18c02804b0bd41e287b0803f0104967801f00562aa41e282f500521bf44da81b9066a2bf200fc039005600ec014896d0dfa06e401a8ce10d421a2c9f88029003e01d4012403580521bf496789b5180e00fc6de401f80521bf400f83b7259e00940dd85b70aee40847828047180605bc6f3402580521bf400f83b7004a011c0e990210b6d0096967801f004a00d421f404780521bf496789b5174231ac01fc2f503b500ee01f8029003e0edc1f180470076) (ReplayFast.packedGroup 6 0x188404f80a0801337240048efc813f03cc1e28033011a25e445a809e814300cc1e289e112c2027e04c8e66813b3744079808d15fd026e9cd862b0c4235ec0468aea81331d643ec808387d200241f3404385ea21b443788750f5e1d6439e831f298223aa01cc039008500ce019804280af16fc04182010412029c04c820505ea1abc04d805500ae3dac3df871d0bed026e053808305ea02b40638f3b0cfa167c436886f03921ebc3ac862c81330bd435784d10afe48ac436886f0f5e1c2c3ac91c311d6047408687750391020e2df83c505ea1abc9d48ec30666396471f8dc904020814104886d00aa08dc05387af2386279408687750f4e030c0e482e309ae3c12007c02527521e0c8e387dd00a6003a006c00d14cd01161c98045078a013a036c57700b701fc2db404381060102016c02d0dee010a00bc06d010201fc0204011802e016a001c0110005025e1b28002812b57d40014093a00e000a046d1270005022e00b87e0811333840014087a7e2000a042d1d50005020e2b18002810346f4001407f8dfa000a03ec6bb000501be35c800280db1adc0014065802e335a02ec0171965013e00b809c809b005c1f0404b802e3362024c01716a1010e00b8b54807f005c673403b802e2b2a01cc00306e233bc5f140338706000a018c06b074100be1d5806b073d00b600b87cb165d00a66778002804f005c04e83c51665003650680032bca005c00180230056027400693f12382009c0168b331306020c5bb400d805600a4006802d827a005c015809d1aba57f2006c01700461ab404e8b3313060f1407e81bd00ea014474e85850fb21f543ab87590ebe459409a8347068601cc915800d05fe0b3405a4027802e02740138b7a80574ddc00140298ae601042b68d3300061ae437e806500da129a013c9bf1aba2fba00ec09916e9006603587728007000c00bc05d0081000e0218029004600bc00b804b000618940388032802f00e400b806f000600c400c8033005600ec17b83b70c3a0134168811303d1005e01c8003004e0b6400e801700320f0417b81f5005d005e186802f00ce00ca001c003002d009e0018017004e00bc0378029013a4ffc0164027803a000c00c80170052027401686af004e0edc017804f02de06ec21f40278056009c01740038072008c0218003006200fc024802a807f00cc020856b00c600fa024c02900320a3c079804b040a01248e240718b8201c432991f3108212dca0b40718976408a00ec0230061006e0358006800b0bd435781cc8007010400283ab000601ac00d8697060e01c4254801d268e021c724923a803701ac1d592f70036021c348406f800a00aa033c3ab009a0eec03e839c807b18945e6920b0aa90016002800300d50016001804107561a44020808100de001400380670079007e035801e80bb306c08b81b100ba010a03ec56b00d501460288e5880f31d7c437405b80462d42006c05b001901d629b800c80e7112c006401f894a007a038c49f003d01be2c8801e80db163c00f406b82d2007a033c503003d019627e801e80c71b5c00f405d80ba0cda02fc053031500561e287d7002a0fa2001c003257d013e001805e8097000c6d0404980060ca2021c003251100ee00194708073000c660403380063502018c00316f900be0018dae805b000c5f8402b80062be2014c0031b6d00660018c66802f000c6d94007896a007a002c167003d000e00182e10009000e00180071372001c6d186a3008200a4002802f000e027400b83b70032317c55981bf10ae21840e0873d039500660028049037e00bc0038d9f0052027442a886122ca06545f4803107761f9c96240178052001c011809d000600140178ec5003229745f481bd037e20dc8ef885710c2005c1dd82f90e8a1ebc39e8ee506460fb40a985730066061a014c041000a001c02e8734801f029c161802a800700141708003000a001c6d18935005200ec65c802d0c9e0104380800f00722aca007c6a3000a0a3c8b48f2b106e003c96d403b80760012001c005000600eead2804080070014170804112da000c016c0071b3e368c0188ab3061a00b2018c1bf10aa45940038da30d462f346ce402d837e215c41980071b4600141dd8ab31912362c13680d0800b0014020400f89a2003a002c02d0046001401881bf10ae1ebc133944c80630014016808b042a00c418696052b9a4b3a018c02d011607f4002802f01ae2fca002c02d000a00ec988804b07763cac2bb802d011607f4018809d01b22e4c42b87af008600ba025c02d011607f45c988570f5e00c404e802f00962194021404b805a022c0fe802f04b24314021d2a12bf900ee5c9885d0e42215c3d78031005a00140178645022a45a401d808b03fa4b8c0c9805525422fbc553809317d500ee0168005022a1914018809d06d24472018c02d000a0f8c001802d26222e4c42a916510ae20cc1f18003022a482401d803116d500ee8b483c71e2a2e4c42e87210e3a215c41983e300060ce435193711bba194c4578af315ea043c2e28f450ff61842018cc651b4e51fc6d6402d805e001c5788da3126a1a8c0188cb900762fa400c81730082166401686c680770104003873502e616640df88610e7a21548b288570f8a1ebc0038031197200bc57889351b46008c031819f075600ec8b48f2b07ce1c4426882d705a6))) (q (ReplayFast.packedGroup 6 0x4f34a0140138022001c019800d1372013c0078da2802300ac0038be9000600ac2f4800d17e61aac0008011002601049c68039154e01cc1124013805657f45f9804f008223e402381bb087e2e72008c02b000600cc4c5808500de2f8c0308074801f000481b400d80824b240198983001200a4008800301e600340238b74801b000c0798009003a10e4019898300520044015802d009a447a004c0412382000a003c0f3000500160318094800700cc00189c30056000c0278007000a26f44ba93ff1315001600280410006555c34680930279001600380050006008c4c1802b009e010401489c3137226bc2cc8173131622044d982f5078a1abc007801504121ebc41991c3137a07441628261007a56dc24c80af1605001e00189be800b04f4001c02300560014003811b00120e4c00580130082001c5f98d7f01fa032c3ac87d917e6013c001808b009a31a41f4908f007606ec0d6959f15f5000e3ec804f00064b2c02c882f0019004e003800500122fcc0058d7f05ea046c1c9804f019657dc7338c690776010400192cb001b0eac017806b1f6e0682004c009001a2fbc002804f008648ac00080171b4d00360208009000a001c027807f0052021c00682f500863cec0ed8d76801b01fc0278beb0f16424c0dd811d0256016c0db908c8013001c02780cb02360eec022808b078a2fbc0208bd50ad600240dd80588013013c014801b010e02245f18aa717d61a2c7a7800100321f548b28f92800b007c002833900410016002804103a64b22002c041000e032c03f92c9000a424c2d54005800a01a403f8007019616dc0d8819a800b004c02080290022003400f8007004a2034004811b072603f40088339019601640024025803e004c07e804100520044006806d00a1004e020802916dd004603a8b6e801b0104014801f034e005c0088b91170603f40064011803e01040148017004a07ec00b81bb00264fcc0084013834e06ec009878b00b9004e07e8012804b2e545c78b81000201cc07e80791c49007e0158b32800f001c01580231666010401480230056001c00f8b7900422dfc59a8b7b25922dbc3128bcd10da21bc41987592cb2399c5a1867505e6183c3088b65093609b40184021804e2dfa00fc0070042008c003804116fe2a5c0278089003e01f41768b32803f0224043807d1722012459c801f05b22a5a00fc21116ed004e2f4800d80e611948484007800e013a004c07f2125001e005800d001201040158bef17c61ab40098bed17de006c55382d92bfa01fc5ea800700cd006eafe86d901262f545f48bed0c4a01c2009c08b173a0cf43d69165179a2fb2006c00900562fca004c04f0026470c3d787d70f5a1ee417a801b008201fc014800d0102002434595f71cce31a41dd93e4803723ac1e280e28027470c3da87230f5a1ee417a831902360104014800901fa57dc73388eb0eba04c463483bb14ce06ec1d5801309e201ac0f580188027470c3da872301fa04c40e182f50f5a1ee473383c3006a1ad4403873903da18c4404851d099a17b405a4009808216648e187af0fae1eb48b28d7f1af624ac0ad86af1d8648ac1e291b1222600242c18549059a07b405a4009a3861ebc3eb87ad22ca056c761922b078a134416683e7006e0fa2003c68b01010006000863500562fb2000c0010c6a0d2a002c04d21190006027800500aa001c00085bf05ea18fc31586410d560f1404c88eb0012020c3eb870b0a2a002c04d400580020bd4320804f078a46a40ad80050f761d643d787d925420f9c0c18056800f4e6c000c6350002001c032400b80520102003c0010c5618d400540018bd2000407981148003000417a86350c7e18ac32086ab000e004c02a85eb046a007c4758025236a1d8495091c3040600fc77e801b0a2a02dca46805f0ea613dc8fc80dd0ae21d6a00dcefd0aee13bc6ae8a5d0a92006a01fc0010d561904315863f0c6a001c0098025236a4a8410180550bd608d400f88eb05ea1d8405b84ef23860b5c01f8dc90aee15240a0807b081212a201fc9e5021a0562012c6ab0c8218fc00080550bd608d400f88eb078a1f6443783e907ce3b0c16b82f50b3e00948e187ad0bce14542a4814a804b04740c18170803f0f1417a87bb0e4a1d643d7870b10ea1f6495091c301663b0c1f483e704060b5c08281410da213cc27b859f0b0d004e1e282f506d6001419981bb0aee060c2cf801300b637da009c31902da29fc6b0856b003d001e00082f50c6a001c8d4803b1901001e1e282f50c7e190435585eb000e1f1c3e291b50eb21f5c47583e913ca004a003c6ab0c8218fc00080550bd60094019803f1326552400382911df900fe35586410c7e000402a85eb004a0f1431a80431d863204003c577078a0bd49688c7302a61f5c385948909de001a012c2f5063a00943c193a90fba1eb416b92430bce02dc28a80e7038a052c2ab92d118bd004e1e282f50f8e1cec3e291b50ec221d43eb91c301663b0c1f4801307cd00ee3dd87590f5e1f143ec8076800318d431586210002002c025808d0075002e079803e80030bd431586410d560f1404e80530002002c0478f6b0f061d6410787d90e863b1c1f3409d8c4218ac31a809f013a01bc1e282f50c7e19043558099235223ac2f580f7001215dc04187d70e1613bc293409f85ea18d431f862b0c82) (q (ReplayFast.packedGroup 2 0xe0008dab1b36013c006802b17d640dc3108115011a2bcc1028783008203f40148d76800300340088013000a16fc00180330bd200040488afb271a0102002c013001216fc0088003006600340488005009e003c0058d7e800b025c0204001809e16fc000800f238e005409e820509e200144ba40158002) (ReplayFast.packedGroup 0 0x118007002e000400180331375)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39010 : (runProg 6 (evenMask 217) (s39010,get4 s39010 0) p39010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h84 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,Z6916,(R u1 Z3 1)⟩,⟨Z873,Z4944,Z873,Z873⟩,⟨Z1655,Z5482,Z1655,Z1655⟩,⟨(R Z2660 u116 116),(R Z5857 u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z290,(R (R Z4009 u42 42) u106 106),(R (R Z7200 u52 52) u116 116),Z290⟩,⟨Z1049,(R Z5046 u127 127),Z1049,Z1049⟩,⟨Z1845,(R Z5573 u117 117),Z1845,Z1845⟩,⟨(R u121 Z2952 121),(R Z6132 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4459,(R Z7701 u108 108),(R Z514 u15 15)⟩,⟨(R u57 Z1251 57),(R Z5281 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2125 121),(R (R Z5663 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3304 126),Z6376,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z663,Z4786,Z663,Z663⟩,⟨(R u84 Z1438 84),Z5387,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2413,(R (R Z5761 u42 42) u106 106),Z2413,Z2413⟩,⟨Z3495,Z6628,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z6988 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),Z4967,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),(R Z5502 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z5968,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4119 u127 127),(R Z7356 u28 28),(R u7 Z339 7)⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨Z1893,(R Z5594 u117 117),Z1893,Z1893⟩,⟨Z3018,Z6212,Z3018,Z3018⟩⟩,⟨⟨Z550,(R Z4527 u102 102),(R (R Z7774 u52 52) u116 116),Z550⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5306 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2233,Z5695,Z2233,Z2233⟩,⟨Z3335,(R (R Z6444 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z703 u110 110),Z4832,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1498,Z5423,Z1498,Z1498⟩,⟨Z2461,(R (R Z5777 u42 42) u106 106),Z2461,Z2461⟩,⟨Z3534,(R (R Z6682 u52 52) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R (R Z7051 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z943,Z4995,Z943,Z943⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5520 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2843,Z6018,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z422 65),Z4265,(R (R Z7510 u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5234 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R (R Z5615 u42 42) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z6268,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z583,(R (R Z4579 u42 42) u106 106),(R (R Z7817 u52 52) u116 116),Z583⟩,⟨Z1360,Z5328,Z1360,Z1360⟩,⟨Z2262,(R (R (R Z5715 u42 42) u102 102) u106 106),Z2262,Z2262⟩,⟨Z3385,Z6508,Z3385,Z3385⟩⟩,⟨⟨Z772,(R (R Z4866 u42 42) u106 106),Z772,Z772⟩,⟨Z1557,Z5440,Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z5795 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,(R Z6738 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z7128 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5546 u42 42) u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2920,Z6068,Z2920,Z2920⟩⟩,⟨⟨Z469,(R (R Z4381 u42 42) u106 106),(R Z7639 u108 108),Z469⟩,⟨(R Z1204 u20 20),(R Z5259 u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2052,Z5644,Z2052,Z2052⟩,⟨(R u126 Z3200 126),Z6320,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u79 Z628 79),(R Z4709 u117 117),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1393,Z5360,Z1393,Z1393⟩,⟨(R Z2342 u110 110),(R (R Z5739 u102 102) u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3437,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z803,(R Z4898 u117 117),Z803,Z803⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5463 u102 102) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2608 u116 116),Z5825,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3632,Z6858,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R (R Z6930 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z884,Z4950,Z884,Z884⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨(R Z2664 u116 116),(R Z5861 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4047 u127 127),(R (R Z7253 u28 28) u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5053 u117 117) u127 127),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5580 u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2956 121),(R (R Z6164 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4469 u102 102),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z518 u15 15)⟩,⟨(R u121 Z1270 121),Z5286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R (R Z5667 u42 42) u106 106),Z2189,Z2189⟩,⟨Z3317,(R (R Z6396 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z679,Z4800,Z679,Z679⟩,⟨Z1461,Z5394,Z1461,Z1461⟩,⟨(R Z2424 u15 15),(R (R Z5765 u42 42) u106 106),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3503,Z6644,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R Z7005 u108 108),(R u1 Z36 1)⟩,⟨Z907,Z4972,Z907,Z907⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨Z2829,Z5984,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z343 7),Z4199,(R Z7392 u108 108),(R u7 Z343 7)⟩,⟨Z1112,Z5214,Z1112,Z1112⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R Z5598 u42 42) u102 102) u106 106),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z6226 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,(R (R Z4551 u102 102) u127 127),(R Z7787 u108 108),Z557⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨(R Z2239 u108 108),(R Z5701 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,Z6460,Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4840,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u126 Z1535 126),(R Z5427 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2469 46),(R (R Z5781 u42 42) u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3548,(R (R (R Z6696 u52 52) u108 108) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7073,(R u65 Z69 65)⟩,⟨Z958,(R (R (R Z5002 u42 42) u102 102) u106 106),Z958,Z958⟩,⟨Z1771,(R Z5531 u127 127),Z1771,Z1771⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6032,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z436,Z4303,(R (R (R Z7529 u28 28) u52 52) u116 116),Z436⟩,⟨(R u7 Z1145 7),Z5239,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z5621 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6282,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4607 u117 117),(R (R Z7832 u52 52) u116 116),(R Z594 u108 108)⟩,⟨(R Z1365 u28 28),Z5340,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2296 46),(R Z5722 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3412,(R (R Z6526 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z780 u15 15),Z4870,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1564,(R (R Z5444 u42 42) u106 106),Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R Z5801 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z6755,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3880,(R Z7136 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5021,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,(R (R (R Z5550 u42 42) u106 106) u127 127),Z1818,Z1818⟩,⟨(R Z2927 u116 116),(R (R Z6094 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z483,Z4399,(R Z7656 u108 108),Z483⟩,⟨(R u84 Z1219 84),(R Z5266 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5648 u117 117),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3206 126),(R Z6336 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z635,(R Z4729 u127 127),Z635,Z635⟩,⟨(R u84 Z1425 84),(R Z5366 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5745 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,Z6580,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z4903 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5467 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z5829,Z2613,Z2613⟩,⟨Z3642,(R Z6865 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,Z6958,(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z4954,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),(R Z5493 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5866,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4071,(R Z7274 u108 108),(R u7 Z305 7)⟩,⟨Z1077,Z5194,Z1077,Z1077⟩,⟨(R (R Z1870 u108 108) u116 116),Z5584,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z6180,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4485,(R (R Z7755 u28 28) u108 108),(R u79 Z526 79)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R (R (R Z5671 u42 42) u106 106) u127 127),Z2198,Z2198⟩,⟨Z3321,(R Z6412 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z684,(R Z4812 u127 127),Z684,Z684⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u79 Z2431 79),(R (R Z5769 u42 42) u106 106),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3519,Z6656,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R (R Z7029 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z915,(R (R Z4981 u42 42) u106 106),Z915,Z915⟩,⟨(R Z1734 u42 42),(R Z5510 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2833,Z5998,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4215 u42 42) u106 106),(R (R Z7442 u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1123,(R Z5221 u127 127),Z1123,Z1123⟩,⟨Z1925,(R Z5606 u102 102),Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z6236,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4561 u42 42) u106 106),(R (R Z7796 u52 52) u116 116),(R Z569 u28 28)⟩,⟨Z1337,Z5315,Z1337,Z1337⟩,⟨Z2248,(R Z5706 u127 127),Z2248,Z2248⟩,⟨Z3357,Z6476,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4857 u102 102),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u126 Z1542 126),(R Z5432 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127),Z2500,Z2500⟩,⟨Z3566,Z6708,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R Z7085 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R Z5009 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,(R Z5537 u102 102),Z1788,Z1788⟩,⟨Z2888,Z6042,Z2888,Z2888⟩⟩,⟨⟨Z446,(R Z4327 u102 102),(R (R (R Z7562 u52 52) u108 108) u116 116),Z446⟩,⟨Z1182,(R Z5246 u127 127),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z5629,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u108 108),Z6292,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4635 u117 117),(R (R (R Z7844 u52 52) u108 108) u116 116),(R Z598 u108 108)⟩,⟨Z1374,Z5347,Z1374,Z1374⟩,⟨(R u46 Z2302 46),(R Z5729 u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3422,(R Z6534 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z787 79),Z4876,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1574 u15 15),Z5452,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2548 121),(R Z5811 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z6784,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R Z7159 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1027,Z5033,Z1027,Z1027⟩,⟨Z1823,(R Z5558 u127 127),Z1823,Z1823⟩,⟨(R u57 Z2939 57),Z6112,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4427 u102 102),(R Z7663 u108 108),(R Z490 u106 106)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5271 u42 42) u106 106),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u57 Z2095 57),(R Z5652 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R (R Z6344 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z650 u69 69),(R Z4750 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1429 84),(R (R Z5374 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5753 u42 42) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3469,(R (R Z6594 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R (R Z5471 u42 42) u106 106),Z1637,Z1637⟩,⟨Z2632,(R Z5836 u127 127),Z2632,Z2632⟩,⟨Z3651,(R Z6878 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z6976,(R u65 Z21 65)⟩,⟨Z897,Z4961,Z897,Z897⟩,⟨(R u65 Z1694 65),(R Z5498 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),(R Z5872 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4095,Z7298,(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5200,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1877,Z5589,Z1877,Z1877⟩,⟨(R u121 Z2964 121),(R Z6196 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R Z4515 u42 42) u102 102) u106 106),(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),(R Z543 u67 67)⟩,⟨Z1288,(R Z5302 u127 127),Z1288,Z1288⟩,⟨Z2210,Z5685,Z2210,Z2210⟩,⟨Z3325,Z6432,Z3325,Z3325⟩⟩,⟨⟨Z695,Z4824,Z695,Z695⟩,⟨Z1487,Z5419,Z1487,Z1487⟩,⟨Z2454,(R (R (R Z5773 u42 42) u106 106) u127 127),Z2454,Z2454⟩,⟨Z3527,(R (R Z6668 u52 52) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,Z7035,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R Z4990 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5515,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2838,Z6010,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z405 1),(R Z4239 u117 117),(R (R (R Z7484 u52 52) u108 108) u116 116),(R u1 Z405 1)⟩,⟨Z1127,Z5227,Z1127,Z1127⟩,⟨Z1931,(R (R Z5611 u42 42) u106 106),Z1931,Z1931⟩,⟨(R u121 Z3047 121),Z6252,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z575,(R (R Z4569 u42 42) u106 106),(R Z7808 u108 108),Z575⟩,⟨Z1341,Z5322,Z1341,Z1341⟩,⟨Z2252,(R (R (R Z5711 u42 42) u102 102) u106 106),Z2252,Z2252⟩,⟨Z3376,(R (R Z6488 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4862 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1547,Z5436,Z1547,Z1547⟩,⟨(R Z2504 u110 110),Z5790,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3572,Z6715,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R (R Z7116 u52 52) u116 116),Z141⟩,⟨(R u84 Z1007 84),(R (R Z5013 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1794,(R (R Z5542 u42 42) u106 106),Z1794,Z1794⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6052,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z457,Z4359,(R Z7601 u108 108),Z457⟩,⟨Z1197,Z5251,Z1197,Z1197⟩,⟨Z2041,Z5640,Z2041,Z2041⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6304,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4671 u127 127),(R (R (R Z7851 u52 52) u108 108) u116 116),(R Z620 u15 15)⟩,⟨Z1389,(R (R Z5353 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2310,(R (R Z5734 u102 102) u117 117),Z2310,Z2310⟩,⟨Z3428,(R Z6548 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z794 79),(R Z4888 u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1580,(R Z5458 u102 102),Z1580,Z1580⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5819 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3616,(R (R Z6844 u28 28) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z3991,(R Z7169 u108 108),Z267⟩,⟨Z1041,Z5039,Z1041,Z1041⟩,⟨Z1831,Z5563,Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6124,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z496,Z4437,(R (R (R Z7683 u52 52) u108 108) u116 116),Z496⟩,⟨(R u57 Z1244 57),(R (R Z5275 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),(R (R Z5659 u102 102) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6360,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),Z4778,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1433,(R (R (R Z5378 u42 42) u106 106) u117 117),Z1433,Z1433⟩,⟨Z2402,(R (R (R Z5757 u42 42) u106 106) u117 117),Z2402,Z2402⟩,⟨Z3488,Z6610,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z856 65),Z4940,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1644,Z5478,Z1644,Z1644⟩,⟨(R Z2638 u52 52),(R Z5842 u127 127),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3670,(R (R Z6899 u52 52) u116 116),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,Z6920,(R u1 Z4 1)⟩,⟨Z881,Z4945,Z881,Z881⟩,⟨Z1656,Z5483,Z1656,Z1656⟩,⟨(R Z2661 u116 116),(R Z5858 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4011 u42 42) u106 106),Z7206,(R (R Z294 u69 69) u72 72)⟩,⟨Z1054,Z5049,Z1054,Z1054⟩,⟨Z1848,(R Z5576 u127 127),Z1848,Z1848⟩,⟨(R u121 Z2953 121),Z6136,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4461,(R (R (R Z7728 u52 52) u108 108) u116 116),(R Z515 u15 15)⟩,⟨(R u57 Z1254 57),Z5283,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),(R (R Z5664 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),Z6380,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4789 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1440 84),(R Z5389 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2415,(R (R Z5762 u42 42) u106 106),Z2415,Z2415⟩,⟨Z3498,Z6632,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R (R Z6990 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R Z4968 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z5503 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z5972,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4191,(R (R Z7358 u28 28) u108 108),(R u7 Z340 7)⟩,⟨Z1107,Z5209,Z1107,Z1107⟩,⟨Z1895,Z5595,Z1895,Z1895⟩,⟨(R u57 Z3019 57),Z6216,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,(R Z4531 u102 102),(R (R Z7780 u52 52) u116 116),Z551⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5307 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u108 108),(R Z5697 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3337,Z6448,Z3337,Z3337⟩⟩,⟨⟨(R Z704 u110 110),(R Z4834 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1499,Z5424,Z1499,Z1499⟩,⟨Z2463,(R (R (R Z5778 u42 42) u106 106) u127 127),Z2463,Z2463⟩,⟨Z3545,Z6688,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z7059,(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z4998 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5521 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2848,Z6020,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4273 u42 42) u106 106),(R Z7518 u108 108),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5235,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6272,Z3071,Z3071⟩⟩,⟨⟨Z586,(R (R Z4583 u42 42) u106 106),(R Z7823 u108 108),Z586⟩,⟨(R Z1362 u28 28),(R (R Z5330 u42 42) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u42 42),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3386,Z6512,Z3386,Z3386⟩⟩,⟨⟨Z775,(R (R (R Z4867 u42 42) u106 106) u127 127),Z775,Z775⟩,⟨Z1558,Z5441,Z1558,Z1558⟩,⟨(R u57 Z2515 57),Z5796,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,Z6739,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,(R (R Z7133 u28 28) u108 108),(R Z165 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5018 u42 42) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1815 u67 67),(R (R (R Z5547 u42 42) u106 106) u117 117),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2924,Z6080,Z2924,Z2924⟩⟩,⟨⟨Z472,(R (R Z4383 u42 42) u106 106),(R (R Z7641 u52 52) u116 116),Z472⟩,⟨(R Z1205 u20 20),(R Z5260 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2073,Z5645,Z2073,Z2073⟩,⟨(R u126 Z3201 126),Z6324,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u79 Z629 79),(R Z4711 u117 117),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1421,(R Z5362 u127 127),Z1421,Z1421⟩,⟨(R Z2344 u110 110),(R Z5741 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3441,(R Z6568 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z811,(R Z4899 u117 117),Z811,Z811⟩,⟨Z1606,(R (R Z5464 u42 42) u106 106),Z1606,Z1606⟩,⟨(R Z2610 u116 116),Z5826,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3633,(R Z6859 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3719,Z6937,(R u1 Z10 1)⟩,⟨(R Z885 u20 20),(R Z4951 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5487 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z5862 u127 127),Z2665,Z2665⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4059,(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5054,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1867 u116 116),(R Z5581 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2957 121),Z6168,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4473 u42 42) u106 106),(R Z7740 u28 28),(R Z519 u15 15)⟩,⟨(R u121 Z1271 121),Z5287,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2190,(R (R (R Z5668 u42 42) u106 106) u117 117),Z2190,Z2190⟩,⟨Z3318,Z6400,Z3318,Z3318⟩⟩,⟨⟨Z680,(R (R Z4803 u42 42) u106 106),Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),Z5395,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2425 u15 15),(R (R Z5766 u42 42) u106 106),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3505,(R (R Z6646 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R Z7018 u108 108),(R u1 Z37 1)⟩,⟨Z908,(R Z4975 u117 117),Z908,Z908⟩,⟨Z1715,(R Z5507 u127 127),Z1715,Z1715⟩,⟨Z2830,Z5988,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z344 7),Z4205,(R (R (R Z7393 u52 52) u108 108) u116 116),(R u7 Z344 7)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5600 u102 102),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z6228 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z559,(R (R Z4553 u42 42) u106 106),(R (R Z7789 u52 52) u116 116),Z559⟩,⟨Z1325,(R Z5312 u127 127),Z1325,Z1325⟩,⟨(R Z2240 u108 108),(R Z5702 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,Z6464,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4842,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u126 Z1536 126),Z5429,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,(R (R (R Z5782 u42 42) u106 106) u127 127),Z2472,Z2472⟩,⟨Z3550,(R Z6700 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R (R Z7080 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5003 u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1773,(R (R (R Z5532 u42 42) u102 102) u106 106),Z1773,Z1773⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6036,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z440,(R Z4309 u127 127),Z7532,Z440⟩,⟨(R u7 Z1146 7),Z5241,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z5624 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6284,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z595 u108 108),Z4611,(R Z7837 u108 108),(R Z595 u108 108)⟩,⟨(R Z1366 u28 28),(R (R Z5342 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2297 46),(R Z5726 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3413,(R (R Z6528 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z782 u15 15),(R Z4872 u117 117),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1566,Z5446,Z1566,Z1566⟩,⟨(R u121 Z2541 121),Z5804,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R (R Z6762 u52 52) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3881,(R Z7141 u108 108),(R u84 Z187 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5025 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,Z5551,Z1819,Z1819⟩,⟨Z2928,Z6100,Z2928,Z2928⟩⟩,⟨⟨Z487,(R Z4405 u117 117),(R (R Z7658 u52 52) u116 116),Z487⟩,⟨(R u84 Z1221 84),(R (R Z5268 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5649 u117 117) u127 127),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3208 126),Z6338,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4731 u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1426,(R Z5367 u102 102),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5748 u102 102) u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3452,Z6584,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z825 1),Z4925,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5468 u42 42) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2626,(R Z5831 u127 127),Z2626,Z2626⟩,⟨Z3645,(R (R Z6867 u52 52) u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,Z6968,(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z4955 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1677 1),(R Z5495 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5868 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4075,(R Z7287 u108 108),(R u7 Z309 7)⟩,⟨Z1079,Z5195,Z1079,Z1079⟩,⟨Z1871,(R Z5586 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6184,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z529,Z4501,(R (R (R Z7757 u28 28) u52 52) u116 116),Z529⟩,⟨(R u121 Z1279 121),Z5292,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,Z5673,Z2200,Z2200⟩,⟨Z3322,Z6416,Z3322,Z3322⟩⟩,⟨⟨Z689,(R (R Z4816 u42 42) u106 106),Z689,Z689⟩,⟨Z1476,(R (R Z5414 u117 117) u127 127),Z1476,Z1476⟩,⟨(R u79 Z2434 79),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3521,(R Z6660 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R Z7031 u108 108),(R u1 Z41 1)⟩,⟨Z917,Z4982,Z917,Z917⟩,⟨Z1735,(R (R Z5511 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2834,Z6002,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z396 1),Z4227,(R (R Z7449 u28 28) u108 108),(R u1 Z396 1)⟩,⟨Z1124,Z5222,Z1124,Z1124⟩,⟨(R u46 Z1926 46),(R (R Z5608 u42 42) u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3033 57),Z6240,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4563 u42 42) u106 106),Z7798,(R Z570 u28 28)⟩,⟨Z1338,(R (R Z5317 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2249,(R (R (R Z5708 u42 42) u102 102) u106 106),Z2249,Z2249⟩,⟨Z3372,(R Z6480 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4859 u42 42) u106 106),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u126 Z1544 126),(R (R Z5433 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5786 u42 42) u106 106),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3568,(R (R Z6710 u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R (R Z7093 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5010 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1789,(R (R Z5538 u102 102) u117 117),Z1789,Z1789⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6044,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z451,(R (R Z4329 u42 42) u106 106),(R (R Z7566 u52 52) u116 116),Z451⟩,⟨Z1184,(R Z5247 u102 102),Z1184,Z1184⟩,⟨Z2030,(R Z5631 u127 127),Z2030,Z2030⟩,⟨(R (R Z3121 u108 108) u116 116),Z6294,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z599,Z4639,(R (R Z7848 u52 52) u116 116),Z599⟩,⟨Z1375,(R Z5348 u117 117),Z1375,Z1375⟩,⟨(R u46 Z2304 46),(R Z5730 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3424,(R Z6536 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z788 79),(R Z4879 u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1577 u15 15),(R Z5453 u127 127),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2556 u117 117),Z5814,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,(R (R Z6791 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R (R Z7165 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1030,Z5034,Z1030,Z1030⟩,⟨Z1825,Z5559,Z1825,Z1825⟩,⟨(R u57 Z2941 57),Z6114,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4429 u42 42) u106 106),(R Z7674 u108 108),(R Z491 u106 106)⟩,⟨Z1235,(R (R Z5272 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6348,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4771,Z652,Z652⟩,⟨Z1430,(R (R Z5375 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5754 u42 42) u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3470,(R (R Z6596 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),Z4934,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1638,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1638,Z1638⟩,⟨(R Z2634 u52 52),(R Z5837 u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3656,(R (R (R Z6879 u52 52) u108 108) u116 116),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R Z6978 u108 108),(R u65 Z22 65)⟩,⟨Z899,(R Z4962 u117 117),Z899,Z899⟩,⟨(R u65 Z1695 65),(R Z5499 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),Z5956,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4099,(R Z7333 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5203,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1879,Z5590,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6200,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,(R Z4521 u102 102),(R (R Z7765 u28 28) u108 108),Z546⟩,⟨Z1296,(R Z5303 u117 117),Z1296,Z1296⟩,⟨Z2212,(R Z5689 u117 117),Z2212,Z2212⟩,⟨Z3326,(R Z6436 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z700 u110 110),(R Z4825 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1495,(R Z5420 u102 102),Z1495,Z1495⟩,⟨(R u46 Z2455 46),(R (R Z5774 u42 42) u106 106),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3528,Z6672,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7043 u28 28),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R Z4991 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5517 u117 117),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2839,Z6012,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z415 65),(R Z4251 u127 127),(R Z7485 u108 108),(R u65 Z415 65)⟩,⟨Z1128,Z5228,Z1128,Z1128⟩,⟨(R u46 Z1935 46),(R (R Z5612 u42 42) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3048 121),(R Z6256 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z577,(R (R Z4571 u42 42) u106 106),(R (R Z7810 u52 52) u116 116),Z577⟩,⟨Z1353,(R Z5323 u117 117),Z1353,Z1353⟩,⟨Z2259,(R (R (R Z5712 u42 42) u102 102) u106 106),Z2259,Z2259⟩,⟨Z3378,Z6492,Z3378,Z3378⟩⟩,⟨⟨Z758,(R (R Z4863 u42 42) u106 106),Z758,Z758⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5792 u117 117),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3574,Z6716,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z159,Z3861,(R Z7118 u28 28),Z159⟩,⟨(R u84 Z1008 84),(R (R Z5014 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1799,(R (R Z5543 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2907,Z6056,Z2907,Z2907⟩⟩,⟨⟨Z461,Z4371,(R (R (R Z7628 u52 52) u108 108) u116 116),Z461⟩,⟨Z1198,Z5255,Z1198,Z1198⟩,⟨Z2042,Z5641,Z2042,Z2042⟩,⟨(R u126 Z3195 126),Z6308,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4679 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1390,Z5355,Z1390,Z1390⟩,⟨Z2332,(R Z5735 u102 102),Z2332,Z2332⟩,⟨Z3430,(R (R Z6556 u28 28) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z796,Z4891,Z796,Z796⟩,⟨(R u79 Z1582 79),(R Z5459 u102 102),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5821,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3617,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z268,Z3995,(R (R Z7172 u52 52) u116 116),Z268⟩,⟨Z1044,Z5040,Z1044,Z1044⟩,⟨Z1833,(R Z5565 u127 127),Z1833,Z1833⟩,⟨(R u121 Z2949 121),Z6126,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z497,Z4443,(R Z7684 u108 108),Z497⟩,⟨(R u57 Z1245 57),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2105 u42 42),(R Z5660 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3301 126),(R Z6364 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z657,(R Z4780 u117 117),Z657,Z657⟩,⟨(R u84 Z1434 84),(R (R Z5379 u42 42) u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R (R Z5758 u42 42) u106 106),Z2404,Z2404⟩,⟨Z3489,(R Z6614 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z859,(R Z4941 u102 102),Z859,Z859⟩,⟨Z1649,Z5479,Z1649,Z1649⟩,⟨Z2652,Z5850,Z2652,Z2652⟩,⟨Z3672,Z6904,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,Z6923,(R u1 Z5 1)⟩,⟨Z882,Z4946,Z882,Z882⟩,⟨Z1657,(R Z5484 u117 117),Z1657,Z1657⟩,⟨(R Z2662 u116 116),(R (R Z5859 u117 117) u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4027,Z7239,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5050 u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1851,(R Z5577 u117 117),Z1851,Z1851⟩,⟨(R u121 Z2954 121),Z6160,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z516 u15 15),Z4463,(R (R Z7732 u52 52) u116 116),(R Z516 u15 15)⟩,⟨(R u121 Z1265 121),(R Z5284 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R (R Z5665 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6392,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4795 u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1443,Z5390,Z1443,Z1443⟩,⟨Z2418,(R (R Z5763 u42 42) u106 106),Z2418,Z2418⟩,⟨Z3500,Z6636,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3780,(R (R Z6997 u28 28) u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z905 84),(R (R Z4969 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),(R Z5504 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2827,Z5976,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),Z4195,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u7 Z341 7)⟩,⟨Z1108,Z5210,Z1108,Z1108⟩,⟨Z1897,Z5596,Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z6220 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,(R (R Z4539 u102 102) u117 117),(R Z7783 u108 108),Z553⟩,⟨Z1316,(R Z5308 u117 117),Z1316,Z1316⟩,⟨(R Z2237 u108 108),(R Z5698 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3339,Z6452,Z3339,Z3339⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4837 u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u126 Z1530 126),Z5425,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2465 46),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3546,(R Z6692 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7064 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z4999,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,(R (R Z5522 u42 42) u106 106),Z1765,Z1765⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z6022 u52 52) u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4275 u42 42) u106 106),(R (R Z7520 u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R (R Z5237 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z5618,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6276,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z589,(R (R (R Z4587 u42 42) u106 106) u127 127),(R (R Z7825 u52 52) u116 116),Z589⟩,⟨(R Z1363 u28 28),(R Z5336 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2268 u42 42),(R Z5717 u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3388,Z6514,Z3388,Z3388⟩⟩,⟨⟨Z777,Z4868,Z777,Z777⟩,⟨Z1560,(R Z5442 u127 127),Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R Z5798 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R (R Z6746 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3868,(R Z7134 u28 28),(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5019 u42 42) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5548 u42 42) u106 106),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R Z2925 u116 116),Z6090,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z478,Z4387,(R (R Z7648 u28 28) u108 108),Z478⟩,⟨Z1206,(R Z5261 u102 102),Z1206,Z1206⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5646 u127 127),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3203 126),Z6328,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z631,(R (R Z4719 u117 117) u127 127),Z631,Z631⟩,⟨(R u84 Z1422 84),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u110 110),(R (R Z5742 u102 102) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3443,Z6572,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4900 u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,(R (R Z5465 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2611,(R Z5827 u127 127),Z2611,Z2611⟩,⟨Z3635,(R (R Z6861 u52 52) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z6955 u108 108),(R u1 Z12 1)⟩,⟨(R Z886 u20 20),Z4952,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1666 1),Z5488,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z5864 u117 117),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),Z4063,(R Z7261 u108 108),(R u7 Z302 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5055 u127 127),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5582 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2958 121),Z6172,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z522,(R (R Z4475 u42 42) u106 106),(R (R Z7750 u28 28) u108 108),Z522⟩,⟨(R u121 Z1274 121),(R Z5288 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R (R Z5669 u42 42) u106 106),Z2194,Z2194⟩,⟨Z3319,Z6404,Z3319,Z3319⟩⟩,⟨⟨Z681,Z4804,Z681,Z681⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2427 u15 15),(R (R (R Z5767 u42 42) u106 106) u127 127),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3506,(R (R Z6648 u52 52) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,Z7019,(R u1 Z38 1)⟩,⟨Z909,Z4979,Z909,Z909⟩,⟨Z1718,(R Z5508 u127 127),Z1718,Z1718⟩,⟨Z2831,(R Z5992 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z387,(R Z4211 u102 102),(R Z7394 u108 108),Z387⟩,⟨Z1119,(R Z5218 u117 117),Z1119,Z1119⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5601 u102 102),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3030 57),Z6232,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z561,(R (R Z4555 u42 42) u106 106),(R (R (R Z7792 u52 52) u108 108) u116 116),Z561⟩,⟨Z1328,Z5313,Z1328,Z1328⟩,⟨Z2241,(R (R Z5704 u117 117) u127 127),Z2241,Z2241⟩,⟨Z3353,Z6468,Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4847,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u126 Z1539 126),(R Z5430 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2489,(R (R (R Z5783 u42 42) u106 106) u117 117),Z2489,Z2489⟩,⟨Z3563,(R (R Z6702 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,Z7083,(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R Z5006 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1782,(R Z5534 u102 102),Z1782,Z1782⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6038,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z441,Z4317,(R Z7535 u108 108),Z441⟩,⟨(R u7 Z1148 7),(R Z5243 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z5626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6286 u52 52) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4619 u127 127),(R (R (R Z7838 u52 52) u108 108) u116 116),(R Z596 u108 108)⟩,⟨Z1372,Z5343,Z1372,Z1372⟩,⟨(R u46 Z2299 46),(R Z5727 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3415,Z6530,Z3415,Z3415⟩⟩,⟨⟨(R Z783 u15 15),Z4874,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1568,Z5447,Z1568,Z1568⟩,⟨(R u121 Z2542 121),(R Z5806 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z6764,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3882,(R (R Z7143 u52 52) u116 116),(R (R Z189 u67 67) u72 72)⟩,⟨Z1023,Z5026,Z1023,Z1023⟩,⟨Z1820,Z5552,Z1820,Z1820⟩,⟨(R Z2929 u116 116),Z6104,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4407 u117 117),Z7659,(R Z488 u106 106)⟩,⟨Z1223,(R (R Z5269 u42 42) u106 106),Z1223,Z1223⟩,⟨(R (R Z2081 u72 72) u103 103),Z5650,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6340,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4741 u42 42) u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1427,(R (R Z5372 u102 102) u127 127),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5750 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3454,(R Z6588 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z827 1),(R Z4926 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5469 u42 42) u106 106) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z5832 u117 117),Z2629,Z2629⟩,⟨Z3647,(R Z6874 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,(R Z6972 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R (R Z4956 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z5496,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5869 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4079 u102 102),(R (R (R Z7288 u52 52) u108 108) u116 116),(R u7 Z313 7)⟩,⟨Z1082,Z5196,Z1082,Z1082⟩,⟨Z1874,(R Z5587 u102 102),Z1874,Z1874⟩,⟨(R u121 Z2962 121),Z6188,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,Z4503,(R (R Z7759 u28 28) u108 108),Z535⟩,⟨(R u121 Z1280 121),(R Z5299 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,Z5678,Z2202,Z2202⟩,⟨Z3323,Z6424,Z3323,Z3323⟩⟩,⟨⟨Z690,Z4817,Z690,Z690⟩,⟨Z1479,(R Z5416 u127 127),Z1479,Z1479⟩,⟨(R u79 Z2440 79),(R (R Z5771 u42 42) u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3522,Z6664,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R (R (R Z7032 u52 52) u108 108) u116 116),(R u1 Z43 1)⟩,⟨Z932,Z4984,Z932,Z932⟩,⟨Z1741,Z5512,Z1741,Z1741⟩,⟨Z2836,Z6004,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4229,(R Z7452 u28 28),(R u1 Z398 1)⟩,⟨Z1125,Z5223,Z1125,Z1125⟩,⟨Z1928,(R (R Z5609 u42 42) u106 106),Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z6244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4565 u42 42) u106 106),(R Z7799 u108 108),(R Z571 u28 28)⟩,⟨Z1339,Z5318,Z1339,Z1339⟩,⟨Z2250,(R (R (R Z5709 u42 42) u102 102) u106 106),Z2250,Z2250⟩,⟨Z3373,Z6484,Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z4860 u42 42) u106 106),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u126 Z1545 126),Z5434,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R (R Z5787 u42 42) u106 106) u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3569,(R (R Z6712 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z7107,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5011 u102 102) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,(R Z5540 u102 102),Z1791,Z1791⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6046,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4331 u42 42) u106 106),(R (R Z7593 u28 28) u108 108),Z452⟩,⟨Z1191,(R (R Z5248 u42 42) u106 106),Z1191,Z1191⟩,⟨Z2036,(R Z5634 u117 117),Z2036,Z2036⟩,⟨(R (R Z3123 u108 108) u116 116),Z6296,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z609,Z4651,(R (R (R Z7849 u52 52) u108 108) u116 116),Z609⟩,⟨Z1384,(R Z5351 u127 127),Z1384,Z1384⟩,⟨Z2306,(R (R Z5731 u102 102) u127 127),Z2306,Z2306⟩,⟨Z3425,(R Z6544 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z790 79),(R Z4882 u127 127),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1578 u15 15),(R (R (R Z5454 u42 42) u102 102) u106 106),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2560,(R Z5816 u127 127),Z2560,Z2560⟩,⟨Z3614,Z6823,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R Z7167 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5035 u127 127),Z1032,Z1032⟩,⟨Z1827,Z5560,Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z6116,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4431 u42 42) u106 106),(R (R Z7676 u52 52) u116 116),(R Z492 u106 106)⟩,⟨(R u57 Z1239 57),(R (R (R Z5273 u42 42) u106 106) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),(R Z5655 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6352,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4774 u42 42) u106 106),Z653,Z653⟩,⟨(R u84 Z1431 84),(R (R Z5376 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z5755 u42 42) u106 106),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3471,Z6600,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1640,Z5473,Z1640,Z1640⟩,⟨(R Z2635 u52 52),(R Z5839 u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R (R Z6883 u52 52) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z6979,(R u65 Z23 65)⟩,⟨(R u84 Z901 84),Z4964,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),Z5960,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4107 u117 117),Z7337,(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5206,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1885,Z5591,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6204,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,(R Z4523 u102 102),(R (R (R Z7768 u28 28) u52 52) u116 116),Z547⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5304,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2213,Z5691,Z2213,Z2213⟩,⟨Z3327,Z6440,Z3327,Z3327⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4828 u42 42) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1496,(R (R Z5421 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u46 Z2456 46),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3530,(R Z6674 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,Z7044,(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R (R Z4992 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1761 u102 102),Z5518,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2840,(R Z6014 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z418 65),Z4259,(R Z7502 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5230,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1942 46),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3058 121),Z6260,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z578,(R (R (R Z4575 u42 42) u106 106) u117 117),Z7811,Z578⟩,⟨Z1355,(R Z5326 u127 127),Z1355,Z1355⟩,⟨Z2260,(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117),Z2260,Z2260⟩,⟨Z3382,(R Z6496 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z770,(R (R (R Z4864 u42 42) u106 106) u117 117),Z770,Z770⟩,⟨Z1554,Z5438,Z1554,Z1554⟩,⟨Z2507,Z5793,Z2507,Z2507⟩,⟨Z3575,Z6732,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,Z7119,(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),(R (R Z5015 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1805,(R (R Z5544 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2913,Z6060,Z2913,Z2913⟩⟩,⟨⟨(R Z462 u42 42),(R Z4377 u102 102),(R (R Z7632 u52 52) u116 116),(R Z462 u42 42)⟩,⟨Z1202,Z5256,Z1202,Z1202⟩,⟨Z2044,(R Z5642 u127 127),Z2044,Z2044⟩,⟨(R u126 Z3197 126),(R Z6312 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z623 u15 15),Z4683,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1391,Z5356,Z1391,Z1391⟩,⟨Z2336,(R Z5736 u102 102),Z2336,Z2336⟩,⟨Z3433,(R Z6560 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z797,Z4892,Z797,Z797⟩,⟨(R u79 Z1585 79),(R (R Z5460 u102 102) u117 117),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2596,(R Z5822 u127 127),Z2596,Z2596⟩,⟨Z3619,(R Z6852 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z269,Z3999,(R Z7192 u28 28),Z269⟩,⟨Z1046,(R Z5041 u127 127),Z1046,Z1046⟩,⟨Z1836,Z5566,Z1836,Z1836⟩,⟨(R u121 Z2950 121),Z6128,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z503,(R Z4453 u117 117),(R (R Z7693 u28 28) u108 108),Z503⟩,⟨(R u57 Z1248 57),Z5277,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R Z5661 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z6368,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z659 46),Z4782,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1435 84),(R (R Z5380 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,(R (R Z5759 u42 42) u106 106),Z2407,Z2407⟩,⟨Z3491,Z6620,Z3491,Z3491⟩⟩,⟨⟨Z864,(R (R Z4942 u42 42) u106 106),Z864,Z864⟩,⟨Z1653,(R Z5480 u127 127),Z1653,Z1653⟩,⟨Z2657,(R Z5852 u127 127),Z2657,Z2657⟩,⟨Z3689,Z6905,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z6926,(R u1 Z6 1)⟩,⟨Z883,Z4947,Z883,Z883⟩,⟨Z1658,Z5485,Z1658,Z1658⟩,⟨(R Z2663 u116 116),Z5860,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4039,(R (R Z7246 u52 52) u116 116),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5052 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1857,Z5578,Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R (R Z6162 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,(R Z4467 u127 127),(R (R Z7737 u28 28) u108 108),Z517⟩,⟨(R u121 Z1268 121),Z5285,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),(R (R Z5666 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3315 u127 127),(R (R Z6394 u52 52) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z673 u30 30),Z4799,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1447,Z5391,Z1447,Z1447⟩,⟨(R Z2423 u15 15),(R (R (R Z5764 u42 42) u106 106) u117 117),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3501,(R Z6638 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3783,(R (R (R Z6999 u28 28) u52 52) u116 116),Z35⟩,⟨(R u84 Z906 84),Z4971,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1706,(R (R Z5505 u117 117) u127 127),Z1706,Z1706⟩,⟨Z2828,Z5980,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z342 7),Z4197,(R Z7366 u108 108),(R u7 Z342 7)⟩,⟨Z1110,(R (R Z5212 u42 42) u106 106),Z1110,Z1110⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5597 u127 127),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u57 Z3021 57),Z6224,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z555,(R Z4543 u102 102),(R (R Z7785 u52 52) u116 116),Z555⟩,⟨Z1317,(R (R Z5309 u117 117) u127 127),Z1317,Z1317⟩,⟨(R Z2238 u108 108),Z5699,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3341,(R Z6456 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4839 u42 42) u106 106),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u126 Z1533 126),Z5426,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u46 Z2467 46),(R (R Z5780 u42 42) u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3547,(R (R (R Z6694 u52 52) u108 108) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7066 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z5000,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,Z5525,Z1770,Z1770⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6028,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4291,(R (R Z7527 u28 28) u108 108),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z5238,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z5619,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6280 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z593,Z4599,(R (R (R Z7828 u52 52) u108 108) u116 116),Z593⟩,⟨(R Z1364 u28 28),(R Z5339 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R (R Z5721 u102 102) u117 117),Z2295,Z2295⟩,⟨Z3390,Z6524,Z3390,Z3390⟩⟩,⟨⟨(R Z779 u15 15),Z4869,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1562,(R Z5443 u102 102),Z1562,Z1562⟩,⟨(R u57 Z2525 57),Z5800,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3593,(R Z6754 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3875,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5020 u42 42) u106 106) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5549 u42 42) u106 106),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2926 u116 116),Z6092,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z480,Z4389,(R (R (R Z7650 u28 28) u52 52) u116 116),Z480⟩,⟨(R Z1207 u20 20),(R (R Z5264 u102 102) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5647 u117 117),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3204 126),Z6332,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z632,(R Z4727 u127 127),Z632,Z632⟩,⟨Z1423,(R Z5365 u102 102),Z1423,Z1423⟩,⟨(R Z2346 u110 110),(R (R Z5743 u102 102) u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,Z6576,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),Z4901,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5466 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z5828 u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3641,Z6864,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R (R Z6957 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z4953,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1668 1),(R Z5490 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5865 u117 117) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z4067,(R (R Z7263 u52 52) u116 116),(R u7 Z303 7)⟩,⟨Z1076,(R Z5056 u127 127),Z1076,Z1076⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5583 u117 117) u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2959 121),Z6176,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4483,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u79 Z525 79)⟩,⟨(R u121 Z1276 121),Z5289,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z5670 u42 42) u106 106),Z2196,Z2196⟩,⟨Z3320,Z6408,Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4809 u117 117),Z683,Z683⟩,⟨(R (R Z1471 u30 30) u61 61),Z5409,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2428,(R (R Z5768 u42 42) u106 106),Z2428,Z2428⟩,⟨Z3517,Z6652,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R (R Z7025 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z910,(R Z4980 u102 102),Z910,Z910⟩,⟨Z1724,Z5509,Z1724,Z1724⟩,⟨Z2832,Z5996,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4213 u42 42) u106 106),Z7428,(R u1 Z389 1)⟩,⟨Z1121,Z5220,Z1121,Z1121⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5605 u102 102),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3031 57),Z6234,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z564,(R (R Z4559 u42 42) u106 106),(R Z7793 u108 108),Z564⟩,⟨Z1336,Z5314,Z1336,Z1336⟩,⟨Z2247,Z5705,Z2247,Z2247⟩,⟨Z3355,Z6472,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,(R (R (R Z5784 u42 42) u106 106) u117 117),Z2490,Z2490⟩,⟨Z3564,(R (R Z6704 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3839,Z7084,Z87⟩,⟨(R u84 Z998 84),(R Z5007 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,(R Z5535 u102 102),Z1787,Z1787⟩,⟨Z2878,Z6040,Z2878,Z2878⟩⟩,⟨⟨Z443,Z4319,Z7536,Z443⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z5628 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u116 116),(R (R Z6288 u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z597 u108 108),Z4627,(R Z7839 u108 108),(R Z597 u108 108)⟩,⟨Z1373,Z5344,Z1373,Z1373⟩,⟨(R u46 Z2300 46),(R (R Z5728 u102 102) u117 117),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3417,Z6532,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z785 79),(R Z4875 u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1571,Z5448,Z1571,Z1571⟩,⟨(R u121 Z2547 121),(R Z5810 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z6783 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R (R Z7156 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z5031,Z1025,Z1025⟩,⟨Z1822,(R Z5555 u117 117),Z1822,Z1822⟩,⟨(R Z2930 u116 116),Z6108,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z489 u106 106),Z4411,Z7661,(R Z489 u106 106)⟩,⟨(R u84 Z1226 84),(R (R Z5270 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,(R Z5651 u127 127),Z2083,Z2083⟩,⟨Z3230,(R (R Z6342 u52 52) u116 116),Z3230,Z3230⟩⟩,⟨⟨Z644,Z4749,Z644,Z644⟩,⟨(R u84 Z1428 84),(R (R Z5373 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5752 u102 102) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3458,Z6592,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4927 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,(R (R Z5470 u42 42) u106 106),Z1635,Z1635⟩,⟨Z2631,(R (R Z5834 u117 117) u127 127),Z2631,Z2631⟩,⟨Z3649,(R (R Z6876 u52 52) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z6975,(R u1 Z18 1)⟩,⟨Z895,Z4958,Z895,Z895⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),(R (R Z5871 u117 117) u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4083 u42 42) u106 106),(R Z7289 u108 108),(R (R u7 Z317 7) u15 15)⟩,⟨Z1088,(R (R Z5198 u42 42) u106 106),Z1088,Z1088⟩,⟨Z1876,(R (R Z5588 u42 42) u106 106),Z1876,Z1876⟩,⟨(R u121 Z2963 121),Z6192,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4513 u42 42) u102 102) u106 106),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u79 Z538 79)⟩,⟨Z1282,Z5301,Z1282,Z1282⟩,⟨Z2207,Z5684,Z2207,Z2207⟩,⟨Z3324,Z6428,Z3324,Z3324⟩⟩,⟨⟨Z692,(R Z4822 u117 117),Z692,Z692⟩,⟨Z1485,Z5418,Z1485,Z1485⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z5772 u42 42) u106 106),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3524,(R (R Z6666 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,(R Z7033 u108 108),(R u1 Z44 1)⟩,⟨Z935,Z4988,Z935,Z935⟩,⟨Z1754,Z5513,Z1754,Z1754⟩,⟨Z2837,Z6008,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z402 1),Z4231,(R (R Z7472 u52 52) u116 116),(R u1 Z402 1)⟩,⟨Z1126,(R (R Z5225 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u46 Z1929 46),(R (R Z5610 u42 42) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3046 121),Z6248,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,(R (R Z4567 u42 42) u106 106),(R (R Z7801 u52 52) u116 116),Z574⟩,⟨Z1340,Z5319,Z1340,Z1340⟩,⟨Z2251,(R (R (R Z5710 u42 42) u102 102) u106 106),Z2251,Z2251⟩,⟨Z3375,(R (R Z6486 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4861 u42 42) u106 106),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u126 Z1546 126),Z5435,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R (R Z5788 u42 42) u106 106) u127 127),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3570,Z6713,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,Z7112,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5012 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1793,(R (R Z5541 u102 102) u127 127),Z1793,Z1793⟩,⟨(R (R Z2902 u54 54) u64 64),Z6048,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z454,Z4347,(R (R (R Z7595 u28 28) u52 52) u116 116),Z454⟩,⟨Z1196,Z5250,Z1196,Z1196⟩,⟨Z2038,(R Z5639 u117 117),Z2038,Z2038⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6300,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z618,(R Z4659 u117 117),(R Z7850 u108 108),Z618⟩,⟨Z1388,(R Z5352 u102 102),Z1388,Z1388⟩,⟨Z2308,(R Z5732 u102 102),Z2308,Z2308⟩,⟨Z3427,(R Z6546 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z791 79),Z4887,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1579 u15 15),(R Z5456 u102 102),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5817,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3615,Z6830,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3983,(R (R (R Z7168 u52 52) u108 108) u116 116),Z247⟩,⟨Z1038,Z5036,Z1038,Z1038⟩,⟨Z1829,(R Z5562 u117 117),Z1829,Z1829⟩,⟨(R u57 Z2947 57),Z6120,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4435,(R Z7682 u108 108),Z493⟩,⟨(R u57 Z1242 57),(R (R Z5274 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R Z5656 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6356,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4775,Z654,Z654⟩,⟨Z1432,(R (R Z5377 u42 42) u106 106),Z1432,Z1432⟩,⟨Z2401,(R (R Z5756 u42 42) u106 106),Z2401,Z2401⟩,⟨Z3472,Z6602,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),Z4937,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1641,Z5476,Z1641,Z1641⟩,⟨(R Z2637 u52 52),Z5840,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3665,Z6892,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R (R Z6980 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),(R Z4965 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),Z5501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2821 u102 102) u117 117),Z5964,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4111,(R (R Z7351 u52 52) u116 116),(R u7 Z338 7)⟩,⟨Z1103,(R Z5207 u127 127),Z1103,Z1103⟩,⟨Z1888,Z5592,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6208,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z548,(R Z4525 u102 102),(R Z7772 u108 108),Z548⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2214,(R Z5694 u117 117),Z2214,Z2214⟩,⟨Z3333,(R (R Z6442 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z702 u110 110),Z4829,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1497,Z5422,Z1497,Z1497⟩,⟨(R u46 Z2458 46),(R (R Z5776 u42 42) u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3531,Z6680,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7049 u108 108),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z4994,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1762 u106 106),Z5519,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2842,(R Z6016 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z421 65),Z4263,(R Z7508 u108 108),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5231 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1947 u54 54),(R (R Z5614 u42 42) u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3059 121),Z6264,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z580,(R (R Z4577 u42 42) u106 106),(R (R (R Z7813 u52 52) u108 108) u116 116),Z580⟩,⟨Z1358,Z5327,Z1358,Z1358⟩,⟨Z2261,(R (R (R Z5714 u42 42) u102 102) u106 106),Z2261,Z2261⟩,⟨Z3384,Z6500,Z3384,Z3384⟩⟩,⟨⟨Z771,(R (R Z4865 u42 42) u106 106),Z771,Z771⟩,⟨Z1555,(R Z5439 u117 117),Z1555,Z1555⟩,⟨(R u57 Z2509 57),Z5794,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3577,Z6733,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z163,Z3863,(R (R Z7126 u52 52) u116 116),Z163⟩,⟨(R u84 Z1013 84),(R (R Z5016 u42 42) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5545 u42 42) u106 106),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2914,(R Z6064 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z467,(R Z4379 u102 102),(R Z7633 u28 28),Z467⟩,⟨(R Z1203 u20 20),(R (R (R Z5258 u42 42) u102 102) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,(R Z5643 u117 117),Z2047,Z2047⟩,⟨(R u126 Z3199 126),Z6316,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4691 u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1392,Z5358,Z1392,Z1392⟩,⟨Z2339,(R (R Z5737 u102 102) u127 127),Z2339,Z2339⟩,⟨Z3434,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z800,(R Z4893 u127 127),Z800,Z800⟩,⟨(R u79 Z1591 79),(R Z5462 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2607 u116 116),(R Z5824 u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3620,Z6856,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z270,(R Z4007 u102 102),Z7193,Z270⟩,⟨Z1047,(R Z5043 u117 117),Z1047,Z1047⟩,⟨(R Z1839 u52 52),(R Z5568 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2951 121),(R Z6130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z509,(R Z4455 u117 117),(R (R (R Z7695 u28 28) u52 52) u116 116),Z509⟩,⟨(R u57 Z1250 57),Z5279,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),(R (R Z5662 u102 102) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z6372,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4783 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u84 Z1437 84),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2409,(R (R (R Z5760 u42 42) u106 106) u127 127),Z2409,Z2409⟩,⟨Z3493,(R (R Z6622 u52 52) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z871,Z4943,Z871,Z871⟩,⟨Z1654,Z5481,Z1654,Z1654⟩,⟨Z2658,Z5855,Z2658,Z2658⟩,⟨Z3691,Z6910,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39010 ok39010)
