import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s18670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371909859828724056118) (lf 90117) (lf 90117)) (node (lf 12550856883) (lf 137999849668630) (lf 12550856883) (lf 12550856883)) (lf 17181712592) (lf 3211591)) (node (node (lf 9961593105863934033926) (lf 981890277923455040) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12685058205) (lf 138000118513706) (lf 12685058205) (lf 12685058205)) (lf 140203907735783) (lf 8412490000317058220056)) (node (node (lf 1843357) (lf 1117015860944044108) (lf 1843357) (lf 1843357)) (node (lf 40136939708425) (lf 138004682096734) (lf 40136939708425) (lf 40136939708425)) (lf 16577781975) (lf 131951865233436)) (node (node (lf 101166882259080) (lf 1080989262411546724) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728595) (lf 1071957877390688292) (lf 1728595) (lf 1728595)) (lf 3326221) (lf 7896107282434980642868))) (node (node (node (lf 1089541) (lf 1144014369366818870) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424645268) (lf 137999849668634) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1099004218327990436) (lf 3277151)) (node (node (lf 29138736029715) (lf 1026926275271098432) (lf 29138736029715) (lf 29138736029715)) (node (lf 175926223028272) (lf 1103512762401538096) (lf 175926223028272) (lf 175926223028272)) (lf 141303419117745) (lf 9371846792941266337816)) (node (node (lf 12013887651) (lf 123159932829786) (lf 12013887651) (lf 12013887651)) (node (lf 5973286921) (lf 6493920523659648335884) (lf 5973286921) (lf 5973286921)) (lf 2105581) (lf 8043618180232095678508)) (node (node (lf 24741897609229) (lf 1103472077786349576) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511405016791359471638) (lf 1071950177185234986) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424537) (lf 136351522422836))) (node (node (node (lf 11074117765) (lf 117660227125306) (lf 11074117765) (lf 11074117765)) (node (lf 106115288719541) (lf 1130500274499485732) (lf 106115288719541) (lf 106115288719541)) (lf 1071983720075411622) (lf 3424627)) (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624729795) (lf 138002668585022) (lf 13624729795) (lf 13624729795)) (lf 2007219) (lf 6715425576528734748700)) (node (node (lf 15369347237) (lf 15435907174) (lf 15369347237) (lf 15369347237)) (node (lf 14631395522) (lf 101165002047508) (lf 14631395522) (lf 14631395522)) (lf 17249067249) (lf 136350985551916)) (node (node (lf 3288719399) (lf 1103512759717183496) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 936857580050448454) (lf 66526426767385) (lf 66526426767385)) (lf 3244331) (lf 8043618185729653817398))) (node (node (node (lf 13490135177) (lf 9371972912422530613306) (lf 13490135177) (lf 13490135177)) (node (lf 1531963) (lf 137999849865254) (lf 1531963) (lf 1531963)) (lf 61030076604459) (lf 3473791)) (node (node (lf 12416393353) (lf 1035937872572366920) (lf 12416393353) (lf 12416393353)) (node (lf 125357748953220) (lf 138001997611078) (lf 125357748953220) (lf 125357748953220)) (lf 8121147495) (lf 109961632350236)) (node (node (lf 15503646887) (lf 9371972927815693402198) (lf 15503646887) (lf 15503646887)) (node (lf 6375989319) (lf 101165002637332) (lf 6375989319) (lf 6375989319)) (lf 3318163) (lf 7896026217641687826484)) (node (node (lf 12953460909) (lf 137998105296908) (lf 12953460909) (lf 12953460909)) (lf 794653) (lf 3440955) (lf 8265042165009354391606)))) (node (node (node (node (lf 286727) (lf 981884781439172662) (lf 286727) (lf 286727)) (node (lf 6863008549520194945170) (lf 16442179606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7181459523) (lf 3342663)) (node (node (lf 3288473609) (lf 123158187999296) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956091) (lf 138001058758704) (lf 69823350956091) (lf 69823350956091)) (lf 17047617775) (lf 810731502924365848)) (node (node (lf 12953297049) (lf 1080990361923141708) (lf 12953297049) (lf 12953297049)) (node (lf 5973286983) (lf 101164196741128) (lf 5973286983) (lf 5973286983)) (lf 206716307161176) (lf 9150566931048665137180)) (node (node (lf 90068884478223274941366282) (lf 1144040757645885542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134467) (lf 101166210334758) (lf 14430134467) (lf 14430134467)) (lf 3260687) (lf 8486403092794760036404))) (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 16844832794) (lf 65424633159703) (lf 65424633159703)) (lf 7449927751) (lf 3178857)) (node (node (lf 10182728842672787832836) (lf 8855473088855513284672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953526449) (lf 134703463465030) (lf 12953526449) (lf 12953526449)) (lf 9445818464107209818288) (lf 119856968712216)) (node (node (lf 29140078338083) (lf 136354072559706) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912455598217) (lf 7305577262904345001996) (lf 114912455598217) (lf 114912455598217)) (lf 1941693) (lf 8412580083304722071596)) (node (node (lf 95119232770189) (lf 1130496974085505032) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254360342726) (lf 108863999754302) (lf 135254360342726) (lf 135254360342726)) (lf 3244315) (lf 9371927873127721943092))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (node (lf 106115288719513) (lf 1103489671851704356) (lf 106115288719513) (lf 106115288719513)) (lf 7584145509) (lf 3424633)) (node (node (lf 84023517546404981246148614) (lf 126457259802696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15235375299) (lf 16845094974) (lf 15235375299) (lf 15235375299)) (lf 2023603) (lf 9150395794262824747036)) (node (node (lf 125906229502117) (lf 16107044970) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 81369766248468) (lf 44535388921925) (lf 44535388921925)) (lf 17249018081) (lf 1026915280154820652)) (node (node (lf 4228243499) (lf 1103472078054785036) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 3211569) (lf 9150422830154240180278))) (node (node (node (lf 352267) (lf 1080966172667363386) (lf 352267) (lf 352267)) (node (lf 137451571470514) (lf 1130517866820010022) (lf 137451571470514) (lf 137451571470514)) (lf 16175177957) (lf 102261695397895)) (node (node (lf 10404368996933625331722) (lf 14362001484) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98530627489893313900199942) (lf 1130517869235929162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523800663) (lf 8412616103305648078876)) (node (node (lf 11208532105) (lf 8486511200076538052698) (lf 11208532105) (lf 11208532105)) (node (lf 62127843418185) (lf 81370169409556) (lf 62127843418185) (lf 62127843418185)) (lf 3514795) (lf 819754095341912116)) (node (node (lf 131954281685164) (lf 1103473178103300116) (lf 131954281685164) (lf 131954281685164)) (lf 69825498701911) (lf 3277119) (lf 981884780365316150)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954895824997842998) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 169328347742228) (lf 134703462531094) (lf 169328347742228) (lf 169328347742228)) (lf 15504007363) (lf 3244369)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (node (lf 34638576148527) (lf 1103490772168654896) (lf 34638576148527) (lf 34638576148527)) (lf 7584211025) (lf 9371765728147973521432)) (node (node (lf 123158188490904) (lf 119861129461846) (lf 123158188490904) (lf 123158188490904)) (node (lf 5436416069) (lf 7674737322161552801800) (lf 5436416069) (lf 5436416069)) (lf 140754200461496) (lf 9371972895929856196636)) (node (node (lf 102266125508770) (lf 1144046255204073578) (lf 102266125508770) (lf 102266125508770)) (node (lf 1761367) (lf 936849888703545382) (lf 1761367) (lf 1761367)) (lf 3195157) (lf 12080218164))) (node (node (node (lf 2483200005) (lf 864793390150582330) (lf 2483200005) (lf 2483200005)) (node (lf 11437512780695877238806) (lf 138002668584986) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 61029808136231) (lf 3391851)) (node (node (lf 99516071190661) (lf 9372062987713613070400) (lf 99516071190661) (lf 99516071190661)) (node (lf 5033730115) (lf 134704134553680) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 10201415704)) (node (node (lf 55528894275589) (lf 131956428636256) (lf 55528894275589) (lf 55528894275589)) (node (lf 114362699776136) (lf 8781316788803793485836) (lf 114362699776136) (lf 114362699776136)) (lf 69826438225983) (lf 8043681230626878980140)) (node (node (lf 130304007577741) (lf 138001058430984) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 108863999901766) (lf 66526963769431) (lf 66526963769431)) (lf 3227941) (lf 8855473082258443518004))) (node (node (node (lf 581639) (lf 963872581952913466) (lf 581639) (lf 581639)) (node (lf 136901614297241) (lf 134701180977188) (lf 136901614297241) (lf 136901614297241)) (lf 8121016393) (lf 3539321)) (node (node (lf 48929945346069) (lf 139651399532616) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953940559313576148996) (lf 138001863393348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1859795) (lf 100066027552796)) (node (node (lf 56628540137507) (lf 139654620758136) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 828753600833699860) (lf 44535388872717) (lf 44535388872717)) (lf 17248821441) (lf 9150620983040286703660)) (node (node (lf 7449600047) (lf 1130496974353940492) (lf 7449600047) (lf 7449600047)) (lf 52232909840411) (lf 3391797) (lf 8043645207327418089526))) (node (node (node (lf 81000833945388945089052676) (lf 900825483691229248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953559227) (lf 1130534359494672422) (lf 12953559227) (lf 12953559227)) (lf 62129856929895) (lf 15301640199)) (node (node (lf 15944730714125) (lf 15435874380) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007083520195) (lf 1130534361910591562) (lf 127007083520195) (lf 127007083520195)) (lf 7986667575) (lf 1035913683047907356)) (node (node (lf 12416589989) (lf 1080983764853407834) (lf 12416589989) (lf 12416589989)) (node (lf 101553901283135817486237712) (lf 5906087958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211529) (lf 837768493851426868)) (node (node (lf 3557187619) (lf 134702523645972) (lf 3557187619) (lf 3557187619)) (lf 12913153249393756520526) (lf 3440961) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 1035927976967716918) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759972) (lf 16442392598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 125909316706469) (lf 3490135)) (node (node (lf 12013707411) (lf 8412697187890150195264) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719620923899950) (lf 1103496269726875696) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 1657386792661942320) (lf 9371810764144247308312)) (node (node (lf 2886000675) (lf 14362165334) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 666609712409772044) (lf 4899512329) (lf 4899512329)) (lf 2105595) (lf 8412526040109193527340)) (node (node (lf 12483649698) (lf 1103463281693196296) (lf 12483649698) (lf 12483649698)) (node (lf 52232641470487) (lf 101166478983210) (lf 52232641470487) (lf 52232641470487)) (lf 3227927) (lf 125356405981236))) (node (node (node (lf 10000343173) (lf 109963645616186) (lf 10000343173) (lf 10000343173)) (node (lf 135252279746738) (lf 1130494776941264932) (lf 135252279746738) (lf 135252279746738)) (lf 131407143297191) (lf 3457393)) (node (node (lf 810733705035423890) (lf 1026930672914759752) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 13356277955) (lf 138004682702958) (lf 13356277955) (lf 13356277955)) (lf 2023669) (lf 8265105198911463276568)) (node (node (lf 15369281699) (lf 15301689444) (lf 15369281699) (lf 15369281699)) (node (lf 58829979639883) (lf 1071957875780075532) (lf 58829979639883) (lf 58829979639883)) (lf 1153061709118619886) (lf 123156845821996)) (node (node (lf 8707655931444491223180) (lf 1130514566271811592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882073) (lf 12348801112) (lf 66526426882073) (lf 66526426882073)) (lf 3260711) (lf 7379535399074901999670))) (node (node (node (lf 9740205138888510980100) (lf 9371927876426256826426) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953526425) (lf 1130496976098770982) (lf 12953526425) (lf 12953526425)) (lf 8121098313) (lf 3359103)) (node (node (lf 1261056275853262856) (lf 1008916274808094792) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125357748953282) (lf 1103496271203270726) (lf 125357748953282) (lf 125357748953282)) (lf 2040053) (lf 7379562406379015110684)) (node (node (lf 10847144912193109417990) (lf 9371927891819419615318) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 792714902438805524) (lf 6376005711) (lf 6376005711)) (lf 3227907) (lf 9150666019036560490540)) (node (node (lf 11215908654132681342992) (lf 1103490769752735756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 794715) (lf 3424567) (lf 864791191127326774))) (node (node (node (lf 10470137988) (lf 8265042170506912530496) (lf 10470137988) (lf 10470137988)) (node (lf 12953559221) (lf 138000118300714) (lf 12953559221) (lf 12953559221)) (lf 69826438324303) (lf 16107044875)) (node (node (lf 12684861581) (lf 17046683724) (lf 12684861581) (lf 12684861581)) (node (lf 126457260597442) (lf 1130534362313244752) (lf 126457260597442) (lf 126457260597442)) (lf 16712130743) (lf 123155772080156)) (node (node (lf 101166882275492) (lf 8855473106447699329120) (lf 101166882275492) (lf 101166882275492)) (node (lf 15034097864) (lf 6308954138) (lf 15034097864) (lf 15034097864)) (lf 3326217) (lf 8486367063997741006900)) (node (node (lf 12282405043) (lf 134700107235348) (lf 12282405043) (lf 12282405043)) (lf 1843297) (lf 3227973) (lf 131953610063926))))) (node (node (node (node (node (lf 155653) (lf 8265123229802647207990) (lf 155653) (lf 155653)) (node (lf 12282388643) (lf 138000118136854) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 3227975)) (node (node (lf 1140957193) (lf 1144019866924712000) (lf 1140957193) (lf 1140957193)) (node (lf 12684992669) (lf 138000118562858) (lf 12684992669) (lf 12684992669)) (lf 139654084813030) (lf 9150359763266782461976)) (node (node (lf 1581209) (lf 1035953265466703948) (lf 1581209) (lf 1581209)) (node (lf 48933703852103) (lf 5460866824533992112136) (lf 48933703852103) (lf 48933703852103)) (lf 16577781943) (lf 136349911810076)) (node (node (lf 1400875) (lf 1117018059967381604) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 90165859565604) (lf 5839151171) (lf 5839151171)) (lf 3162383) (lf 8043681235024925491252))) (node (node (node (lf 872488965) (lf 9372026953419035902006) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 138000118136858) (lf 1499191) (lf 1499191)) (lf 9003074083391570215076) (lf 3318163)) (node (node (lf 29139004465171) (lf 8855464081656258527296) (lf 29139004465171) (lf 29139004465171)) (node (lf 21475369022) (lf 1130534360165761072) (lf 21475369022) (lf 21475369022)) (lf 1153054011731837136) (lf 10201169944)) (node (node (lf 15235113123) (lf 125358956118106) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 828743704692031500) (lf 114912455614661) (lf 114912455614661)) (lf 2105533) (lf 837764095804915756)) (node (node (lf 26941055082509) (lf 1130493675550572552) (lf 26941055082509) (lf 26941055082509)) (node (lf 135254360342726) (lf 101166881636400) (lf 135254360342726) (lf 135254360342726)) (lf 3490073) (lf 139650057355316))) (node (node (node (lf 13221601413) (lf 119859250413626) (lf 13221601413) (lf 13221601413)) (node (lf 12416639157) (lf 134702523777060) (lf 12416639157) (lf 12416639157)) (lf 1108012517094375590) (lf 3252619)) (node (node (lf 47832447000599) (lf 119860189937736) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161600707) (lf 16442392638) (lf 14161600707) (lf 14161600707)) (lf 2056439) (lf 7379508363183486566428)) (node (node (lf 12148056197) (lf 131956831289446) (lf 12148056197) (lf 12148056197)) (node (lf 1663170) (lf 81368021385236) (lf 1663170) (lf 1663170)) (lf 17249067233) (lf 139649520484396)) (node (node (lf 4228259887) (lf 1130534357481406472) (lf 4228259887) (lf 4228259887)) (node (lf 12691792317210438467608) (lf 111056983359562) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260715) (lf 8412553067204515938358))) (node (node (node (lf 109961364447364) (lf 1035930175990972474) (lf 109961364447364) (lf 109961364447364)) (node (lf 34638576050203) (lf 1103490771497566246) (lf 34638576050203) (lf 34638576050203)) (lf 1630363545429098570) (lf 3506559)) (node (node (lf 101165338624136) (lf 1080973869248757832) (lf 101165338624136) (lf 101165338624136)) (node (lf 1630279) (lf 1103512763877933126) (lf 1630279) (lf 1630279)) (lf 8121147479) (lf 7896107269240841109532)) (node (node (lf 126456052375714) (lf 9371981935014948159574) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 1071957876316946452) (lf 7449731143) (lf 7449731143)) (lf 3350935) (lf 8043600170231632674868)) (node (node (lf 16174686381) (lf 1130534357749841932) (lf 16174686381) (lf 16174686381)) (lf 630813) (lf 3473723) (lf 8412616117599299239990)))) (node (node (node (node (lf 286739) (lf 8855419040162426601526) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 16844832790) (lf 1482805) (lf 1482805)) (lf 15504023779) (lf 3195211)) (node (node (lf 5435957257) (lf 125357211287616) (lf 5435957257) (lf 5435957257)) (node (lf 35738356211759) (lf 134701986070576) (lf 35738356211759) (lf 35738356211759)) (lf 139654084813030) (lf 6863008534118911098904)) (node (node (lf 15100780697) (lf 1117019159478976588) (lf 15100780697) (lf 15100780697)) (node (lf 48933166964745) (lf 828753600028393480) (lf 48933166964745) (lf 48933166964745)) (lf 140754200477940) (lf 8855446047466539712540)) (node (node (lf 90068884532267570048622602) (lf 9372026979807314968678) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134419) (lf 882806693175001126) (lf 14430134419) (lf 14430134419)) (lf 3293455) (lf 8855337974269622157364))) (node (node (node (lf 1409392645) (lf 7896071256936496496698) (lf 1409392645) (lf 1409392645)) (node (lf 11437260579116744491030) (lf 138001863180314) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449927719) (lf 3228009)) (node (node (lf 99516071190675) (lf 1080969471202246720) (lf 99516071190675) (lf 99516071190675)) (node (lf 1153027620096901296) (lf 138001998348358) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1153054011731607728) (lf 123155503644696)) (node (node (lf 55528894275619) (lf 139652607492186) (lf 55528894275619) (lf 55528894275619)) (node (lf 936859236700815496) (lf 7674512144379207122956) (lf 936859236700815496) (lf 936859236700815496)) (lf 1153058959936815292) (lf 864785693569187884)) (node (node (lf 103915460059277) (lf 1103478674856214536) (lf 103915460059277) (lf 103915460059277)) (node (lf 16510542022) (lf 12348751934) (lf 16510542022) (lf 16510542022)) (lf 3277083) (lf 8486511179185817124916))) (node (node (node (lf 73735) (lf 131953878499386) (lf 73735) (lf 73735)) (node (lf 136902151184567) (lf 1103490771363348516) (lf 136902151184567) (lf 136902151184567)) (lf 8121016421) (lf 3449251)) (node (node (lf 10256777044238822162438) (lf 13422641224) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1613893) (lf 138004682096702) (lf 1613893) (lf 1613893)) (lf 2056419) (lf 9371756723147742019612)) (node (node (lf 125906229436549) (lf 17046683754) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448843) (lf 6272631656766815633428) (lf 5436448843) (lf 5436448843)) (lf 17249018049) (lf 8855464070661142249516)) (node (node (lf 7449468971) (lf 1130493675819008012) (lf 7449468971) (lf 7449468971)) (lf 6376087635) (lf 3244337) (lf 9371783759039157452854))) (node (node (node (lf 614411) (lf 1116994970223198266) (lf 614411) (lf 614411)) (node (lf 137451571470506) (lf 134701315194918) (lf 137451571470506) (lf 137451571470506)) (lf 16175177901) (lf 102261695397899)) (node (node (lf 10404369013426366930954) (lf 14630469708) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 98531217785703672605851654) (lf 134703731114058) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523800631) (lf 8855337961075482624028)) (node (node (lf 12416589991) (lf 9150593986731289870426) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192781) (lf 1071938082557329428) (lf 62128917192781) (lf 62128917192781)) (lf 3547567) (lf 7379535397975390371892)) (node (node (lf 1466419) (lf 1103475377126588436) (lf 1466419) (lf 1466419)) (lf 52232909938767) (lf 3350935) (lf 1035927976699068470)))) (node (node (node (node (lf 1204357) (lf 1026920777712959542) (lf 1204357) (lf 1204357)) (node (lf 99517816152213) (lf 138001997414422) (lf 99517816152213) (lf 99517816152213)) (lf 15504007331) (lf 3342673)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 1130512369932877872) (lf 69823216705591) (lf 69823216705591)) (lf 7584210993) (lf 837753100688637976)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 891787498916200456) (lf 44535120437257) (lf 44535120437257)) (lf 2089211) (lf 9372062967922403770396)) (node (node (lf 11544125602) (lf 1144050653250650218) (lf 11544125602) (lf 11544125602)) (node (lf 52232775721031) (lf 101166210547750) (lf 52232775721031) (lf 52232775721031)) (lf 3227925) (lf 117659824472116))) (node (node (node (lf 4630683653) (lf 9150449853951027707962) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503480342) (lf 16845045786) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 131407143526567) (lf 3457387)) (node (node (lf 99516339626117) (lf 13422395464) (lf 99516339626117) (lf 99516339626117)) (node (lf 5033746499) (lf 16443179096) (lf 5033746499) (lf 5033746499)) (lf 811059) (lf 131951596797976)) (node (node (lf 10773348923200854310916) (lf 136354475212896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 1071933684510277644) (lf 1663051) (lf 1663051)) (lf 1720444884563640414) (lf 11543347244)) (node (node (lf 103915460010125) (lf 134699301715976) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348761) (lf 1071965575314260038) (lf 53332287348761) (lf 53332287348761)) (lf 3162407) (lf 9371981916323250487348))) (node (node (node (lf 40133852274697) (lf 9371909862027747311674) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953526453) (lf 137999715909668) (lf 12953526453) (lf 12953526453)) (lf 8121098341) (lf 3187075)) (node (node (lf 48929945346057) (lf 8265105225299742343240) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940561512800755716) (lf 1103512763743715396) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1859763) (lf 9371765730346996776988)) (node (node (lf 56628540203047) (lf 8486484176279750525014) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448781) (lf 6494019607249497178132) (lf 5436448781) (lf 5436448781)) (lf 3162371) (lf 1080958476085968940)) (node (node (lf 1450033) (lf 1103478675124649996) (lf 1450033) (lf 1450033)) (lf 137453652033738) (lf 3424565) (lf 8265006136212335362102))) (node (node (node (lf 81000834017446539126980612) (lf 109964048269376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107381) (lf 1103478677137915946) (lf 12685107381) (lf 12685107381)) (lf 69826572574827) (lf 15301640203)) (node (node (lf 1946378261) (lf 868428) (lf 1946378261) (lf 1946378261)) (node (lf 127008023060679) (lf 134704133767248) (lf 127008023060679) (lf 127008023060679)) (lf 17114800375) (lf 1080949679992700956)) (node (node (lf 11879620745) (lf 1144034160576118874) (lf 11879620745) (lf 11879620745)) (node (lf 101553901350691461298454544) (lf 130849266401302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227913) (lf 7379562419573154644020)) (node (node (lf 3557187603) (lf 138001058529300) (lf 3557187603) (lf 3557187603)) (lf 12913288357932669026390) (lf 3522881) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 8855473083357955145782) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759956) (lf 16845094934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 130307497435301) (lf 3178841)) (node (node (lf 14161191059) (lf 981890278997311552) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070832541742) (lf 134701986283568) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 141303419363505) (lf 109961363914776)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 6051198665889813790732) (lf 5973352521) (lf 5973352521)) (lf 2056429) (lf 100067101294636)) (node (node (lf 1417261) (lf 134699301388296) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1071957877793341482) (lf 52232641372183) (lf 52232641372183)) (lf 3277079) (lf 126455917625396))) (node (node (node (lf 11074084997) (lf 8265042167208377647162) (lf 11074084997) (lf 11074084997)) (node (lf 1107986675685277862) (lf 1103475378200330276) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 135805189808295) (lf 3482023)) (node (node (lf 810731505810817156) (lf 109958276939848) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624713411) (lf 138001863180350) (lf 13624713411) (lf 13624713411)) (lf 2056437) (lf 8412679151501408124952)) (node (node (lf 125905692565667) (lf 131956697071716) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 76971720032268) (lf 58829979607107) (lf 58829979607107)) (lf 1153061709118619886) (lf 125355869110316)) (node (node (lf 8707709976289488486540) (lf 1103496267042521096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769417) (lf 107758045659198) (lf 66526963769417) (lf 66526963769417)) (lf 3309863) (lf 837769591349788726))) (node (node (node (lf 9740205143286557491204) (lf 1008908578226700346) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16711688377) (lf 1130500274633703462) (lf 16711688377) (lf 16711688377)) (lf 1621357445350457416) (lf 3383707)) (node (node (lf 1261056275853246472) (lf 8855446071655795523656) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 109964384813188) (lf 1130517868967493702) (lf 109964384813188) (lf 109964384813188)) (lf 2007269) (lf 105563585773596)) (node (node (lf 88859811120685952352403462) (lf 8412724221582542372950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 101165002375188) (lf 5302214727) (lf 5302214727)) (lf 3252619) (lf 9372062976718496792620)) (node (node (lf 11216124826914795126800) (lf 1103492968776024076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 745549) (lf 3522871) (lf 9150449851752004452406))) (node (node (node (lf 11543879812) (lf 8412616123096857378880) (lf 11543879812) (lf 11543879812)) (node (lf 12953559213) (lf 1130512369530224682) (lf 12953559213) (lf 12953559213)) (lf 69826438291535) (lf 85772107743256)) (node (node (lf 103364630315148) (lf 1026938369496236108) (lf 103364630315148) (lf 103364630315148)) (node (lf 126458200121538) (lf 16845095000) (lf 126458200121538) (lf 126458200121538)) (lf 17114783975) (lf 125354795368476)) (node (node (lf 96768164659336) (lf 9371981940512506298464) (lf 96768164659336) (lf 96768164659336)) (node (lf 16107839688) (lf 130849266401306) (lf 16107839688) (lf 16107839688)) (lf 3195149) (lf 864790091615698996)) (node (node (lf 12550840499) (lf 137998642167828) (lf 12550840499) (lf 12550840499)) (lf 6510338137) (lf 3260741) (lf 136351656640566))))) (node (node (node (node (node (lf 286725) (lf 8412697182392592056374) (lf 286725) (lf 286725)) (node (lf 12282388627) (lf 134701985955862) (lf 12282388627) (lf 12282388627)) (lf 7181475939) (lf 3260743)) (node (node (lf 3288473613) (lf 117660629778496) (lf 3288473613) (lf 3288473613)) (node (lf 7084401006900703232156) (lf 1130534359763107882) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 139654084813030) (lf 7379508360984463310872)) (node (node (lf 1843353) (lf 1080989262411497548) (lf 1843353) (lf 1843353)) (node (lf 5436416071) (lf 828743704423596040) (lf 5436416071) (lf 5436416071)) (lf 16577650871) (lf 139648446742556)) (node (node (lf 58827831877675) (lf 1144039658134257764) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 828755801064947750) (lf 5839151123) (lf 5839151123)) (lf 3211535) (lf 8265042163909842763828))) (node (node (node (lf 1409359877) (lf 9372062982216054931510) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 138000520839194) (lf 30239992635415) (lf 30239992635415)) (lf 1099008066820014244) (lf 3342687)) (node (node (lf 29139004497941) (lf 9371972915721065496640) (lf 29139004497941) (lf 29139004497941)) (node (lf 21475369008) (lf 16845832254) (lf 21475369008) (lf 21475369008)) (lf 1153054011731837104) (lf 1116976278525280280)) (node (node (lf 8338730055520019054755) (lf 126458467762266) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 666609714825691148) (lf 110514274869385) (lf 110514274869385)) (lf 2007277) (lf 105564659515436)) (node (node (lf 97318390292645) (lf 1103473177297993736) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430126278) (lf 1071957878195994672) (lf 14430126278) (lf 14430126278)) (lf 3162395) (lf 8412679166894570913844))) (node (node (node (lf 11074183301) (lf 123157785346106) (lf 11074183301) (lf 11074183301)) (node (lf 101717107974297) (lf 138001058660388) (lf 101717107974297) (lf 101717107974297)) (lf 1108016365720617126) (lf 3375481)) (node (node (lf 10256632912558071889926) (lf 123158724870216) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15235342531) (lf 16845045822) (lf 15235342531) (lf 15235342531)) (lf 2023651) (lf 98966515908636)) (node (node (lf 15369412773) (lf 136354877866086) (lf 15369412773) (lf 15369412773)) (node (lf 1786059) (lf 81369766215700) (lf 1786059) (lf 1786059)) (lf 17249067201) (lf 8412679162496524402732)) (node (node (lf 7449485359) (lf 137998104707084) (lf 7449485359) (lf 7449485359)) (node (lf 12691900403601495359512) (lf 1071967769371279434) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309867) (lf 8486340043499488362550))) (node (node (node (lf 106507) (lf 8855473085556978401338) (lf 106507) (lf 106507)) (node (lf 1414164371814629418) (lf 1130512369261789222) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630363545429098538) (lf 3539327)) (node (node (lf 50031738724379) (lf 1117002666804592712) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 1130534361642156102) (lf 56630687899719) (lf 56630687899719)) (lf 8121147447) (lf 8043681221830785957916)) (node (node (lf 11879637157) (lf 1080981565830152278) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 81369766543380) (lf 7449862223) (lf 7449862223)) (lf 3449251) (lf 8412535051706494795828)) (node (node (lf 132504104607917) (lf 134700106694676) (lf 132504104607917) (lf 132504104607917)) (lf 53332690034775) (lf 3522875) (lf 9371846809433940754486)))) (node (node (node (node (lf 548883) (lf 9371927874227233570870) (lf 548883) (lf 548883)) (node (lf 169328347856932) (lf 134703328296982) (lf 169328347856932) (lf 169328347856932)) (lf 15369789635) (lf 3178833)) (node (node (lf 5436219409) (lf 126456722931776) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956087) (lf 138000520953904) (lf 69823350956087) (lf 69823350956087)) (lf 17047609574) (lf 7084369463003828371480)) (node (node (lf 15101075613) (lf 1117024657037197388) (lf 15101075613) (lf 15101075613)) (node (lf 4899528713) (lf 101164197281800) (lf 4899528713) (lf 4899528713)) (lf 1153058410315284664) (lf 8486529180390187106332)) (node (node (lf 90068884532267569981440010) (lf 9372063008604333998182) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 891813892429758502) (lf 14698569923) (lf 14698569923)) (lf 3326223) (lf 9150485879449511854132))) (node (node (node (lf 2483134469) (lf 8043645209526441345082) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 138001997414426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6912794663) (lf 3309929)) (node (node (lf 99516339626131) (lf 1144019866924957760) (lf 99516339626131) (lf 99516339626131)) (node (lf 1597507) (lf 134703731900490) (lf 1597507) (lf 1597507)) (lf 1153054011597390000) (lf 125354526933016)) (node (node (lf 29140078338053) (lf 125359358771296) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514207752328) (lf 666609716570521612) (lf 110514207752328) (lf 110514207752328)) (lf 2089087) (lf 900814488574951468)) (node (node (lf 130303739125901) (lf 1130500272620437512) (lf 130303739125901) (lf 130303739125901)) (node (lf 135254360342726) (lf 130854232637502) (lf 135254360342726) (lf 135254360342726)) (lf 3293467) (lf 8486529193584326639668))) (node (node (node (lf 188423) (lf 139650460008506) (lf 188423) (lf 188423)) (node (lf 12416639129) (lf 1103492970386636836) (lf 12416639129) (lf 12416639129)) (lf 6913040457) (lf 3473785)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 1103496271069052996) (lf 55530505183301) (lf 55530505183301)) (lf 2056403) (lf 6863008536317934354460)) (node (node (lf 8412526040113556504708) (lf 136355548954736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 6493992585651732906004) (lf 44535388921869) (lf 44535388921869)) (lf 17248952545) (lf 9150611975841031946284)) (node (node (lf 4228243495) (lf 1130494775330652172) (lf 4228243495) (lf 4228243495)) (lf 6376087579) (lf 3309873) (lf 7379562420672666271798))) (node (node (node (lf 42334217805837) (lf 1144016568390074426) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126003273486450858) (lf 137999850127398) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 15906676909) (lf 622603)) (node (node (lf 10404369013426299748362) (lf 15033172044) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98531217821735768226848774) (lf 138002265997386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7986798679) (lf 9371846795140289593372)) (node (node (lf 11879637129) (lf 8855473103149164445786) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192777) (lf 101166210138134) (lf 62128917192777) (lf 62128917192777)) (lf 3383707) (lf 102266661453876)) (node (node (lf 3691421747) (lf 1130496974890811412) (lf 3691421747) (lf 3691421747)) (lf 69825364451415) (lf 3375425) (lf 117659958689846)))) (node (node (node (node (lf 1335429) (lf 8855464076158700388406) (lf 1335429) (lf 1335429)) (node (lf 103916265447589) (lf 138002265882646) (lf 103916265447589) (lf 103916265447589)) (lf 1876069) (lf 3359063)) (node (node (lf 1812127763) (lf 139650862661696) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672815) (lf 1103492971191943216) (lf 69823216672815) (lf 69823216672815)) (lf 62129856716849) (lf 9371783742546483036184)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 936823495189987336) (lf 5973286981) (lf 5973286981)) (lf 2056411) (lf 7379508371979579588652)) (node (node (lf 12483657899) (lf 1103458883646619656) (lf 12483657899) (lf 12483657899)) (node (lf 52232775720983) (lf 101166210596902) (lf 52232775720983) (lf 52232775720983)) (lf 3162391) (lf 119858847760436))) (node (node (node (lf 4630814725) (lf 9371810782835944980538) (lf 4630814725) (lf 4630814725)) (node (lf 101167352135846) (lf 16845094938) (lf 101167352135846) (lf 101167352135846)) (lf 127008828350631) (lf 3285391)) (node (node (lf 6641530511650192507012) (lf 981894675969966152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5570650179) (lf 16845832286) (lf 5570650179) (lf 5570650179)) (lf 679987) (lf 136349643374616)) (node (node (lf 11611185315) (lf 139653010145376) (lf 11611185315) (lf 11611185315)) (node (lf 58829040083011) (lf 828753600296828940) (lf 58829040083011) (lf 58829040083011)) (lf 1720444884563640382) (lf 117659287601196)) (node (node (lf 6936768500368374268044) (lf 137997836599304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 111063023157322) (lf 66526426882121) (lf 66526426882121)) (lf 3211559) (lf 1144013269855191092))) (node (node (node (lf 9739988966106397196292) (lf 8486484160886587736122) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416622745) (lf 1103512761596231716) (lf 12416622745) (lf 12416622745)) (lf 7584129097) (lf 3219847)) (node (node (lf 48929945329673) (lf 9371909869724328706120) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907571876035) (lf 1130534361507938372) (lf 125907571876035) (lf 125907571876035)) (lf 1728691) (lf 7379535384781250838556)) (node (node (lf 10846928735012479320070) (lf 981902373625217110) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 828755799856988180) (lf 5436465227) (lf 5436465227)) (lf 3187075) (lf 1116987273641803820)) (node (node (lf 35737416605713) (lf 1130500272888872972) (lf 35737416605713) (lf 35737416605713)) (lf 16779010258) (lf 3359031) (lf 8412580088802280210486))) (node (node (node (lf 95118293049477) (lf 7896107289032050409536) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685107373) (lf 1130500274902138922) (lf 12685107373) (lf 12685107373)) (lf 69826572574823) (lf 15435874315)) (node (node (lf 1946329101) (lf 16107044940) (lf 1946329101) (lf 1946329101)) (node (lf 127008023044291) (lf 138002668699728) (lf 127008023044291) (lf 127008023044291)) (lf 16712130791) (lf 117658213859356)) (node (node (lf 12416491657) (lf 9372026973210245202010) (lf 12416491657) (lf 12416491657)) (node (lf 132506252353737) (lf 101166210138138) (lf 132506252353737) (lf 132506252353737)) (lf 3260681) (lf 105565196386356)) (node (node (lf 3959873587) (lf 1103489670777962516) (lf 3959873587) (lf 3959873587)) (lf 12913288357932669026382) (lf 3547567) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 9371981917422762115126) (lf 1597603) (lf 1597603)) (node (lf 9002839869819446395028) (lf 138004682096662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1099008066820260036) (lf 3277145)) (node (node (lf 115460667506835) (lf 9371927879724791709760) (lf 115460667506835) (lf 115460667506835)) (node (lf 1581121) (lf 134701986332720) (lf 1581121) (lf 1581121)) (lf 132507191877809) (lf 7896107267041817853976)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 6124985642184786214924) (lf 48933703852041) (lf 48933703852041)) (lf 2056381) (lf 8043600165833586163756)) (node (node (lf 26941055131685) (lf 137997836271624) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151174) (lf 93464394448938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463) (lf 12080463924))) (node (node (node (lf 13221568645) (lf 9371846811632964010042) (lf 13221568645) (lf 13221568645)) (node (lf 135252279746726) (lf 1130496975964553252) (lf 135252279746726) (lf 135252279746726)) (lf 1108016365720846534) (lf 3359091)) (node (node (lf 810733704834072708) (lf 1080973869248512072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 14161584323) (lf 138001997414462) (lf 14161584323) (lf 14161584323)) (lf 2007267) (lf 9371972893730832941080)) (node (node (lf 12148121765) (lf 136354743648356) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385855918090) (lf 76972122898444) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140754603163894) (lf 126455380754476)) (node (node (lf 8707709976289488437388) (lf 134699301928968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287234073) (lf 111056580591678) (lf 53332287234073) (lf 53332287234073)) (lf 3162411) (lf 102266795671606))) (node (node (node (lf 9740205143287027277830) (lf 1026922976736215098) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16711622809) (lf 134702523793446) (lf 16711622809) (lf 16711622809)) (lf 1621361843396968520) (lf 3408255)) (node (node (lf 10268876937) (lf 9150593976835685220424) (lf 10268876937) (lf 10268876937)) (node (lf 1026930679425286276) (lf 134703462678598) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007221) (lf 9371810766343270563868)) (node (node (lf 12282290339) (lf 8486511197877514797142) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 882806691967041556) (lf 6375989323) (lf 6375989323)) (lf 3260675) (lf 7379517383576880857140)) (node (node (lf 91882494649641645491191824) (lf 1103496267310956556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 745501) (lf 3359035) (lf 9371810780636921724982))) (node (node (node (lf 11544002701) (lf 9371846814931498893376) (lf 11544002701) (lf 11544002701)) (node (lf 12953559197) (lf 1130514568553513002) (lf 12953559197) (lf 12953559197)) (lf 69826438291503) (lf 9150287705672744402968)) (node (node (lf 1286297) (lf 1144034160575987788) (lf 1286297) (lf 1286297)) (node (lf 1646665) (lf 134706147213400) (lf 1646665) (lf 1646665)) (lf 17114783959) (lf 126454307012636)) (node (node (lf 101166211170440) (lf 9150666047623862812768) (lf 101166211170440) (lf 101166211170440)) (node (lf 16107962577) (lf 828753601907441700) (lf 16107962577) (lf 16107962577)) (lf 3244301) (lf 900818886621462580)) (node (node (lf 12148170915) (lf 16844537878) (lf 12148170915) (lf 12148170915)) (lf 53332690018385) (lf 3342661) (lf 139650191573046))))) (node (node (node (node (node (lf 548869) (lf 8486484158687564480566) (lf 548869) (lf 548869)) (node (lf 12550824083) (lf 138000520839190) (lf 12550824083) (lf 12550824083)) (lf 7181492323) (lf 3293511)) (node (node (lf 5435957261) (lf 119859653066816) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244535) (lf 134702523875376) (lf 35738356244535) (lf 35738356244535)) (lf 16108085478) (lf 98966247473176)) (node (node (lf 1843393) (lf 1117018059967332428) (lf 1843393) (lf 1843393)) (node (lf 44535120453641) (lf 666607515802435592) (lf 44535120453641) (lf 44535120453641)) (lf 2039929) (lf 8412679153700431380508)) (node (node (lf 90067113590792198824411146) (lf 9372026978707803340900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 828759099599880230) (lf 14698602707) (lf 14698602707)) (lf 3244303) (lf 8412616116499787612212))) (node (node (node (lf 2483101701) (lf 7379562422871689527354) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 16845832218) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 3514795)) (node (node (lf 29138736029701) (lf 1035933474525855808) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953559225) (lf 134703329247300) (lf 12953559225) (lf 12953559225)) (lf 1085498367919390896) (lf 117657945423896)) (node (node (lf 1351717) (lf 131956025983066) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 7231790286609372577804) (lf 114912455614601) (lf 114912455614601)) (lf 2007229) (lf 8043645201829859950636)) (node (node (lf 97318390292621) (lf 1130494775062216712) (lf 97318390292621) (lf 97318390292621)) (node (lf 16510542034) (lf 107764488110142) (lf 16510542034) (lf 16510542034)) (lf 3195163) (lf 9150566944242804670516))) (node (node (node (lf 13221666949) (lf 125356808634426) (lf 13221666949) (lf 13221666949)) (node (lf 12953526455) (lf 137999715647524) (lf 12953526455) (lf 12953526455)) (lf 9076870067985174806694) (lf 3408249)) (node (node (lf 10256777027746147745798) (lf 125357748158536) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161633475) (lf 16442441790) (lf 14161633475) (lf 14161633475)) (lf 2023635) (lf 8486313007608072929308)) (node (node (lf 15369281669) (lf 139653412798566) (lf 15369281669) (lf 15369281669)) (node (lf 14631395522) (lf 81368021418004) (lf 14631395522) (lf 14631395522)) (lf 17249018097) (lf 8412697176895033917484)) (node (node (lf 3154468903) (lf 137998104739852) (lf 3154468903) (lf 3154468903)) (node (lf 12691900407449987383320) (lf 130849266450520) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178801) (lf 837769593363054646))) (node (node (node (lf 221195) (lf 9371981919621785370682) (lf 221195) (lf 221195)) (node (lf 1414164371814629402) (lf 1130514568285077542) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630363545428901930) (lf 837764092583575559)) (node (node (lf 10404224881745549475850) (lf 9150666034429723279432) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 56630687883331) (lf 1103496271471706186) (lf 56630687883331) (lf 56630687883331)) (lf 8523800679) (lf 8265042150715703230492)) (node (node (lf 12416508069) (lf 9372062999808240975958) (lf 12416508069) (lf 12416508069)) (node (lf 53331750395977) (lf 909808494495481876) (lf 53331750395977) (lf 53331750395977)) (lf 3482023) (lf 8486322028001467220020)) (node (node (lf 16174817457) (lf 1103472078591655956) (lf 16174817457) (lf 16174817457)) (lf 69825498701915) (lf 3244351) (lf 12214435894)))) (node (node (node (node (lf 548899) (lf 1008906379203444790) (lf 548899) (lf 548899)) (node (lf 169328347856916) (lf 138001863180310) (lf 169328347856916) (lf 169328347856916)) (lf 15369789603) (lf 3211601)) (node (node (lf 1204243) (lf 12885770304) (lf 1204243) (lf 1204243)) (node (lf 69823350956079) (lf 1103489672657010736) (lf 69823350956079) (lf 69823350956079)) (lf 1974385) (lf 100065759117336)) (node (node (lf 15101075609) (lf 1144046255204073548) (lf 15101075609) (lf 15101075609)) (node (lf 48933703852101) (lf 1071957875511640072) (lf 48933703852101) (lf 48933703852101)) (lf 136905708437688) (lf 8855464061865049227292)) (node (node (lf 102815948431523) (lf 1117024657037197418) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 909828290939273254) (lf 14698569875) (lf 14698569875)) (lf 3178773) (lf 9371846808334429126708))) (node (node (node (lf 4630618117) (lf 8412580091001303466042) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 138002265882650) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 61029808365607) (lf 3342697)) (node (node (lf 99516339658901) (lf 9372026958916594040896) (lf 99516339658901) (lf 99516339658901)) (node (lf 4765294659) (lf 138002266783818) (lf 4765294659) (lf 4765294659)) (lf 974947) (lf 126454038577176)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699792520) (lf 666609716973174796) (lf 114362699792520) (lf 114362699792520)) (lf 69826975096895) (lf 109962706092076)) (node (node (lf 97318390243469) (lf 134702523547656) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1071964475802632260) (lf 53332287348809) (lf 53332287348809)) (lf 3195173) (lf 9371972909123995729972))) (node (node (node (lf 319495) (lf 8043744288718243676218) (lf 319495) (lf 319495)) (node (lf 16711622839) (lf 1103496268921569316) (lf 16711622839) (lf 16711622839)) (lf 8121098343) (lf 3506553)) (node (node (lf 13745439023113) (lf 136352864600136) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953832472922519257092) (lf 134703328460868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2056371) (lf 7084369465202851627036)) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 828752501322055700) (lf 42336231399437) (lf 42336231399437)) (lf 17248952513) (lf 1035922479409578028)) (node (node (lf 7449468967) (lf 1103475376589717516) (lf 7449468967) (lf 7449468967)) (lf 6107521051) (lf 3375413) (lf 105565330604086))) (node (node (node (lf 80999653353768227677749252) (lf 9372062984415078187066) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 137451504287914) (lf 1103512761730449446) (lf 137451504287914) (lf 137451504287914)) (lf 1957999) (lf 14630469643)) (node (node (lf 1286173) (lf 15301640268) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 138002266046538) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986798647) (lf 10469605404)) (node (node (lf 12416508041) (lf 9371981937213971415130) (lf 12416508041) (lf 12416508041)) (node (lf 101553310987325458780586000) (lf 12348751894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178761) (lf 8412553066105004310580)) (node (node (lf 3959857203) (lf 1103478675661520916) (lf 3959857203) (lf 3959857203)) (lf 69825364418639) (lf 3408193) (lf 119858981978166)))) (node (node (node (node (lf 1597573) (lf 9371972910223507357750) (lf 1597573) (lf 1597573)) (node (lf 101716973625493) (lf 138002668584982) (lf 101716973625493) (lf 101716973625493)) (lf 6778560549) (lf 3424599)) (node (node (lf 5570224147) (lf 8412679173491640680512) (lf 5570224147) (lf 5570224147)) (node (lf 11732696719620923932718) (lf 1130514568956166192) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 7583965233) (lf 105563317338136)) (node (node (lf 2885984291) (lf 126458199326806) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 666609712141336588) (lf 48933166948361) (lf 48933166948361)) (lf 2056379) (lf 98967589650476)) (node (node (lf 102266125508770) (lf 1130480481410842632) (lf 102266125508770) (lf 102266125508770)) (node (lf 48934106488855) (lf 1071957877524906022) (lf 48934106488855) (lf 48934106488855)) (lf 3211543) (lf 123157382692916))) (node (node (node (lf 9463472261) (lf 900822185156345914) (lf 9463472261) (lf 9463472261)) (node (lf 1107986675685277862) (lf 138004682096666) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 135805726941351) (lf 3309935)) (node (node (lf 702645114753925252) (lf 1008916274136842312) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 6644392003) (lf 134706147819630) (lf 6644392003) (lf 6644392003)) (lf 1666396739890462770) (lf 139648178307096)) (node (node (lf 12148056227) (lf 126459138850916) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 101164465717260) (lf 58829979623499) (lf 58829979623499)) (lf 1720444884563509310) (lf 119858310889516)) (node (node (lf 8707709976289488486564) (lf 1103489669972656136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106505241) (lf 114361558040656) (lf 48934106505241) (lf 48934106505241)) (lf 3227943) (lf 7084387493895012302902))) (node (node (node (lf 79791760533807327459983364) (lf 981886980462428218) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16711622837) (lf 1130534359360454692) (lf 16711622837) (lf 16711622837)) (lf 8121000009) (lf 3416479)) (node (node (lf 1261056275853262868) (lf 8855419050058031251528) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125907571875973) (lf 1130514570432561222) (lf 125907571875973) (lf 125907571875973)) (lf 9224480056518695862450) (lf 102265050841116)) (node (node (lf 10847144907794593103878) (lf 9150566962934502342742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 828759098391920660) (lf 5436465223) (lf 5436465223)) (lf 3195139) (lf 1144008871808679980)) (node (node (lf 62126769446957) (lf 137998105034764) (lf 62126769446957) (lf 62126769446957)) (lf 16779010250) (lf 3408183) (lf 8486367065097252634678))) (node (node (node (lf 94568470126724) (lf 8043681241621995257920) (lf 94568470126724) (lf 94568470126724)) (node (lf 12685107357) (lf 138001058709546) (lf 12685107357) (lf 12685107357)) (lf 69826438324327) (lf 16107044871)) (node (node (lf 10537312397) (lf 16643981388) (lf 10537312397) (lf 10537312397)) (node (lf 117661167575234) (lf 1103512764549021776) (lf 117661167575234) (lf 117661167575234)) (lf 16712130775) (lf 119857237147676)) (node (node (lf 12416589961) (lf 9372063002007264231514) (lf 12416589961) (lf 12416589961)) (node (lf 131956429430984) (lf 5906087962) (lf 131956429430984) (lf 131956429430984)) (lf 3293449) (lf 8412580087702768582708)) (node (node (lf 3691405347) (lf 1103492969312894996) (lf 3691405347) (lf 3691405347)) (lf 12913288357382577635406) (lf 3195205) (lf 12214681654)))) (node (node (node (node (lf 106663500726404) (lf 1080963973644107830) (lf 106663500726404) (lf 106663500726404)) (node (lf 9002857884217955877012) (lf 137999715434522) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1099008066820260004) (lf 3211615)) (node (node (lf 1220629) (lf 9371954901322555981888) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 138000521216048) (lf 175926223028272) (lf 175926223028272)) (lf 132507057660081) (lf 8265042148516679974936)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (node (lf 5436416009) (lf 6272559594774731063308) (lf 5436416009) (lf 5436416009)) (lf 2105589) (lf 819749697295401004)) (node (node (lf 26941055131661) (lf 137997836304392) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 93464797315114) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231) (lf 131953475846196))) (node (node (node (lf 10000375941) (lf 981886979388571706) (lf 10000375941) (lf 10000375941)) (node (lf 135252212596902) (lf 1103478676735262756) (lf 135252212596902) (lf 135252212596902)) (lf 1108016365720846502) (lf 3391859)) (node (node (lf 810733705035423876) (lf 1117002666804346952) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 15235326147) (lf 138002265882686) (lf 15235326147) (lf 15235326147)) (lf 2007251) (lf 1080947480969691160)) (node (node (lf 11611185285) (lf 139653278580836) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 1071933684510818316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249067257) (lf 131952938975276)) (node (node (lf 3288719403) (lf 137997836861448) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 936856480538820676) (lf 66526963769369) (lf 66526963769369)) (lf 3195179) (lf 7896044233139708969014))) (node (node (node (lf 13490004101) (lf 8855464078357723643962) (lf 13490004101) (lf 13490004101)) (node (lf 9150449853405433594008) (lf 138001058676774) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1621361844068073544) (lf 3441023)) (node (node (lf 12416393365) (lf 1026930673317609544) (lf 12416393365) (lf 12416393365)) (node (lf 125357547602052) (lf 134703462727750) (lf 125357547602052) (lf 125357547602052)) (lf 8523817079) (lf 900805692481929244)) (node (node (lf 15503515811) (lf 9150593984532266614870) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 101165002588180) (lf 7449731147) (lf 7449731147)) (lf 3293443) (lf 100067638165556)) (node (node (lf 11216124835161333678096) (lf 134699570364428) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 794701) (lf 3391803) (lf 109963377180726))) (node (node (node (lf 385041) (lf 12885524544) (lf 385041) (lf 385041)) (node (lf 12685058221) (lf 1130517867088445482) (lf 12685058221) (lf 12685058221)) (lf 110621361578709332299202606) (lf 94568200896536)) (node (node (lf 1581213) (lf 1080987063388209228) (lf 1581213) (lf 1581213)) (node (lf 48933166964805) (lf 138004682096728) (lf 48933166964805) (lf 48933166964805)) (lf 17114783927) (lf 10469851164)) (node (node (lf 101166882275464) (lf 9372063005305799114848) (lf 101166882275464) (lf 101166882275464)) (node (lf 131956429430984) (lf 101166076330020) (lf 131956429430984) (lf 131956429430984)) (lf 3293453) (lf 109963242962996)) (node (node (lf 12148170899) (lf 134701314785302) (lf 12148170899) (lf 12148170899)) (lf 17248821457) (lf 3162439) (lf 8043744286519220420662))))))
set_option maxRecDepth 524288 in
private def p18670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186630c86270cc51c7e0f7820e8cd7066453c4669853a145c3b4866910a11706514866b0b82147428c872b14421c7c15582470e9d1cae514851d0a26146428b8c450ea61d54391875705121cac12382aa8eab147428d87548ea728a428e851b0ea61d560db8167144d1d4e28985170fb21c8a3a7c5150a26041c4fe8a35044e208440483e7101d1d260278517184a055462d8a228e3f288451484cf0986145c4fe823f044e1da43e3466b8b8219ac25d84cf0996130c289851b14521c7c0f181e10ed21d2414489910e9e08dc0b28161083e262422489848e9f12ec26585130a3605c4127841f1902264a3a4c66b14521c7c0f0876903c6133c261874902c21d5411b47498a2612146358a368e3f28a433584bb099e132c26185130a361d5c14482930e561c7c0f382470ea608dc0b28161083e1d3c22487488fb31d5c149871e8ed3144c3b48287052622b23b4c51310420a243ec4755899612ec0b8851b083e1d540b584c30a261cac45081e3115611243b488a68ee30a8460485dc8eab078412d81e70ea61d2422987548cd7145c39181e303c221a433588308ed3122421f466b90a212ec265851b0a2e28a414687c7144e05c4127841f10d6114c42e45c18b821da442884bb099e132c28d85171452289c0b88a1f083e217409787711206090c4188669851a1f1a2e4cc0f041917065138a251452070c28b87690cd619a4428819b0a260654511819d18fe287c4cf81670112288408c818d0b8216fc32186550b6e17246128c59051a109c21581df146e123c2424c8389d20fa429b4c4783de0832409c35d0f6b315c55f477b823a065a3b4ca290ed2066c28b819514451da60cd8c830f6a0a246428a1f144e12ec265851b083e1dec3ec8813025e1da23bdc24704861dec09788a08f6b12ec26585130a3620846238a1f190e090c3da4c878a3a12ec26784cb0a26146c10c87b4988f289c0cd8c469907066c2898293050e22b46418c85944e311e0b88a25033e311c4e34c838976133c26585130a36287c48187b58f6a04bc20f89849903114c4c24c7f82ee05d4512819d143d31f61ae8c57145d1da612382530ed130560fa829304cd196632d8659182931ee5118461145d31e65f1899e98ef132c261851318eb110c2464c7198ae2b5a637c36106ba31ba4e5cc7113962742639c51514fa241453d4c718346067c51e45738c8615ca637ca67120a2992625c04d0102312c0654c6d8cb61772635c513114e22a423a88ac98d30e544aa4c6781de03a24e5c19d13952fd601c8bf4903f144c410881f08ea2062632ca6708622b5a2bdc6550af5308661081da98c7010403b4c61809e316262fc03700ed219e28b851310ce11cc43145bd806e00e407d456386be0d8c56b45618c1202042b1858c8aab16cc2dd85550ac215bc30385bc98bb161c040455b8102160c2c385550ab615bc30185bd8b7a016262dc1130331316608c815698af14541a24c558a2a0d7c1b18a97120a2a4a629c069033e02140044c51920a2b82627c3651505000e02a8003018907760ee8080989b01bc0ec857b0caa1722457c6430b3122a628988af115611dc4544c4b8b32190c2c341dd8b1607742e6c5610b9916f600382ea8013071428a81d91846171c004804d00a215545018a130b7a24140c484611429312603380691445311e020807a983f03dc60f45958ca61652622c5171887047c0cc42dd86460b72620c42705dd30fe6118c1d160130f632985b2987719542d34c39823a066261bc6530bfd30d632a85848b73166c31a85b89867031402a8c318b2a194c2b745918caa1642617c03700f530b62b085ba985724141d64c298cba18c632b8630984f16ec04085610b15309608c815498470764610c0810b8e194c2c14c1f807e01da60ec51506c20d7431ccae5120a2bc22b3c5670c71306e26584c302c210fa60cc1451205176e24684a48a771504240853a8ad715ac2ed4bff97fe177260bcc070adb15b432c4c1589be14da5fdcbfb0bb9304e0f78c118a12083c607c6470ba3195c2e8456d8ada1914284424b89f213642a5824b0a19303626c85470a15302e26f8508981315b42f64c0789d614da602c56d0bda0a8a601c2a3045e17562f685d38cb617522b2c5d3054615942f84c018cb22ffe32d85ce97fb07b41074641818608ba2d1c641096d15a62b485a297f7196c3224b1589b2142a589c5650bb208ba30ac65b0c292c4632585d29217132c25e8bd4921313ac146822c920f2fdc109c11d032502d6109809901692416160834692071374129827904310c6e18d89030892114c4854903921a112c484431b920e24142278902860b0c6c58a8305162514462a4851086370c6c1848b1097f316cc32985c684db145c13a826c97ef145c1364bf581ba018a5f9c60517e318d42cd4bef84e607ec10c4bed898a13441d34beb8a9614425f4c4f50a1d2f9e26c851097cb1364279850c90a3144c28b886c8757130c1d38850874b0eac26383a487ff0ffc2954be393720f444df48518a2e21425f0c2bb06812f7e1918bdd85720be25edc32705f12f66194806297af0c9c17b4bd584fa14aa0c8c11f03211f8621c87e097a714d45e8c645179f196c32c4bcd89c60ee42844bcb92620ec448d4bc989ca1422480c1f5050e09923f0c11f02c50db61d883b50fc10da61b4836d1201) (ReplayFast.packedGroup 6 0x44fe8a1b0a2e06945018a01032a261400180670096144c2468489084e06bc0ee81c103c6281a0eecc2702ad06960008a1b130a280400189fd00ce012c28981c7034a28742468489084e055c2dd86230b1602040d7c0890116281c24e8a16834b000450d89fd0a2a144c62b8a1507a211844b985311415000e28b8113023206645014001899e130c0ee80030452089c11f8001044a06940418227056e025411381cd0096144c28b829f04c60a640ac8155084e044c08a848d0332229c51e8a8513a214c40d780ff0fb90a6628a85bb0b6e188c321859d0bce032c14c83e907da20d40838802834b089c000809500ce073402582b7034a04540aa85bb0b6e188c321858b0b3a179c04080cb07de0a6215bc517156a2a7c15488350afe1eda112c1dd000608a411384cf098608fc00081cd0096022411282b71602019c0e685150a26145c1778a8304c61f043e584790f8d0bbe28a85170332065400e819b068e308c1af8aee856f012c0e68227011208940008067053e0adc298836513210ade28b8c3f10ba066c0ca42258a2612342448427091e08940ac4001839a144c51a87490b7616cc2db86230ca6190c2c585770b8e179c14c8531146e12242478001144a02240ef40018a261224025849d1462022c1ac831f0102000402c41a58a260a7c13188a7034a0aa441a87dd01ca0f9c36781010fa5069653b81a514890a7e28a851718561f02114ca2903ba19ac56480030096264c552829f056e2b2c17788ad011208a2177c5130912123428a84cb0986145c2218905157e0f44416889b03c60654393818514f10ade51480670cd6012c28a81cf06ca0adc456842b02ae16ec311858b0c0e02041778083157e275c1e881a71136118453c42b7839e012c04480810b06161c32986430b8e16dc0ef8157091e11c42138c6a853f28a4033866b0096145c07f82a9115a02240e0822915960d94611819b032a29e4629819d13ae318c52342298382144c2468489084e123c0ab822597f2077a001c0031452000c56481dd0a26145c4c982250382071c0e78811115908964c98229044a19ac04a804b056e055c2dd86230c0e0bbc55f835d07a20a7a177c515120a0d1c55e82ad07360d8417742b78a26109c246842b15950a7e033804b0b16157c2d6808101d202240778c85053e00442f782b5056e18fe32b863f096d264e335804b132605542dd86230b3a1da40698ac49327144c28b81c1038e073c546881194f22b2c0ca81e30911000e0ee804b0a3a133c26185130a36145c0e68227047e264c3348811146a019c4e68a9f0112000c06789fb08f21f2c13180e515061b4c0cc819501ee04740de44798a2a30cc0ac85bb0c46162c040833908f22bbc580890518ed30ce2898c32939b089c0e6804b0a26145c2bf87cb139a188c2dd81591867109c23b848d16012736025859d0ed2034c57d457f80ce0734025851704c603945418199032a069c089819b13c20554041802300de15fc2dd4811844e264c2618517099a20446198289139930ce6198395146530ce28984c3099a30ca408c9930986144c2668c2b05120394369810110220f94619c3a7100130ae26185130a2e13343e589cd87da0e9c3df41dd8a2a133c26185130a2e1334510823f14c229b40ee882b07a2299c482834714ca0eb400e839b0332296413187bf051a214a415c5150a26145c4c98287051a21620eeca6d1866298426784c3047e2884033804b0a2a144c28b8c8b14e21224247882b14b206640ca801d03360d1c53383d1106a079452d80890386077241ac5150a26145c3e8889d052620b2415ca6d14c2288428a84c30a26145c2668263139a20d441683d107da299c615882a939b29840e48513191629c4244848f14da30cc07f89cd14b628e61548a5e939b2884033804b011207740cd819f033a27346318a38991729b453084cf098608fc51085150a26145c26685311916296413187cb106a216408183d10d2a299c0618905075a214a645ca6d14c214c40e88c331442019c02585150a26145c0cc8195003a066c1a38a6707a2227452f82a914b602246114c89808201e2643c5730b953216010802300f2275a335c517022604643354c8185720bda02ec04b00b931fe01f807898df109c2464c5b891a2a8a62ccc5714f931060e481bf151930e6289835b06be2b845808c3588721232619c51518dd2b5e1a28ad6984b07445424c0f988a29dc0b38a3c9813145455f8905068e2af400e82ad073631040b14a5794ae059c55c4a0f8096145448283471426007415682bb02c6283c213800b86020baa001c04b0006188c2dd8155001600146194003809615dc2ce8002980b0d9460e49938a2a144c28b880d05121f024c8c0810532162431a85e89313069c4e249858a2a0d741b08a15120a284a456ca8d044e281a2e2c011010230d42ab41878b16061c31185c4914f145c5208c3914e9217642e8a36834b04740d2485d84c62a12410c347152d17e632185f88c1317ac30441a78a2e069c0ca480f94ea098c54642a58eaa0a920d2c517034a065a404c81b0526262a3ecc5730af91da604a80c48eaf19742efc6570bbd170e31a85c28aff188c2bf41af835e318a3aac6490be11d4e35880a50dfd1d3e1808a2a8e57171400886230abd198e24e84888bbb30142ee46498c961922313c58b0101)) (q (ReplayFast.packedGroup 6 0x145c24481af01d6062c114849d101e089454f42298a2a145c5608af504c608961cd884e8317002404485130912062c0c6c49d153e315c112418b8012022c28a8af507a2062a075ca75093a29fa005c04b004e045c395818c8013000428a800b001228b4482829706010026005800900023114624804b07ee0a6c1b980810b0a162432a86350b4e16fc30586210ab60a5c11480e901d60a52114c5150ab624141fa82ef045202540768263157e118419e42ef943a0bbc56543f594f231cc5018a8307ea2a122adca1314f62af4177c09504c603b2075c0e901d602541318a0a8453282c50a822905dd0fde005800900023114624804b0a2a0a4414d80e706e6098c04085850caa169c1fb89050b6611e650d83d114290bb658083d105d90fde0b58aaa85370a6c0e481cb157a0a5c565429b988a29e453d829705350dce28a8373180a2b8461c85ac86e7144c2448297093a2b841ac8ada85db145431c42918a2a2af4564890507a22afa073cc7307a22a0a005c001188a3124025800b0522039c51b8a2305da072c040435f88c22afa14ac0951405039e073800b05c600046228515098613345648a7915960a5450583ad07362afc23083d112a90a560008c4518920a4402580e700162b2c53c81cb010214541a3829505762aea19fc0810b06194c2b7805885db002c28a8301068e0a5415d8a2a81cf002c62b830100023114624829100960a6c04085850caa169c1768263067e286c04a80e707ba03b219fc26305c614542618517099a0eb419d8531143a2bc41cd83d1109d0cee26684c305c60eb428a85130a2e216442983d107362852180c001188a170463d8a3685df118419f42ed98ae00046228c490522012c005829b0102162431a8621150a288c53e8a0315060e6c29883d107ed0a6e0e48c24852b160c329856f009600a418080588523002c1718c5708f1002e00485150a26122424e800b06b60d5c0c5c34515d1002e0c58513091a109c0008c4500961454186800b05220bb4175839b055a0acc1a38a148523312428a85130a2e180c30286430c6a161c2cd80810392288c501809507360d140658a7d052a0a441e888588017012c0008c451892144c246842703160c3454181c901021634304804b05d60acc005418b945200242898489093a123c246842700023114624804b0a2a0c345648ac1141602541cd82ed0bfe180430286530caa18d430685a70b360dcc06383f9019a0d145528abf05520f446338110801300245468001001214540c58c5515460a5c549835b068a2a5a0c5c001188a002453a8a2504c6145428b818b1526241454b8297154611842bf42978a2630d2114c1c904c6003400780ed067606320c5c001188a31240048a750392012c04085870c86180c28a830d03160bac15682b31041062e28984270852316a004c001188a31242898009091a109c21c818b03860a5c14d830d04510a6e0008c451892070c02580810b0a19542d38a2d15c229ec5098263012a03b41e88c70852f145414b8ae106ba2b5a14bc51506c20d6c1a28aee8453012c2ad418b80120004289848d0872109c6228c490096282c1778abd15920c341cd83610ac20bb2004c001188a312402582ef0abe062c0008c4505de158c004835f045100260008c4505de062c2b18c49009602042c186530b8e00242988a83156a059c14d8a52801300046228c4905de012c04085890c6a17a40c582970012280c13189fc801300046228c4905de012c04085890c6a17a40c582970b06194c2e3856f0ac6147428d800914ee303c0b38027036e076402a89cb019e307c4f640098002311462482630b820614004456380023114624804b150a2c0460e80810b06194c2e38a57053706740ec418b800231141778c49009614542b1818b146e217450e8b01012a307404085850b0e195432185a70c0603b41e88af1120a0d1c57282ad05760e6c174830115a9062e0258001188a0bbc2b18c490a2a062c2c58461045202042c386430c06166414d8a35145e24141a389fd145a0ab415d839b0e9e0ba22ccc2290a6211dc005c04b0a2a2bbc482834715c20ab415d800a845314541b282288537144c13185170a2a21640008c451892012c04085850b0e162432a86430c6a169c30185e90536088c2cc85b3812a0f7407345998002283c50a458b9892145426185130a2e13345118c4f0102280c54185850b0e162404a85310caa190c31a85a70b3218841fa8a7d18e624141cd83ad01960a1c42943f58a6202541e880e907c20fd20c5cc490a2a144c2e086690446062c6278a03150602546258531073625cc1e88c728317145413188510a62162c0c585bf0caa1614040822986c608a22d6c90515dd062e28c851b0a2e062c0eb84a510d1162e28a85170aff0f3c42b4563988a31242afca29159629e456488131416020404a85850caa169c305855f08c20f44074833d87c60cf22afc8130102161c32186030a2a2afc604890504462af41cd8c4a88f3158c572835b15e10bbe62081c314f10ade6248a230232077214fc1e3032908a66288aee8017002c568422587a22a5a0d2c5150a2629e453e853107a225ba001c46110ad0006000804b0a2e27f45008a1b00ce000c4c281a51406066400e8225143a073c11481dd0112020c4c48a068453130c26684270862284c1d382fa844b) (ReplayFast.packedGroup 6 0x287207ec8071016112440240e795462a7c1e885311546296c28a84cb0986144c2158300813b06743904081809e055a03fc51b000601fc28b81990226007407584cf0996130c2898519099a1234244823f084e02042568443074e2f5a040c001134e31e44df899d009e20ac0ab8095044e0a6203fc4cf0986144c246842700fe299c53e823f02b6285203fc5130912123400184cf0996130c28c851b0a2e133411f807f0102098c1778037095a110c1938c0d074e018c0818105060e0f441fb8afb0f920db43df4081884e03ac52c8a831406013c1e88095044e20ac14c815880ff000c03f808101cd01fe28e851b0376133c261823f000214544d48a7514b22a0c50183d1044e01fc38e817513950206131800301d6019c28e85150a36145c0dd80fd013a067c04287210cce1c8c1e8833914da020408c818681fb000428a851718f20cec4cb40e784c61454000851d0a36145c4d68a9f07a201fc0ba81b714821c840d08c2f13a9027628e851b0376145428b89d513c20f4439089cb02ea01fe28e84cf0986146411b82ab060d000e26784c30a2613340018a29144201fc51b8a350a6208fc4fe8a33074e089c1ca880080ff28840e6804f145e01ac289851704a21234518842706aa02740d38199138e044c03f409d945e094451883550a2612342138c77144200044cf84cf0996133407e8087138e00dc04e80e681fb073402782b68007000c0d2409d81fa03dc0318173013a0bc4092801e81cf144c112848880ff021c0ee4003800600044dc8177155d000e26784c3047e039c03f82e30996145c0018183034e066400e818b045210fc5ed42298002145428989a7133a270c63c89bf044e0eaa0c5c2e30996130c21f818a80070a44131800304510a465428a591406089c1fa42298a2a145c3e387c108c20bb2073c4cf0986144c2468489084e039c533823f142a08a40adc15b15dd08a628b829f14f9056e1138095039a013c28a85130a2e098c08c87c10f96056c1f682910b75039e28984890a2e0a7c073422583c601f2073c4cf098608fc128807f05c608a419e830701ce0fdc1318224867b144c24480ff03ca01f2114c4310452098c11283f7044e0eb2114c51514fe29644e880e7069a089c3f442258a2a145c3e3833d0f8101fe03f81a580020d7a03fc4c318ee132c22384cf0a26145c03f8a6715e23194112407f899e130c11f8c770a2e01fc0d282290329089611f8a15044e1f1440c881d04c60a242398a7d0fae089440d43ad94720c1a0d2c1a51505062e28c851b094610c40c583ad07ee089c14b849114d10eb628983ad103e11dc2388822831729c4113851515f2062c176834d0fd10eb628a880710320cdc3f5422984520fdc23c42298986132c2238515045229c45328a6d07a210a44034229899a130c1d68515079e201c3ff842b04522b9223cc1e1060d10c628a85130a2e11e450b89c5069a20fc47e82930fd10a46311859d0195000e1fb8003060e0a441548ab887ef0f4423c822714d90d7e1af89b487eb14542898a8301ce0eae298880c86bf05dc552433d866e1eea177c4cf098608fc00085150a2e269c4ce89b518f20bba03fc2630a26145c19e846110da14c403f433d8986132c2238ae516020f4428a851704c60a4419e8854834b2a1426584c314f6111c1af81a486e70dd4256435f950a10c452c4347986e15ba19ec42d14e10cee0cf8720860f20ac41a4301887e25ba177c263044e1f0214dc5150a2612542988974852f1454289897512e211dc4b64295895a1212148c5150a26145c131853110b1000e28a851715c22a0c580890504c6000c57742518a26198a112c1e5032906be28a8346831b145c433886483172a140d389e281d7070c0e68a5a80ff29b458084cb0986145c57084470862218a005c04b060e0baa004c4cb0986144c6228c748003144c0048089011600045128a3118ae198c18040018012022c04480010a2a145c0058c5700fe03ac0c6818b15922bbc58082630005062e0c6807f18ae14542898517035e215c42c818b0a620d7a0c5c07f0a2e14540d7800100120224045800b01d628740c5884f072a2bfa0d7c18d00020024044808b001603ac03f8c570a2a130c266826314162b2c55f8461074e31a4562418d80020024044808b001603ac03f8c450a2a144c53c8a0315062a14298818b12b20e54540418b898613341d340eb8a26122414b8a93093a2b6a03fc0090116002c62b80890002311426185130a2e133414880e7035e098c03f82ed01d62bbc29883a715da0e5442940eb801600040048089011601fc1768c4501ce0a4413181af099e130c28b84cd07a2118457d83ab01a61a4c08181051062216c33483b104720944435407f8a26122414b818d15b5002e0008c450a2a130c28b84cd05c60eb4075800b031608941318857109e08a42308c5700fd08a6580839b1439089626684c305c60eb428a8ac914162b2c1cd8c5706be25520c5c4cd09860b8c1d685150a2629e45018a83150a0e6c2988958801703ac0048089000231140c5822504c6315c03f83d100162a7a03fcaf115de14c419d400b80023114004818b044a098c0d7809501d601fc62482b307a22c04230800b02ca294a112cac907a21ed20d7cc5708f1062e54183d118b103ae26684c305c60eb4004808b0112000462285150a26))) (q (q (ReplayFast.packedGroup 6 0x1bec05286ac8c77145c138852a85f70bec196463989f2093c0c646378a0a0e9a31ac4ff0a8918ce20582288c5f0a5c11480490b8118b628283a28c5711c420384628c4b0b5416b801e8c470a341514621827a06ea15bc4fb056d1876234852a8c2f07b4052820e8c2713c432045458a8a0a422f1c3cf0bc5161e1ad85868c0b1394302460d96ca03c459d460b8bbe175a303cb130cbd180e301822e8c0b08bc28486038ad619422d6c4dd0b5917fe27281f5050e300a091c4f703190486090812309ad17f627385348bef00ec03145938cb21912258c593179108ce59680d3162d08ae11584b1046514fe29f8b148beb00cc05445f38122025458c45eb860215c22f4c4f70bcf152458a436386c610a417545e5962217c22ecc293182d171e12d8298817f04f40d340b9870e09ba009c0bf002602e22e1c4730a690b862a3852a85b30b6400b82e08b830aec16d45bf962a131414b45bb8a0a08e22dbc54f03ce12922d9c279028a06ea2d8c54d0a5516be0f6828d045d0af626882970452012415e82da8b5b09e429545ab83f208722d3c47308cd169629485230945168e32385088b37166c10745a1881e103400f459b896214222ccc2750a55164e3aa82a28b1b0784155458b8c9214222c4c57b0c01161e159830d0b0b0bac2c1c34700b115fe0148089063201622b1c085069e00bc0394561870e09422afc04300f515761ca80ca858b009c02c42c3858a0b0c26b40e7844e039c2dc81548ab7010c2acc2bf05b506c60d8807a8aaf07e40d3455589fa154e2a182908a7b1f64038449f8942127c295453b816e02fc04c81a68a730abc174451987ae15f2288c00901d1143e0f782648a1b0d44038450b841a17442f782a0899b0ae416d44c3803205320dcc57300b106d60dc8529036901de02081b301f201da25dc3d505450afe15f82bd09ad12de02a8c31018912a629f8be4892b13f414a44858ba6173a23cc217047b011405d4235846a132411e444780ca31320eec04f03b910c601c80ba884b01442aa400b86ae002a02cc04b00b10156025805480b7012c02d40578096015a0aac04f02a901ce0328072831301a40c440e980ce03a2076c06701d90bae02882ea80df019403742e980a20ba20acc04f02b1032e02680ca818f013406340c9809a0322038c06500e103ae26c80ea8847192c2d144218c96185a20fc64b0bb1107632585a0860f190c18343f78c8618aa1fac6430b610f5e321859285df194c17743d58bea17ca1e9c5f50bc90f3e31d8632866f196c19b43ad8bd618ba1d5c5eb0c490db62f5861286bf17ac2fe435d8c4618da1aac6230c590cf631a861c86031954180433b8caa17da19cc6550b5d0cde31e84b68023157400843078ab20042180c55700210bbe2a98010818b025402680c485db010c03c42b78a2614ea14fc4d90a210a6e26c8be8816b011405a429989b22faa14bc4db083d087626e821c843f137410f42698a2e09a214ac5130a710a46289853c84df14541ea426b8a2a0f5a128c51507a508a626d841c844b136c212422189b6108210dc4db0845086626e821a8377137411041a789ba08620d2c4d90a1d063626c850c8317145c13741878a2e09aa0bbc4f51819055e26e8bee81fb0b0417b40eb89ee142a073c04f044e1da204ec03700f1023607b8c7e80ff170c2d540098ca61692000c0011361000e00080030012267c0b78a268013000c00080090006311428e851b00fe023404e816f02d206dc55782630a2a145c5448ab507a21c840ce8a44813b0234131807f0006311400080e7013a059c4d8409d800226b428e85150a36145c4d181b70139039e0008be2811b000c6228001135205bc53b407f800605b4000816b136100264da816f1549000e0048a2f00d6000c5148a3500fe28dc298808d144e28dc5128001133e12ec26585130a32146c070817502b6287c252841f1456124c20b8986811b28dc2988a2f144a170428985190a3612a4518829b092a0cdc487407f945201fc5138a21144a28d463e8001133e03ac0708175143e023404289c7006e018c1938c76811b0454073407f946a31f45148a21009e03ac5128001133e144c28c851b146202345138175143e12b408a81dd084e1212004c00300fe2afc00480fc81cf013c073400994c2019c564835d07a22a9400089b50976132c28d851701c205d40ab815b1576108c0bb800903320c9c00a806282ef291c546851d0a2a146c53c81b7033a105c3a3415b807a2f620abca8d000226d40ba8a47022a070402785130a32146c560808d03ba109c14a40fd95920f445658a8d0996130c28c851b094a10fc249829681cf144c63781dc80ff01fc00180e715e22bbc2988af1152e299c26584c30a26146428d815a81cf03f403f800302ee039c0ab8a6d0996130c28985190a36129421f8493085622a40c682891315055e26584c30a32146c0ab4177899e130c58083d1047e0c1a07ec07f0006132c26185130a32146c07e8a67152e2bc4577853102b7129421f84930856262a07ec51900061474155807f0996130c28d80fd02b629b40abc4a5087e055a0adc0fd01ce132c26185130a32146c12384a5087e124c21588090319055e28a851307a214c414b897308e225ba07ec0010976145426584c30a32146c4e18a71160205d41e88247094a10fc20f80fd044e) (ReplayFast.packedGroup 6 0x15b23edc83305261f6a44fc3e912ad0ef635a83bd1265220e44183df113d24464888892837714141c5820509ad02be05781ba9007200c4494695850e1a5251ec82905261f3a3e4c28d05121f2251cc41f0cbd026604c809b09ad203e6238289101d28de14487e8946b0e3c1374a3389c2258a518c3b90d65244644283b90d2d1aa635483b9122128be39783c10cfd28b61e086a694571cd41dc867e945324641dc86b0944f21cc1da8884944b24441da88c29447140421f4731923a1ad41db88ce8e5b1cb41ed8730943b1e0c1ed877c8f63112c22987b088c710142314a0182fe17dc0bc4869821a273239bc4530f3d1cce4c4820103f628743998a0110d21cda399ca230e65221e135888690d31e5443487ee94470f6c3c8812f0b921f9a399c3db0e65288614682a0943f114c4484a1d9312287450088ec943b132450dc5e71399285e2a18400942713ac1468a12942b09ac4764a1388e6075c33445358cce14d2507c28d0976204a505c4f50bcd23b64768928940f0efc35649ad87be1f9a3e2c4570ee5186620887c48827104c4d6439f8c320e7a2c9c4df0b25226e2a7889a8b17320c2c5865e9407140c0b0841105e2110a500c4d504dd168e27285a290db0a34239886c89870114261476189d213ac3b043cf879e27f620284648bcb179410749fb83d205ea4f6c3df11dd278e5e98508877b0ef446749e1828a08824ebc38909ad27562c88600829702cc0a5821e93a301ec02180fa939b09ac47249cb8c4a08a24e3c4731025069612781a4938b059c22149c385ae08824dfc3df0f2126e649983df11ed26d61ef88e8858f0d0c128426b858e09aa415c40b105526c6179832e935b057c22149a98a4208924d3c40b044120ae179882a933b140c4ce49a388d218ea4cfc46904492676179844280f701ec07d4997802a007416d4993807a05ea4c8c8b307be23124c6c1470449262e1dd892e900722241dd8872875f262c40183ae9317244c49983b511890ebe48e83af119d086e2078139043511c6203847108c910f6244843c931309dc13446b9877e0ec41dd869c8d3f1a7c1dc83c111a51a7e34f83b50d71261e0a382208f77136c23487ba930b0aec1a1498189be3042164c2c9068525d62818161081610fa4b9c46905c119a633485348b0b0fb42c248e385ee110a46fc8e308a6116446f48e39302115c471497188d6166245dc3df117525b6052880a92bf0fb41f3895e92bb064c5fb495983da30424aac40f02720a5a319c4690c6524ae28084d6859311a4164485b88ee216c61485fc8ddf0f6c37749218fce0f6c3f746f992420f641ee86f8924324841f086f6910f221c1ed887e924b24941ed88f0921f24ac1ed88f891fb08040c5450b851a142a476c3db11ed239647283db07b223b2479c8f107be24ba472c8eb07be2482456c79507b61e422d1c1ed0c7e168a3e9c1610fa522a63c883e30d8914ce1f48532914f07b427783369137079c155486d8cd2204a435c3870c59213e2058503109d21a609785c98b922f22433c5470c7121961f188ee90c704bc42ec1ed0419216e203847708c51f4e28187d290b30b241a1485790ae1bbc1ef86f890af0f841f188ec90ab1c0c1f188f690a721fc1f186da8dff23cc1f186fe90a30dd4200484f82c2110a405c28d101520fe2e9822c906b060404e81bc906313fc148482b8a0210f2411c2c1068512ee25d86648b9307b42e445998a2e1662108c2110a111bae22984570dd51156229845511c917862f0858b89be162a258c2870961208614684b0903f006c00b80ba903b13642a4852a90370e2400f42a5854a142240cc54d0801204e275828d0a6920460b08440901f2ffc28742c985920aec114480b8aca2ff2404c94908ea2502403c773051a1d72402c47308ee250a401c3b107762302108c2110c8d1ffe1f6895c85c31364170472388e2251a2c9c5930a1119863918bc8879f0f3c33085348fd72d6c5b1853116c11fa623a85fc8fbb050411247d987621a9a3abc293182a1d5c29a41b9811606e22ecc4eb0bb1111e042844681cf07340734069809e01a2286c0870a190dce2a683728faf0a3460345b384a616ca0d6c1ad0fae01ea1a2c04102990b1e1a28343058e09ba3ebc01503251f4e10082368f9709745f347c783f609cc1344425801e1092390c4fd070e0e8a306c60d16ed13b627684e309d22632182c305061a1c823e2c413003d047e08f81928e570a0c2a6872a8237046c0b143b387660ee4499456d8ada14ca3dfc5b501011eee2a0852a87370e6c06347b782e20a5a034c06902320c023dac3f107570eac2cf4155822a05523b4c18512011d3e23a828d0bf91d2627185088e8f071c630472b88d614aa393c20104d11c8e32385d117f91c8618f8321178118ee2058296888b153c31d42118ba20842220c445098a11022c2c4df0a65146603885190151003e00780050b091c7623482288d9f0cec2b845898b1201c2349c46d0a55142e0f6850a8a7f321c0ed44f389e614fa335c28d180e19a6150866787aa1992331c2730a55196e2058442884b1094040465984ea09a232bc2af05fe0ba20dcc36f0372184232ac03700c5189e1e880ec8197025406544ab809a189a253c4a70a4212aa321c64b0172190a329c2c90685192e49383db11e9190e271891a8c830ccc135463d8f32)) (q (ReplayFast.packedGroup 6 0x157458180270446022458b84b716310d762ae8b0283a315740e88067163107465818b2503a22c8c0b5816716422c6c59780890926009c1b2853109560cfc1ae830d06320c7c23f8b29164e2cac2138bde8dbb2c840b58b2282ab05542aec16f1645055658e8b25039a2c5c59782270be615742ce8c2d02aa1b722aec55d16591b7636e8b1a8fab009c3e1c08b00b11b760ba8b22877b059c59143bb877a24cc1e083bb0d551a6644e83dd0db906de23581e3036d1a5640b88a5050e2182348c6910faa0a4c4174691851a0a243e14197832e0c1434a86988237046c0c04197832e1a423dcc7b910490c161828a3c893312643a04aab8a8213f2537c08901a612da531c04905bd010e02184db15e9011e02380bc9423284456e8aab13691a36346842b085a2b8a346ca6f0852298a0cbc1970d191f2e2a387ca8d730a3435c4b4d8ffa213414388948b5b16b413e801296770f8c4784b37864608a2589c16102fd16ae12285aa950b2f245fd8900909f0bcc42747d7950a1f5a586c1a1033e2d322f2c1e3094907be0f785e49603134c110484382de110a170c46b05c114d642183dd0dad06de13f813d036d07ce14485350fb5028e0f980a3041d29661448a590fb52bfe28f852509592bee04580891531032604880c88c3730dc30d4347868e0ba257cc3e30d452bd615d82de95e30c5c18e8acc95df0fe41be4aed85da0cb22c4c08705d20d342c44ae98b2a291a572c4db05b12b864638adf8896232256dc51f08012b5e16c89b695ab0f0422b86ac95a3231c22988cc955f136c26c8ac8940f136c55e8aaf15a2112c503892c95a324bc1df86ae8f431e8435a80a50e052b2649e894d08922512562c3df11e12b064f6892c957b136c55e8abf889e114c49b4abd89b62aee49d8ab98896250a4dac9b5156b12e425f83a6936b136448e84db122a114c22b891b11822abc4da8912955f147c4284aab872e0e5456f4aa58a0608fa2c6c25b0b19052623681490c752a8e0a0846d052d13f627e82908a6f11a425141f183e2083a1cfc4e9073e14da0d7c1af0576000a54fc29303ea099254bc2430aad2a4e5d4842d171105660e68158951b14042098411003d2a2604180588ee3240414387708843091c0b081788743107c210822f096a0e82542c6670c452a0e04a80c6950302540744683833e06fc0ec435b86463202175c2b306b60baa15fc02300ad099e0368682838f07d41334069838e01a2104c01d0036082415f435f86be16020d2c4f90349030606083f08ca7194c128898504411efe026804f046101a603487be94ff14a4256453f811214fc02c458b8762162a53ec2b905bd09e613c8253113529ee139821e94f3090c53bc1f90a06058411b4739828a102c0d38529052d104620882f50885194e268865304a1187e26a84c9074d126633f83bf0e710fc61f880e91876187a1a5c34b0931090613c8145048129d61c583a894e309c40c34a6d88720cb2120c2410aad121627584848c0f13ac3038c0680230ac401a8010867f012c19f437f853e2f9c2a3837e94d30e54523465786c2195a174c35b05660ba2533c079002e0d0252cca590bdd2996044805894b3177c519c1ef04cd17ae2f5805883cb11ac2a781e5094902be14080ae82970a040a547bb8a261eea09dc46d027508661398218930f00e403140bf84fe02fa4b5c22912aa1892457c06106f5203e02382da8d1707bc317c0a5182117962f287da8b4b0814101840b140618944c389568ab72d7c58680cf16dd156617c83a8844b16a445780ca80d711a426d806b050605040f18225052e06f426584d3098a156a250c225052e103416d449b82d608fa212c23502ca0a5c11cc4d30437131411c406b88d201ac114821b131a10340808a6511c90c1614682890f7901ae080806a832f0a24345406b80d6065c0e4896a832f01ac0e48a670abe06540cb41c988d218ec205816114d2051c266419788d20af40cb8147083205cc0b2817105b618bc15c81c90c5a0eba0e4cbb117322cdc5868bb517260d6c186842d0106071c212419788d2136c14b84cb09a613142ac8047091a0de42d280fa80d7126c250814705b60ae440784690936299c25084190c5e04e40a382db0572065c2478305176a2ec45cc8bab00d601441ad81c91746157c1bc8a59166e2edc0438c20860b05d418249bf937e1eaa182c3790609128626d84690c760a5c26584d3098a103c2ac803d02c605ea24dc469057a126c20c862f04a2239224dc46909b618ec14b84cb09a613142068559007a128424d8a32894329b425082f9060b0c144c84a6d86f2128a534c5030885299e26d846914c2273209dc40f02760a5a4b5c379094d257e02380ba913f257c44f896a94cb0b1c00f4a3386f222c624684a2904b209445849d78a0a275a276c4ed1465298628b82770b61296e234829694b32e645d1819f166d295e29184a494a72dfc59b81a317451436017850c843307ec10c4a478122031a0d7c1af000521be2b2820c8b5f13ac2d7482590de0a1c412480f874a0eba3edc28905450b1e1c782c6890b217424285ae8c07137c3018c0a8f93061440747b98f921f6a35cc2890f711a7e35c869e948b0a5c269840d081e087c520c0ad003d278e0fe81ff003d255e1018205003d129e24684a692671a6c1df88c49067137c4f1456d89be) (q (ReplayFast.packedGroup 6 0x1394072839b03e61f5c38785fe812b148c27e819712a229643eb815d079a1c22008c02101da032414381f50a4613f42f480b9050609fc0088197041e173c63681c703de1c4a008c02101da032414381f50172148c27e828304fe14a42728095002204fc3ed81f30be2107c20083a517da08b41ba82f3166e10ac3d887ac802303b401080c9012a09fc0088459089e114c3c481590f0d00461c8801101da00840648095044a139414381f50a4613f413f82630782115c17c87db0bfe17bc2f885df083e133c11642f98f5e05643d9426381da0084064809501720a0c13f86c307ba1e0a112c28304fe14a422584510f161e1c0d9c14103c6267c0ccc13b05da066204ac28703ea159410740678bde0a8a010c0ed04fe008413a82830172025429184fd00ce06cc36887ef01ca29620d9c76307ba1b020d5c52314fd0086082802082bb03944944021817200842aa890e82471adc38280a50f4500860918021050609fc3d085050c3e2fb411f816115461b3c225863c80430324076828904fe0a0c00880130a0a088c31b861f0b762d1c5a1823f07160e240b7816b02ba007c5838b59004229ba0cbc7a707ba1b2209fc5e10d95048e2918122826b006c00b80bc81db09ec14180b90db60f741f18880819721dc22b88988023041400840c9817209d41418534812b1f041ee86cc80cf20341ee86d2809b04d409f801e802309fc14180130196164c05c839104ea09ec293851d0a46100407682f900ce03245b8860d009a02545418a67035606cc1768bf1177a2e745c18bbb022e0042064c51d0a4e09ec13a80cb0a461004141827f0172164c07682f917da187c1d280130a5a065c1118505047e275c11280c9178e2da40788b3d14ce06ac5e18b9f08c20d8a064c0b907220a0c2988b6b16e603c404880c9167e165c53381ab18762f145d082630c4d0be65f6861f074a14b45bc8b770a62065c5bd8505047e275c112c43905f20dd424540ed802603b45bc8b77169214bc29880a507a207cc3ba40ed8a460e94009839101da03941cd8b6505120a4c3e881230d2903b61e88b65168a0eac04a882d01da0a3411243d1814a1db21d5cb6907a224145b340cb8b260fe405c8391050609fc13a827b0a461c4427e86b7014a004c34c8b4916ca2d145b48535050e039406583ab07e51c462c980b904fe148c27e85e187ba1ea22c9c28304fe1b1413a80b90506148c13d827f0bc219ec36d85930bd21c0a376c6ed08ae1c422f0c4fd0e09164e29a84df0a12191c2e8871f0bc2164c1e6839a8c930f74494459b854617bc2f885d10c92166a377c6ef0ded1a5636d86970eea20a434a889292ef029435b496b9096113c42447ab870e0e9a385c3df07c61c2a3aac287038d1b1e3d583e10d8d1bae26982051395048e12781228bc31784375470f86ca1d5234ac4df0d15164e14485928d231a4434a46eb851228ca2dcc6eb0e1d133e0e38265150616e43a341218992133c26a81209003139426f880092d3227c4bb44ab828a12aa299c4e90a651a0e04286828b1b09ec2c6405d811201723eac31f0fa9254e55e8aae857f020c15f493380462a22208c501082124760688a688caf0e4c32b44ed8a0e13b240bc28114891ed6044858689db137c2764731902e1cc23aac7b5148d046e08d817e85bb0ae416e43bf8fb61d541df489d850e218230ec4db0c3906362a4818c90c307d4309482f88ea283a12ec25d053d1a4e26d86928393072431947d98fb22f32412c37b08011c4e4bb80e50e2506d613b807a833306f40da82750331206e13d889a902f205c1da8a2c902f1a6c1dc88c08233053c4844069823201a22eac5d5045920460fa863e86bf00bc167835f00e11f8660587d98fb219421dfc3bf18151f661ea87da83a3074421f471d89a6081410186250e391d4e05286da8bcb151c2f242c385860bda36ec015003202da367c6fd0d5e02943cd468988e627f21e1c61b07850a4627d82908cb30a1c149887c8c07105c02d86cf05a1160e2c182e88be7026c40d45e3849a16722e6c4650bc609922cec1610469157644f897e815f0954057455b8b4208822abc96b12aa1684312898c896f2174600881289572c0460c42458816270a058c1f9048a02c410e447f85e6204221dc2970a52155a1f5c2f30cb50ef613f813d152d0ece38080a50f3d0e6e37b80a50f290d761d9835d077e244a1b1c7530d110aae290852905550d761d9891c8517254c1f489688313062435a41bf8ab606fc5a080d5161106fe06980d1160906263ec86aa80cb01940df819f184103a60f6862e80ff2a7c60a818900fe03a2119c29303ea030c1dc8602844f061454f41d189a6131411b415988da050431d415583f629ea073c02906261f0a062c30d06c5012e0cc86590325002621a843b09ad00160258009163a2c5c58c8b25044e08cc06280e70b3a2fc40028c2d0aea12ac2138158824304840cc400986ba08cc36e80090112012e0aa8b0280132c5c591816f164a070c581847f0aee1734597857300960ef40b38b1b096e00242ca81d116620a2c2f981d90736067459487e1163d0a2e0628b17163217cc592828b050e031c03380ed07d6317225bc56f06ba11fe36e808900ba0c8459643bd877a11fa255c05500b6022c18c830d16562c9c5ef8b2888ff2c6c23f86dc818b2c5c0628b1888ff) (ReplayFast.packedGroup 6 0x5842818c1b027e0812088c11114f210844544111809a080c2f18507038624440e1804d056e080c08883d10bc6108444a84df11161c9434b812f0ea608420e1c04d056e080c08885e307a215b40b08a2b0386166c48a8919025e1f24100884087a3078c1e8459b809a0adc10181110bc604041dc848e8adb070c26f804d02c20adc10181110bc604042b6848f077e1bd22b6c04d056e080c08885e302c2070c080854389be123c1df87d90dae08061008aa4891f2be433d41c3809a0adc2f181c3054b247c1dc86b68387013415b85e308420bf4247891f0e92193c2b484e3127e1adc38280a5054a166c06d81c30421108602682b7040604040884203848e079c40d8421162600ec12381610a0617fc101814c8a671e0422b87a4887f1dfc22b879886371e3c22b87ae8223044418d8a790f2d0c6e088831b14f21e4a18dc31b022229e43d143b1912e115c43a41118222221421f811111120c6e0b083b1063510fe44181118bc6044421f85330a86256c22b88d28a871b4c22b88c08a671a7c0b0831b125a115c462431b981619145e7831a88ff258422b88d4887f04441c5c8d108ae24fa161c6bd08ae1a82088c5e30a0e06242f182c3071604421dfc62f03d62a921c5c38b122614c435383bf10810e2e2988c0b0c8a2f3c1c588450fb21aaa1c5c161063714cc237813f15490b0e48f89350e921b5432381270ba2083462383e103d621344c48704846f21f422b88a48407080c11b4205887e110425e82c283a3093453b404d840a074418d804d0ada1344179862c849324c41ef88f4809b013410281d188a62ae2026c543040a114c48d804d03a2081422986430492029435c83b908a6304c42542498492081422986b284930924026c20508fe0814229845703a20134518820503a2115c229804d0c8622443a486b30c9e1944052856907aa084415282a301b6070e098812f038614fa026c04d0d8507461c5820508a607440868700871708141c5847f88a6246a1c5c205071611fc22987008a87081453c873688ff074410284531462114c44884530a62212c3f086df129d0e2e1c5820508a601342dc438b8216074218dc20508ae2b420e8c2050896114c0e886dd12f1074610281d108a6115c46641d183a2081422983e112610746102838b0636114c123816112360744498431b87160814229831b0e0208142298891040a114c49885310d660efc425438b863608141c5820508a611fc31a894e88ff141c1028453073629e4359891b0f3e22445e685310c8e212c2e88c47024e1b5218dc2490099081649d86e508b22b441028ac10aaa122423f42059276113c10286cd0e1a141c1f1831a840b081456082258a8620c2102c915040a1b3411282470a0605842ff86fb0f321ba435c84e30d5a1a2c42346e987721ab2112c249040b2454366820508b20892373c50309aa08fa102c1610a061b340268a790f321ab431e893f077226040f5823e809b280c0b08503049a0184589817d009a081411d46e5889e24da36fc5030aa51b360808ac08b3b0a2436641d18a060fa423781d0849309242ce46dd8a0e0f7c18d46d589c6280c0b082a503a605ec02f895715491b4e1ef88fa809b01340f446cd981619441ea883309260a8235cc2470fa517fe0fc823a8adb05844ce40b1828602c21f4c3e9076215b21b2c0bf06c917662f9892a86cb07ec13889071205094e45d88d8817f07ec12980be84d309dc13440c9919e03063108991021a1f7c30680950d7220e406080c9100621e42ec858b07ce21d405c8876819323142c588c10fae0f9c05c88c2818320e43ef86b901de042c439869b0fae08cc1fc84e5116607cc2ff80c907b60d9406043ed81860fb430346b98c1a234232cc8d1119a21cc39781d71441025604a87cd012a19644134095812a0a1c35c87e48d97096440d45e18bc21b941ed86de8d931b241f183e1116d0e2e229838a8d931b9c1ef86de8d8b1b541f188368d870f8c45e46c187c621c21ecc3d911b51a163c6868507721e0228ac51510750f661ec88d68d331e141ef877c8d2b1b7410f46278e561cca310c6e107c622ca30fc1fb04aa02fa306c4f30c1a231c46782b715bd18364c88543104909fe27d854483c3094c0f0813d04fd179623585e484ff09fc5fa81808bc30f8c1ee88b48bab0f6c46145bb89aa09422d6c2bd04a1165e13b80fa8b2714a42d6456581662902298c2770e4d14be141846d103909a60fd82688a2b0f7c41b44d7854a022406d422193522c54262822088ab237c4c18455131d133e0368004899b0c94230c03d09990fce271880087a311ac1b9418986ba06221e6c03305a10e3e28a84d7071b0e3c1c6801e87570f8c47a439b9796253213fc27f0c410e2e38586f307c223fa1b1cbed14450be61ca8a8285bf2f245e8881284c70f8c370422591720f8c374420f807a0b7a0f7c3e311f1071e1f188e883331a3c3f683b90ff5065e586800482bb12ec3f4413f8992134c21f40ed8baa0a8a072c1e3050614a40a081990fb9032614385dd0ea9025635c883c8023004405c82830df100861ef86f0802302e41c8828304fe0fe407685e9004203241438011012a04fc03385df038e039437b828700ce177c0e383cd0fad04fe29184fd012a1c141c8852309fa04fc0828976827f1e8c14383f900ce177c0e386c501cb))))) (q (q (q (ReplayFast.packedGroup 6 0x141c22b8ad1018211ac28b803f0b620eea01fc45702422b42004c38b028600840c780090fc608640e44009831e050c088802108b2002440a813d179219142e9803f017e06ea01fc021102a137c42f81f5052620cc116846f029e04fc48184b1114500260ab814309ba0444008850108d604f40f181b7037a19540bd815f188631140fd8155007e17cc00483a8831f055c0a184dd0222004428080210a0e115c56880c108d6145c0fd813d03c606dc0aa81bd031e00fc32a85f30bb205ec21a83a884330084283836501810726410887a83631534252412189ba04f430f8255036e04840d341438716055c0a18157039206c2105c459127506c60d880e989be1ab43cc80e90df603fc09b41c982ae115c60586470ba2072421f869b0c2e1b8407f882110e507a64fe818314e1055e1c5811102ae07a40fcc8ef07b602e449141e983d2072422b81f9020a23120fcc3fb0fad07a622b8ad10d96070a0e4c45700421f7a0ddc8211145055e0ab81b11042055c081888a836300843f941578042115c08187df026f20840e14111871604dc088814395aa04e645980b90ba9044608880b10f8e04e413c802102861fca09cc0210a0e030422c8455102a1d2c42f8bc917f6089a09bc1110042141c09b80c108ae24fc0108507022204dc060845704aa04e418a87f3108e0a4c16c8ba68273044409b80210a0e030422b81390d2209545d541438042141c0608457108e12c40e141398042141c060845908ae09e449d413784aa137428b81fb02ae086409b8143015618642ec411182220e2a058c0210a0e115c05880c0822304444638139027721a431041118222115c0ca813b00421fcc410888a832b0f04356413b88ae10fc01087f303da137c60880ff0c7904460888103118e04e601087df087e070c39781ed025e218c25b85cf08de174c08c83628223140422b88ef07b61eac49140b18e661882026c72f08a21cf2010c021044a0134010811101471504418404d80420894010804d014604e40a3840b09fe136c05885a5051d02c601082b71322116412440a38042013427f81610cb6056415b80a3134e02c4192854513f502c6205865b0572238a051c0210aaa02c4051811185ce0922058caab0041028e051884f0099028e01082250162028c088802117ba1c841614111809a11a415e80a301622f7431640b1814602c40108aab0a4213fc243829481630134114840d0146134411b40a3809a136c0108513081606ec15b84ff02c2056420881c9134e0b6c2a281e90221008605880a3067e0084026813b089e065412181f9048205140ab8739111a25ac4a387d9122d065611a879a8277028c010804d0f3e090c0fc8739032902c60518021009a0e3c09d844f0f3602c4357413b8f3e1acc058c243028a02c42d5843b01561682051c13b019a028c227833f00420e3c27682051282251c48b847307d224bc10581b112d5082e227868b0b3a1bf4086888c836314c40f8417d830a1904233413b81461164227804d071e1abc464824d02fa11b409d8aa30dd6086a0bec0a3089e0e3c3578459119201841268947128211cc19f80210906013439e820b05ae23c41ef892f021e22340eb8ba5048e106c0d8817d17022ce408f81a11735091e12684248417113c357845911920184126804d082a2ebc587802900b615c417d833b055a0b42051c021071e120c163820b067e250c4a786770cf22524402891b08a20fa41dc89311066091c44880a305121c04298884a848f0334123810d00260ecc3f542c780420b1c35988f507c6042c38043b18a52155a1cec55117a90e3e010823500990656241879f129e25244028243028a0ef40ab873f032a212c0c28b9a867f0e3c227804d004208d419f8924871f008447a83db124e0cfe2b0882310d50c6e2b0892685cf113c47942c780420922161c2c3089e116446442c387b208ee2288942846b12244ba41c9828e04e400f41718136257a010c04d08d200840e4837306ea1c740b8854d116105c628189a302c205c411d41c9809a00840e48469058615342ed816502e208d2161c04d004207242a684690bb60134234829704731314269849b04710086026802108d2155c00d82c711c90a3e1c788e4846f14142ac4021809a141c03586c9046e0134283806b08a20084497423783920132108c5170c4d036e37489148197219437d404d8196013410180da840b245c1dc86ae84070dd440c41f196761bf2065c1f10196114446340cb819624dc0f8c45701962b7a06dc0db125a036c065844b125d036e4f680cb08962b12051cbcd0ca20f54151828f0c9e15a432286150c8e17441dc84e1014a18bc05180db09ae08440f884b5004e17ac19f82e707de0e72010c3e1004108062948a5683a315042408494838721cc22b888a8197058455280cb09aa18da088c0491325032e02685070406044406581d114f214cc10081c3076a1a12100c7c50eed070e02682b70196044453c831b02c2070c2378833051208043b584570edd0746065811103a210fa065c111009a080c1028a27009a080c0888205056e08dc0b083bf181619145e783b10b0a032c373826e840b044428382050bc61cc2102c111009a0adc0b085e308420b0c10243bf88de070a161c4df0a860b0c1df86e308ae1c1a161c69d08ae1aea102c2c30dda11fc27183be8387) (ReplayFast.packedGroup 6 0x174c18082310b6a07340404129809a246c056893b0896250c359814f02422f3432285d30296253c1198128829709fc448889d025309a442540ad809a02b412440b3809a0922056c04d001202cc05680d79056155424440ad80120bf420a80b3084e116c3148159015a0084026864302ae1fe44a486b30cf219dc48d879f0e7e17244ac8129025a028417784090706168a059c0ad00420484059804d0aaa120c086850704be1fe44a48891129e0a344028bac81670084026864302ae02b428486450ff225243cf894311ea101c45383db070209bc49340ad80420134321812100120a040a2818f0296087c04f80ad0ab61894059815f0022035a059c1210012063c0a28281043e027c059804d004206542aa87f9129223d44488943129e0a3442d83db06660c6a0cac021009a190c06bc1570a12193c2b487f90d66246c06180d6831f134c0fe81ff0c4a2782059c5b3183212ac059818e82ab02bc0048155081609540a389e10e72063e16a89e2815f22a405781658242113c0f840af82aa002442b80af009a008401f8105031e059433d83b90dea20ac50b848882cb0f8c35183b9017e0594474418f8b92049c31d85210801051e0a38244823307b42398103102612dc0e9865f024e05ec20f81188243013409041579462246a057c0af009a215c090844f017e07c2087c6ef07c60f7447540af82aa01340048121089e1bfc45480af02ca07c2057c04d0242113c00480af02aa11cc0c786ef021e2614191815703e1043e2278021007e215c0f886f5134e049c2e484b707721b6c087867a831f008401f804d0242113c00480af02aa0f8c1ee8b3b11d223ac0c789850646055e0ab8250831f215c4d381270b9212dc1dc8853021e1a8a0b2c4891055055e26384d10879055602680cb8196114c090414f80421fe422987f282870bcc546413f86aa116a09bc28b07ce1ffa08dc20704e62572088c1e70235013602689cc821326b43f840e987120ea2060c2810182087c05985f30751030626a83a8815f07bc382407583fa1a52026c54d10a2002201fc7e707c61b42008c50107d5002600480110222002400884590475004601f80090a0e00440268281018101363108011807e01340088469028a205c52d84d3029500460048010807f002403a811100ea00fc0048507015e0a0c060c8c9089604fc46340af80ea00fc05780c108d606ca060c54d08d6002430681e30bb502be3648075801211642288943007e002403a846b015d01d6141846b08a2115c49b81e3028206f403a84a0815f06cc008403f815e0024088803f0182273413b80af0a2e00242a6861d15c1030631080af88a21164004894308a2115c01f8517001227342a6804d04ee187449b404d88a200240f8403f81d2013401f80090222008428380c10a9a188403584fd020a1cc201fc04d0012044407480af0042141c02680c109b611a40358513073a1cbc41c803f0fbd02be310804d8012008422880af0782013442487f512821abc47883e30dfa04dc084888c815f02bc22880090f3502be0748101015d04fe3dd806a826f061448082870bb903a607489908223232422788cc807f232c01f887281d30024228898b08a200240888011137e114422c800912860084004850700d6150422887f50b92049c0748a5b08d2242a088c45100121b1c057c0090022114422c80210fea250c05780e980122504446804d007e2122057c46912aa079c33085c90d9e049c12c816302f100462288457126d00260048159015e00843ef8011119a1394465813b10e6264405f88d10cb20a3407440af8012004422c840b027e27840a280210ff2252439f8137015e1acc1e08143112200fc088884a827f004422c80210ff21e7c09f88910492053c093885d0b9217441da85ef123614042a98623129d053e004801108b200843fc879f0492269c31d852911ea0f8c380814f0782042c359414f83da1394608809f13a104fe0088459027e050e0868248827f004409bc45902430eac3804111932e0a040fd895c82070a3451080e98cce170a05fc4fb0aa502c60098004802300244d18145017e00442838009056e268c093863300d611a401080e9144e0ebc2a680b108de040c46887df096e1dfa081c3b5038e1bd2074c5010012268c319804908d20b6c15e82b9074502c625281650161004600880090a0e0adc03586208163128c1ad84408023002423484db088a00244d186330a0e0adc0358145130a02fc1da801101621bd41ee8a24817f00243198021134626140a28127016224842e488ac8163268c23489550c6601241c68250802300240108501134618cc02484db05b606bc10440098012183422b845912760adc004c00915a2115c1054009801200440588457076a2452058c507075e1cc4459810b04c50046058801108d6002401080bf0fe60e2c48a81c303c60a3416f858b08de06c449640bf8716040c01087f303c203a2058c457002211ac004802101621f7c1c588c110e6078c14682df0b1611bc0d888c48163008428384570182004400483f303ca11bc28486470c6207a44654011816202fc13c80b1002202fe01087f3026e0e2a01fc18515090046058802100120fcc08187f310d218f44ac843e80130024306845908ae24ec0e88009822200440a18009007e231c22c8195024224ea01fc4dd0042)) (q (ReplayFast.packedGroup 6 0x6bc030880e826b04dc0848134834f0afc0784047834e04dc02341a7826e03c45b68b7505722e4c020808f05fa0c9458582bf02e715bc2ca82f91729023e5b6808f1726010407380c717e215d45fa8b0b06420afa0b8c2bf010614f209ecb0b0082016a078cc7f1669011e084804681cf0e4417b40cb87fa2e5205bc3931729019630d83c480a30c2c1a382be808301440658041172202dc5ca8b93019a056c5c5806505fa0c9c1ba829f171a0abc32b860106760424066801316a20ecc1e684530f4101965c980cd130e0192065c101016f01045c880cd016e2d444c38327021210c451a8b93172a0e941ae8be70952151c14d80cb091602ca05bcb6d01a22e4a020c04117260234032cb5101a22db2020c04100a302dc5854041972a2db402080e717162cd4066803d02e6018c5c9810916fa0bf419280d1072a2e345a88171002600b4077826f0b122f845c74041970e0334084817f172628040bc8b6d01a22d4400980e717162e4c0688b51064a2e341ab8051019a125c0848b3500ca2e1440f820f08322a8c02089cd053e0e9409e40e786222cd40788b0b06a200bc0d980e7037215c42bd83e10a1903c607881b3166a05cc5be841706a200bc0d385f905a5069e1a880870afa18440d3850c81e3042459a8b8716ea125c1a88087019a03c41b881b386b22e52078c60f0af6143407780f100262d420d8c35106bd06be0848012817b042405e41a787c20dba0ccc3211725065e277828d08ea19a20cac18508e609942e683d3095e19942e1418f900e1e3a0a4c3790e560dea0a3c149028d0636309817d883e04762f882a2808b096c40d401189d6004411640418082136c23489cd14c21dea020c77b023a01040228596823b0474084814c82cb00942c340ff820e092c07f4159971a0d845ca4149800a065c0d18b528207040c3ac40ad8776052416c80ad06ee2efa05dc89b091a0802056c0bb12fa02b44734157808a05320aac57100b5021618c8084829f00f419482da80db01b43a0414b89f206320a4c119119d05160a28552828f065c5a54145898e09ba092c0090d6904560048a1482130424080811504ae0492084c11504ae042209ec157129904de08089cc822b2734080811481af035c4028808825303a408d4125801226e206bc94f0e46252a065c0d70195046608c893c82432aec4a6411b860a2d3208cc2cd11ed02ee1b480ba822b215c14f810980122152081c4490ea103a608380e881ff00844dc40e981fe215a060c0c11771035e09b896f07ca258a065c13712f5030644f855d12d20f944b340bf945e1d0205dc8e7117e0dac46e40b79726034c5b640b3816610ac2168bb281672e342148b96815f192438140ad86ce2432055c60d0f1d029e14987e881431d4c34b407b8a3a01ea04dc54b0b190216013860280cb0214032408189e20e8203dc5230b2501d617a80e8809b0a4c43040119472170a004c021014e113c03a87f5010202b4053844f00ea00843fa80a700ea01ec004804d0102008400880af0136035c0a381590fda1fdc3f3871b0e920f6c32387ef0c6202fc3fe8473146a05f405d81b50f79026e040800900ea01ec02680210a0e035c0cc4011804201d4053844f0fea008400480a700ea01ec040809b0292102c0a2818f0022278431d8c19007e0b54294821f0aca057c05f812507e61ff40c185090c8e193431885670fee1f9c38d87cf08e6169c0eb834a8137141c00881988103008403a810880f701d4026814e80eb01d40538453158201ec057807509ca029c227845300121e6449b893901020184086888b023202fc49f408180ea029c229808103f2036a040c075014e114c560810500f602bc03a84e5014e113c22985090c8a19cc3cc86ad0ce224e40f685c90cc200c40508081122a04342aa888b013624fa040c5d30186184c1188115039a02042da830108120e0c19b407b80f601d40538453158101ee03d80ab015a01d427280a708a6013400480db05e614042aa80cb127224fc209810d0182222c09e810303ae1cea055c07b015602b608581548157029c03a8453015624e42728453021a142432285d311161ab404d893f0aaa245444e8269108d02ae02680750195026e23982de80f701d455f80a680eb01d44e64011831e051431d8529043e146c0a3840b09b600440af85d880eb01d4057810b0012013403a80af0136035c0ac84e5014e141c03d8a2b017e0a94086891103ae040c514407b801201d4057809b0156051c0ac85c90cc2049c04f863b0a5201ea055c00900ea02bc04d804d01ae051c0ac87930f221a1c1ed8795017e1e8c119876d146a02ec0da409b813601d4056409b80ea029c227879b1282249405c86af03da19d427282050b92198428480310c8e19142e987bf122e02840618613046204540e680810b6a0c0420483830c7d01d60808009031e051405584db0166059420581470c76146c294821f00ea02dc2ec809b0ca61aa41ee86ee816700240c78c19028a02ac053844f03e205640a3863b0a52087c03a80b710a6026c08d8653096214d2053c0a7016502b608580ae814f029c0858120815705140c78255043a069c05583b0814f013405380b90c95029e02680ad1276112c4a484050d66053c33b86790c86055c48d80c302521e7c0f68bcd0cc2168c2e486050c8a029c05083830256) (ReplayFast.packedGroup 6 0x130a00fc4b5073d00662758756802f19b41ed826b0cdd005600980a28003007c15b81e70002206c14c854f019a0aac256815b0c6600540bc8a010076005c1ba8327029a0d0c00c84130286131c128835d00f5005600080cd0029000600f81e7019a06040bf8001055616dc21b84331136149c0df80990479007e00f81110c6a079c05d401f83ce033401681e7053200e400f8169001a010444d82ab03560dcc555832706ba10b45d8404182d2079c2538327091a02ca01cc0cd0bee03340f3802d802a05e200fc0091289005607f816f003e005444d401f805a00540b6816f02d2057c02f80390556002408685c70c7602b4617874114a6007c0c4403982d201d4004816d02de042401c801500be30bc2e380a500e201045ab8b5f169e068c24c40a5802a00e40b781090b8e1544051c07100f327c44f9852a80eb05b40b782aa80bf21a41558834803f007c2808074803f140402f82f314ea007a016c02d002a05bc2e3889b010d00b60b1816d02de0aac4aa401580f2058c03c827b04e2064413e803902da05bc08481690b8e0a7400a811300c6317c291852900e200140a38b4f16ae2d5401686830b960fd400481330206105c256832916b901e601c827b04e206440b6816f021205a405185290c7609ec13e8c5f04e2171c038814716be01e424c80c906e609fc24440a382d209ec1388191007205b40b7810904f609f462f85c700e2051c13d8523052200243f5875a80f70024060403980f605bc01c816910d214ea01bc68f006e1b4204ec449089a2332047c1090f3d021e0908abf15910216084825e80f30bf405f40778a922092010c7df034a0084467407180121e82035c5e9139901962a489cc80af145c13b804b903a273200dc9cd000711a440c8859003611a426d800307fd006e02581070036050402b810102120a1202bc01b0a9a10041ba85f700d601dc1648003010a11a426d8a6100ae25c4109818b016a00240df8065008101ae2a6840106ea021400d8469042a0a9c025825f01462554072806b032601c2025c4690a9a10041ba8079010a0024025408588d215340bb84f3010a0a7c3db85da810b15342628b14803711a42a685bf003501e642c85ac8037041400d404b821602ba00dc46909b6153403c801b0552042412f81e314b625540c984cb098a012c1ba849d07fe0a54035807191fa0a12025c01b00f20aa4084825f1346153429b82250919006e038808500f2268c234854d093a002414b899f09a613142078bdf052a012c11c818b02c6006a038c54d00e214da042c1e700f311a42a684a500e3268c2468553098a296a032c6a504ce19f202bc4dd0cc50156239868908c6011e0c183330b762fda020c7a1016100de052875e803b282c4e64017803a005c0a64033913a182c3b4402b851a19a200dc9450f722a4a006cb95001a2e2c023803706462e440198b0b011601c2006c03705fa006c5a8803316160094020815500362d440208033161600345c782b1006e009417e808516fa0cec2c882cf069e2cd464480ef005617d201bc033161600dc5c580550082006c34d803301c5015618b8b92806f011c15c80e700662c2c52e8a5f00aa2e445b68037166a066400d8b51012200cc5858041057e15bc2ca80c680ab2db4020803316160c7c00d8b51004a022c02b8ae90add00ce02384cd172601545c8800d171e006c5a88041171600cc158830f06920b3c2fd833d0012032c1e34055808e0c9c2308b931716011c193837f062a014600488ce808f2db45c68b93072e006c5a8800d171e0104523859f0c120c24174403785da05242af400d801a2cd40288037008e01540438b8a80ab0154077804705822dd400d8b510126010405b4055801a2cd404e8050808f003459a8051006e01e45ca8b93171a006c5a88b75012601040778047130a2e2a028cb9516ea003459a8b9314ba297c5858055011e02245c88b8710462e34185806501de03e4028849f15dd01961c9804105da00245c580650cad02de2fa83410b1e0f24288408f9616022c02a400d801a02e45ca400d811e02dc006408f972600340478b8b16da2e3400d8b51172a24745f98656801b006c5a880f5001902de19380b681732c2c0418054816f03f405c890480e32c2c5c98b91063a006c5a88041004a01c402b40559726006c5a88b0b004a010402a80718ade165448e8b6c801b006c5a8800d005702445b6400d9722006c5a8802b00822e4c05e80dd001a02dc585400d801a02f401e8071010f0c942e0407197220d4c5c88b8d06ae2e4c05e80dd010e006c5a8802b00e216041b680cb06dd03761818823171902f65c8808700362d440158041171e0d3428c400d97222e2c1888b911716010400d8b510a1a15f41eb80870bea00340d840b786a605c2047c2bb029d014600d8b5101260d84020839307e20f245f08b8b008f195c4ea85f480372db40238b8b172601045ba80bd00362c2c01481730279006e05b8137035e01840288b8d026e006c04780f0817b011c5c58315172502de0238b8b172604dc05e8317016e2c2a05ecb9516ea2e4c09b804105f22fc42ba80bd161603740d740bd826e01040d340b7807202f2028c2e316da05645c9804717160bfc4e683f900820e5c1e18538808f2e4c09b8041008e2e341768b35130a2e3c09a8b0b016e014209ac135026e))) (q (q (ReplayFast.packedGroup 6 0x1364013805113b2068c023405180a21ed202fc01306f60bf400a8a91147e009c2c183971409015e1bd832300ae004c004898500bd016e26c805a80bf149400a8527037a13645268a9513b6016e0d1874080970dec191804b00af2bb4080837c8097004c4d08015135626540d185250a4e06f426c804780121d02022c9a1082e26da01cc0150072274c4e4819d139d010617e801500b2016c01680d5011a27ba01ac2d9159d00be00a808915220e4c4da402d802a022404189d2805701044db80351341004e0098049008e01140b384d9097212f42218009128a121c346401d85fa0b62009c0090026011412682590056136c28f84d9010e1fec148801c805728240158013019a012c17e8015151626cc02e856f0b2a2b0c48e8ac68057254c009804b008a015c178816701be109c00a899913de27d44f4857f0ade15c461e857b0e8e27ac109801513de066c0d480050ac60d0c4fb4029885a2512009c02b008a005426d84dd137a2a6c5678089005215fc2b8857b005e27e40168013033603bc037808d13bd00be00a8a9b0afe15c42c8802909b2137403880ef1432033c04880a88057012c022802b00ca26dc017899901a2266a017c0151356136c25c84c109b213740b3802d002626940cd80ef038203dc4ca802f00be111a032c02b05fa005426d80d300d6059c016819b140a27fc0e0806480d700ac06a80d313c9019603285cb0ae601742bf80d31419019604484b9098213640ec805f853a08fc0424057897a12e44e2404b8096000402ac319062a26f2025c001136e0c845674045808a26bc0258051884e254a025caa70092011c554830d002a2a1c04484db0a4e147c29284dd14c60aec556816505d601e4304881f0af2033402e404789b60b72022c045002a13645438ab7092600244a64045808a0b2c196837a808b00540bf843912a501060148027149100ee18c8033862226ea018c2d9159900ae26c8124802b00840158137002900ae010816b09b20aa404284b9098208fa010c10513990056293851f09b2149426e8014803b1364449828d12a1006604c848a8003000400e805080032324056800111a1000e28b80408003000400c81090005000600c80010066014426c802102121c543b580650b31008600c802100362334053866507aa1f6c0234021852607d400c800109ce0144463809d0272230408487cb0e2a1a6c2f280c308de08bc51c85fc8033000402880210056006400d8547118e1f2c34d803101d62302018c403052607b4273886107da175c2b585d10bbe2044332885d0c2e143c1c285fd0256072c23b807e80330084015829304c207b4111800109ce14b421388cd08ea029c00c865d0cbe17442ef8631083e217438f850f0f7e08b4117803101e6024c08b8153139a00ec1e48a8100fe16a4203862b00f60ad4408403b8bc200ec396402b80021cbc010803300a200ac28b8275009500ae362802b119a11d4111852d084e145401dc2830066014440e848301360254565402b80a201142f2882708de283a000c0010041000e02f875c800300ec01588c70002112446640018212088c0cd80510f961a6c00080030ee500ee507810900a200ac4638449119a151c146803308de11dc25281d3054217bc2e888630f3900ae273801b119a11d401d81d7005500ee028801b119a00ec2b58665014e00cc09d86c1104e015c36c403b80a2011c09d803b0d361b0436c805500d6230202ac1ed00a2088c29680330c26015c04a403b80760142023c0510212171c3b94033821201dc0288055119a006c463860d0a5200cc052813b01561df43ce878908ee139c1ed878310ce063c42d8047079d01de028805502ee233202ac109014a015402fc051049e052c34c4055814a1e74052875d02761dcc29485210a36015446386930e2a075c43680a50efa2734052878f00be014202ac0a50eba04ec0528773082a02ac4e3865d0c6200cc2948055143900ce03b80b1015e183409d80a500a204243b9876b0e2a1e3c05988670f3a1d742f4825d118200cc34d40b38276029408487730512014446681d7054217b45e78a3714161e22058c109014a1a62057c52900a2146c4b988cd0276029429081090ee61dac38a879d030a075c3b886390eb9029609d88870a52146c05288c70a421a4c39780af0a52146c05288c700a225cc46681d70042065c436825314162382057c8d1015b13cc028405f8a0e051402f40a5882a183446880770276014405288cd10ce1f2c34d800380a21cbc4e680030fbe04bc2f4848501862302052c0a50a42014431c80770e5e075c097850b0fbd029609d887280ef01dc4e640a3938e28e42d7405f87b6017a03bc52900a2146c170807700a10286146818c813327340808145021d01f61a281570009000612d800080070694004889301460264004889300062a8c2628a1a8007042400488930e4a223c00189cd0e4a04243ba85e704ba132443f89890db6004c050807d099d000e00188910a5a1f3c3ba81ed1052046c0ca40998132224c4458003143d026604c801d1119028e27988948133000c44884491115000e4e6800311160264446844d040621ca04cc1770012224a00bc0170b8901ee00b830680eb005c0ee405f921e13cc494404184ee207201dc25d139900e601c81a1034629ca01cca3b033e28fa016c479042e) (ReplayFast.packedGroup 6 0xbe09487bd0e3e173c5e785c30fed00a604c8001005a1ff2000c03917fa17442f785cf0ba6026431189cd008e007400080490052132444e8989109900a6405891e804f0104024401389920122007c00f08ee00b43fb400f801e11dc084879c801f00e4007840303da139c146817d0b5e1f5c15185ef0c7e0e6400b803a801f004c00784770079005e00e89cc8027003c23a8477005d003e0f684e7004e10bc0308423001e19ac1c083cb0025003e01484e708fa11ec013806116222174096804f085e054401a85af03da108c04b838103aa1f5c1e58017001e0ab41a14061851a047201ac28d02f9009e1468026805311dc23a846f00c200bc01a8055005100be00d802e80c311bc23a847700c60184021828d03da139c0be8909085e0a8c2f7863f07020e9a031c1ed08ee11d4237806300360a340108055031a1a02031c021051a063435f406192ca006c02a8744807700ec273828d00c211d4237891b00aa1cd2030c1ed10c6173c215883e800300043824037824600dc146803880bf253c224800a80bb010402480471399000e001811480b716fc08a40598a5e045202bc221022901562f2811480a7179c08a405194160452025cc0d0229012658a8114808f152408a404589f20452021c4f70229010627a8114807b03a4450403b81d2221201cc0e9110d00d607488a2806703a43bc403181d21dda017c0e9115500a60748728803f09dc0c3401d8bd20452003c0e9110e0a343af40018002045427981ee8003045412e80e9022a042401688870002282c1018029003a1d7c417879a800300b40038001003b123c074802d110e25b401f400181d2042427488870ebe1a1c14680c30046007c31183ef0be217b420e841f01022f3c06c822f04560074409800103ee073c03a402981d2221c014879e805b069408a400787c60f7400388e88057006c0474007822a13dc00383a680531acc4b687f8804f07b427580ec804b11cc2e18c2908c5007e00f86068003014c0004023876e000200ec2e50001001e1c3800680330a340334015889a0002009c26f000d003e1288006801b080c4e64005800a0842005c099127d00260f6828d10dd001e4e6810111d60f8c37b4005800e00340ba8009001a001c007800502de004a002c00f001a001c25e84b910860054002800700c226d41c884db09b2002c0434015801e003400a84db097a12e428f84d90a4a12b400c8443010d00660b78006801f00140048007064e0c9400c80150a3e149425684d9001e253451f8497149d006600a851f0a4a12b400484d9151e2b3424b894c801f136c26c800e802729ac25e84b909b22b742218028801f105c49e400580120034003852709b21374070817517ea018c32a803d000a16f43d040058a4a005429381bd09b613644f389ef13ea001420b81a30e9900364e68adb001e001c25e84b909b2004c1938ab3155200640068443085a25144578a068033001c0098329154e2acc00784db09b212fc0b48a43082e2ad445780db04de23b2009c37b001f136c26c801906ea000416c8aa700120462003c0070026003c00e401380260004190800115ca01544db401d800e006600a8afe802726f426d803506320002007c3751399002e26c818906ea1cc2003c015000e05ec009800b0002136c198832f009229f2005c4db05fa002c56b80130066002e009800f00162bc4579400f863a0c4c17e8ae5159d002e26d801c800f254c0058015000e059c543400b8016005400389ab00262a6418f8427147e1f542bb83550045002e00a80071356004c54c831f0002022c213852709b214942488aa108722a4419583570016059c0078a3f0faa009c2b885870af60ce454a804313a606f408f8039026601cc037845300d9002e00a8a87000f109c0098019000e124c24b8af708722ac40098ad9061a0004195801515f6149c29281670076009c2c38ae7008627740de802c800f0064213801300560bf401281c5005e059c011801515f6109c31483ad186e15e402c82c5000e00ec52a800b0872292a017c025038a109c00c801300560bf4558802f156e18a41d68439186e15e455487c3000e002a012c4270032004c01582fd02be058426e879f002a2bec26d8031007601040c0802f07ee0eb42e5857903b61f0c499819b004a01f2020c2fd002a2bec26c802307ee0eb42e5857903be017414e80cd010900ee5278167156100c60138a650a7e15dc097813e8057136c000803b063e00c200cc01309b60064000803b15ad006600989bb092e26f4009851f09b226c4200839a8027005426d801306f6006401589ab008a05ec4a98a6d1382124c49d402b86f60064009802b002a012c54d8a3f151e105c020857706aa254c17e8427008d012e009801502f60dec17e8013003200ac04480590aee0d544a9842714da00bc2498a5515a6105c023c00908b900be21382fd0047002422f40198026008c017801915d500be00a8a9b14a2149c2928043037a277c016c00900b500661bd82fd004626f400a8a9b002629440138a650ade30dc1918add05661ed4062842700322bf2011c37b0646005402580570046017c0178a9c8047004c011837b06462bb402b804b005a009c0288a10805b0c8c5258051004a03dc4f3402380ae012c009837b064600b402f8047149627240118050808f149400a8527037a)) (q (ReplayFast.packedGroup 4 0x80c000400380360006010800101321adc01680010072000c00486b10cfe284c3474009801227340008aa30996016424740098006026400081090d0e00b401c86b70d5a1a8c34781ed051a13ac0048019026217443188bfd0d62028c2248011004a1a2419a809100d1000e3598001821200b40038013002e00044e68047004e011c04c87fd03da175c2e8820d024e18c448f80c3129e251c02f805b00ae252c24180d708da157c2388b3303421d0a000c0010132004c3fe8017123e03340918039013e227442689cd000609dc00f81ad01f5004e00980290ff200e425d8813001e01744a14029939a004c0038039003a014401481ed09761d3c0508916805300e40ae87f48027000404c80cd006e04a400989cc800f273408088a88003000401681090ebe273400e8109005a000404c80290f3a001c3d187610f3e1e4c23985c30cba197c318841f009a184c3b684b303d611940c1826c800f001c3d140298002023c08480290002026401789cd089200aa017c0310e321ebc0eb89cd00a600ac02281970ec900ae0298051008a1ecc019802f0ecd00a60848039000200b43af802b000200a44e68051005f00bc0eb8716805f065c3cd402b800202643d140298056000600b80290002273401680990ff21fb4274802f007e004e02380131311) (q (ReplayFast.packedGroup 2 0x2640008947126e00e4003802d0fea283c23780d700aa1cf40978485139a030c00e89168003000400480148003000400180390022002a000c02d00061fcc0008099005a1ff4273800f001a00b401f80990ffa00e44e6800503e61ef2006c02d00020084347804b00861fb400680228023003c5074009939a) (ReplayFast.packedGroup 0 0x424001805d0002001401086ae800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18670 : (runProg 6 (evenMask 217) (s18670,get4 s18670 0) p18670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h80 h84 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s18670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5480,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1274 121),(R Z6184 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2501 u108 108) u110 110) u111 111),Z3644⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5600 u102 102),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u126 Z1545 126),(R Z6480 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2856,Z4778⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z5736 u102 102),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1822,(R Z6708 u111 111),Z1822,Z1822⟩,(R u121 Z3058 121),(R (R Z5018 u42 42) u106 106)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5857 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2083,(R Z7530 u28 28),Z2083,Z2083⟩,Z3380,Z5354⟩⟩,⟨⟨⟨Z35,(R Z5505 u117 117),Z35,Z35⟩,⟨Z1340,(R Z6244 u77 77),Z1340,Z1340⟩,(R Z2610 u116 116),Z3754⟩,⟨⟨Z443,(R Z5639 u117 117),Z443,Z443⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6530,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2924,Z4848⟩,⟨⟨(R u65 Z854 65),(R (R Z5761 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1838 52),Z6890,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u126 Z3201 126),Z5227⟩,⟨⟨Z1082,Z5974,Z1082,Z1082⟩,⟨Z2213,(R Z7684 u108 108),Z2213,Z2213⟩,Z3434,(R (R Z5380 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5542 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1421,Z6360,Z1421,Z1421⟩,(R Z2662 u116 116),Z3837⟩,⟨⟨Z496,(R (R Z5663 u42 42) u106 106),Z496,Z496⟩,⟨(R u65 Z1698 65),(R Z6584 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2953 121),Z4937⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z7043 u28 28) u75 75),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u126 Z3292 126),(R (R Z5275 u42 42) u106 106)⟩,⟨⟨(R u7 Z1135 7),Z6026,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,(R Z7823 u108 108),Z2262,Z2262⟩,Z3521,Z5423⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5576,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1447,(R Z6416 u95 95),Z1447,Z1447⟩,Z2735,Z3884⟩,⟨⟨(R u80 Z589 80),(R Z5698 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6644 u111 111),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u57 Z3020 57),(R (R Z4992 u42 42) u106 106)⟩,⟨⟨(R u84 Z952 84),Z5806,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1995 7),(R (R Z7134 u28 28) u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326,Z5318⟩,⟨⟨(R u84 Z1219 84),(R Z6092 u111 111),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u62 (R u46 Z2364 46) 62),Z3593,Z5447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5484 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1282,(R (R Z6198 u75 75) u95 95),Z1282,Z1282⟩,(R u57 Z2524 57),Z3651⟩,⟨⟨(R u7 Z340 7),(R (R Z5610 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1557,(R Z6496 u28 28),Z1557,Z1557⟩,(R (R (R Z2875 u87 87) u103 103) u117 117),(R Z4795 u117 117)⟩,⟨⟨(R u80 Z796 80),(R Z5744 u102 102),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u52 Z1826 52),(R (R Z6754 u28 28) u75 75),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5034⟩,⟨⟨Z1046,(R Z5865 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2123 121),(R (R Z7588 u28 28) u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386,Z5358⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5511 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1361,(R (R Z6260 u77 77) u95 95),Z1361,Z1361⟩,(R u52 Z2619 52),Z3793⟩,⟨⟨(R Z462 u42 42),Z5644,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u80 Z1649 80),(R Z6542 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2928,(R (R Z4860 u42 42) u106 106)⟩,⟨⟨Z869,(R (R Z5766 u42 42) u106 106),Z869,Z869⟩,⟨Z1857,Z6894,Z1857,Z1857⟩,(R u126 Z3208 126),Z5241⟩,⟨⟨Z1108,Z5984,Z1108,Z1108⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z7734 u28 28) u95 95),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3445,Z5396⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5546 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1426,Z6370,Z1426,Z1426⟩,(R u52 Z2667 52),Z3860⟩,⟨⟨Z517,(R (R Z5667 u42 42) u106 106),Z517,Z517⟩,⟨(R u65 Z1704 65),(R (R Z6592 u95 95) u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2957 121),Z4950⟩,⟨⟨Z908,(R (R (R Z5783 u42 42) u106 106) u117 117),Z908,Z908⟩,⟨Z1925,(R (R Z7064 u77 77) u108 108),Z1925,Z1925⟩,(R u126 Z3302 126),(R Z5299 u117 117)⟩,⟨⟨(R u7 Z1143 7),Z6046,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,Z3546,Z5429⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5581 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1496 u77 77) u95 95),Z6432,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,(R u126 Z2809 126),(R Z4405 u117 117)⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5708 u42 42) u102 102) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1787,Z6656,Z1787,Z1787⟩,(R u57 Z3030 57),Z4996⟩,⟨⟨(R u84 Z999 84),Z5818,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2042,(R (R Z7167 u108 108) u111 111),Z2042,Z2042⟩,Z3337,(R Z5323 u117 117)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z6118,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,Z2407,Z3610,(R Z5456 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5493,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6206 u75 75),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2547 121),Z3691⟩,⟨⟨(R u1 Z389 1),(R (R Z5614 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1564,Z6506,Z1564,Z1564⟩,(R u52 Z2884 52),Z4812⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R (R Z5753 u42 42) u106 106),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨(R u52 Z1830 52),Z6864,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z3123 u108 108) u116 116),Z5046⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5870 u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2189,(R Z7592 u28 28),Z2189,Z2189⟩,Z3413,(R (R (R Z5363 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5517 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1365 u28 28),(R Z6276 u77 77),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2632,Z3803⟩,⟨⟨Z480,Z5652,Z480,Z480⟩,⟨(R u1 Z1666 1),(R Z6550 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),(R (R (R Z4864 u42 42) u106 106) u117 117)⟩,⟨⟨Z884,(R (R Z5771 u42 42) u106 106),Z884,Z884⟩,⟨(R (R Z1870 u108 108) u116 116),Z6900,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3231,Z5250⟩,⟨⟨Z1118,(R Z5992 u28 28),Z1118,Z1118⟩,⟨Z2248,(R (R Z7750 u28 28) u108 108),Z2248,Z2248⟩,Z3491,Z5409⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5555 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1430,(R Z6386 u108 108),Z1430,Z1430⟩,(R u52 Z2674 52),Z3864⟩,⟨⟨Z550,(R (R Z5671 u42 42) u106 106),Z550,Z550⟩,⟨(R Z1736 u42 42),(R Z6620 u111 111),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u121 Z2961 121),(R (R Z4956 u42 42) u106 106)⟩,⟨⟨Z932,(R (R Z5788 u42 42) u106 106),Z932,Z932⟩,⟨Z1937,(R Z7097 u28 28),Z1937,Z1937⟩,(R u126 Z3306 126),Z5305⟩,⟨⟨(R u7 Z1149 7),Z6056,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2310,Z3564,Z5435⟩⟩,⟨⟨⟨Z269,(R Z5587 u102 102),Z269,Z269⟩,⟨(R u126 Z1530 126),Z6448,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2826,(R (R Z4565 u42 42) u106 106)⟩,⟨⟨Z657,(R (R (R Z5712 u42 42) u102 102) u106 106),Z657,Z657⟩,⟨Z1794,Z6672,Z1794,Z1794⟩,(R u57 Z3034 57),(R Z5007 u102 102)⟩,⟨⟨(R u84 Z1007 84),(R Z5832 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2053,(R (R (R Z7261 u75 75) u95 95) u108 108),Z2053,Z2053⟩,Z3352,(R Z5336 u117 117)⟩,⟨⟨(R u57 Z1244 57),(R Z6130 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2423 u15 15),Z3616,(R (R Z5466 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5499 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1336,(R (R Z6218 u75 75) u108 108),Z1336,Z1336⟩,Z2596,Z3722⟩,⟨⟨(R u65 Z421 65),Z5626,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1578 u15 15),Z6514,(R Z1578 u15 15),(R Z1578 u15 15)⟩,(R (R Z2902 u54 54) u64 64),Z4837⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5757 u42 42) u106 106) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),(R Z6885 u77 77),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u126 Z3195 126),Z5202⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5958,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2202,(R (R Z7648 u28 28) u108 108),Z2202,Z2202⟩,Z3425,(R (R Z5376 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5522 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1390 u75 75) u95 95),Z6352,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,Z2658,Z3829⟩,⟨⟨(R Z489 u106 106),(R Z5657 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u65 Z1689 65),(R Z6568 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2949 121),Z4869⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1885,(R Z7000 u28 28),Z1885,Z1885⟩,(R Z3258 u111 111),(R (R Z5270 u42 42) u106 106)⟩,⟨⟨Z1125,Z6008,Z1125,Z1125⟩,⟨Z2252,(R (R (R Z7763 u28 28) u108 108) u111 111),Z2252,Z2252⟩,Z3503,Z5419⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5565,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1437 84),Z6404,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u52 Z2683 52),Z3880⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5689 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6634,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u126 (R u121 Z2992 121) 126),Z4979⟩,⟨⟨(R Z942 u20 20),Z5795,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),(R Z7119 u95 95),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321,Z5310⟩,⟨⟨(R Z1203 u20 20),Z6074,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u62 (R u46 Z2351 46) 62),Z3575,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5591,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1539 126),(R Z6460 u95 95),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2839,(R (R Z4579 u42 42) u106 106)⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5716 u42 42) u102 102) u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6688,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z3048 121),(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5844,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z7392 u77 77) u108 108) u111 111),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3359,Z5347⟩,⟨⟨(R u121 Z1265 121),(R Z6154 u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2454,Z3635,(R (R Z5470 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5481,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1276 121),(R Z6188 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),Z3645⟩,⟨⟨(R u7 Z335 7),(R Z5607 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1546 126),(R Z6484 u111 111),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2872 u103 103) u117 117),Z4782⟩,⟨⟨(R u80 (R u79 Z790 79) 80),(R Z5738 u102 102),(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨Z1823,Z6713,Z1823,Z1823⟩,(R u121 Z3059 121),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨Z1023,(R Z5858 u117 117),Z1023,Z1023⟩,⟨(R u57 Z2097 57),(R (R Z7535 u95 95) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3382,Z5355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5507,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R Z6248 u77 77),Z1341,Z1341⟩,Z2611,Z3756⟩,⟨⟨Z446,Z5640,Z446,Z446⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6532,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2925 u116 116),(R (R (R Z4849 u42 42) u102 102) u106 106)⟩,⟨⟨(R u65 Z856 65),(R (R Z5762 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,(R Z6891 u28 28),Z1845,Z1845⟩,(R u126 Z3203 126),(R Z5231 u117 117)⟩,⟨⟨Z1088,Z5976,Z1088,Z1088⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7693 u28 28) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3437,(R (R Z5381 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5543 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1422 84),(R Z6362 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2663 u116 116),Z3854⟩,⟨⟨Z503,(R (R Z5664 u42 42) u106 106),Z503,Z503⟩,⟨(R u65 Z1700 65),(R (R Z6586 u95 95) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2954 121),Z4940⟩,⟨⟨(R u84 Z904 84),(R (R Z5780 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R Z7044 u75 75) u95 95),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,(R u126 Z3293 126),(R (R Z5276 u42 42) u106 106)⟩,⟨⟨(R u7 Z1137 7),Z6028,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2264 u42 42),(R (R Z7837 u108 108) u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3522,Z5425⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z5577 u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1461,Z6422,Z1461,Z1461⟩,(R (R Z2740 u54 54) u61 61),Z3885⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5702 u117 117),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1765,Z6650,Z1765,Z1765⟩,(R u57 Z3021 57),Z4993⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5810,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1996 7),(R Z7136 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328,Z5319⟩,⟨⟨(R u84 Z1221 84),Z6100,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u62 (R u46 Z2368 46) 62),Z3594,Z5448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5485,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1288,(R (R Z6200 u75 75) u95 95),Z1288,Z1288⟩,(R u121 Z2535 121),Z3663⟩,⟨⟨(R u7 Z341 7),(R (R Z5611 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1558,(R Z6498 u95 95),Z1558,Z1558⟩,(R (R Z2876 u87 87) u103 103),Z4799⟩,⟨⟨(R u80 Z797 80),(R Z5745 u102 102),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1827,(R Z6808 u28 28),Z1827,Z1827⟩,(R (R Z3118 u108 108) u116 116),Z5039⟩,⟨⟨Z1047,Z5867,Z1047,Z1047⟩,⟨(R u121 Z2125 121),(R Z7589 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388,Z5360⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1362 u28 28),(R Z6264 u77 77),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u52 Z2620 52),Z3795⟩,⟨⟨Z469,(R Z5647 u117 117),Z469,Z469⟩,⟨(R Z1654 u95 95),(R Z6544 u28 28),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R Z2929 u116 116),(R (R Z4861 u42 42) u106 106)⟩,⟨⟨Z873,(R (R Z5767 u42 42) u106 106),Z873,Z873⟩,⟨(R Z1867 u116 116),Z6896,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 (R Z3210 u110 110) 126),(R Z5243 u117 117)⟩,⟨⟨Z1110,Z5986,Z1110,Z1110⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z7737 u28 28) u95 95) u108 108),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,Z3446,Z5398⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5548 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1427,Z6374,Z1427,Z1427⟩,(R u52 Z2668 52),Z3861⟩,⟨⟨(R Z519 u15 15),(R (R (R Z5668 u42 42) u106 106) u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1712,(R Z6600 u95 95),Z1712,Z1712⟩,(R u121 Z2958 121),Z4951⟩,⟨⟨Z910,(R (R (R Z5785 u42 42) u106 106) u117 117),Z910,Z910⟩,⟨(R u46 Z1926 46),Z7083,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u126 Z3303 126),Z5300⟩,⟨⟨(R u7 Z1145 7),Z6048,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u46 Z2296 46),Z3547,Z5430⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5582 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1497 u77 77) u95 95),(R Z6434 u108 108),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,(R u126 Z2813 126),(R Z4407 u117 117)⟩,⟨⟨(R Z623 u15 15),(R (R (R Z5709 u42 42) u102 102) u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1788,(R Z6658 u108 108),Z1788,Z1788⟩,(R u57 Z3031 57),Z4999⟩,⟨⟨(R u84 Z1001 84),Z5821,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2044,(R Z7169 u108 108),Z2044,Z2044⟩,Z3339,Z5328⟩,⟨⟨Z1235,Z6122,Z1235,Z1235⟩,Z2412,Z3613,(R Z5459 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5495 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R Z6208 u75 75),Z1322,Z1322⟩,(R u121 Z2548 121),Z3696⟩,⟨⟨(R u1 Z392 1),(R (R Z5615 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,Z6508,Z1566,Z1566⟩,(R u52 Z2885 52),(R Z4822 u117 117)⟩,⟨⟨Z811,(R (R Z5754 u42 42) u106 106),Z811,Z811⟩,⟨Z1831,(R Z6865 u108 108),Z1831,Z1831⟩,(R u126 (R u121 Z3151 121) 126),Z5056⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5871 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2194,(R (R Z7593 u28 28) u108 108),Z2194,Z2194⟩,Z3415,(R (R Z5373 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5519,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1366 u28 28),(R (R Z6280 u77 77) u108 108),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2652,Z3806⟩,⟨⟨Z483,(R (R (R Z5653 u42 42) u102 102) u106 106),Z483,Z483⟩,⟨(R u1 Z1672 1),(R (R Z6554 u28 28) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2946 57),(R (R Z4865 u42 42) u106 106)⟩,⟨⟨(R Z887 u20 20),(R (R Z5772 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,(R Z6916 u75 75),Z1871,Z1871⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z5258 u42 42) u102 102) u106 106)⟩,⟨⟨Z1119,(R Z5994 u95 95),Z1119,Z1119⟩,⟨Z2249,(R Z7753 u28 28),Z2249,Z2249⟩,Z3498,Z5411⟩⟩,⟨⟨⟨Z159,Z5558,Z159,Z159⟩,⟨(R u84 Z1431 84),(R Z6392 u111 111),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u52 Z2677 52),Z3866⟩,⟨⟨Z555,Z5673,Z555,Z555⟩,⟨(R Z1738 u42 42),Z6626,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u121 Z2962 121),Z4965⟩,⟨⟨Z935,Z5791,Z935,Z935⟩,⟨(R u46 Z1939 46),Z7107,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3317,(R Z5307 u117 117)⟩,⟨⟨Z1182,Z6058,Z1182,Z1182⟩,(R (R Z2342 u110 110) u111 111),Z3566,Z5436⟩⟩,⟨⟨⟨Z270,(R (R Z5588 u42 42) u106 106),Z270,Z270⟩,⟨(R u126 Z1533 126),Z6450,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2827,(R (R Z4567 u42 42) u106 106)⟩,⟨⟨(R u46 Z659 46),(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1799,(R Z6674 u108 108),Z1799,Z1799⟩,(R u121 Z3045 121),(R Z5009 u102 102)⟩,⟨⟨(R u84 Z1008 84),(R Z5834 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2055,(R (R Z7289 u75 75) u108 108),Z2055,Z2055⟩,Z3353,Z5340⟩,⟨⟨(R u57 Z1245 57),(R Z6132 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2424 u15 15),Z3619,(R (R Z5467 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1337,(R (R Z6224 u75 75) u111 111),Z1337,Z1337⟩,Z2605,Z3725⟩,⟨⟨(R u65 Z422 65),(R Z5628 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1579 u15 15),(R Z6518 u108 108),(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2913,(R (R Z4839 u42 42) u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R Z5758 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1835 52),Z6887,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u126 Z3197 126),(R (R Z5212 u42 42) u106 106)⟩,⟨⟨Z1076,(R Z5962 u75 75),Z1076,Z1076⟩,⟨Z2207,(R Z7651 u28 28),Z2207,Z2207⟩,Z3427,(R (R Z5377 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5525,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1391 u75 75),Z6354,(R Z1391 u75 75),(R Z1391 u75 75)⟩,Z2659,Z3830⟩,⟨⟨(R Z490 u106 106),(R (R Z5659 u102 102) u117 117),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1692 65),(R Z6572 u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2950 121),Z4870⟩,⟨⟨Z897,(R (R Z5776 u42 42) u106 106),Z897,Z897⟩,⟨Z1888,(R (R Z7005 u95 95) u108 108),Z1888,Z1888⟩,(R Z3259 u95 95),(R (R Z5271 u42 42) u106 106)⟩,⟨⟨Z1126,Z6010,Z1126,Z1126⟩,⟨Z2259,(R (R Z7772 u95 95) u108 108),Z2259,Z2259⟩,Z3505,(R Z5420 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5568 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1438 84),Z6408,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u52 (R Z2689 u20 20) 52),Z3881⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5690,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6636,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4981 u42 42) u106 106)⟩,⟨⟨Z943,Z5796,Z943,Z943⟩,⟨(R u7 Z1990 7),(R (R Z7128 u28 28) u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322,Z5312⟩,⟨⟨(R Z1205 u20 20),Z6078,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u62 (R u46 Z2356 46) 62),Z3579,Z5441⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5592,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1541 126),Z6468,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2842,(R (R Z4741 u42 42) u106 106)⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z5719 u102 102),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z6692 u108 108) u111 111),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z3055 121),(R (R Z5015 u42 42) u106 106)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5846,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R Z7394 u77 77) u108 108),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z3373,(R Z5348 u117 117)⟩,⟨⟨(R u121 Z1268 121),(R Z6160 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u46 Z2455 46),Z3637,(R (R Z5471 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5482,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1277 121),(R Z6190 u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2512 57),Z3647⟩,⟨⟨(R u7 Z337 7),(R (R Z5608 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1547,Z6492,Z1547,Z1547⟩,(R (R Z2873 u87 87) u117 117),Z4787⟩,⟨⟨(R u80 (R u79 Z791 79) 80),(R Z5740 u102 102),(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨(R u52 Z1824 52),(R Z6738 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z3060 121),(R (R Z5020 u42 42) u106 106)⟩,⟨⟨Z1032,(R Z5859 u117 117),Z1032,Z1032⟩,⟨(R u57 Z2099 57),(R Z7568 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3384,Z5356⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R Z6252 u77 77),Z1355,Z1355⟩,(R Z2612 u116 116),Z3757⟩,⟨⟨Z452,Z5642,Z452,Z452⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z6536 u28 28) u95 95),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2926 u116 116),(R Z4857 u102 102)⟩,⟨⟨Z859,(R (R Z5763 u42 42) u106 106),Z859,Z859⟩,⟨Z1848,(R Z6892 u95 95),Z1848,Z1848⟩,(R u126 Z3204 126),(R (R Z5237 u42 42) u106 106)⟩,⟨⟨Z1103,Z5978,Z1103,Z1103⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R Z7696 u28 28),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,Z3441,Z5384⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5544 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1423,(R Z6364 u28 28),Z1423,Z1423⟩,(R Z2664 u116 116),Z3858⟩,⟨⟨(R Z514 u15 15),(R (R Z5665 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1701 65),(R (R Z6588 u95 95) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2955 121),(R (R Z4942 u42 42) u106 106)⟩,⟨⟨(R u84 Z905 84),(R (R Z5781 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R Z7049 u75 75) u108 108),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,(R u126 Z3294 126),Z5279⟩,⟨⟨(R u7 Z1139 7),(R Z6036 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2266 u42 42),(R Z7839 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3524,Z5426⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5578,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6424,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2741 u54 54) u61 61),Z3886⟩,⟨⟨Z609,(R Z5703 u117 117),Z609,Z609⟩,⟨Z1773,Z6652,Z1773,Z1773⟩,(R u57 Z3022 57),Z4994⟩,⟨⟨(R u84 Z997 84),(R Z5811 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),(R (R Z7141 u95 95) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3333,Z5321⟩,⟨⟨Z1223,(R Z6102 u75 75),Z1223,Z1223⟩,Z2402,Z3596,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5487,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6202 u75 75),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),Z3689⟩,⟨⟨(R u7 Z344 7),(R (R Z5612 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1560,(R Z6500 u95 95),Z1560,Z1560⟩,(R (R (R Z2877 u87 87) u103 103) u117 117),Z4800⟩,⟨⟨(R u80 Z800 80),(R Z5750 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u52 Z1828 52),(R (R Z6844 u28 28) u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R Z3120 u108 108),Z5042⟩,⟨⟨Z1049,Z5868,Z1049,Z1049⟩,⟨(R u121 Z2126 121),(R Z7590 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390,Z5361⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5513,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1363 u28 28),(R Z6268 u77 77),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u52 Z2623 52),Z3799⟩,⟨⟨Z472,(R Z5649 u117 117),Z472,Z472⟩,⟨Z1659,(R Z6546 u28 28),Z1659,Z1659⟩,(R Z2930 u116 116),(R (R Z4862 u42 42) u106 106)⟩,⟨⟨Z881,(R (R Z5768 u42 42) u106 106),Z881,Z881⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6897 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3211,(R Z5247 u102 102)⟩,⟨⟨Z1112,Z5988,Z1112,Z1112⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z7740 u28 28) u95 95),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z3447,Z5403⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5550 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1428 84),Z6378,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u52 Z2669 52),Z3862⟩,⟨⟨Z546,(R (R Z5669 u42 42) u106 106),Z546,Z546⟩,⟨Z1724,Z6610,Z1724,Z1724⟩,(R u121 Z2959 121),Z4952⟩,⟨⟨Z915,(R (R Z5786 u42 42) u106 106),Z915,Z915⟩,⟨Z1928,Z7084,Z1928,Z1928⟩,(R u126 Z3304 126),Z5301⟩,⟨⟨(R u7 Z1146 7),Z6052,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u46 Z2299 46),Z3550,Z5431⟩⟩,⟨⟨⟨Z267,(R Z5583 u117 117),Z267,Z267⟩,⟨(R Z1498 u77 77),(R Z6440 u111 111),(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R u126 Z2816 126),(R (R (R Z4515 u42 42) u102 102) u106 106)⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5710 u42 42) u102 102) u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1790,(R Z6660 u108 108),Z1790,Z1790⟩,(R u57 Z3032 57),Z5001⟩,⟨⟨(R u84 Z1002 84),Z5829,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2047,(R (R Z7217 u28 28) u75 75),Z2047,Z2047⟩,Z3341,(R (R Z5330 u42 42) u106 106)⟩,⟨⟨(R u57 Z1239 57),Z6124,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2413,Z3614,(R (R Z5464 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1325,(R Z6212 u75 75),Z1325,Z1325⟩,Z2560,Z3716⟩,⟨⟨(R u1 Z398 1),(R (R Z5616 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1571,Z6510,Z1571,Z1571⟩,Z2888,Z4825⟩,⟨⟨(R u1 Z814 1),(R (R Z5755 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1832 52),(R Z6874 u108 108),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u126 (R u121 Z3156 121) 126),Z5196⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5954,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2196,(R (R Z7594 u28 28) u111 111),Z2196,Z2196⟩,Z3422,(R (R Z5374 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5520,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z6284 u77 77) u111 111),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,Z2655,Z3823⟩,⟨⟨Z487,(R Z5655 u102 102),Z487,Z487⟩,⟨(R u1 Z1677 1),(R (R Z6560 u28 28) u111 111),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z2947 57),(R (R Z4866 u42 42) u106 106)⟩,⟨⟨(R u84 Z891 84),(R (R Z5773 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1877,(R Z6961 u28 28),Z1877,Z1877⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5268 u42 42) u106 106)⟩,⟨⟨Z1123,(R Z5996 u95 95),Z1123,Z1123⟩,⟨Z2250,(R (R Z7755 u28 28) u108 108),Z2250,Z2250⟩,Z3500,(R Z5414 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5561,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1434 84),Z6398,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u52 Z2678 52),Z3868⟩,⟨⟨Z561,Z5679,Z561,Z561⟩,⟨Z1741,Z6628,Z1741,Z1741⟩,(R u121 Z2963 121),Z4967⟩,⟨⟨(R Z938 u20 20),(R Z5792 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),(R Z7108 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318,(R Z5308 u117 117)⟩,⟨⟨Z1196,Z6060,Z1196,Z1196⟩,(R (R (R Z2344 u77 77) u110 110) u111 111),Z3572,Z5437⟩⟩,⟨⟨⟨Z290,Z5589,Z290,Z290⟩,⟨(R u126 Z1535 126),Z6452,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2830,(R (R Z4571 u42 42) u106 106)⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1805,(R Z6680 u111 111),Z1805,Z1805⟩,(R u121 Z3046 121),(R (R Z5012 u42 42) u106 106)⟩,⟨⟨(R u84 Z1010 84),Z5836,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2073,(R (R Z7322 u28 28) u77 77),Z2073,Z2073⟩,Z3355,(R (R Z5342 u42 42) u106 106)⟩,⟨⟨(R u57 Z1248 57),Z6138,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2425 u15 15),Z3620,(R (R Z5468 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5502,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1338,(R Z6232 u75 75),Z1338,Z1338⟩,(R Z2607 u116 116),Z3729⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z5631,(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨Z1606,(R Z6522 u111 111),Z1606,Z1606⟩,Z2914,Z4840⟩,⟨⟨(R u65 Z843 65),(R (R Z5759 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z6888,Z1836,Z1836⟩,(R u126 Z3199 126),Z5214⟩,⟨⟨Z1077,(R Z5964 u75 75),Z1077,Z1077⟩,⟨Z2210,(R (R Z7656 u95 95) u108 108),Z2210,Z2210⟩,Z3428,(R (R (R Z5378 u42 42) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1392 u75 75) u95 95),Z6356,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,(R Z2660 u116 116),Z3833⟩,⟨⟨(R Z491 u106 106),(R Z5660 u102 102),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u65 Z1694 65),(R Z6576 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2951 121),Z4893⟩,⟨⟨(R u84 Z901 84),(R (R Z5777 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1895,(R (R Z7031 u108 108) u111 111),Z1895,Z1895⟩,(R (R Z3260 u95 95) u111 111),(R (R Z5272 u42 42) u106 106)⟩,⟨⟨Z1128,(R Z6014 u108 108),Z1128,Z1128⟩,⟨Z2260,(R (R Z7783 u95 95) u108 108),Z2260,Z2260⟩,Z3517,(R (R Z5421 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5573 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1440 84),(R Z6410 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u52 (R Z2690 u20 20) 52),Z3882⟩,⟨⟨(R u80 Z583 80),Z5691,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1761 u102 102),(R Z6638 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u126 (R u121 Z2998 121) 126),Z4990⟩,⟨⟨(R u84 Z945 84),Z5797,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),(R Z7129 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3323,Z5315⟩,⟨⟨Z1206,Z6082,Z1206,Z1206⟩,(R u62 (R u46 Z2358 46) 62),Z3589,Z5442⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5597,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1542 126),Z6472,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2843,Z4749⟩,⟨⟨(R u80 (R u79 Z785 79) 80),(R Z5731 u102 102),(R u80 (R u79 Z785 79) 80),(R u80 (R u79 Z785 79) 80)⟩,⟨Z1818,(R Z6698 u108 108),Z1818,Z1818⟩,(R u121 Z3056 121),(R (R Z5016 u42 42) u106 106)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5850,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z7491 u28 28),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,Z3375,(R Z5352 u102 102)⟩,⟨⟨(R u121 Z1270 121),(R (R Z6172 u75 75) u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2459,Z3641,(R (R Z5472 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5483,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1280 121),(R Z6192 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2518 57),Z3649⟩,⟨⟨(R u7 Z338 7),(R (R Z5609 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1554,(R Z6494 u28 28),Z1554,Z1554⟩,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z4789 u42 42) u106 106)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R Z5741 u102 102),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1825,(R Z6739 u95 95),Z1825,Z1825⟩,Z3071,Z5023⟩,⟨⟨Z1044,Z5861,Z1044,Z1044⟩,⟨(R u121 Z2121 121),(R Z7578 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385,Z5357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5509,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,(R (R Z6256 u28 28) u77 77),Z1358,Z1358⟩,Z2613,Z3763⟩,⟨⟨Z454,(R Z5643 u117 117),Z454,Z454⟩,⟨(R u80 Z1644 80),(R Z6538 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2927 u116 116),(R (R Z4859 u42 42) u106 106)⟩,⟨⟨Z864,(R (R Z5765 u42 42) u106 106),Z864,Z864⟩,⟨Z1851,Z6893,Z1851,Z1851⟩,(R u126 Z3206 126),Z5239⟩,⟨⟨Z1105,Z5980,Z1105,Z1105⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R Z7733 u28 28) u95 95),(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,Z3443,Z5395⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5545 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1425 84),(R Z6368 u95 95),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2665,Z3859⟩,⟨⟨(R Z515 u15 15),(R (R Z5666 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1703 65),(R (R Z6590 u95 95) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2956 121),Z4947⟩,⟨⟨(R u84 Z906 84),(R (R Z5782 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z7059 u77 77) u95 95),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 Z3301 126),Z5286⟩,⟨⟨(R u7 Z1141 7),(R Z6040 u77 77),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2268 u42 42),(R (R Z7850 u108 108) u111 111),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3545,(R Z5427 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5580,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6428,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2743 u54 54) u61 61),Z4197⟩,⟨⟨(R Z620 u15 15),Z5705,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1779,Z6654,Z1779,Z1779⟩,(R u57 Z3029 57),Z4995⟩,⟨⟨(R u84 Z998 84),Z5816,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2041,(R Z7159 u108 108),Z2041,Z2041⟩,Z3335,Z5322⟩,⟨⟨(R u84 Z1226 84),Z6114,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2404,Z3609,(R (R (R Z5454 u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5490 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6204 u75 75),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),Z3690⟩,⟨⟨Z387,(R (R (R Z5613 u42 42) u106 106) u117 117),Z387,Z387⟩,⟨Z1562,Z6502,Z1562,Z1562⟩,Z2878,(R (R Z4803 u42 42) u106 106)⟩,⟨⟨(R u80 Z803 80),(R Z5751 u102 102),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1829,(R Z6847 u28 28),Z1829,Z1829⟩,(R (R Z3121 u108 108) u116 116),Z5044⟩,⟨⟨Z1054,(R Z5869 u117 117),Z1054,Z1054⟩,⟨(R u121 Z2128 121),(R Z7591 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412,Z5362⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5515,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1364 u28 28),(R Z6272 u77 77),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2626,Z3800⟩,⟨⟨Z478,Z5651,Z478,Z478⟩,⟨(R u1 Z1663 1),(R Z6548 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2939 57),(R (R Z4863 u42 42) u106 106)⟩,⟨⟨Z882,(R (R Z5769 u42 42) u106 106),Z882,Z882⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6898 u111 111),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3230,(R (R Z5248 u42 42) u106 106)⟩,⟨⟨Z1114,(R Z5990 u28 28),Z1114,Z1114⟩,⟨Z2247,(R Z7747 u28 28),Z2247,Z2247⟩,Z3489,Z5407⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5551,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1429 84),Z6382,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u52 Z2671 52),Z3863⟩,⟨⟨Z548,(R (R Z5670 u42 42) u106 106),Z548,Z548⟩,⟨(R Z1734 u42 42),(R Z6614 u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z2960 121),Z4953⟩,⟨⟨Z917,(R (R Z5787 u42 42) u106 106),Z917,Z917⟩,⟨Z1931,(R Z7085 u28 28),Z1931,Z1931⟩,(R u126 Z3305 126),(R Z5303 u117 117)⟩,⟨⟨(R u7 Z1148 7),Z6054,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u46 Z2304 46),Z3563,(R (R Z5433 u42 42) u106 106)⟩⟩,⟨⟨⟨Z268,Z5586,Z268,Z268⟩,⟨(R (R Z1499 u77 77) u95 95),Z6446,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,Z2825,(R (R Z4559 u42 42) u106 106)⟩,⟨⟨Z652,(R (R (R Z5711 u42 42) u102 102) u106 106),Z652,Z652⟩,⟨Z1791,(R Z6664 u111 111),Z1791,Z1791⟩,(R u57 Z3033 57),(R (R (R Z5002 u42 42) u102 102) u106 106)⟩,⟨⟨(R u84 Z1004 84),Z5831,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2052,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2052,Z2052⟩,Z3351,Z5334⟩,⟨⟨(R u57 Z1242 57),Z6126,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2418,Z3615,(R (R Z5465 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1328,(R Z6216 u75 75),Z1328,Z1328⟩,(R u52 Z2576 52),Z3719⟩,⟨⟨(R u1 Z402 1),Z5619,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1577 u15 15),Z6512,(R Z1577 u15 15),(R Z1577 u15 15)⟩,(R u52 Z2897 52),(R (R Z4828 u42 42) u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R Z5756 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z6884 u75 75),Z1833,Z1833⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5198 u42 42) u106 106)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5956,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2198,(R Z7596 u28 28),Z2198,Z2198⟩,Z3424,(R (R Z5375 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5521 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1389 u95 95),(R Z6292 u77 77),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2657,Z3824⟩,⟨⟨(R Z488 u106 106),(R Z5656 u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u1 Z1678 1),(R Z6566 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4867 u42 42) u106 106)⟩,⟨⟨(R u84 Z892 84),(R (R Z5774 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R (R Z6997 u28 28) u108 108),Z1879,Z1879⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5269 u42 42) u106 106)⟩,⟨⟨Z1124,Z5998,Z1124,Z1124⟩,⟨Z2251,(R (R Z7759 u28 28) u108 108),Z2251,Z2251⟩,Z3501,Z5418⟩⟩,⟨⟨⟨Z163,(R Z5562 u117 117),Z163,Z163⟩,⟨(R u84 Z1435 84),Z6400,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u52 Z2680 52),Z3875⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5684,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1754,Z6632,Z1754,Z1754⟩,(R u121 Z2964 121),(R (R Z4969 u42 42) u106 106)⟩,⟨⟨(R Z940 u20 20),Z5794,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z7118 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319,(R Z5309 u117 117)⟩,⟨⟨Z1197,(R Z6068 u95 95),Z1197,Z1197⟩,(R (R (R Z2345 u77 77) u110 110) u111 111),Z3574,Z5438⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5590,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u126 Z1536 126),(R Z6456 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2836,(R (R Z4577 u42 42) u106 106)⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6686,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u121 Z3047 121),(R (R Z5013 u42 42) u106 106)⟩,⟨⟨(R u84 Z1013 84),Z5837,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R (R Z7366 u77 77) u95 95) u108 108),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3357,Z5346⟩,⟨⟨(R u57 Z1250 57),Z6146,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2427 u15 15),Z3633,(R (R (R Z5469 u42 42) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5503 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1339,(R Z6240 u77 77),Z1339,Z1339⟩,(R Z2608 u116 116),Z3752⟩,⟨⟨Z440,Z5637,Z440,Z440⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z6524 u111 111),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,Z2920,Z4842⟩,⟨⟨(R u65 Z849 65),(R (R Z5760 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1837 52),Z6889,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u126 Z3200 126),(R Z5218 u117 117)⟩,⟨⟨Z1079,(R Z5968 u77 77),Z1079,Z1079⟩,⟨Z2212,(R (R Z7682 u108 108) u111 111),Z2212,Z2212⟩,Z3430,(R (R Z5379 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5534 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1393 u75 75) u95 95),Z6358,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,(R Z2661 u116 116),Z3835⟩,⟨⟨(R Z492 u106 106),(R Z5661 u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u65 Z1695 65),(R Z6580 u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2952 121),(R Z4898 u117 117)⟩,⟨⟨(R u84 Z902 84),(R (R Z5778 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1897,(R Z7033 u108 108),Z1897,Z1897⟩,(R u126 Z3291 126),(R (R Z5274 u42 42) u106 106)⟩,⟨⟨(R u7 Z1132 7),(R Z6020 u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,(R Z7808 u108 108),Z2261,Z2261⟩,Z3519,Z5422⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5574,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1443,(R Z6412 u28 28),Z1443,Z1443⟩,(R u52 (R Z2691 u20 20) 52),Z3883⟩,⟨⟨(R u80 Z584 80),(R Z5694 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6642 u111 111),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z3019 57),(R Z4991 u102 102)⟩,⟨⟨(R u84 Z947 84),Z5800,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),(R (R Z7133 u28 28) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325,(R (R Z5317 u42 42) u106 106)⟩,⟨⟨(R Z1207 u20 20),(R Z6086 u108 108),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u62 (R u46 Z2362 46) 62),Z3591,(R (R Z5444 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1544 126),Z6476,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2850,(R (R Z4774 u42 42) u106 106)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z5735 u102 102),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z1820,(R Z6700 u108 108),Z1820,Z1820⟩,(R u121 Z3057 121),(R (R (R Z5017 u42 42) u106 106) u117 117)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5852,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7527 u28 28) u108 108),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3378,(R (R Z5353 u42 42) u106 106)⟩,⟨⟨(R u121 Z1271 121),(R Z6182 u75 75),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u80 Z2500 80),Z3642,Z5473⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18670 ok18670)
