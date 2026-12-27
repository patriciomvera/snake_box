import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s34262 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 963853889584152600) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 126458199326806) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7305658332095684329492) (lf 15369789635) (lf 15369789635))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 9150566931048665137180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 1144046255204073568) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690218) (lf 7674737332057157451802) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 864790093561856052) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 666607518621007880) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731607728) (lf 8191246172719034187814) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18143619751945) (lf 1026938371845161046) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 900825485033406528) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 891787499989942280) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067247) (lf 8191327255104513048646) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 7084324429206577840156) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530236715075) (lf 16643981408) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099008066820260004) (lf 8781541973183208931348) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10537279629) (lf 3473785) (lf 10537279629) (lf 10537279629)) (node (lf 8486322024707295297670) (lf 810742497369554988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 9372063014101892137072) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574827) (lf 747685506053357600) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 963870384875814966) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 1035926877187604532) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027399313) (lf 6125039683181291503624) (lf 14027399313) (lf 14027399313)) (node (lf 1108019663920054450) (lf 972870984980430890) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 119309428007061) (lf 1080989262411497479) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 8412697187890150195264) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107586635) (lf 7305586270103599759372) (lf 6107586635) (lf 6107586635)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 100066027552796) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 139654620758136) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 828753600967917590) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 136348502523915) (lf 1302673) (lf 1302673)) (node (lf 101166882259080) (lf 117659287601196) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314800843) (lf 134703463465030) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735727) (lf 7969876233336327274528) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 810733705035423890) (lf 13422911560) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 132504104607917) (lf 8043681236124437119030) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721043) (lf 7231871349203642138632) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712130791) (lf 936857586492899398) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 8855139800492854706200) (lf 120407060603027) (lf 120407060603027)) (node (lf 1400987) (lf 136352864600136) (lf 1400987) (lf 1400987)) (node (lf 53332690001999) (lf 7305703363693911605260) (lf 53332690001999) (lf 53332690001999)) (lf 3326217))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 8486403079600620503068) (lf 11611185315) (lf 11611185315)) (node (lf 7896134315035445444742) (lf 1026940568519573594) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 882787997316579350) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 1143997877296545816) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 1053936877919010860) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332327052) (lf 7305541231908302716936) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856913457) (lf 7674728330355460833316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782161559) (lf 14630838362) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 9371909859828724056118) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 891813890416492552) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315284696) (lf 7969885260326791331908) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 720662262378037388) (lf 9371810764144247308312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019870683611294) (lf 8855464086054305038408) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 6510338137) (lf 8191327223218675843084) (lf 6510338137) (lf 6510338137)) (lf 3293463)))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 8412697165899917639704) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 139652339056726) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 7305703368091958116372) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3457393) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 1116978477548699676) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 9371981942711529554020) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177963) (lf 6125057710773940551712) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812127763) (lf 98965375418420) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 828744803935240200) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 936839988938145830) (lf 811059) (lf 811059))) (node (node (lf 88520954929301) (lf 1117010364392734806) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512780695877238806) (lf 9371846814931498893376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441666201) (lf 909801898499457032) (lf 119311441666201) (lf 119311441666201)) (node (lf 17114718431) (lf 8781650087062056714310) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 8633850931400998748188) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 131956697071716) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 999880488116797460) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3219847) (lf 11610988677) (lf 11610988677)) (node (lf 12416589991) (lf 100067101294636) (lf 12416589991) (lf 12416589991)) (node (lf 972888033719779464) (lf 1103489669972656136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833839) (lf 7305703374689027883040) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29138736029701) (lf 1080963975187660854) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124835161333678124) (lf 9371972909123995729972) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728595) (lf 7231844327605877866504) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7674728336952530599984) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 1080990363466727526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 1144019866924875840) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 7969687071156861091852) (lf 120410684874907) (lf 120410684874907)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 8855256896282189807644) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8634058128869695373398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 747680008495218710) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 819738704125280280) (lf 1433739) (lf 1433739)) (node (lf 129204361732267) (lf 126455380754476) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513099) (lf 1103490773510832196) (lf 15906513099) (lf 15906513099)) (node (lf 140203773485263) (lf 8191246169420499304480) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 109957605818375) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 117659958689846) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 7969741112153366380552) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114783959) (lf 111063023288394) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 774702705234247704) (lf 14698111123) (lf 14698111123)) (node (lf 1581215) (lf 8412679177889687191624) (lf 1581215) (lf 1581215)) (node (lf 122610245099727) (lf 101164465848332) (lf 122610245099727) (lf 122610245099727)) (lf 3162383))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 119857237147676) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 1144034160576036954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 891795196571336726) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 900805692213133323) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510409228) (lf 100067638165556) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449747535) (lf 8190984947447971807240) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792662138928) (lf 936838889426518052) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 6715326495144419672198) (lf 15301927012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 8855419040162426601526) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 101164197412872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410180837560) (lf 7969930296323065118788) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 87971467526284) (lf 900803494800850968) (lf 87971467526284) (lf 87971467526284)) (node (lf 175926222913568) (lf 8855473093253559795784) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510288977) (lf 7305586274501646270484) (lf 6510288977) (lf 6510288977)) (lf 3490073)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1116976278525444120) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 128657491050586) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 101165002719252) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 10847144912193109417990) (lf 8634112140179386712092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 9372026978707803340900) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177957) (lf 738678306798600224) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 1144013270459334708) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 7969669054559328321544) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 8781650069469870669862) (lf 2007251) (lf 2007251))) (node (node (lf 119307817394327) (lf 1080983766396960858) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282290327) (lf 125357211287616) (lf 12282290327) (lf 12282290327)) (node (lf 119311374549144) (lf 8191327221019652587528) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249067201) (lf 8191327257303536304202) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745649808) (lf 98966515908636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907571875973) (lf 131956831289446) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 6493974572352735019030) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (node (lf 11879620745) (lf 9371765739143089799212) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 134702523580428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090855) (lf 891813892027105312) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190675) (lf 12886007872) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 8855491096656953032756) (lf 132503030849709) (lf 132503030849709)) (node (lf 12470404365078690807826) (lf 7969714090555602108424) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 891809490222497840) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161576584) (lf 1117024658043895920) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 9371981922920320254016) (lf 12416622745) (lf 12416622745)) (node (lf 120410617757850) (lf 7969714092754625363980) (lf 120410617757850) (lf 120410617757850)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8043645193033766928412) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 1035945568885276758) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 891813891356016662) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695879) (lf 963853892201398296) (lf 1695879) (lf 1695879)) (node (lf 11745452195) (lf 139649520484396) (lf 11745452195) (lf 11745452195)) (node (lf 15906463885) (lf 1103503968992739416) (lf 15906463885) (lf 15906463885)) (node (lf 9372026984762366017742) (lf 936836690403262496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 47832447000599) (lf 1053952273028038728) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 7305676339897124077576) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 999917876880851032) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236557) (lf 9150404799263056248856) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341559) (lf 8855419050058031251528) (lf 17114341559) (lf 17114341559)) (node (lf 140202699612319) (lf 7453376395475658784780) (lf 140202699612319) (lf 140202699612319)) (lf 3293455))) (node (node (node (lf 79791760533807327459983364) (lf 3539301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369347237) (lf 128653330300956) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 9372026973210245202010) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545428901930) (lf 8191327228716233981974) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715085) (lf 963856091224653852) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 109963242962996) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 6124985639985762959368) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 909828290939273254) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7896026205551422750854) (lf 15704580202) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347742228) (lf 1144014369366736950) (lf 169328347742228) (lf 169328347742228)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7674755370644922777670) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 10201333784) (lf 2080595991) (lf 2080595991)) (node (lf 17248559289) (lf 9150639012831959007304) (lf 17248559289) (lf 17248559289)) (node (lf 1859683) (lf 7969687075554907602964) (lf 1859683) (lf 1859683)) (lf 3244321)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 8634112137980363456536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 15301640288) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 7674737328758622568468) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282355879) (lf 9372026939125384740892) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614601) (lf 9372026979807314968678) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 7305658338692754096160) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 900819990092513334) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 9371909858729212428340) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 828747002958528520) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 101166479114282) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349909) (lf 136348502524000) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 136352327729216) (lf 12416639157) (lf 12416639157)) (node (lf 136354006106264) (lf 1071931485487693832) (lf 136354006106264) (lf 136354006106264)) (node (lf 1157564758855909568) (lf 999917871512141912) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 8486313007608072929308) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 136355146301546) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214755541699262988326) (lf 8191075027137100775446) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647215) (lf 83571943604235) (lf 647215) (lf 647215)) (node (lf 101166882275492) (lf 8043681230626878980140) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698504387) (lf 134702523662358) (lf 14698504387) (lf 14698504387)) (node (lf 140203907735783) (lf 101165808025632) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 1053947874981527616) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 7305649318299359805448) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 999895881279586352) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 7895909108658213191704) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 125357748158536) (lf 16711688377) (lf 16711688377)) (node (lf 794653) (lf 828753600296828940) (lf 794653) (lf 794653)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 109961632350236) (lf 55528357404677) (lf 55528357404677)) (node (lf 118211393151171) (lf 9371972927815693402198) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 101165136936982) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842271574581133446) (lf 1035911486239457304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633859947400709554314) (lf 8412697176895033917484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129756332376260) (lf 5903588682303826657288) (lf 129756332376260) (lf 129756332376260)) (node (lf 9372026984762097385646) (lf 765702103586127908) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84023517546408279781031942) (lf 1117002667811340360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 139650191573046) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 7453277314084833198088) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161192) (lf 1071978769453793374) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88521223397525) (lf 8412580072309605793816) (lf 88521223397525) (lf 88521223397525)) (node (lf 2089135) (lf 1080973869248675912) (lf 2089135) (lf 2089135)) (node (lf 1004422578034032798) (lf 8781541968785162420236) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162391))) (node (node (node (lf 13490004101) (lf 3441003) (lf 13490004101) (lf 13490004101)) (node (lf 99517413499013) (lf 963856088607408156) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1080990361923141728) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 7305631313796454940698) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 1144000076319801372) (lf 11879456905) (lf 11879456905)) (node (lf 1062944631225090188) (lf 8633977045384704884788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 7453151213295266594824) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011731837136) (lf 7674728331454972461094) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 48929945346069) (lf 16644137080) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319124) (lf 9371999931821271629878) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882121) (lf 7453376393276635529224) (lf 66526426882121) (lf 66526426882121)) (node (lf 210015244632158) (lf 7969930297422576746566) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1319071) (lf 131951596797976) (lf 1319071) (lf 1319071)) (node (lf 106115288670369) (lf 9372062992111659581512) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806307) (lf 7969714097152671875092) (lf 6778806307) (lf 6778806307)) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 1302679) (lf 8412679151501408124952) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 128657222615126) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 8191102047635353419796) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 1035913683048071196) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1144050653250650208) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458493610) (lf 891797395594592282) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7674638256168252833928) (lf 12080701492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 5903633718300100444168) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011597390000) (lf 891803992664358950) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 48930482233353) (lf 1035945571099918422) (lf 48930482233353) (lf 48930482233353)) (node (lf 30239992635415) (lf 8412616123096857378880) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 8781541966586139164680) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067231) (lf 972886378143219782) (lf 17249067231) (lf 17249067231)))) (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 94568469331996) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459205866317692932) (lf 17046683744) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1099004218327990436) (lf 909808495569223700) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11611021453) (lf 3506553) (lf 11611021453) (lf 11611021453)) (node (lf 11879637157) (lf 8486313016404165951532) (lf 11879637157) (lf 11879637157)) (node (lf 119311039013001) (lf 1103463281693196296) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826572574823) (lf 828755800662294560) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29138736029715) (lf 100064618610742) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 1144013269855109172) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948497) (lf 6272613635771236352008) (lf 16174948497) (lf 16174948497)) (node (lf 2040053) (lf 972878686393663536) (lf 2040053) (lf 2040053))) (node (node (lf 119307817394313) (lf 1080989263955099748) (lf 119307817394313) (lf 119307817394313)) (node (lf 136902151184567) (lf 8634058116775067467840) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 7969669056758351577100) (lf 52232909840411) (lf 52232909840411)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 7896026204447548293148) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 981902372954128470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 7305658333195195957270) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 139647037456395) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 119858310889516) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 134704671424600) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485287) (lf 882793494874718240) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 810731505810817156) (lf 963880280480464968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030833297) (lf 8412616117599299239990) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 7305658325498614562824) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 972886383511928902) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 9150287705672744402968) (lf 14698127515) (lf 14698127515)) (node (lf 11946770586) (lf 139651399532616) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701911) (lf 792710507210866700) (lf 69825498701911) (lf 69825498701911)) (lf 3178765))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 8633977032190565351452) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 1035947767908532314) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 7674737329858134196246) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731785) (lf 774704900767711243) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 1080958476085887020) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 7453115184498247565320) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 7674737337554715590692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171532435) (lf 14630871130) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466531) (lf 981884780768084022) (lf 1466531) (lf 1466531)) (node (lf 135804653068439) (lf 936849886690279432) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153058410315284664) (lf 8191246189211708604484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87971467575444) (lf 109961363914776) (lf 87971467575444) (lf 87971467575444)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 972854492306014220) (lf 6510338081) (lf 6510338081)) (lf 3326231)))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 8855419023669752184856) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 14630518874) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 792714905257377812) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 10846928735012479320070) (lf 1144000075715575836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 8855491123045232099428) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726117) (lf 828752502127362080) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570224147) (lf 1026919677798285319) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 7231799291609604079624) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 8191327237512327004198) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84122774184073) (lf 1144031962157006934) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639127) (lf 117660629778496) (lf 12416639127) (lf 12416639127)) (node (lf 136903762043033) (lf 7969930263337716285448) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153061708850118878) (lf 1071965570348154950) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 8855211860285916020764) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369543875) (lf 136354743648356) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616135) (lf 1071938082557460500) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11611119757) (lf 3416479) (lf 11611119757) (lf 11611119757)) (node (lf 11879637129) (lf 7896026213243641315372) (lf 11879637129) (lf 11879637129)) (node (lf 972891882211819656) (lf 1103490769484300296) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826438324303) (lf 7969786161343779700768) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83417800140907063963435012) (lf 1116992772206690358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 8634112153373526245428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 7305631303900850290696) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 882802290967740464) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969714099905612644488) (lf 1117019160485757030) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526453) (lf 8486529200181396406336) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244874) (lf 6125039685380314759180) (lf 122060489244874) (lf 122060489244874)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 9371765730346996776988) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8855419057754612645974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 828755799991205910) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 900803497418096664) (lf 1695883) (lf 1695883)) (node (lf 11611234467) (lf 128654404042796) (lf 11611234467) (lf 11611234467)) (node (lf 14027415693) (lf 1103500669115629636) (lf 14027415693) (lf 14027415693)) (node (lf 140203773485231) (lf 891800694129475616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238247673875) (lf 109960223260744) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607889) (lf 119858981978166) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470487) (lf 8191102041038283653128) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783927) (lf 972891881070067792) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043492070650799079562) (lf 98966247473176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2089153) (lf 9371909869724328706120) (lf 2089153) (lf 2089153)) (node (lf 140202699612375) (lf 1071957875780075532) (lf 140202699612375) (lf 140202699612375)) (lf 3211535))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 10469769244) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 9371972930014716657754) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 8191264178321450680342) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 10470088732) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 7896026217641687826484) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 630578721601978376) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792661942320) (lf 972867686445547556) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7895918115861830975622) (lf 15301959780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347856932) (lf 9371927874227233570870) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076770979996205891734) (lf 1071957875511640072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105589) (lf 936856481612562500) (lf 2105589) (lf 2105589))) (node (node (lf 1302559) (lf 9150485864056349065240) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 9150620998433449492552) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510288929) (lf 7969669061156398088212) (lf 6510288929) (lf 6510288929)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 53328528744465) (lf 1143997876692320280) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 131956025983066) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7305793440084505690132) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 8855473069064303984668) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745161) (lf 9372063007504822370404) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974509) (lf 6494001599448057430048) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 1144013270727770164) (lf 14161191059) (lf 14161191059)) (node (lf 1433771) (lf 8043744285419708792884) (lf 1433771) (lf 1433771)) (node (lf 53331750363153) (lf 8191029983444245594120) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 7305703380186586021930) (lf 2007219) (lf 2007219))) (node (node (lf 119307280507017) (lf 1117012563415990362) (lf 119307280507017) (lf 119307280507017)) (node (lf 16577388695) (lf 126456722931776) (lf 16577388695) (lf 16577388695)) (node (lf 136354006220952) (lf 972852293282758664) (lf 136354006220952) (lf 136354006220952)) (node (lf 17249018097) (lf 972888577166475338) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 864779649745617040) (lf 7896017197248293535772) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15369543813) (lf 136354877866086) (lf 15369543813) (lf 15369543813)) (node (lf 61029808136231) (lf 828750302432985110) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (node (lf 12416491657) (lf 105564659515436) (lf 12416491657) (lf 12416491657)) (node (lf 12175328513094792527882) (lf 1103490769752735756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140203907735787) (lf 936849888300892192) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626131) (lf 963875882433953856) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 9371999930721760002100) (lf 12953460911) (lf 12953460911)) (node (lf 14698602707) (lf 8191075019440519381000) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 8191291214212866113584) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161560200) (lf 1144050653854679160) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 117661166649416) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 720652913172807692) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404707) (lf 864776896805077020) (lf 55528357404707) (lf 55528357404707)) (node (lf 118211393167559) (lf 1080981565830070358) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 936849887629803542) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 981868290710913048) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 963864884700430380) (lf 129204361715875) (lf 129204361715875)) (node (lf 15906513093) (lf 134704670769240) (lf 15906513093) (lf 15906513093)) (node (lf 9372026984762366017710) (lf 8191327234213792120864) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84022336846697872777953286) (lf 1080973869248479239) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 128655075131446) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 7453250292487068925960) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372063017957162926262) (lf 118759604682840) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15944730714125) (lf 7379562404179991855128) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499311) (lf 9371927884122838220872) (lf 1499311) (lf 1499311)) (node (lf 140202699579599) (lf 7674737324360576057356) (lf 140202699579599) (lf 140202699579599)) (lf 3195157))) (node (node (node (lf 9740205138888510980100) (lf 3457383) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 131951865233436) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 9372063002007264231514) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 972859989864153110) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 85770967449628) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 8043681235024925491252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 828743704423596040) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 999900283486847014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 15704612970) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 8855464076158700388406) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563640414) (lf 7969903275824812474438) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (node (lf 12953460897) (lf 9371999941716876279880) (lf 12953460897) (lf 12953460897)) (node (lf 6913040483) (lf 6125039689778361270292) (lf 6913040483) (lf 6913040483)) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 9372062965723380514840) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 15435874400) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 7969885233938512265236) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503581351) (lf 7379508371979579588652) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125705) (lf 9372063008604333998182) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941677) (lf 7674593220167616217120) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 12214255623) (lf 12013756563) (lf 12013756563)) (node (lf 1958063) (lf 981883681256456244) (lf 1958063) (lf 1958063)) (node (lf 16174948559) (lf 7305604282303086018568) (lf 16174948559) (lf 16174948559)) (node (lf 1859795) (lf 7453376411968333201450) (lf 1859795) (lf 1859795))) (node (node (lf 119307817394325) (lf 139647037456480) (lf 119307817394325) (lf 119307817394325)) (node (lf 101717107974297) (lf 139650862661696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1071975465952804952) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 8855247889082935050268) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 139653681234026) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 720658410730946582) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 9060483083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 900814489917128748) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772246211) (lf 1103489670912180246) (lf 15772246211) (lf 15772246211)) (node (lf 132507192058063) (lf 1071957877122252832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626117) (lf 1080969472745799744) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 8043645207327418089526) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 7969732104954111623176) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 891820490707484740) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671595675) (lf 8043483061248158040088) (lf 10671595675) (lf 10671595675)) (node (lf 16711622809) (lf 126457259802696) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 7305658327697637818380) (lf 1826911) (lf 1826911)) (lf 3227913))) (node (node (node (lf 1105927) (lf 3277139) (lf 1105927) (lf 1105927)) (node (lf 55528894275589) (lf 8043681221830785957916) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486173379) (lf 9371981935014948159574) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 1071957876451164182) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 1053925884748972056) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 114362766885004) (lf 6124949611188743929864) (lf 114362766885004) (lf 114362766885004)) (node (lf 9372022478413690945710) (lf 792723701350400036) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 100615582834835) (lf 1144024265575612488) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 963870382258569270) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 7969786148149640167432) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716307161176) (lf 130854232637544) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223397517) (lf 8633941001194523066392) (lf 88521223397517) (lf 88521223397517)) (node (lf 2089119) (lf 1144024264971386952) (lf 2089119) (lf 2089119)) (node (lf 1144036915530088606) (lf 8191291194421656813580) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3211543))) (node (node (node (lf 10268844169) (lf 3457387) (lf 10268844169) (lf 10268844169)) (node (lf 125906229502117) (lf 8855401011470265925660) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 1144040757645852768) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411765419) (lf 7969714100451206758426) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 11543830572) (lf 14026940553) (lf 14026940553)) (node (lf 1062946280693858444) (lf 8855337974269622157364) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 7674512142180183867400) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011731837104) (lf 882796793409601574) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143619768329) (lf 17046757502) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 9372026953419035902006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 7674737322161552801800) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304358953199) (lf 8191291226307494019142) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 119861129461846) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 8191075026037589147668) (lf 7181492323) (lf 7181492323)) (lf 3211559))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 8855401009271242670104) (lf 14966579351) (lf 14966579351)) (node (lf 5570601027) (lf 131955757547606) (lf 5570601027) (lf 5570601027)) (node (lf 15772475619) (lf 747678908983590932) (lf 15772475619) (lf 15772475619))) (node (node (lf 221195) (lf 3408241) (lf 221195) (lf 221195)) (node (lf 30239724199971) (lf 1053928081825988636) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120437257) (lf 8855473108646722584676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062978719843958954) (lf 8191327230915257237530) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 12080734260) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 12080382004) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 6124994647185017716744) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 7674755353052736733222) (lf 974947) (lf 974947))) (node (node (lf 10330573015638421454868) (lf 1053959969609433174) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1396180759362289702) (lf 8486403099391829803072) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526426767385) (lf 7674755336560062316552) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204310388959) (lf 8781623065464292442182) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 88521223381137) (lf 774704904257503260) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940559313576148996) (lf 126459138850916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 936830093333495828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508069) (lf 9371756731943835041836) (lf 12416508069) (lf 12416508069)) (node (lf 972891882211819716) (lf 1103464381204840456) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826572574799) (lf 7305676353091263610912) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004465171) (lf 1026920779659116598) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446929) (lf 8486529193584326639668) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 6493974564656153624584) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007269) (lf 999900284157935664) (lf 2007269) (lf 2007269))) (node (node (lf 119309428072601) (lf 1080989262411497483) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639129) (lf 1026926274868412480) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 675616916899020812) (lf 122610245066907) (lf 122610245066907)) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 12013838499) (lf 819740900531290140) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8412697199984778100822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 7969741119849947774998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 702645113813434392) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 11543511084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478159274122) (lf 134705074077790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 7674737335355692335136) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 810733704834072708) (lf 981894678989979720) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460881) (lf 8486403093894271664182) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 7453232278088559411208) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 999907981276201030) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820755) (lf 9371648634557661675544) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581239) (lf 8043744296414825070664) (lf 1581239) (lf 1581239)) (node (lf 53332690001951) (lf 891813890684928012) (lf 53332690001951) (lf 53332690001951)) (lf 3195149))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 8855337961075482624028) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 1080983764853325914) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 7969885235038023893014) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 810733704162213916) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 1144008871808598060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 7674476113383164837896) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 7969885242734605287460) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 1106016) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466515) (lf 8412697182392592056374) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571270) (lf 972878683709308936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 891820485338775620) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87971467575436) (lf 7896107267041817853976) (lf 87971467575436) (lf 87971467575436)) (node (lf 21475369008) (lf 9371972920119112007752) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018337) (lf 6124994653782087483412) (lf 53332690018337) (lf 53332690018337)) (lf 3408153)))) (node (node (node (node (lf 548883) (lf 3375405) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 1053925882802733080) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 891813891221798932) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 3539313) (lf 1269899) (lf 1269899)) (node (lf 10847144907794593103878) (lf 8486529180390187106332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 9150639028225121796196) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941739) (lf 7305649331493499338784) (lf 1941739) (lf 1941739))) (node (node (lf 10134659219) (lf 1026919677798285323) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 131953475846196) (lf 1450159) (lf 1450159)) (node (lf 53331750412361) (lf 7305586267904576503816) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 972868785957175334) (lf 2023669) (lf 2023669))) (node (node (lf 101715094462613) (lf 1035947770123173978) (lf 101715094462613) (lf 101715094462613)) (node (lf 16577405111) (lf 119859653066816) (lf 16577405111) (lf 16577405111)) (node (lf 136903761928345) (lf 8191291192222633558024) (lf 136903761928345) (lf 136903761928345)) (node (lf 17249067257) (lf 8191291228506517274698) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 725166411895472272) (lf 9371720694350722990108) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15369576645) (lf 139653278580836) (lf 15369576645) (lf 15369576645)) (node (lf 61029942616103) (lf 6051252714582900473878) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416508041) (lf 819749696624312364) (lf 12416508041) (lf 12416508041)) (node (lf 972891882211803272) (lf 1103500665089097736) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69826438324271) (lf 792721502327144480) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182728842672787832836) (lf 1144014370239397942) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 8855473082258443518004) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 7453205256490795139080) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576596) (lf 1144040758250029158) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288703129) (lf 8855464081656258527296) (lf 106115288703129) (lf 106115288703129)) (node (lf 122060489244826) (lf 6493974566855176880140) (lf 122060489244826) (lf 122060489244826)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 105563585773596) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 9150566962934502342742) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071983720075411622) (lf 7969786155846221561878) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 131952938975276) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906463941) (lf 1103500669249847366) (lf 15906463941) (lf 15906463941)) (node (lf 140203773452495) (lf 7969903254934091546656) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47830433718291) (lf 1026930675263766600) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497320592) (lf 12214599734) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 47834326425623) (lf 747672311913824264) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 999913478834339920) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 12953510063) (lf 981894676372734024) (lf 12953510063) (lf 12953510063)) (node (lf 122610245099679) (lf 7305793435686459179020) (lf 122610245099679) (lf 122610245099679)) (lf 3244303))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 125354795368476) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 8855473103149164445786) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 8191291199919214952470) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436219409) (lf 10469212171) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 105565196386356) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 5534689829625983565832) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792259289136) (lf 882806693175001126) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7896026202252887867526) (lf 15436144742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 169328347856916) (lf 1035927976699232310) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798002144061472918) (lf 7305793433487435923464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105581) (lf 972885278631592004) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 117657945423896) (lf 2214846487) (lf 2214846487)) (node (lf 12953526449) (lf 9371981927318366765128) (lf 12953526449) (lf 12953526449)) (node (lf 6510223393) (lf 8191029990041315360788) (lf 6510223393) (lf 6510223393)) (lf 3244315)))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 1138821) (lf 1138821)) (node (lf 53330676293657) (lf 8486529178191163850776) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 136354072559706) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 882786897804951572) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282290339) (lf 9371981903129110954012) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 9150639029324633423974) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177901) (lf 828753601639006240) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 864791193073483830) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 963869282746941492) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 675614717875765256) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 792726999885283370) (lf 2023651) (lf 2023651))) (node (node (lf 119309428007063) (lf 1144034161180262490) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 128655746220096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018962432152) (lf 8781623031379431981064) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17249018049) (lf 972891875701358672) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 864779649611399312) (lf 8043591149838238384156) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1026930679425286276) (lf 139653412798566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 7305631311597431685142) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385035) (lf 3473791) (lf 385035) (lf 385035)) (node (lf 12416589961) (lf 8043645201829859950636) (lf 12416589961) (lf 12416589961)) (node (lf 14698537163) (lf 1103500665357533196) (lf 14698537163) (lf 14698537163)) (node (lf 132507192090831) (lf 972878685319921696) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 86321931657349) (lf 981890280943468608) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 9372026952319524274228) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 720650714149552136) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 936845486496284720) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404098780955983101962) (lf 6346382606463792283672) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136901614280857) (lf 119860189937736) (lf 136901614280857) (lf 136901614280857)) (node (lf 794715) (lf 7674584201973245181964) (lf 794715) (lf 794715)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 8633941003393546321948) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486189767) (lf 1117010363385905238) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 972878684648833046) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695903) (lf 83571944194072) (lf 1695903) (lf 1695903)) (node (lf 15772016811) (lf 8634040091381441675308) (lf 15772016811) (lf 15772016811)) (node (lf 14027366541) (lf 5534653800828964536328) (lf 14027366541) (lf 14027366541)) (node (lf 8855513644349823500462) (lf 972865487422292000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517438318590189256710) (lf 1080973870792310856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 7231916385199915925512) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 1071975470918910040) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 105563317338136) (lf 18143888187405) (lf 18143888187405)) (node (lf 1499295) (lf 1026930672914923592) (lf 1499295) (lf 1499295)) (node (lf 140202699579551) (lf 7969885229540465754124) (lf 140202699579551) (lf 140202699579551)) (lf 3227925))) (node (node (node (lf 9740205143287027277830) (lf 3359083) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369412773) (lf 136349911810076) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 1080989262411497568) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307900334251) (lf 999881587628425238) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 14026940557) (lf 1035913685262712860) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907620) (lf 8412616116499787612212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 7231790284410349322248) (lf 7449862223) (lf 7449862223)) (node (lf 132507057660081) (lf 101166210678822) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619768341) (lf 16107233392) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 8855473083357955145782) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 882780300735184904) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244697710) (lf 8191264204709729747014) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10805829787) (lf 126454038577176) (lf 10805829787) (lf 10805829787)) (node (lf 17248559281) (lf 9150666034429723279432) (lf 17248559281) (lf 17248559281)) (node (lf 7181475939) (lf 828750302298767380) (lf 7181475939) (lf 7181475939)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 87046201075363972919787536) (lf 6641602571436743295004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 15704342624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 8191246162823429537812) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9731940485) (lf 3424633) (lf 9731940485) (lf 9731940485)) (node (lf 15503646887) (lf 98967589650476) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013061) (lf 9150666053121420951658) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 7969741125347505913888) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8855419039062914973748) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 7453178234893030866952) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 7674737340853250474026) (lf 1859763) (lf 1859763))) (node (node (lf 101715094446217) (lf 1035953267681312868) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297269) (lf 8412679173491640680512) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376087635) (lf 7969660049559096819724) (lf 6376087635) (lf 6376087635)) (node (lf 3187075) (lf 1071978764487688286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 3422871587) (lf 9371756723147742019612) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 136355548954736) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 8781370837496880168982) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 126452897726475) (lf 1187979) (lf 1187979)) (node (lf 101166211170440) (lf 8412616112101741101100) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772377291) (lf 1103490770423824406) (lf 15772377291) (lf 15772377291)) (node (lf 132507192058031) (lf 7305793446681575456800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6641530511650192507012) (lf 1144019867529101376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 864791190456238134) (lf 16174686381) (lf 16174686381)) (node (lf 981902380672499858) (lf 738665112659066888) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 936856486981271620) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 702645111196188696) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405433594008) (lf 128656283091016) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690034775) (lf 7674593209172499939340) (lf 53332690034775) (lf 53332690034775)) (lf 3260681))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 900805693824106524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044291) (lf 9372026971011221946454) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 7305793441184017317910) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 1080947482513244184) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 9371927868729675431980) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756332376204) (lf 6493884492663606050824) (lf 129756332376204) (lf 129756332376204)) (node (lf 1974385) (lf 999900283352629284) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499315) (lf 8412679167994082541622) (lf 1499315) (lf 1499315)) (node (lf 135804250415303) (lf 792708308187611144) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307046488) (lf 7453376426261984362564) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 86322065875085) (lf 8855301930079440338968) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114259631) (lf 8486529204579442917448) (lf 17114259631) (lf 17114259631)) (node (lf 1144036915530023070) (lf 936825695286984716) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227927))) (node (node (node (lf 13490069641) (lf 3539307) (lf 13490069641) (lf 13490069641)) (node (lf 125905692565637) (lf 981870487116922908) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 1080992560946430048) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207851638955) (lf 720660609754202138) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 1116987274648551468) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 9150485879449511854132) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 7969660047360073564168) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919390896) (lf 7674737338654227218470) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48930482233367) (lf 981902375571374166) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098977826827436180) (lf 109964048269376) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 7969885227341442498568) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249067255) (lf 936857581124190278) (lf 17249067255) (lf 17249067255))) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 14362083414) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 720657311219318804) (lf 15504023779) (lf 15504023779)) (lf 3227943))))) (node (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 1826975) (lf 981868288093667352) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 136353804124246) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 765693307493105684) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3441009) (lf 352267) (lf 352267)) (node (lf 56628540137507) (lf 1080949679992864796) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745221) (lf 9150621013826612281444) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071985919098699946) (lf 972862188887408666) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5570207763) (lf 98965106982964) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 125356405981236) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 6493929528659879837704) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 8191291208715307974694) (lf 974899) (lf 974899))) (node (node (lf 10330573015638421454856) (lf 1080981567373705302) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1396180759362289686) (lf 8855337980866691924032) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136903762043081) (lf 7969903241739952013320) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783967) (lf 999907975907491910) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 106113677893785) (lf 8486276978811053899804) (lf 106113677893785) (lf 106113677893785)) (node (lf 13490495683) (lf 128658162139236) (lf 13490495683) (lf 13490495683)) (node (lf 1099008066820014244) (lf 972858890352525332) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10537246853) (lf 3187075) (lf 10537246853) (lf 10537246853)) (node (lf 11208532105) (lf 7084369473998944649260) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 134702523547656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324327) (lf 765699904562872352) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 29139004497941) (lf 1035927978913873974) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 8855464075059188760628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360086160) (lf 828750301493461000) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007221) (lf 101166881767472) (lf 2007221) (lf 2007221))) (node (node (lf 119309428007049) (lf 1117018060974129252) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622839) (lf 1053947873035288640) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 8486322014807327686684) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 8486484176279750525014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 8191102048734865047574) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 810731504870522904) (lf 1302667) (lf 1302667)) (node (lf 11745468587) (lf 125355869110316) (lf 11745468587) (lf 11745468587)) (node (lf 14027415749) (lf 16443179112) (lf 14027415749) (lf 14027415749)) (node (lf 131407411994799) (lf 7969885240535582031904) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 810733705035423876) (lf 981894675969933323) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16174817457) (lf 9371846809433940754486) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 7674593206973476683784) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 108864000032838) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698143899) (lf 94568200896536) (lf 14698143899) (lf 14698143899)) (node (lf 1581231) (lf 963880277863219272) (lf 1581231) (lf 1581231)) (node (lf 69825364451415) (lf 972878683977744396) (lf 69825364451415) (lf 69825364451415)) (lf 3244301))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 117658213859356) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 1117012562409160794) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642313) (lf 8191246163922941165590) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957257) (lf 819740903148535836) (lf 5435957257) (lf 5435957257)) (node (lf 1351104630041640972) (lf 8855473077860397006892) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 7969624018563054534664) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662138960) (lf 891802893152731172) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782210711) (lf 1138784) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 8634058111277509328950) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 999900281473581064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 8781541999571487998020) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86321998758028) (lf 8043681219631762702360) (lf 86321998758028) (lf 86321998758028)) (node (lf 21475368992) (lf 8634112164368642523208) (lf 21475368992) (lf 21475368992)) (node (lf 53332689952801) (lf 828744804740546580) (lf 53332689952801) (lf 53332689952801)) (lf 3424537)))) (node (node (node (node (lf 548899) (lf 3391789) (lf 548899) (lf 548899)) (node (lf 35736342732817) (lf 1080947480969609240) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 972878684514615316) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 10847144912192639614982) (lf 8855464061865049227292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 9150666049822886068324) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 7969732118148251156512) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 7674521149379438624776) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 999890383721447462) (lf 2007267) (lf 2007267))) (node (node (lf 119307280507029) (lf 1053962168632688730) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282388631) (lf 12885688384) (lf 12282388631) (lf 12282388631)) (node (lf 136354006221000) (lf 936823496263729160) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249067249) (lf 936859780147445834) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 864779649745649816) (lf 7084360458003596869660) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 13490495621) (lf 128658296356966) (lf 13490495621) (lf 13490495621)) (node (lf 57731273252903) (lf 6125039690877872898070) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139275) (lf 3383707) (lf 139275) (lf 139275)) (node (lf 12416589989) (lf 8855256905078282829868) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 134699302060040) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 882806692772347936) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 900825487650652224) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 9371981916323250487348) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 7674566185375712411656) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 7969885249331675054128) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822186296669536392) (lf 1080992562489983082) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184565) (lf 9371972915721065496640) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060489179290) (lf 7305631306099873546252) (lf 122060489179290) (lf 122060489179290)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7896071240443822080028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 1026938369496318038) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 882806692101259286) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 10201686040) (lf 1433735) (lf 1433735)) (node (lf 15772000427) (lf 136350985551916) (lf 15772000427) (lf 15772000427)) (node (lf 13624713357) (lf 134703462809670) (lf 13624713357) (lf 13624713357)) (node (lf 140203773452463) (lf 7969930276531855818784) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650343447) (lf 1035937874518523976) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 828755799051681800) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781943) (lf 114361558171728) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236565) (lf 819738701508034584) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953510047) (lf 8412697192288196706376) (lf 12953510047) (lf 12953510047)) (node (lf 140202699612367) (lf 7674728317161321299980) (lf 140202699612367) (lf 140202699612367)) (lf 3260687))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 126454307012636) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 9371981937213971415130) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 936831192845123606) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 10470121500) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 9371810779537410097204) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 5682263782215928414216) (lf 7449731147) (lf 7449731147)) (node (lf 141303419363537) (lf 891813892429758502) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7896026205551489900678) (lf 15435874315) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1387137825643986964) (lf 1080963973644025910) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 7453367386077380771848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181868268) (lf 1071964470836527172) (lf 17181868268) (lf 17181868268))) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (node (lf 12953526433) (lf 8855491107652069310536) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738332016672) (lf 675621314945531924) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211553)))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 9371972893730832941080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 139652607492186) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 7453376399873705295892) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15503515811) (lf 8855491083462813499420) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125765) (lf 9150666050922397696102) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941733) (lf 7231871362397781671968) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 864791193341919286) (lf 12013723795) (lf 12013723795)) (node (lf 1433767) (lf 8634040095779488186420) (lf 1433767) (lf 1433767)) (node (lf 12396716473473078722576) (lf 5903651732698609958920) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023635) (lf 972878685991010346) (lf 2023635) (lf 2023635))) (node (node (lf 88520954912905) (lf 126452897726560) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117012018962432152) (lf 999873891047030792) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17248952513) (lf 999913473465630800) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 810733701276532764) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 131957099724906) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 7969714098252183502870) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (node (lf 828759099600830600) (lf 109962706092076) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772278987) (lf 1103489670777962516) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090799) (lf 999900283084193824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 1035933476472012864) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 7231862342004387381256) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 972874283515314224) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 85772107743256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 13422559304) (lf 12953526425) (lf 12953526425)) (node (lf 745501) (lf 738667311682322444) (lf 745501) (lf 745501)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3260753) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 9371810766343270563868) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1144031961552781398) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 999900282413105174) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 1026904286984699928) (lf 1695919) (lf 1695919)) (node (lf 15771984035) (lf 981879283209945132) (lf 15771984035) (lf 15771984035)) (node (lf 15906414733) (lf 5682227753418909384712) (lf 15906414733) (lf 15906414733)) (node (lf 9372026984762365821102) (lf 8781623044573571514400) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84023517546404981246148614) (lf 1080973869248479243) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482931) (lf 136351656640566) (lf 1482931) (lf 1482931)) (node (lf 119311441748167) (lf 7305703361494888349704) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693419988264484952) (lf 122058139566174) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214830101) (lf 7896071238244798824472) (lf 2214830101) (lf 2214830101)) (node (lf 2089143) (lf 1035937872303882312) (lf 2089143) (lf 2089143)) (node (lf 1144036915530088654) (lf 891789699013197836) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277077))) (node (node (node (lf 10268778629) (lf 3391851) (lf 10268778629) (lf 10268778629)) (node (lf 15369281669) (lf 139648446742556) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 1144039658134208608) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900137643) (lf 1071939182069088278) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715081) (lf 1080949679992307723) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907596) (lf 8486403092794760036404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 7305577260705321746440) (lf 14027448523) (lf 14027448523)) (node (lf 141303419117745) (lf 7305793449980110340134) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13745439023113) (lf 16644104312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 9371981917422762115126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348761) (lf 8781532959386884407304) (lf 53332287348761) (lf 53332287348761)) (node (lf 210015244697694) (lf 909835983359918150) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10805829783) (lf 128653061865496) (lf 10805829783) (lf 10805829783)) (node (lf 17248559265) (lf 9372026963314640552008) (lf 17248559265) (lf 17248559265)) (node (lf 6778806339) (lf 7305631310497920057364) (lf 6778806339) (lf 6778806339)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 6715389547731715719196) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 16107044960) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 891794097059708948) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 8043591158634331406380) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 9372063010803357253738) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 8191102054232423186464) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 9371927873127721943092) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948553) (lf 693629116385280008) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 891806191687614506) (lf 1728691) (lf 1728691))) (node (node (lf 119307280490633) (lf 1053967666190827620) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 981890278326222912) (lf 12953526455) (lf 12953526455)) (node (lf 6376087627) (lf 666609717644263436) (lf 6376087627) (lf 6376087627)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 6644097059) (lf 7084369465202851627036) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 139654083887216) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 7969732112650693017622) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 131950455947275) (lf 1187975) (lf 1187975)) (node (lf 101166882275464) (lf 8486403088396713525292) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416439491) (lf 1103473178908606496) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735759) (lf 7674728328156437577760) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 702645114753925252) (lf 13422878792) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751766673) (lf 109963377180726) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 828753600028393480) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 107764488405060) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537361555) (lf 8633778871607937433624) (lf 10537361555) (lf 10537361555)) (node (lf 1466539) (lf 131954818023496) (lf 1466539) (lf 1466539)) (node (lf 69825498701915) (lf 765688909446594572) (lf 69825498701915) (lf 69825498701915)) (lf 3293449))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 10773348927598900822020) (lf 8412616103305648078876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023109831) (lf 9372062999808240975958) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 8191237156723686408214) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 1035922479141093420) (lf 26941055131661) (lf 26941055131661)) (node (lf 129755929673868) (lf 7231754255613330292744) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856913489) (lf 101166076461092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171548823) (lf 14362435670) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 8486466144289054965814) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 882806691161735176) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 7674737355146901635140) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223348365) (lf 9150449835259330035736) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114259615) (lf 8634103157169387765832) (lf 17114259615) (lf 17114259615)) (node (lf 1144036915261587614) (lf 8781587004781436207116) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3277079))) (node (node (node (lf 13490135177) (lf 3162479) (lf 13490135177) (lf 13490135177)) (node (lf 125906229436549) (lf 8855419025868775440412) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 1117021358502264928) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071986469458690250) (lf 972878684917268506) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 819754097288069172) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 9371846808334429126708) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8191020976244990836744) (lf 13893198023) (lf 13893198023)) (node (lf 9445818464107209818288) (lf 7969885243834116915238) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48929945346057) (lf 117656804655190) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296204436) (lf 8043681241621995257920) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769417) (lf 8191246156226359771144) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358887647) (lf 8781587036667273412678) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302683) (lf 8043744270026546003992) (lf 1302683) (lf 1302683)) (node (lf 1153027619828400288) (lf 125358687682646) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772459235) (lf 828753600833699860) (lf 15772459235) (lf 15772459235)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p34262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac00847a78f4e00423d2c7a500211e863d080108f3f1e7c008479b8f36004284bc0e300ba425a825c06120954036047900ca00f023c80350038e46400a7edc7231fb51da639187688c431c94310437b8e4e0dea1bec72706f90a8603482a085b3023c16c446380d6118a0b4c06702d105be033816e82e3019c0b8408180ca0202056c08b015905b6033816c82d7019c0b5461f8e4a187a313c7250c4d188e39286228c4b1c9431243798e4e0de21bfc72706fd0dde39383768ec71c8c3b147678e461d9a3b2c7230ec90476046811c839702340e5446580d61192233c06b08cd11860358460a1971d048164fe98e4e3fa27f1c4131fc53e7e0348f9ea1931a5c3b75097a12e01ba3ffc1f700ce06243ff50c78c1600c2862c7990edd41de0729076902b1a6c17a47618b0e1d0c3b04807902a201a234c06b08d1430e2ee85df218314cc2d850bf884e423628f84d8900300448468800a17b04140ba8152a177115c2b54fc5809a3f1285cc3150db51f3e2828652851b018414640bb8f9e02ea85bc101216b13ec06c50b3866a03623ebc8810fad42c642187b6a15f223441d883907d51ff63fe80baa0970c0c82550ad908a21464548850a157023c18480d8a1530d0c06c50638176418c0aa44c581221312853c06906160362852c0f309c1428e019809890131eec404506b87220afa3d1c0e509e218bc3d1505780ba05ec0aa47a388fe01743d147c98f9202ea3e8c7d10519224645588910e15217e02e885e80eb017403a485f806e01ba005c17b01c60bfc02e906b10be2004145800b0006415a835c05d0f7e1f8483547fd8ffa0a42850c7dd0fd9202e42f880aa13f0c3c36d483f912e20fa426c82d10991f2e3e580baa13b0c3c37c509ba1220faa84cc4291f81425e83d8216a12b017406d809500e2424e3dd87c6858b021c1625061811603cc1789060a1232274419508f93ee049c538508d90be1e9a845c72b0eb1422634e864a913b227c44e5087a06a0daa842c7350b861dda841c6571f7142061ff888981e22222456c8af115a40ea83fc4fd01b141f628485dc8ff303bc3fc4805914e201283dc7f10f77225c3dd507780c241da83cd0350eb13fb60248feca0ef00d40375075a06e1d623e2c8a90f894126824832aa0df3eb4434506180a202b282fc8a9100d1ff683087fc952b018483748478176025c3e488a70f851fe6045804701591ea63508a948f3b1fe4400879d0f521edc425905e8f9b1f3405d47a381761f243e6879d0f461edc423905fa0be01ca839c897108d41c6400885f109541be11d828ca0db101c2a8844aa0d701bc0008152a0d3025419387c5102b22a440a50678122419627b80d88fbb225c3ee50638fba418644b87cc90331ea440c505f800a1112444c08b03be22223ecc8a70fb1417602f803701c605ec823c06f0176411c3db5053a0a61fe282dc3170729416645387f88fd722a43f54843914e210a3ffc10d02d11f7e3ef88810ffd415e0a9806f20ab1f64829c8a70f6d41463f787d391521f4a827c7a9100141364588877915621da3e8c80101761ea43e8504b84760a2a824c0bb1026411e45387c89113013c05647af8f5e2222822c72b0eea410e7d787569f6709d47fc482b8e563eca3d9c7b310551ed63da88aca08301ec0d8503f82c20e5281ec0a109c140ee3958776a0731d6c81bc36d206b226c40ec8ab103940c639390308f5b22743d6883307c91ed63da88990eb540ce18e83e4a0630d541bc502f8e461e4c3b1502d8e461e4c3b0502b8e561d6a814c72307521d9a813c2470061409639b8776a04704dc80d5021842a0f9a80fc387203b20bc412c8af1049406e3918357076a0de240fc81f07ce1eb44195019915a22bc40d501786a20db280ac07f09553dfe351843f1efd3e162b9843f1f09404e0a8838695b316d456c489391261c2a3f4c15103091ec63d887e8a0231c8c3b0485d915e21721a5c89f103d0cde1a5833701b1403e015802d0c1d4036126831505b1402e11480a103c94026387876ea00f0c4416c50058d1a12f426c50038f1a1d8a800c73707093ffe122824307853ff61e1808f04860c4c16c4ffb812213fc20984c49ff31c9c1d583769fef3fdc6c584771af93fde7f88d8f08f635ea7fac7910edd3fce06280d504593fc624684751b013fbe03584630e9a11827f6c06501ee065c0404feb91021f7a7f4c35706ed3f9e04783c29fcb032c0688030848f091412387208acf1d342b3806b09fe118a7f1c06b09fe11827f0c37502793f7e28480d89fbb1c5438d856890ab215428a47698f2a1da27edc7410ecd3f66016840f082205141b987209faf066c2cc4fd5821a04fa11ac0bf019a08c2117c235018208ba7e9c7230ed13f46391873f0ec93f3e27d85269f9b034c1184fcb81fa0d3242ac843114e21522b6c56d0e2e159a7e4c72704ea189a2edc5690ace1d3424ac4f900d6125420584628baf176c06a85d69f8f07ec27d85dc9f8b019407d849f01013f0e29a85370e3e1c441bb8fc184fe09ac0184fbf8e62160c3ad4fbd8d363eee388876e9f731d6430b8fb7913621ae455886a9f6b0a741ca4fb38eb23ec63ba8faf91323eb645788ac9f571cbc2be875a823b04740e54fa9983e15d46024fa78e621d6a7d2c75b1f471c1c1b54fa186461bb27cfc24906220a82172c32305c9) (ReplayFast.packedGroup 6 0x2292912c2b107fd488e29384dca443024404690c0a43f089c0f2521d8e4e1dba90dc08b011a079290cc7430ec9485e43688b2a42b1acc37f521383a636c2125c24b049a1c82908c721049a0f0a3cdc061046e1e6a907c4ef080e18cc225520d811213b43e4520b81be03a466c5209846e0972903c13906fd48163998774a40703f4900c1f901b147fe0fd80d8a3fb141c23351fb87ce3e964188833103a22747d251f9809602025f4c6650cc22fa28fbc65b0cbe195c5f048ad915a22628fac65f1f363c343198f82a3e7198430d91f19f6e1d6220bc5350ac2105c39051e180ce47828f7c53322b147b62fa8618a3d7474c06c808d078547a68a4866ea3cf1ba48f2c7af1141478e8aa8fa6a26744cc22151e180d615b28efc4e508f242c422451dd81fa08ca8edc0c30465442e0f8910a812b424c04a51d98d2e187a8ebc0db006644f40e68096a3ab010c09651d3811e0c4c06c51d18d1a1a028e7c1f9046147361b28030a3971e7c3dc506380be418a404c8090589472616f91c784760b128e2c0590061068e07b81a30101470e303874f0e41201e19f869b064f028c17b42fd85fa0c9c40382c4a38307f408a8170a37f15642828466a34313fc8d051bd869620ca8ddc0ab03d146e61da8378a36f17cc30b51b587660de28d9c3b90ed146c609b8378a35f09b41bb51ad8f2a1dba8d5c745205d051e29985ac8283051c00b8140a3531a843ba51a786260f828d2c7230f26440a8d1c6890edd46862098462a33f18548cec86510f1466e3c9876ea3331a44381519790460daa8cac71d0c49464e1ab83c2a32309ec1be518f875a0dfa8c6c0ab0386079a8bfc72b0bfe12f42d5917f0cfd462e2bf875aa31305848c3c7510add46163cb83470df5460e13a837ea30301fc0d9517f8d3a16ec3b9517d86a20e1a8bdc35506f545e642c880ca2ef070c8bac4bd0b6145ce2dd903aa2e30b3c1e146718d4219c28b7c5ff0cfd45b625e85aaa2d7180c018516980fe12b28b3c797068e0ffa8b2c89b0eb5458e39290c8a2c31e5c3b7515ba2b60db28afc41f0c29457630186010061456e383875aa1530cc48545159838616b28abc6c101b1455684883e6a2a709d41bb5151859e1a028a7c1a103c5453612182d8a29702240439144a293227443c5147913a1d6a8a2c5f50ce5450e030884b20e6413c003c7cd000e0a328a0c08909de1f2289fd00b01b2022c0f244978816125c230513d81fe08c289dc40708fe44e622290b1a162017285ac1fb01fe42d289bc03901ca122c02e51358c0a19fa899d0b100e144c62e4912f8a6616aa2d2c69b09bd04762d2811ca25b181436b512b8ed208c2894c1fd031a05a2893c721048e00c43008280a1e71a2c87950f18f6e0172863c0ab03c93e3636c90f10dad3dd630690c69ee33dd427384f11ee13dd67c684e51ee918ee31d86410e410bc61fc888903be013c1789100a24b105c20a8720a247115c4fa512189f2118a88fc6bf0f1544761aa8376a237019c10180d8a23308140b451178d1a1a1288ac5ff0c3d444e34491118d661a0a453c033114d443e37b86f50edd443606d803300dd442e08481b4a2130f841ae83c2a20f0f2406c5105861a081c85b51038d261dba7efc2071fbd440609f814702220dda87fc6d90dae43f63028684a1f7100422150f98d6a036287bc10d02e11fbe10c80970f8a1fba87acff1086943b628490ec9fbf0c6c7ef50f38bfe1a123eac7d50f8d43c6302864ea1df1a24342507ba0f60862876c78921c9229e453806ea1d70dac40e90e990620f92873c7b720ed439618d86d8a14304cc1318030836f055485081b6a1c704b43ebc7d70f49438634285ff0c1a0a0286fc40b08d143761238280a1b7141c2058462a1b31eac40d50d789f211a286ac7490f15434e101810d02d143462f98fb8a19f147c38150cd8d1a1dba85ec78906360f82851c02b022e0de41405095885a1a5c804861ea0db1eec0375069901201ba82ec68f05ed415682a806ea0af20e41f34ff18822103c3904fe786361e041f04fd18f1a3f427ecc825103522be3c98fd2912b0bfc06f803d05c62252455c375115301540a148a78f721f1404b489f8f8e025a148c291112f41c42224895810641a23e8c0610fa11ff603087fc8f47015c7ec479d85fe1e8a031c0630f39224e0f6905c8acf159c2b4488f89da41b2445c083212922060468fe690ff07b485e487b83da415a005c1ed001521d604190a280e7123c7f8405d80ba01ca037c05d00dd01c602e8070836b02140da428b80c20a2a04cc0830131026e041809a836f02140db444780c6111a222c06308890256041809489670224259444380c6110a225c063089511260318448851f0184147429180c20a420acc05f02b1055602f815482af017c0ab415380be054a258c0890961025e04180968ec31c8c3b0486d913e224a414c89f10511f9e44f87e690cb227c436480f9156203a3d0c8970f411fde44b87f68fab225c3ea47c9914e1f223cdc8a70f35213e453887e9077229c4274839907620e2411c83b1045204641d881090c721944314873911621ea437c88b10e5216e445886e8f5722bc3d54859915e21d2416c82d10b1210641688408a63220429847f391021fca3cfc8a90f3d20f6454883c8feb22a43fa470b912a1c2a3d5c88f0e1514c642d85308023)) (q (ReplayFast.packedGroup 6 0x123c49f52c5928611d495b4f7b9ef64b0e035806509554b063a2839d252d4afe1a890eaa57b43641b552bba32e46da95cc06b00ca36543198d7c9f133e247874f7b9ef62332787c0d1019a01ac03385df1e1e1772747d0bd0ca138fe71f8d3b02f63a3a90cc06900ce01946a48e4502f63a724a5d219129625fc2c08942929715dc2bd894aa4332354465857311a13dee4b28581127d37b606880cd0e8637b2430cf7b077221847bd80cf019a0e9c1f0913b8e7e3e22896c06b00ce01946c88d130a8e35fa7cec0cd017e01940b98215046634ca7c4c78d20213dee4308e6700ce01ac2b680691ea23d1472b8ef30a8e1d9c3a089831e2318bc7ab4e6781a2033403580671cce1e342ef85dd0e863c3e299856a9ccf03440668e669b1b034406680bf00ce05cc6c68f1102fe060c72b8f0f1c653c466c6817301a2033405f80671ea239540bd8eb51e1f08cc3ca8e678eca48646f6c73f0bbd36360b980d1019a02fc0328d8d04661e543b292190e7e177c6b34d8d9cce019c03289279aca05f4684486190c24ae44938ded1b193ace6f38eb319e6019c0328f0182ea3422759c0671bce399e0328d269bcf399c0bd81811bcd399e6fa81771c6537b606880cd0bbe156c3918ded0ebe0ee43b780cf0d2602fc34d834d00d201941d992950575394e0bb8e529cbf37ec3b74e4782f63ada6fdc0d1017e1a4c2934d8d924e4ae40b985910e8636346f6c17301a2033405f8763247e1e4c11985271d65363649392b900ca1c8c06880bf0ebe37b46fd8d8d2206149a6fdc3b902e6007c0098e5f1c8e37ea72fc06b00ce39d47338e3908fe24ba6fdc17702f637ea6f6c173019a02fc7804927a57205cc43080d1019a02fc2c385df124e37b472f8f01877208ca6f6c0cd01a2177c0b9801f002637b40a183af073a39b26f6c06700ca37b4689817519fd37b60338f0f030237b2736c0cd1cd7033c1f04e5f80ce01946998f0f1c71249e72f92b9019a218406885870bbe380c035806900ca4ad489689271ef63e2437982be924f033406885df00ce249a72fd2b9019a218406885870bbe019c7808e5f256a44b4493c9272482260a72fc861019a03442c385df25723c0403281730e4602fc03580670ebe3c446898e751cce39b424e8e5f00720ee41198e3901c644ec73584c90edd3c4643080cd01a2161c2ef92b91e1e3c441d1891d02a22572788c0cd01a2177c0b980bf00ca007c00982331a6605d47238cfe9e1f05cc06680bf003e004c0bb817b077208cc6fd8e478766050a701c173019a02fc034806700ca007c0098d4b1c8e05dc0bd8ef31c063a7c0a183af04653c0606880cf00d601a431486d91f123c3c780862b1e213e267ce8f870c5a3e227cec62f0c663e727bdc06b00d23e5c7bd862f1e0d4ae646683bb10c24ad406680cf25720f82896c0d1019e01ac03487410ec6193c328879322594ae6066886101a2162c2ef92b7247e1d044ae92b9087e25b295cc58d127d4ade0358f44a56b01a4033874506ba0e52959d2950edd4ac69568776a55f4094956c3e5255720e445b52958026008434b869b0501248e0e181e2922b248c10a891490cf1e24328896c90c315c403883b30e7e49741d3929500d201944818965123a24c42f7835110c2219c40e883906d60fac954c251254f0c7415d5295a52a1cfc92e929c9bcb01ac034806702f606046f28de90c5e37ba497c94b1196085449752a592fe085449952a380d601a435c8650a54349d4466529f90c617ba94ec8cd2537259410a8930a53301ac03380651ca235840bd8eb0a32b46541bb529780d2019c1aa83949d67019c0328e531ac605ec75952958e7e0eec801529380d601a4424c5fd0c9d01c639f9002800b1ef4424847908860014038529185fe450a3e8c2ff0fa14a3e031828ca51b1c6c38f824e90a708dc077c3070519011e02380ef010120fe27184b1084620fc429528b9fca118a944c50708c54a1e3028686a23f1e3c88f419181aa03140c8823282b31b143028648821307c40848158a50b14d4941c41b0e411c0605f80bd081a015c0184189831205aa37ec6fd0eda1c02940c4b5226106de0f88109039e05d40db527f842a49f68aa875ca4f7028426e527990b2206a93bcb0714da049c4f9527591d6049c4815273913621ac30a52718d7249be3a3878aa4db1cb43ab526b8ea21c8286bc4a921ae12b2934c5f50c2949960b0875124624992933c39b2061499629985ab234215ba1b7c66124ca216c30b87050e121d6481a836ea4cb2084450836f0e0e1d62931c1f923a54986336904d0ee5497e3958756a4bb0ee491f525b897a137a92cc5fd0c3d495e3b684b709b9467e35085f5233e19b292ac69f0bf619b2218c69b01560bda214c429086200c287ec091011e43f2929c31d0dd149464328886a49f1d0491f524d8bea185c8cbd19710e1492e1a5836aa493022c047869904f60be2923c07f058149162c39218a487024404685aea483054472b523f8f2a1d8a888c689222148f6348876ea4771e448645239868e1c0a90fc08b011a487a91bc6850d0e1a2436c52358d3a1dd2919c2750c4148c62c48568a45f216c410522d86a2049c1b6522b811602340f352298bea185a482c8ef119e049c48250138e7a404a89dc4eb22754446048808f2221489e13682f88f671cc41c3875b0f66) (ReplayFast.packedGroup 6 0x34406680bf00d63e047bc85271d1e177c3a68f0e91a713bc48781b708d6034406680bf00d632dc46984931c5238f46668f791d8e149c6fd8e1c9c7b018c68f4e2988d6018c68f80e30916124c031806b00ce39947b08f7902f613546ea803300de1ee43e28097039a38a446f865f11b138a600f801307620512469c46b00c614340358f7d1bf6034405f8527199e019c7348f8700c63e0c0d085971c423b2c0bd88d911be49b444c8fad0b6a234c2e5903b11c138868b08e0c9c3b0664701d161046532de23e806308d6243c2778d1f08fe034405f81b71f2a37ec2938cd300d23c344b686331bca3e6a277c1b708d6034405f806909de11cc23f8cb71c4a38147148e150a4e37ec2638e230ca237947018e2a9bcb1bbc3b74d1380b637940f69046908f20741b84651880e13ac06880cd0c523a3c2ef85dd0a7e166c689844a89df243c0db846b00c6034405f806b1c32387470f85271bf6124c2458e1b1c26131c26a8e171b3600cc06d84ef1c4211ac0668599076e0e9485e44ef811201ac70f80671bd201a4700805b0d3a0c1c31684ef0c9a461470689371bee08440f688468c9b194438a864c9c1b033405f8e3c996f008c0098725086a32da487c06b121e383423f8e10921f243c964819b25994b2603592c8a5a3018c28652c9a592124c23e8f46a59b11ac0318598921f11ac0318067121e05cc2c0859925994b3e727817b1d5d4b3672a817b1d69243e031806b00ce019448781b111be15fc964cf4308fe3d4a487c90f08d64a96031858e9cf339e424584731e8d39e679d847f1e7d243e0db846b121e11fc7a7846b01a202fc293847f08e601a4032802300263cfc21a91391dea0afc3798e031eb5399e26a8dc8921f01ac7a080d1017e149c03580691982019445fd10f057d06de0358065121e06dc6b0886189223d1a289c1d510c106de0db851308d6018c487858f117d369e6d38e7903a636ba6d3c1d5039e369a45fc491091e01ac7c14513836e1214247890f08d6018c2898173254a22fc68f8e66917f018c06680bf04660fec8b188bea54b144c0b981b7091e243c235806300d6019c95281770b323992952c90f036e144c247817308d6018c03585991c354a8e03580671c6a4a760bb8df6917f01ac01180130b3210d47b04513836e243c28988bf119a14fc248848f00d6019c7348f831c3e069401a81051d96415443d51398e9a4a4a801c72b0ee535fe25e867e917f06dc248848f121e233403581a11f0506de03181b70a1b15fc4bb41b78a22243c032806b1afe22fc286851308d6018c6be913902e606840d28cf71a5606dc68dc53f0b1d06de032806b00ce34340f6810500d2350c06880cd20c60c1c1818d831aa21e242ee859b078206dc68d48bf80ca01ac65580d1019a022404288bf1af2346c34985a7200544e6035890f00ca033405f85ed1a5642b61f782329f3b1a6c05584e0921f144448789749f1308dc3e8490f88f211dc23a850d08d6018c06880cd00ca3e246b48caf1b263e7429f86930b3205cc48790038bba36363c7876e921f11dc23c806500c611ac23a8d931a3e34049658caf1f12033405f890f258e06941198d8d07f61dba68fc1a10b31243e0f6859b020a06dc0aa8d1f0fb6169c428890f1b113e76032847708f211d46c98f1188d6163a747c747254538f60d282329c0718cc4b64d13a15a12c2487c407096123f647e890f04ae269a66bc81d06d524be4978cd903a6345a497c1d5039e335a48ac0cd017e05cc1198eb290c3025c3eac7d50259018e701892f10c23c440318587127e033405f81730466007c00992c9258e4b2c0ba891502860ecc499c06b00ca358423b8d68922b01ac0328d0108ee33da433c3a72569018e0318f1112ba05440668e03017e05cc119801f00264b3c48e406390ce4b340668e03017e3c440b9823310c24a7407380d1019a01ac03480671c7238ec71a8e2f0bbe13943178063000624541464003801e000c89c4915860e1e2471e486780ce019448a8d131bda019c0328d1500d634340348d050c5e03340688d1310ce177a48ac0cd1c0602fc7888173046601ac0348065122a0e040a8893312fe4a947ce8d351a4234ac6f6862f1d1e25b248ac0cd1c0602fc78881730466034403289151a6637b42ef9003074e247248ac0cd1c0602fc78881730466007c0098915259f4b040a183a71d654b360668e03017e3c440b9823310c203447c48ded0bbe400c96492c7254a4b2c0a883a712294b2e035806700ca345423b8d0ca59301ac033849108f239a40bd8ecaa58f01ac0328d3508ee34aa95bc6930d1a26ba788ce03019e03347888071256a0f82788c3bb1199380e1dc8e030f2a24bc43087630e8237b47c492c7256e01a47888ef2a58f253c2c688d8a58b1a4430f52c386820ffa6c6c6931b193ace03380651d65210e3db88430885380e3ca83b90ec61d046f692b71c063c444b643a38e8a0e8c91f4f8980d601947c48f87092235fa7c4c47908ee365a7bdc6990edd24be7bd8861125e3e2403580651b2211e47c04f899bda3e22733c06b00ce11e4732817b1d8d363646a851111b924be430850b2586399c7bd80cd017e019c032801f0026232c6c683b9076608cc4978e371a6205dc0a18df89ccf3dec1dd8e671ea13dee430850b1ef601ac03383bb2586399c2b692c5225a))) (q (q (ReplayFast.packedGroup 6 0x68468f875f196d33e60bd907b00dd33c6447848b090a077c235806b1bf63df2447c1df0b4601ac4478cef9ebe12447b2488f80d6168c0ef8f3b027a384c0338e5d199211ac06880bf0a4e37ec447817b1c423af2447c06b1eca0684664888f11be33b63af876e911f197c333866511b2237446b88618d224962328c06b1ec91796450875c83bf17940b9847f08f211cc2d1813d08d6019c3288e1503be05ec73041dfa5c2033405f886103be3afc770823307f60dd49594861a5c2034405f85271bf64b5a328c06b1cf117962d1806b1cf204f42d1847308fe17940d08e148bcb13bc2d1847308f211fc328855103e613c44308f6b117201ac034805b1df6179479586f30c9a4bbc7b748618b4611cc23c847f01a202fc23585271ed519460338e608b47218409e84ef0b7611ac011801f00263824032865109de019c2d1855119da11fc6f745a39b0e13bc328886108d604f42d1847f0b4613c497280d1017e01a40338e251c0a37bc26984c709aa149c0f98e231b3e0224203803301b6223c225920f1c561bcc70582ff1a2638846fe488f81b602240348e05019e016c010884520e621443e287cd096621d4181866905b60b6470345a380ca13c497280d1019a02fc034806700b6007c67d8ced19e2134c26384d50a4e33e42038d010c5e223c42288510962166c2d18cef039638840f44d878ca2019423c84771a01194603580651b0e385c70c865119ed385e430813d09de16ec2358023003e004c704d2d9034210d497181430ebe0dd42ca8e018c4237a603580670e361c542b74d9b8d4648126c3c46b00d6218409e84ef00ce131c6c38de91c2e07cc276806b1b0e13546cd808309a64b943b7806b00ce37a40348e0100ca33dc06880bf0a4e016c3af86f70b32163c70481730a7e17926c3c1a11a3e1d7c971486188d64b9406880bf00d2019443088bf917e149a430c06510c2361c96d8d629b0f218423c893290c301940358d6110c23d02655c72f0eb504f609e92f68a8739942498e68847f3cbc2498f30827b13bc655823f027a150a2f2c0e505fe1f2483187b7000201ba09ec5bb23c21794034806700ca016c00f80131b0e11fc97f8e271e6e3c3473984c709aa039417f81f31f26378c906803305761f0c3db809706ea01bc0e681730279361e2dd91e10bca11ac06880bf0a4e1b74035806900ce016c00f80131c363cbc7328eff199a03940f982ff098e13547b98dd5011213b4906803320921f0c3db809705c601bc0e68ee502e63f822f2c46b00d6124c23e894b1b0e25fc2f28e1f03323b2a6c3c5730af20eec4cc4543a59208fe0358065260208fc65584ef0b7647842358d87129606642a1806b00ce01949814d8780d601a4033806500b6356c6be8d111a9213c40f98d9308e218bc6b984c709aa361c673888f01be4a42982c47b090e35b211fc06b00ca33dc11f8cfca607343469585450bca25fa2a1c0650a8611ec4bf85e51a694c066b08d6508f635a2655ccab25ed4bce035806525f64bca655ccab0ed64bf623592cd81a202fc8878526999b33347b084931ec9333624492cc995711ac03592fd25ca32ac97f8ccd0912332297fc47308fe11f47b652fd88d61dbc6fd92f6a5f711f497d52f780d6019497e807325fe4bdc6bd52ff88f611f46c752fda5fa4bec97b52fd80d601947fb8d92a5f711e423f8f9499974b946654a9586062a5297cc931064625d297bc06b19fd4bd61c083e0a5e73fdc6c9806b00ca3fdc23a8d8ea5e322b484552ef8c662362976cd8108de35d2975d2d31af932ae0358065195a32ac2378ca8a5d301a403292a6a5cf1cc483c9016a5cb008c009872508694b8e96c8cb6a5c3007c009872702854b7e00f801302854b760d08cb6a5b711fc7a752d98046004c34b8434a5af388476152d59ad211c46af52d39ae611c46c952d188fe11cc7b652cd89163e0a277c4ef12c944e644d881d202d33fe67f848f09223e0a67fcf7909263df2328c4911c3d08fe23d8d00847b08fc11e87aa89df11ac03284ef00c64b443288cfd0b1e019467e806919e233fc0358cf708d6008c009855b1a0211c43178cf5086a4a4c4b64651a5a2018c277846b00d601943288d611a3e35f2487c215126d1946031850d0ca118ae34e806b00d218ac32688d9042a461449b465189de243c328913908d6018c2cc92cc9b3311c46b84d779b3211c46bb52cd80ca007c4558d3aa273194403184ef08d601942cc8d648ca313bc0328651227235a2328c4ef036e11ac06880bf00d201940d08d8b1b223524966852708e218bc6b984c71b0e19444b652cd89de01946c9513988d601942778d6500d234fc0318023002611c43178d5f0b1e10d489c896c9e53149c6fd8e20921f13bc4874e1d8bfa1882487c46b121e37ec06880bf0a4e094403480651c3a1bdc15e846b00c6347c79450bd8cbe19944ce4f2980ca1dbc657847b195938a638d87150ad5387603482511b9f019415d4cb7803e004c90e8142921f06dc0318065121e14346c5490f80ca06dc7148d62845b17f431241df8342033405f80691d7e3be4706822d07f2077c79483e3039a22546e748d3a2821eda277c4ef121e06dc235806311a638747148e3d0a1a32da71ec46b01a202fc239847d1eda3e547cc8527098e19447c94e2988d638f270ec46b00c6124c23f8d1f196f) (ReplayFast.packedGroup 6 0x16c01087b70f7220ec3e28e791dea39647a78105098e13547a48dc909d6101c25980990f9a19a416d82d91e31077e2a888d0817707cc2a88154810f01ac05d81df1cf202ec004806700d6077c72881771982021c01a846b01a202fc7a384911e82134c29384d51b8a036c03787b90f8a025c0e69161046908ee848875c83bf021c05d806b03be18ac11d823e8a871ee4037423b8c56021c00480bb0a8601ac11d45438a8605dc066806b00d233fc328880909262014781480982ee033403580691dfe201683b83ef0f721f148eb46519bae124c6ea454380d6019c2a1462b8c56021a2e0c32307d50c0e06880bf1e51077e0ef83028a1f33bc242848b1ef90c0e035846b06064b3467f430387f2383211dccff09aa33320efc46b00d64b9446940878176002403580871d62077c754850f00d600d46d780db0476227c0358daf01b604849518ca2847701ac6d78121254600d46d3806b07823a9411d82e1055e3a3211dc06900d63a6411d830301b641a416241df801201ac04380691d32048405d92a320ee0bfc3db880503be17046d78da70782472475245c18176021c287c06b1d9612442458ec509aa3af20efc06b02424a8c0348e9920ee1ee43e280e5006a077c762850f1d7a122c765450f80d6135404b8dae83bf01ac2488eca810f077c0db80bb0922021c00480e3006a23cc03580671cd1077e28780bb001201ac7a0806700d6398c082818101c600d423592f700de1edc3ec887b0a7e077c2c844e783da04140c080e300b61edc3de87d90f921fcc43d82190a7e170495240878a1e02ec004818101c602fc0358069002607340ea81cf010e3bf46e98e81015a0b6c273906105da3b8c78e885f046e0c0c40444e780d601a477e8f2d196e41dc3db88050782471c78e4087817601ac03384911cd202ec248806b00d23c0c00481cd0176124448781d500d6375c066801f039602ec00480bf002602b4043906105da1244242806b09ce19442678cb31dce3c7c04488928ca31244242865089cf01ac27384e31966133c2d38f62996701ac7bb4087892201ac65b8cbd010e32cc2718f76997b32dc066801f0396121403584cf0b4e3d8c2f384e7117632ca043c08701120f0478d4cb780d60bfc18183c11e2532ce0f6818101c600d402d9046921f073c0358e8291270c0c44948f383da33e23f7c1b711e5144e0e7910a8a1f143c0f680bb0012019c035818101c600d4734848b1cba01bc26a87b91b421f14316450f817600240c080e3006a11ac06880bf1bf6149c3f7850f0a26243a651c03520d9243e0c080e3006a01ac02d876f221e1bbc487848b00de1edc3dc87c50c5a37046ec8dcd05fe131c8a08dd0921f060401a8dd71e6218b484990768a2701ac0338cbd19660414289450f81a202fc23585271bf601ac26a84cb0a1e234e664848b199d143e0c080e3006a01ac02d876f221e1bbc2878307121e122c7ae88d300dd243e183818101c601ac02d8f771e62450487347ef817601ac00480690fde36ec26a8ef709163c0a3f7c06700d601a47218105030200d43eac1d50faa18b2287cf6709163e2a286c0691b9d04f683687f08177019403580671a1a00246b0813d0a1a34ac0f6810502ea05543ee87f10fc220647f587db08d61fbc6bd80eb036e08640e681d5017633820dbc5e7036d02ee075806500d6019c68681ed020a05d40aa87e110323fac0348d43017e016c00980ad05b6328c6a8890f05da14442878d5711760bfc05d4ca380ca01ac0338d0d03da04140ba81550fb6417c0348d430606471a3f7c06500d634ac06880bf1bf6149c36e87ef194600ec0218ce109aa35b2651c7c500ca01ac0338d0d020a01a46a1805b0c5a338426a8d6d0996243c6bc8d5108061f32487c0bf002602b416d806900d601946a182ed1aae0bfc074832a8c5b075431647ef8fa61f14032806b00ce34346958175020a01a46a18121019e016c0098021039a46ec37b8ce109aa132c6b68d790086100c09587cd01121e941b38d51046e0b6469c911505011f36043823b0f3d1bde01d862d81ba025a286c06b00ca14346be862b87de38322d1c6930c4114362b8806b00ce2574277c56d0b76018c2868964842707543f741df8776163a09ec06500d6358409e83bb00ca01ac0338d0d03be35f429f8f1083bf15142b9857900c6266209ec46b0a7e01ac032894b0b2235f2004c46b01a202fc035806509de04f42d181df1bde149c6fd8d871946002467b806500d638846958d81034201a46a1821325ba1bbc6c1862d00d601a432686fb132e23643cb890e8427068437b8cb68013328c2358dfb01a202fc293806b00d2019c03284f1042633d46a08d0b1aea068471081f30aa218bc69480091aaa1bcc3268d770c56265a004c62f05fe03a48a1844b0012003c3e8421388d613c465180d1017e37ec293806900ce019420084711a0234540d085511c4207cc69a8d4d1bca01ac03480650c9a35dc02d83070c66265c46c88bd089641cc10987cc9b0f077c2d1806b00ca361a6f7c5a303be366603580651b3e36646b64d9f99f635d42368d8e9b3335ec2418d809b0f4b546b04d1f8eda1382689c06b00d21d343274cfb88ee3662651c065003e004c3938ca30342050a678d1e50dcd223e68584711a29077e2358cf1111e122c0ef85a3027a01ac73c806b1c3e)) (q (ReplayFast.packedGroup 6 0x20c08281ed01ba02e43164089834a05cc08280d1019a01a4032805b01c213546718cd919b60224275840703da04ac66e80e905fe0e0c0e9853f0aa2214467484b10b361762095c46b25ca4bf2070c46b034a05cc082806900ca36146a38d2f09d6101c0f6828d02aa1f8c426844b0c5e363a05bc0df0086131c01a8099034a05cc0048105010e01a4032805b099e04ac05b80e11a8e34bc0f681d501ba1bdc05cc7c70f8a1f740e98155017210e40a940e1801200ec01a80df013206940b980e1258e07b40db8212816f00d40438065016d04ae0328083016f339423b8cea808700d406f8099034a05cc0048105010e01a4032805b039e08d411f812b016e07b426580431a82355466f82ff01d2075437b87c503a5010e23584cb03da0414032805b0802010c238843b0b76018c10b80b90166074c3e2862d19d5085e26581ed00d2019421e8cdb19ba0bfc0748216887b01a4032805b02a6353221dc043080201a4032805b0876154421e8ce902a6352a21dc1ed020a01a403281550fb61f143168cdb19ba33a417f84f1070504ae04380df006a08d411f81cf013206940b98009020a01a4032805b025634b46a28d6f1ab207b4200804301d20bfc0e987eb0f9a354c1e085131a390e0e0f680e920c504ae043809901be00d411a823f039e06940b98009020a13ac23580d1017e01946fd8527025610ec0f684b3070603a46ae44b380d201946ae82ff1a9910ee0328d34870711ac2759063051b14fc142c551254904ae06780cd00d20194238812b1a8234a46aa876f0c5e07b407482ff07e21e3c97a87fc847f08fc0448065099635bc2388d88847f020c0328cdf08e233aa0e9c7db03a61f2a11ac0351b31085e0828d1b20c5074e21e8154839f00d404c80870012366403281790de635dc034806b0c9a1bd41dd8065020a01a402d833d055e0ec431381cf1a9a35d469e86330802010c11b88bd1002214a0e7c06508e242f447e8d3682f311ac06880bf0a4d04ae6578471195102ee06780bf076e0d3205bc0651a5211c469a403581be02640d2808708e611fc09580bb006a135476140358176021c23f80df013206940348ea10176021c004803501be0264082817908fe06940b9805b1b66036c05b82af1d2105e605d812b01be02640d28087001205e406d80e51b5905e623581a502e6034405f81cf02f21b7429341cf88fe3ab20bcc47f20ee0bfc3df8819065636cc83b87b90f8a11fc01a809705be074c73e83c11d4d02ee043800902e6037c071803520aa11ac08280bb10f6018c68d412b810e002401a80df013206940b9817901c604ac0e7806f08f211cc0348ef9020a034406687b70fb220ec05d887b1e0e14fc21c843d099e1764782859b0961073e0e780e308fe11e42398035020a016c7b58ee900de08dc3db87b90fb2133c43d8f8f087202243cf41cf80b6001c23c847f055e3cd2003c1ed01c6041483b82ff0f6e1eec3ec905910f610fc21e8006825711e423f81cf1bba11fc23c80691e120944071803508d604aa0e7c0e308fe11e401a810500d2016c0e78f09016e3ba20e7c0e308f2034406680691b7a36d442f87b70fb2416405d887b1bb614fc21f85df10a61e246ef412b80de075404181ed01c600d4082805b0f6e1ee43de84e70fb21f4c3f982ff10fe04ac10b838321d502de04180b682f311e423f8ed0816f08dc05b885f0872472a05bc2370106036c42f87b70fb241643cd8155087602dc146415783aa073c6d440df8012037c0bb80870132055c0bc85bb0aa2478411f88d082f3021c0ab80df25e6018c235847d08e6332c23f847901a202fc0348dfb0a4e1dbc7868e3d0dde26ac3198f9a82af021c0ab817901be11ac06880bf25ee11f4968852708fe11e403580690046004c71e899723ea10d4377916282f316ec2a891e112fd055e97b808701be11f4004817708fe4bfc26a8de301b616e445340df8012037c0bc80870a8e02640ab823512fe15fc11fc3bb131108d6035806709dd055e035806711a215b42dd88d500c615fc46f40df846a0194004812100ce037c0d58d31010e055c6c984711ae6135467381d503d223120abc0650012048403381ab1a62362c0db88d481bf021c9798065195a11ac06880bf0a4e037c3cb8e5e81bf11ac06880bf0012021c11a85271bf601a40328d49020a02640668231039a08fc673803b050a14fc0ab87db0fc21f14827809701be356c3798d9525720abc4298d3a82af019465680cf019a055c1c08d8d07c10a160328087019a02fc11a823108d6034411f8ce7039a149c6fd8cad050a36446c685de850b002401d8105010e02ec3ed87d3025908fe03284d525a508d60328cad0132021c004846b019a02fc0b981751a6208d46b9846d1b1608cc1fd8e5e846b11ac032800902e605d469892f700ca32b426980d1019a02fc11f40998012048404c8eb302e60194043846b00ce08d46848cb908f20a14729423580ca0264004817708d605cc0908eb3194e0a1411a8d62850b034406680bf1bf608fe7018526846b02640048177126502660328099046a24cc6b1423580ca02640348ca708d6034405f88be82a700ec041810503da18b406e87c70f861f743d087c9050a054a04cc08700d611e423f809901b639e47338f4e8133002401a806f010e11fc23c8009006a033c035806900ce) (q (ReplayFast.packedGroup 6 0x362011c0231a1d350629a80309a7b0c741f54d3ba1361d6a69cc16109cd34de10491ba9a5f0cf417d4d2d883e142c7ce4d298e6e1dd2692c21f01b1348e05580910a061314011840d1f3a148c06c8d1d8376346e0fc81e49a2f08940a14d1583760792687c0d10989343628586e69a171d1c3294d058836103430f4d01849a090c3104ce599ca2c0a67fc72d096649524bfc97f116533ee29b803099f310b492c4cf78d46196c8224cf581fe149a677c6610dd1144e289887899c717f46714ced910a1b9a675c5110dcd33a639986a30ee533962da8b0499c71d043244ce18d421a9c63c4cdf8d421a9c6184cdd8b7e170c5fd4cdb8d421a9c5964cd98aea15fc5d9423b84760faa66ac8471135333e018836503bf14dc390407383be01ca666c5c718a1332e29b8165230d33268de83ea99831c8c8cd4cbd8b8e490265dc70d0edd32e62919106996f115c181443b887606c2659c6611f71066639191ac831302ac16381c3059646348f781e50b5a044c0c487110e2e1c7c7de88f522c21e3c93181f9046601a41f08199072932be456875a995310fc31a4ca58d4219840a94ca386720bea643c05909c12fce2908be9885e13823dac7b521092c5e2ba8b1697cf44e47d34b33a06e3e9a598c8b521092cae43988b50ee92c5e8428faf1f4d2be6219827d0c49265e28f842d094d25fe44e908a91eb02fc05188f5006124ce1a8892f90da21e2487c1f501b123f621984e091eb148c1a184e100b20bea479d14924d92356138862691a71cac7dc48bf84e2188245ec007127d22ee28886ec917301fc0d548a7821e051244fcb3316622be45958b170a223dfa449c57513d9223e0fa823091170cec17d487f858e071c06c48758d4e3e1242fc3150dad214632a92ba907f160c93f483b8d1a45fa40cc2732141202608690a28077195c01d400581ce0012402c403107d200629992648ffb039c8ef42178a16085a05bc68f016d1f3603087cc8fdf11fc67d47e3a5fe33323f0c03724111f6632b8be88fab0c3490147cb83f6177a3e4c693219d1f16019888a8257080409547c38f2e4b0a0c4c1f703111efe072920a8f7b19548db47bb822a44a23d0c1fb22791d7e1d591828def036c43a46f58d1645ba36ac13724cd1b4e3c79270823b080408e46798cf24032368c2b50df9000e31980028ca3070c2d7462d838618ae2d685a78e3e0f0a2cbc25705cd144e44e875889df0eec7e944e78b1215b2259d1490eb512c638e864e88f717fc345862088e31bb48f2875c88970394001443d8e3e0e5221dc16f21ee06ca21cc503062a19ec36a400380064a3a1dac509040e1e242ee43038e9214cc2e5856485d7172c0a3428d80aa0512142cf491eb619ac78c415782ae484c73d42499bce359211fc7390e5e1cd464d42358cc619743338c86842f11e4287421384262fb434f8bf284271a8c3508be683bf077c7fb41f187860bac7fe407383be363c0398d9283bf4bec67f41d38caa198c3308bea839f2f8c8fb8bdc80df00cc03741b78e423fc40bcc6090061054e39590430ee50256124900680df036c04a806e825714042d385dc81df1e4c1da876281c31a3430584bb0cfd037e5c785751731037612082a081731b4406b86d2816f0b3c17a409980a602b2043c5770afa308201dc72d0be649cc3ac403592ca15d44ae40098c6603ba003c067010e001c004803508fa11fc739403580ce0194688847b1a2900260338065000e0264043846b001200d46528d03060600ea01ac46b08e602dc23f8067006a0c0c71d400980ce001c0438009024211ac10480b908e611e423f80b701ba07a4737806701a202fc03580691bf6149c3b786ef1b4a392473b864d03aa18cc47a40dd88e611fc033803509aa398205cc009000e019c03280b919aa07541048087024211ac06880bf03d21fbc6878dfb0a4e019403380691a0a3294035876f0dde3454326862f11e902e6032800700ce021c01d806500ce135444740b780ce4b9465d408380ce38ea01dd2cb1a1d00d6033847908fe39ba003c087016e11cc23c847f00763dac01a80df013211ac00383030e461662003c035001202dc0bb88b9010e11fc239803b01be041423580d1017e01a402d80830a4e14fc2cc80631d863bec0f984f101c6001c8318f2b060e1bcc7b740b7807600d406f8099010e11ac2cc846b00ca1c8c3af8e5f1b3d020e0418596812f16b4262408383be018a021c7b50ee500ee01a80df013211ac97292d908d633b42cc4035810e002404c80df006a010c05b803b08ee01a40328d4d010e002404c80df006a010c05b803b08ee13940d281730ae20414041853f0b164b1c0f680eb036e055445d89990fba418c3f882ff043a02263d6875c8107020c06f80430132069401a8009010e02dc963803a81070024043809901be00d402180b7007611ac0db828512fd00ee0d2817300d2019402d80890076351c05c8d2e807702240d2817300d601a4032805b010605e4379864d007602e469a862f12d900ee034803b020a019404b40838076041403480650106025e3ea8d20810700ec049810508d6019402d80b91a4a34b490582ff09d6101c04181f303e2345c031858f0a7e025c422844b0c5e34d204bc06500b61f341e08d228107016c05c803b0126020c082806503a61f143e680971a460f0449740b98076) (ReplayFast.packedGroup 6 0x355c28f8523117a03626abcd8914da36246128d57185536262fa82570cda46746e94d578bf619b443c889d1b2a16e460c4cbb958e2b3c56485f51b2a452433645a983aa1e2c36084b501221e3c48185a896631c943b749338eb62284437863490ff095c42cc5f30e5a420a3c5c78f19761e2a2d4c3db048f036429183490e0507566cf84b9031202440ea85a91c06385452c8a7714e228c41238a7510b229aa123c8eb0e4a12d425c80911c3238ac71d8e2b0f261c9443f87031c3e418436d84e10bfa1d0421980310482091c3278533092d21664758091095e1cac2bf875b1136207443b862b14de17f470e861f04a210cc497836b0062290438482411c2d16a666084af03aa16a40c48859126629c46ec8b94926724cc8f7862d0a260b0c3cb8b91171e2e645cd8b8b228a1cac2ba84b2926729dc5118a6d14ea293412b85f50e561e5c7dc86651bca296242cc1d510b230ec5388c1d187247bc3958c031b121ed242cc4af031207542d488591b3e12d40488b31038647bc31685ad058614a418982d90032008468b80d924c60f540f281e3099604844998d57106222c41f2831d1b7a1a7437e4dbd8eea34a43958b569aaf207443b8d5706d924ce6168c4118122d642fa91450e5e24ca598c4b514d629dc5368a7504ae17d43958fb90cae19945378a590a3e2cc444d875b0ae215d46de8a66966317d412b88eb012212bc435881d10ee47b4497866d083e290434e84e107aa1bf407983d301b121665638ad115962b3c5118ac50e5647bc3168ac1058615d46eb45a9961628c45888b07160a47bc3168b01058645144398b3083ab21643929161012206246cf8e030b52381c25a8e231c4a388404884b9117a38ac39285b91c7622f471582510f261c940e6887f0e06387c34e831d20c21b6c0ea84e10e8222dc2198d2900622d3470482469b5f36bc37d4e098a6638222d4c8591c4638842d48e538b7230822d4c5a90b7230722d4c0910312367c70188bd097238ac12885a89c77131c30f871b0e3a1c5413b912683ab20e4408882307d607541744e2b8c4e1884219916a8b5312e47158e3b10f20d2c44e892f211616e45a68bb70b52197c60d4e3b895e1c94048862b0b7225945db8c1b0af217f470e8bfd0c3e0164299874d204d38ae39584af0eb616e444d881d10ee24bc3158b4d0b52306a712c5b91589216666088589c0f16e45c741d583aa0dc242cc4af0312388425a809110b2388c2dc8c1d183230845c78965158a095c2fa872b22c21c442d681c7066e381c7218fb89c0f1e5c3e44859839a388c71585710b72307460c8c21158a095c2fa872b1f72390c28f8e3b10b247b420f8e0690b321a44388859107238943364e498d3a36b271dc5b91c86306412b81d71c7648bc1b84e43983238f63328bb69c77082c10889f11832095c8f6841f22d138ae2dc8c1d1832308456282570bea1cac3ad8fb911362294332881d10ee20e45db83710cda147c0eb8e258d3a34f437e4e238b722c126dec5331b7938862dc8c229c3f42743814e1ba55a34a270cc7932196404438a861f098e21fc84f87029c2f1d3c844866c9c2b367c25a81c30c5a16b438d871f1ffa189418984cf08660b640f28d170042498a701c42d1c06187c31381c31c271c747fe4e0d86ba382e3a783949c131e4c8d58745075216448084e03885a147c270861f0ff21c744cb806b1c05381e27087f9095916a61ae87250b5138163a78da08b5317f470e874f1ffa16a43904e038e4a10b4270861f0c4e1c6c38a8051224d37be35686ab020a0e0a6f2c3470f91377e12b8d779aee3e9a6eec2571bb70d44843875a9bb31e5c2894dd7896645126ead14522923e9a6e9c5f523da107c27086f90e06024c34e831d0cda45e41744d178142079468b81e69ba31e4c6da4dcf8a661d440b085689b9b05847da4dc584120faa6e0c349216536f63a684570ac936ee28f86f89b6b1d141d387629b671cfc3c54daf8d3a19b26cac72d1b2936b618e86fc9b4b0aac2534b1784ae24be1a8836a91eb1064941487f8f261be23fbce1d0c9a0a8c37e462b8bf61a9c336425d8fee0972289c1c30ede1c442d6432789ee140c37c4189895e33040c4878f0da60f5c1ed876f0e221c3439285ad0f160f0434e832712d225c44bb891d12da17d439886570a2619b20c4c4b50122062431581c7038623d42dc88eb10fd23d6048896510ff42a417b84cb064e1bf20c4c4b50972367c6608091058e0b2c0c488f5125e16e453b8a7511d6036443f814707aa299c58b8a40925f02446cf84b9059623d44978da49b530d043814da780ce15ba6d2ccc1184124be16582c7058612d425c8d9f012212bc6118965160a307439580d9006221fc2d683d50a521c6c5a68af906a230642fa892f2289368614e864e8837106c3074d9f8a7607242d64d958cae1d626c4c5751839361e3a686489b0b0d748e14d83894a013425543278122140c18d83269b0340ec6bcd057116d35de1a89086864f42a419380d89adf1d243904d5d89ee149a6acc7410ca5335666a875a9aaf1c243394d55837e079a6a9d0350eb9282e6258a0b16d2170c9204d51898a13dc2704d4d81aa0f824dfc211137d352e2e18c4497e319843318bf09a931cac8a34959800e25624a8c00712a1351e0af856c9a8b2e342da8b8e9a8710b47ce4d0f8a42))))) (q (q (q (ReplayFast.packedGroup 6 0x6248464f8f980e15cc5e04b778e561cc43968b769efb16d44f74f738bae3dcc7be4f8b81a2008c29384d89f0b1c6c38f853d0c4a06fc7fe4f7d8d2e3df47bfc6010c3d3df634b8d510116029c0508f7f09b2149c0688f7c9eff1a5c6a880a70116008c7becf351eef180c30f4f738d2e062426f808b014e187c3018601121322f479a49079212241c79a4b198f1a458a575c7310e5e2baa589cb13163e16f458c4b138b8616fc5894f6f8bba37a27b3c4510c993d9606782d89ec703c47aec1f903c5054e350815293cb160c2ba857f13c93cee05e80c70466486a79acf2d00623cc60df8a369e5f3cbc2be8585178d3cbe4f4857914013cb61b191cc96731cc43978b3881e3078c0f380f1046535466a884de9e570c8c1f24f298e5e1cc45ad4f1f825a414410c4d8d8e4a1a446c64f1d8d42400a78dc72506c6180c3904f198d4e4812789c74f053a17f43254f038d22330277bd2ad0ee9384e30f8e130c4d3b968f3908a8ce3193c325850708c112ce7728a691dee062433884b31e1206242da8c130d423c0c7828b8d1e231e548b14f059696386e1918e1a9e0706247fd87451e063c1460744b383123bdc33884b31e1316d460b44b383123bdc33884af0b6a304c60a86a1096633c45da8cf98d2e33e2678c5110cce33c48454671895e302c6118c1f0d421a5c33881991a8a0c8c7848e1b16993c266118ffb0e8a3c1460d8f038bfa3c0a782c4af197119c66118c210e56307c35087250d2e1dbc3cc83c5169a0d447828c1b19f22edc333908b1136228440e88770f5e0dac33882dd0dd13c1e153864c9e0b49542fd8e1f10f216744364f0399c6193c28183190dad3bee35087350ee93bde7748ee79dce062477b83cb1df53bfe68b80d89dfb048410481e29df730dc5658c27172a095c19183d7257e2d4a77bcc1d1dce3bda5b3c92f16cd3be62c68fda9def2b2c61d8c2704ae3b8c4b88acb031230dc0e191ef0c5a12d46cf85ad18060b0c38f8a370032421468b88b123a6203c1e482e517293bd63a081c30c5a12d42d6809510be1c6c3254ee79dce3ba660e85b914e13b9e70c8ee58d2e3852771c5b5182106de3a381b69dc3095c3308db38e563b2a645c78d1b652fbe5f786610cce2f7a5f7cc8b0cca2fba5bcc72b0e622de2768c3231cd1354e6a9837086df04841b74ecba116335e7dc889b0e12335a762c707232d3b0e0b4856e9d7f1a7437d4d4b8b7e352a75ec5b914793ac63a786090e413ab60278c5581e602b2544c5c70b7e3152540ca8118ce16dc5444a818b6a16e45404ea58e361c5c7524cbb86ba32ec08783c29c13382451b4ea9963e16d45914a3787860c4c16c4a35946a28dc2db8b1a946b16d42dc8a349d4f0d4481c4a538cca15fc740861694a329442da8a529d4b0a7c3294e9180560d8c0db8e8d8e9e0f82627c5c7189d3a0e20f8e5e9d033edc3ab4e7d8c0639ee13286209cf31d343904e778a061bf2737c0e91f11399e7128e5d8bd617841f392ab204938967d391e31132178c7d6902483ab1d3c0db418983aa062470ccc110b6a30720eac6931982075265cc6a70c56413490248758e460d743a2872086972b445628ab7159221d45604327869624ba0eac3270312008c04881d50a060f1c65c86931c2f1e5c91c41d58312008c04881d509ee148c703c3c7220d34165a585b5169929a656185b515891fde1638430864f1fdc0c48023064e140c36084c5081a3864479c8f30b6a16dc53548f3981616e453443278d261e3c1938e168f5b1eb43ac47f7831223cc3fb869109ee341426247f7831223cc3fb8e071cc11fde3488ffb0bfa1fdc30f850308561312703ce250e5606247fd84af096616d460d862b10f22274845875b0cbe15c47038bb689671cac6058c0f1c3e18ac2f084b29c4b06246d2ce5d182d23ce71281891cce23cc5c781891a4716d45c648f39cc217d434984af11e63694691851f099616d46118e430e563ee412882571a5e2b12691c4af1ff623cc2fa8693004602442db85b514d639bc34e85030d7a19b42628d2310f21034562834b207a095c49780d907aa2d32737c6fd0c9a0c7419e829d158a2d34734c257257d36962fa86931816305c39585b914d2369428f84cb176a19947dc825104ae34bc5614da5982e1cac2fa869300463fec04884af1cd213142068f9d207a3694561869d0d7a095c33680d910f20f541a5892f169539a67fd80d701aa140c326829d07c1397e8f892689b4b3e7456182571f72199437e864d1b4a2ed2479c8f31cbe16d460d48f39816305c60788f30bc2387a733c1891c75398e18e8dc49cc330542da8c209cbf1cb432b8759113621dc3158e5d8b6a308a71dcc0d0b6a3062479c62b0cae23ca712c18919c9387e315904d1bb13866349878f0ede1c4c1ed91eb0a4640f270bc4c5081a1a4c3c7802301220f641ed80d90a46429437f4e098e321922703c42d0949380e02c84349bcb08248fd4dd98d4e1ccc3b94dd386a222448b24dbd86963e8a6c4c51f1f39355e07880ac99770d741e183d503952cc63a1872083131a4c0c449338cda49e41b5478b855a19320eac3470df906260ea878f166206222d4ca6f0b72306a123c43f0cbe15e4499418983aa1e3c1ed85a90f161b0425a8189012232ec4b8824699771e3c1ed85130f161b0434e86d3096a330404884af1976) (ReplayFast.packedGroup 6 0x39aa2b9c5730b0227b2735c357201a39ac0185127827609fc1be4fd38ec63f4c3a1859089670d9c0ed8f110965432e25082bc9633070c86544b383b62c64259510793de40d47fbcc1306462b0a70ac05303cd12ce0ed84b3038638547818ff69e0b304c5618b8d0d423c1287bc4290c3d43ae3508d2891070e9c3b344b3a1ee12cc88390eb011a220a883d10709653dde7b786971eed441e1ae900d110716d47b7869712c2090444150f79e06076a875ce6d1f15439e19186e8a19f00640158e00896712cc58c81daa1971c7c29d8a370032380285ec1a5229d12ce0ed8f11096542962fd8e1f10da12bc29485b0a0231a7c63d4ff78b76018c7c5c6971c2610b42198f8f1f1512ce0ed8697198212cc4b28967158a2e3c6118c1f06463fdc70a85bb1efe0d749578b4c9fef3dbc7c544b383b63c4425948838c3e18842158ff68967076c34b8cc103862b1460e8b8f183e308c25983230d4240444418fad1a52341485290b2a02325940e18f6f0d2e06fc04686eb0a1613642159010a167220c7d68778a14b1a5c61189650386302c7b781bf011a171c5fe84d510ea14d4808d0111e69428e35087370ee537163ad9039114a048441c8dc503c5428635083231dc9427e2fe9072a13b1a447bf8e1306c60d94214508d8d7e147437c508988ae12aa843c2970c9d420e1d2903ea0f7193c15384a8a0ef17f4311507388ae361a834c74f20d141b63488e1ca0d3115c3275063876e06ca81ac21507d5401e02682ba9eff41a47fe86209aa309dc31342418c06180479a41db8482076c6a88da78b9647ba6a8c6971b4e10b47bf916303b609047b78d510116187c3018f350f0637a27ffc3230f59369e0ed82411b4e0bac34b8d8d1f1e3dbc45e8f8ba0d21a5c30f862108563ffc79a4e7b885618926d3c1db1b1a070c8b182410d2e3e3c7b78f8b0856369c45e8e7b1e693f5e8f487589b4f1d2438d85fd0f06369a7c5c1c31ede1a5c0ed8d8d1f1e3dde7c58f771efe3cd21dfc7310e5a2d420edc69703b641a41df8fc7885a187a1dfc3bf03b6402c392869722c209047c78fd72502149c47e8fc69faf1a5c39283bf22c23e3c0ed8f6f1f8f41a48b186970c3e18842158ffd1e5a0fc41fa903491fb1a5c05388fc83b71c9434b83bf22c2090404681c3037606fc7b784d50c42187c215842d04ca3f9479a84c50bba019c05f91e10a4e166426e83b703b53dbe34b801b014e10cc6a849098b6a2ed23ffcc230afe2f0a2edc3510e620e12259c12b096513560df81bb0386023430186011fca3dbc79a43bf8482458c34b87250f32401c215842d0866242483486211ffa1c7c38c835d20c610cc216842b077e13540f381e51fae3f1c3ff85daa0d31c743018a36a0a341445c75063a3de14cc91085cd0b62133c0f381e51fae415c38c875120bf469c1e150578e423c3c79643bf8d2e1c943908f1b06ca0efc7f284c509ba022c79680cd019e4422700c1431ec5242612091630f32401c219842d085602340e181bb037e415c70082651211380634b8e011c55415e04686970bba03448088fe4a0ab2c3c582857f15e141462bf8b7ca06b019403482be83b702340ee81db035201947fb4da7837e023478d928b1b4e3cd2803c6971c261a5c0e181bb200e177409584fb09b1401e0df808d0d2e1c940c484df014e187c313871b0e3a1c546f491268483458c1208e150f061a5c1208e150386081c2ef8f73086612d42d8853b01a2032c21580310e3e34041e14f7389f612d426c4e158d2e385432848cb8a02177a120d1630d2e3dcc215842d086609046c688cb1f1f022c04880bd0196488a465c8bd119533c62da8b0299b317ec34f824691973cd43be90508493001c46542419ee610b42c79163048209241f8916308660fdc66c801f00ca019c6784cd9a2c60fdc81a808d018e0324065913e9297252c66c8f8e9ecb16d46094cf18362050a124c24122c60fdc7b98f650482458c1f881e323821a5c216858f086610ac8038cf1208e1c54310922b086610b421581e909aa011c12482651e6a01ac03988ca99e3163c803922b0e4a1a5c8b0916320a23cd400f92930a7a33c41fb8eb2a0a300ac29e8f1a85a3008412782d101b133c63a98f1b1e6a25944ac88dd11b6232c47086a119e1411e4a589e513f6410e0438c06a06f16d460a5007844e078c8e081ac9ecb0f141204e919a023d9479a494b97fa30842bc8bb684833dcc216858f086640dc80383bd0482007c0328067017e03344a58007028608cc12488ca84833cec8b18f73086610b421586970e4a3cb479a802b0c0614f40a187211ec61d4c71581bb04823a447f380d708c21932803d0371ee610b445e84330856410c82390071e69411e06380c907c1401e097842b0d2e009c1b19006a0871a5c392922b1e5a3cd401586030a7a1c843a982651c3940de7b9842d117a0d748068f73206b10cc2158f350d2e00ac215901184ca38aa803d0071c5540360468027146d401e219842b1ffa02347fbc2651e693e1607f903c9ee71a5c7b98f7f1f0a3f864b28fb58b6a25827c5c0bf1f153e168b1877d1f693dce8b186970bae3dcc67c8fa30f323dfc7c283c50b261d4c7da806521ad3e1634b8f7f1aa23e1467c8227078a1d4c7da8f1b00ca019c1db81a903ba187c38e8a369f6b1a5c6a88f850116029c78d8f349f47)) (q (ReplayFast.packedGroup 6 0x64481185b515861d0c4f78c11042a1a844468cc918922ed2446cad911193b9e0c88d229c03161c3b34ceba4a249a2664c66319d531262c383b30ecd2e8e191903487d346940c888711a463d9453485b50646337477183e90e6a2fea5aed08518921a843bc4b2b8126107c257901e916f107c43591ec87d31a843b988b5116e1ebc41c86eb0bda0fa256cc8390b812ae62df85c3189527fe39a873716b9279e2da8c6a913f409480c892e90e306dc0c88f0890bf16fc2e189fe906f08cc25947e9965610e62fa866e8753217c325434b906e48a20c8c1c3036e1c8c0c88743244247bc29985cd0b7616c403184b903b60d7479680a707c22ad48ed81e483b7484451b419183b6070c0db802310c61c5c38f8539146e0f0c00c8095086a21c41a582070bbe417c7b983a90fd20e540c8818f03c50d2e0e181b710c61c7c51b80190a7621c48118d1707860c4c04a82c300423ff40ed80230b5e12bc0c48ef5096a10e4293834d24c6078c0f28093113e2ae40e185af1fc612bc56c914510fa20444f3859706952b660e190bd033e0ada55ccc2d1972309244fcfe31dce227a438c1c3036e218c38f8a3700323ff429d8f771c011fa638f87170eda1fa41d48764906f204443841db836e076c2c688370e8a40a241bc1c3036e076c55a858d106e1d0c91091ef0a66173478785b120be12e47964ab5826a029c0f34837836e076c391858d106e33040e188630e2e1c6c38f83c320be025418980d5043e081c36b81e50b5e192c26784cb213212924f3cb11161632e4584483783861fa438f87190e3a16c48ac80910972134482b813503cd1fa60e1905f043e081c3f441db83861c8c0ed835d0e8a28dc1e18ffd04962c641ce8fe883b7070c39188370eda076c79d8b190b6245644318b410972081c3a185870e3a0d9407890570966013c5f98232906f1c8c3b788370ec22c64431c1c30b62456425a82070bbd20de0e1835720be081c0fc87e98b5e13440f241b7879606da2f7c86b04ae09069148ee2836f1e34391876f0d2609042c08f6500460f5c0db82412046160467891471a4629a412b83230b6a2ed4288866315721bb22c0d0230f1a1c8c3b781c3219e3bfc38f85b122b2024426885bb0ba20f640f28063044a0362120c1b70f1a1c8c3b7869307ae008c7c58ab50fd23d944f38ad9064616d45e78a090a22160410a83eb106a20dc3d788630dd609042f749e78b6a279c5344b67925e48bc91449e784ae0c8c4f385110cc63e8455cc88510d620749148b6693cf279c55c821519911fa61b3878d0e461dbc0e18eff0e3e0d3c2d884d103ca079c10481210fd20f9a55ac78d0e461dbc3498b971f1606dc1eb802322822ad42da8ba0956b16d45bf8ba316762ad4331835104ae49328a0cf8b036e1e34391876f07ae369c2b987e4a15f42bc3764f8b9f1644e4678501f8a16136a7c5cda703860f5c0ed8c8a836f45040db878d0e461dbc1eb8761227615c434980230fca348c2da8d0514d227bc6068ff7042a095c1f591bd125d1f961b386930046070c58c8b410b620d3c1b284d10966079c10481210fca3e2c4e389cd13f23b444f94f8ba0421fa68de836c8fcb2e445598b8b04ae1fa41b8881d0fc906de0db91391615076e1ab81c31f1506de0db81db038633c20edc1db203d3bfe867900d146e0f0c00c802100560c4c1ed8efea19f173c25a85aea03f06dc3c683d70ec2322e5a08365096608241a789cb16022bb4574815107ce1cf480f4b41a19e28da0dbc78d0e461dbc349802306ae408c80683d90b6a3ec40e181bf0376453c8a491470b6a1c8c6458b41083e109c217896118262e3429e9107036e20c4607886b0caa49a28a7c9611a1d322e39f87231915451e2da8c0c8fd32cdc3f489d49917451c64585010bb145263c68760a28f140c47a84c49a1f14646874b4189b607748da4ab996822c5c55c514383863d8a8a0c58d227544f61a88850a2730ecc0385099a24a11a27d8c3571f173ff47bbc3b31fd13c462b4856b0a0a1772781c357075e3c42259c1e303ca013c0a141dba27642f403840238046070c2598f7703b6240c7818f8a8ae715cc5d9857713c53dde01181c306ae28dc0108f7699b31cbc66c4e91818a177a735cfb10eb5008e01191630f1a076c73585b512c23dda735c02322c61e340ed89651eed384e2c08bc093db1ebc41a42418d3a16ec645402384821d540ed8e91085a1a5c011916304821d540ed83571f661e624ccc535089e10724c9c357120f0ec48d842418966241c1208b1b213a319a120c9071d2212cc21691631ede1a5c12081db13263dda120c7950481241e74884b30b6a3dbc48381db13323dda483c69722c610b43ca8e130c3e023430186011cd6241a26ac3ad2361008e28f84d900464262120ce130c3e189c04681bf0376180426a824113da2c4c031509d86ae44e284cc357201a449c1208691213a4b1484c8620a2730ecc8a95099837e4262894c2750c453dfe29a87209d233a440ed88bd1eef0d5c34b8f7f037e449c80682410c3e18842158fc09e233ff41bb4e9189663c447b786971e063e3c7bb842b1cd62c147888f6f0d2e3c0c7c78f77085639ac2598a9d16162bc45868b1116062bb428886a1064616fc85986ea9cd71a5c7488357078607fc0df89ed1fd238ac1ce80211cd527b61358fc12582) (ReplayFast.packedGroup 6 0x3ee2259c03f036e037c29581c307ae208438f88650b62024425983271206247447d92f91cd112ce0e188210e3e16c48ac85d106ca0d8c1eb883709663d8c05080ff0e0213843f28c8a90cb070c38f85b1012200d419387609043070c77f452b980e2b3c61c8b0f0bea095c43683d710ca2d5c18e832306a21cf44978c3d1042206c3c788730f5614a42958c150b621a4c2578dae90db070c81b486587ae4afc5ab40df97322e2c5768ab301be1cbc12b83d71bb62cda408c7570ef33edc91441b7836e1c9c3bc82e9183d1de601f81b718420d5c330890717fa00fc2c983d713e2282c5a6808702a239ca3b0c583112506de1ab8907036d09064358f650cc209020dbc3d7036e00fc69190371efa34142c1839d842a478a174c78f220506de0e183571ffa28dc01083c3012a0f6c86791d30142079407b80fd057500fe0db803f004630620dbc1b7007e30720dbc1b7007e46941ce82e9078a1d845628c1f0bea302c582825718463414350873706a2492c1b58879103619b42d087aa85d300fc562803f234a307c3b0839d036e00fc60585f5171e0c8c61186a1160a095c17487750ef21c1c2cf89328ec30e7401f91a510220f5c5628c1f0f1a2c145a6825716ce198c3b08bb6873b204401f835715b2403489c8ac5234a307c1ab872310ca4b041ce837706f2094461186a1171e0c8c17488190a6a361478c8c1a90cb308c3508b8f1c362d32428c351257920460db881107960f142fa803f234a21b44328c0b10a221f45504851807e20441e291a510da221c5ad8b1518a60d4412b885110e23142443c03f036e20441e291a510da17d41e5886518161cd429585c7110e095c45a8773116222cc4358ee724522dbc32a887116d922d643883e8910f00fc4368b0490fb2b4c556887d15c52196634886515c921b68d281b710220f2c2eb83c50f2a00fc1ab9023075e3c0c505837706f209440ec83ff063a308c4368bfd169a32f44f8486d95ae21b44438c64911b00ac79848878d420ba62fa88b1116a21ac40788770f5e47b4174866d16561baa432cb7118ae2194591487d8e6a14ac2e3888c90db310c6328efb18d120468d28811036e00fc5c78ac518162ff46118c1f0e6a171c19192b090cb095c1a8852b0e7a43644974811807e17d40db83d72272165e6058b0517fa2d341d4852b0e7a0d4486c4581814e07a21d4cac5162e2d320dbc1c3036e48848f785bb0b9217340318b6523de16ec03187230a66070c3a181db06ca0d741ab85c91b4e173486183e1018620dc391853303861d0c0ed9221064f070c25c8ab51e5906de0e185f5007e06dc1e283cb1e06469443185290e361c7c805900d078628dc1e483c70586025401080d9096a19442dd85090a0a35641f4819108722dc462b8b231dce21e20dbc1b706ce070c01f832710c61c6c38f853b1632469480683c3146e3ff455a82c3012a0c4c68b83a907c20b4425a86510b7614242828ea507d2064421c8ae5190231ec43c825710ca1ef21f4cce1202232021d4c1c310c61c7c1e18095058646940db836716321c6c38b803f01aa087c10383a903ca16bc04984af228a21f4408859715ca32e456f4327836e160401f836703862d041a783651ec612cc090820906da207441883e7171d06de0e1803f1f622c1201fc03f004621b48a3403f87d200fc1e2886d036e27fc77185b50f2a0c9c8d2888718261a8466487611211282658b8acc864f2b0c1938b4a93ff21b401f83e915b233c20dbc1b71e1221b601f8c4907d3008c1f4914707d2282401f83c5036e008c0e188630e361c7c8068ffd078628dc80583c9012a0b4425a86510b7614242828d59185a27fc3bb8b07184e2d3c61288b306a242921f4c03f07d22b7443685b514d233748d282571eca2d74458886b10e21ef4607486d95ba0fa401f83c5036e070c43185290e361c7c8068ffd078628dc1e48095234a336c8058c0316a60b4439a908506a212d4459886d0ca217cc28485051ab230ba66dc1c30786025416183c9146e3ff4806900b05a212d432885bb0a1214140c88d5919bd2b761f4803f078a06dc66d91a50b6a2b745b58c7104ae0d44428887118dd0c9e12b83269dcf0d4439e886c99b70fa401f81b710c61c6c38f91a5038628dc01083c3012a0f2480591d3096a194428485051ab20f145688c3f16b230d412b913c87d33b9c1f48cf1007e3b9c1f481b70386218c38d871f201a0f0c51b8021234a025416183c90386402c8e984b50ca216ec7ef85051ab22c2c66d819087d300fc1e28795036e0d5c81183af1e06282c1bb8379038607740ec82510bae0ffc18e85b507d23042773c1b7162200fc0db8f0303863c22446c351111931260e1922123de16ec2e485cd00c62d9680583c701b12b663a183af247d282601f83c5036e008c81183af1e06282c0e185d70b6a31ac5b28a09188a352c9204a0ba38205b40158365146d223690b90a290e30ee492745efa0de48a21f4d1a5141617d43508cdd0ef242cc45886eb10d621dc28591ed0cda107c25784da832310e48268778807f00fc0118191228d00fe8d281911eca16d40c88ac310e246941f48743032200fc2c58c1120523c1201fcee7111a21c40c88c11234a1a842fa83231606095c8838831106a21ac40788770bde1ebc8f682e90cda198c375803f10092236773887107d2))) (q (q (ReplayFast.packedGroup 6 0xf14380824d0e5609040c881b7110e2cac56182571bb63412443cb2b19e106de0c88701048209340db8cf11dc62b0c39585f50f6a095c4088a530cc224247b285298d26147c70b41b78e02093439580df0482070c43183c5078614a445b81b70aea2c0c5a48c0304ae17d442841b781be218c3888529110e06dc56a8aada10a352445941b78586070c1e285f5036e12cc92f866114162aba443c0df10c61c44294872b04ae2ab460185c31416221c9784aad878a17d440884b30cc2282c5aa48b7878a037c431871105862ba45808b0b1416170c2fa8aad161917863ad81b79136226443b8fad228a40ec25785bb0b5d06460c881b70e02090412685c919e22b0c395875104ae17842c189ef182217d47dc8657074a373460745e184ae1cac77185f51022294c32b8909181e1d6c22b829d113219347d692348b9322340e191ef146e17342e483d30032008468b91ea83231c04126872b0ee206440db82410bc2175c56187b504ae3b8c2fa8cb314a6304c484875b0d26226c45b8fa28f6b15d45fd45e18e0209040e18ffd07862d0404a85e116061cac3da8ac0960715d456045e183861cac12b8b030aea17ac2f08d8117152c0e5c68b950bea294c5814b8da3f63bf466a4b0396fa1f3e03f83a50579064612681b7048233c43b8824110c61c5c38d83d307aa070c1e18095058628dc0108019111a2c2c5808d170b8647ac0c884b50d3a1a9c2d787cf161106de380824d0ee22c0c0db8b5d0ec32b0c12b87611a0a178444f41b7849a1dc4380824109a21d842ba81b6960709343b88241171a2c0c5aec1c316ba47ba5c6c24d0ee2090458184d1807e070c431905f0e22081c0fc85af03ca062426890c4965740340e18ffd146e0f0c04a8b2a96e308540a88e3296bb173482f486d84c609cc01843138e9e0a7430384510c9d09061898ee310da0c4c380824d04822dc42c18b5c96e30f1426a89ef139a16fc7fc83ab04a23ff41bc922903b221a48b38fad214627e25aec72b16b909061e284d50cc23fe41d582511ffa0de40ec916716aa27e47df824111352db67fe81d906f121b61898701049a1cac43686d50b6a2e344f782150b062d968aa875a90db1d842c185b510d91d862da8d051c4a2e32189c701049a1cac80680df03860f0c7fe8a37012a0c4c7f4837d004204dc5b283c916560fbc3b0913f0eb612d444c86511f5a45ca5b2c1c31ffa0df409b8fe916ca2e544fb82150b06478c1cc8b5296cb070c7fe837d026e3fa41e182c30e562d94103839920bd2d960e191ef0b5e1d842578dd6849b037c1268f0896bb20441288ff8849b037c61d85f5049a1c0480681c3078a0f0c7fe8a3716b202545958863181214a42ba84b31ff22c42126c0df049a3c221a5c3e106360c5c326424d8e02037c0e183c3146e09340108019012a0b0c7fe888d201a2e6c5688c3b16ba2d641ea88211622095c1a58c3f1a2e1a4c16884b50a3616c432884d90e2e14147ef841f0ca600ec61a4b5d9876070c1e182c30702417c10391ef0b5e302425785751ba91c0601f80230e0230aa5adc69d1c112cae0e183c3049a0f248f785c920160b4258cc3b722cd2b7622b84a4906f070c06f871f06ba0d9443191590b6248842e683e1019e030c193883695b31d448414ad78a3e1a4c2704ad38a6a181c73c4ab58a6a470a410c3991fd11c0601f80df18421c044108b0f156a0f145ab4ab59872310481b85f5038625dc4bc83c9078e402c06c84b5250216c460385291dce22cc8424821807e30844109036955b1a84851904d0cdd282e3cb910290430d5c38081c31ffa3fe2380c03f184240dc01f80df188230843808b0f187217d44bb8acf12f2070c4108b5706ba22345a083c3146e2ad41ea82c3012a093468b91d3096a16c432887170b763f7c28281910ca61a9c619482184ae2c5c1a88737113e206c3d585bb0a524562380d03706ae2e6461c81c307863ff41618821106220bc43b8fad228a421425790c1180d037e06f802318320f2c50580df00462e4456391470386369c1eb8bff169e1cbc2ba8fa7114a20e45568b070e020d446e2832318512ab639382e91e5630a2505c0df007e008c61549ff920e281a06fc3cb01be30745058aad13fd0d2e330834b05c927fe5628b0504ae17d44b3896507ae2d343988b671966195c60f89ff18352ab606f8ac514161c9c5c783d7169a1cc41748c1f154319847ff4a0b81be00fc61049ff8d2622d2499c07f095122d63c786b90da61bec88286f88bcb216c2f2486586ae1c9c0ed83c30e36025432740df81be369c43288b507960f5c7718a690bea16d46788d05171a095c95f873114a60c747fb89090f1e1f2245ac3cb0e4e219406f8da70b6a2e341748f651fee19842da8b8d07ae341439887ac8ef31de43ae48878cc230da43ec301209121b648389ee90cb037c6d3803f206d20861ab837d026e0f9c10a89fa89671cc46e941b78b6a2fea06fc3cb036e037c01f8c1d18422e3c4b28967158a2c145fe85f504ae1cbc7dc8cb30cae199460f8c1b176e1ae436983db07b20f5c5a68597257e173c18e84b301b114ae1a484b38a4a1bf206fc1b7007e037c29584b30e020f5c2da8cf114d21f966828bfb04ae1cc42ba8dda8e031e3c8818713104112ce01f81b701be14ac25985b519e23b8c7b28a6917f6095c2fa86610e5e) (ReplayFast.packedGroup 6 0x16b2599c72d18b525fe4bf9002867f027c19f82f696572db41bb4ae5971615f44ea4ad78cc220aa56acab70b0a271a569cbbd0b0a27da168c02505a12abe560857d138d294e5de8579180527fe5be8579171525ce3a6864a92e3113c255496b8ad644642b248ad8e561cc45bd488da382078a443c6570cc22cb2434c2571d9519ce161867290cb070c2d84673895e19ca41bc0c301820f823f2c251056d1c2e20584648e0317d433645e1857e47e415c45c98cb2325a2cfc7350b9116761d591668b37054472a44d184ae36ca1d4c86d06ed0b4600a81432455092e34f8ca882a721ac67640df84ae1cdc58b889f06a2208c2ce870a812b1a841918ef6807f35e46944023807e008c60c803f0046309c01f80230e02025406f85830e3e451c4b589690b3627ca06fc153012a1c4c1258701007e008c06f9147185a47bc3958a0b0b761d6c61488991f5a3c720a9c0950e3e092c01f80230752451a04ad00d04961c0401f802301be451c61681c31656218c7fe8a370786402c1268bff0e221c5c38d83c9012a0b442e18a0b096a30a432881530cb61424282864918490d8e2b784570b31092e01f8023049613448a3424b81be0d8c01f80230496451a1b7c58313e5092e0e1853316ba167c51b83c30ea21c9c125436381be1c0401f8023049a30b45568bfe849b15d45ff403f849a30741b7870101be093401f835d06c6308c5a687cf0e5617d44288c0b0b3a227a1b1c36f0e02037c126803f06ba0d8c38e871f0386456443185b10b7612bc2f08257169a17d43988fb90cae19946118c1b176e498422b8b5a8bc30934562436f849a00fc1ab8b04849b093401f871f0e020dbc2c189f712e625c4771859b83860c9c2d8436f807e0d74380824d01be2de41b78b531bba2b2a1b7c03f06ae2c2c126c5e1049a166c380803f06ba1c4c06f87e50b0620dc56889c715862aa411385bf06de19844bf90a2906f3c2439582571d9616d43308a0b18251f962f0824d0e0200fc1ae8a6904ae35dc68245e1906e09360e1803f0e3e16c425785e123de17342dd92211b4e166c380835d06ca1c643f2824d0ae215fc2c18f0f064e219219bc797066e0ffa432c16913c627f42b58e1f224509360e1835d069e219411381e3024221a45998ab1194a0932434c1c30e3e16c41ae82571aee2474193486590ca2b4455489c7115a3efa432c2571aee09045ac47e58bc248846d381c3007e1c7c2d891ef0e020d5c38c87e50ae2160c787832713951f9601f83570e0217846d391ef0b761c4c2cd8b111416329458647618b7e09022f0c5e1007e166c38f83a90e020d743b085b515851d862da87e48bc300fc38f859b075217822cdc59b0e0200fc1ae80df10ca3c242da876090cb166c41bc03f0bc30d5c678459b807e13461ab883687530f2c43141d59d8a185a0c8c74d0e4205e63038178807f064460e803f0bea1c0406f859b0322308c3958ac504ae3ee43328661183e14a45db403f8322166c380803f01be13441d48c23111a075439585710bea40344b28ac504ae3ee465986570cca307c60d8bb70e9a115c28f8d830b2e12942138f348b2f182484341d59846175c4a585f50e5600d45298367201a2b145fe8c0b0b2e095c2e383a51f7232cc76e8cc50cae307c60d869306263e8c29e805903a90ea60c8859b0e02037c61185e10e561d6c44d889910d620747d68f19158a306c1d48257053a1d3c40891ed0cca107c841859b03222b1412b80df0bea1c041b38b411966307c5db86930a3e3e8c09584d88bc3037c380819109a2178461147cf84ae2b122f0c72b0eb622645fe85c91815134601f80df0e02166c1b381910386167c7fe83c31682134416180950bc21f3c4a547bb80fe0af22f0c7bb0e5617823ddcae51752315c12b872f1719179675880308b933eb42e387768b37064460e81910b362c122cfc5c916b9166e38085e50322223480688870b36135452983ab06ee09442cf459b910e1c042f28191111a40342cd837723620944529859f8f7648a44348fad1e32167a3ddca530cae167e393896518362b4c436459b920e1c042f285f50e56064444389ff0b360df41288fb90cca195c446900d15aa294a2cdc59b0ae217d43958137158a294c1cc8b8f0f76422c7dc889b1132229468288771f5a20e481283e50b3e0b7433947bb8732166c3b886570cca306c5db874d08ae21940dd87bb1c5215b483e864893ff06444ff83771ffa070c60549ff910e1c9c38085e50ee206445578173026e0df47fe81c313fd2abe5298c0b038614cc5ae8a3707860e341254a5397fa15f44f848878e0217943958191110e0eac1bb837904a23ff440881d90cc2459c60f48878e0217943958191110e0ddc1bc82511ffa077440886610cca1d6c44d886b23da107c5db8ad7183d221e52987010bca221c0c88aae95ab259460d8bb70e9a21b415284570c0e193a557c72b0eb6229441c88991f5a226c43b85f5158a0e645c78d05204a34a41f2859f0d3a1a8418e8673183e0b7437e88110a3e38f2529c7010bca221c0c88c0a916f0f9428f8e48910f1cac0e183c3058617822f2c19101be308a0c8c5b503210dbe58c8acc849b2c6455742418e5632ba0dbc5e50c2d06460c881b716561c041208887049a15c42bf858313de2b0c5da822704ae0edc03f8b1903660dbc609424d8322)) (q (ReplayFast.packedGroup 6 0x85c05f80cd04661d544b280d1077a133449e85df11c2085475b44cd8e52259410b80bf019a08cc26688c7119216e41a888c52072143e0909142899b1d1c3aa83bd0a1e1e1c266400589e608dc002450f80ce24045b888fe87f714fc10b80bf019a08cc4b2875501a2019c2ec83fb0e8e1d2c1de84cd11fe395c0a888c6899b01ac034806700ca395c7a28ef31ace3adc2a6817b11b21334464421792ca0f2c4be821707f716d44ca421787f625f42878965042e01ac03480430d3a1934021870d0b6a263435186a71322263c6ccc7972345266e003894287f70fec10b89650aea18c44bec0d107f603341e585df12ca1c5c8ac87ef8b7223aa287c3cb0a1d18c62da897c8a1f25941fd850f133616ec38b91590b7223c2287c9650b8625ea266c6310965085e4bb83fb0e2e018c39f8ded0f2a266c10b85ab0332133403580650992129a10bc70d12ca01ac03290370ede37ec96c8d990a1e085c3f784731ed5266e4b2899b0b8616fc4be504d800e40da81dc8e10b86234281bc9430b86256a782c06900ca40da1fdd03b07f6019c032904d1e0a06c4466504d80ce019400f8013119a089c0a281af1e0b0edc46643fb92ca41343a4903b23c216ec3a687290e1a019c032801f002605cc2c181431e0a1d6c67e889907f63eb43b7896d12f633a46ec92b6a09b1d0c4bb503f876e06c281dc74312ee240c3a8891d0e5215c44b2875b1136207481d8fb50ab647ba81dc007202e4a842c4893ea06b1d2403580670a6640d2808c751202140de1a382bea06b172c2b7502980d60194813c51f0955407e8f28758a0230e6494b4fc78bfe1a2c7e34d3582ee05d469a500d80d2019c38e87150729400e29f85928f3700dc3cd90f09fff472c02e4ff78b0e4782000c55100013fbe21c825105860bd27f5c6950f2e0d0437d4fd98e9e4a5a7e0c06b00d219327dfc68f22a13ec620f850b094d3e8e29f803512ed13b62dd84ec9c3f1a2470f4af98156169244bc6911aa121ee34d8af88c071a6446a400d8d1a496a004c6990c0500163198897001100060bd800508f23fac43d800d000244ca7c5c04b204d3dfe19e826d05813df602480809eef1a4445a4f738c3e39f42144f718d3a1b9a7a1c1711e6b0d6c1bc4f3181fe41fa797c26d1fd13c9634d876e9e4745543ac46bf8d7e455a78bc5fd24653c2603f81610b1206ba782ce0f1aca05dc72a4f038b7e4092029c05300ae0782780c0d301aa1b5a084c691021202ac1388d2e9dff022c04884de9dfb023404885b09df71f8c975485f90be369277ac1650ad634942b44ee7a0aa1ffc44f8d809dc71d3c14e8edd82ca0e52765cf991f0211fc6c84cb998ae32e273fc08d0122031c86192429a37056c1ca4d1788be1aec6c34cdb866a1af437e4a0b8d2210cc6a847ed866a1adc37e41098d2239f43928a0b004617fc30f843308563b1408484bd0386194443290c10e2e14ec2c78d168213008c34885ff0c3e10ac219872514163b2c45e85991d8a1a442ff861f1cfa07343928f2d006206fc1e18f6305aa04345c68edd1296175c084874f19b6133c68d410988ca1d4c1c0838d1caa39fc7a18f51221615443f687dd02113b7665c905f01aa081c7f7856c9d971c9450586910bfe187c7628e7d117a10ac2198f2d006204bc0df83c303ce078c05084cf24c61ad437a4ec5811a023c06380c9221119c63a7829d0ce13ac60f091c10351190e3218720840316ac2d8913104020362752c74f0c9d36066c08b568c07180c13486209cef044c0f34e6b83d2079408788a89c93015c0a14c67838204bc0f34c4396f20792544ca891886319a68dc3c11a360f8271ec535083933161ae8c1096671d447bf423f847e2cca13fc27f1989386e0fc905e9bcf07a40f281331c3533ce1aa91c2965f379c6938f0119e52bfe597865f15fd387e358868083bf1d340ef4e1b811a00c26e3cf171e460b7c6e34e1798d21bf26d9c0911b65384e0df813303cd382628d8e769bd743042d78ddd89f6177a6edc64d12e63f8a5a0c1c11681375e299926a9bab0c24187868083fb07f40b54dd386ae0de26e6c1fd022a05a26e2c35709a936ce206803099fb36cc6fc8cfd02f637aa0aac10502a936ce6d98d11030238da6d9c17502ee34c2276c4ed1ee136be1ca8d83840605aa6c0cb4d0afe2cfa6bcc81f06d5356678791e09197232c2d84d4986361b6a692c50508c5002e76a8d931e6e39cc0058f0c9a471cdc8be4d179e1e00c2676d12125121bf2670c92f1fb245f266ec1bd0b59336e35886f4998b3f046548cc499931d3c62b8720998b04cc1bc4cbd881632a24f2c9e51e5d04661ca81190e4111de23b84911ac132e63a881de9967188438e86010c060df4657c133006132a61ac835b0061315e1af8c56994b03542314c8b82ba06a2634c0c3018a1b6a62bc361006131464f18583176d31363958e6a80871cac0214c499de6359c7928e5700163ada621c5c3189930864fd8e131841266e4cd89950b7a262a572cae5173106e60dc812f043e0782620c7510a6e0d843904c158b7625fa3ffc7ff188130463a8903e981702ac26e4c07826e0dfa503c5992312163a500d0511731217e42f8a070b8e28025fdc167230d2e3608881130e412dee06280d504652de61128d2496db364c3e28de2917f17fc34788be96b7027c0f24b418a76) (q (ReplayFast.packedGroup 6 0x107c257919e94a329442dc85b7173d415e047809121e50d4e13682f4824b0d4c092836ca0a316248c04da18a06439237bd0930ded03de07b91f8964b18dc1288283056d1c36387870d08ae3682443c887164a196c593503788a615aa147c237051d407e3989079125d1c26384836a9fff160c5824fef867a1f227ebc5b913e13e8e2bf89f09e8b37dc5624f239bee288a78fc1890b553c263988f228ba7174c88f4ef38afe3062764cbb91d3f19845df4e659836160c4fa4e57844e418a360c6c10df539561d28f089c9b30a4723c65718613916386871100ce01ac2b54e39866a0a6415f45ef8bde46a2718c68f0c0a1a02716c5fb0d3e196c7eb4e1f8c0a1b0c3404e01863a11026fdc6c30c0a1d1c3254df984a23fa26fbc25712f937c63028d8788ae1b0c6c34ded84a23ee26ecc2710d32188265cccb90061367625e86509acf0ae415d807f0779092e32e824a951b19845464d5b8ea205842b54d53820a07b478f4d338a12249a688c6051c3d341e34b86269a07043c08985ac99e71ac489a4ce1811e0c547984cd789721072624c74d0b2e24440184b7185b2374c37a8280800713cc0014b6581b6017258cc4f908cd2abe1cf85c4955b36746f881d11bf1278680f86ec924f0c6c36b4183924e060c0bd8e549107220c0c1817b1c99220e683817d1ab504f6019813c85a71b1c1698680880f101c275844485fb12bc2d5423984720b7417e41fd8e8a220a08ac11503f9275e0248142938b05bc0b680c1002e0202209c4ff082611a24dcc5c3138a085410889b8938b275c1068a4e932b26545d489e1041a295a4cac9951516082c5094995842a08444e243898d224612058c68b0161018602f8061071106360c68991821a05b24c7c20302dd26360b081b092fb25f40eac70503a925f666b875892c31cb4868493d844e2c6249dc91118ae304249cc059050124de35d864a926b1d0c700441187621042491c57515592466654803102620de2488c60708ba193a208c69104ea39f47e4862106f6104402b8131006124066e6856e8ee71cb4353877291ff271c2c18ac491f32abc56748e78e4e33ca460c68d0331054e3508153245121ce351882a90b71a8c3de925119dd1e76302864a8e7b0ce405b472984ea110a2f1c4c30b55171614e82b8893f0d1c3cb906d0e061bec310862709fa17fc36d8c6906320ae415d83b7009a127c040454f8a6e15aa2a4cd9b20de1ef2225c3972061110e1cb911c888317d442d88731fde185a204c0591b650fee2e5912e86d31cdc67042ff85fe112a188c2d5058e008a11ec1f5011a03fc8324129811e0c4406c412389d6101c22140b587ee1dba058c5ff0d0102be359868080b7257431880af2276001c49f8965016a016c0588151119902d62ba857711bd02c602d838100ce02bc72a83bd00d239140328d1100d63994058835112ca39cc05a8e7107da171472687b311821e7205ac06b00ca02bc255850b00ce259400f80130b76050c4bb88cd19fa3eac104929f114502c6057805b070218c44b28067118e15dc0a88e5522760f2c1de40af80b618c42c98903119a054403189650b7a1cf40038351070e209c40e893f0e52258480b80cd017e49d41e582331245016e4b280cd017e016c2dd8063015e08cc2c988cd00ce019400f80130aee239a057c0af0c61016e318805b015f0f4448e405b87f625942f1893107f602fc0668233119a01ac032801f002623fc1fd80bf019a08cc03580671c6a15242a780651a0638cc4b288cd120623e42bb800700b64084419882f0fce08f40c28129024602bc02e87b720b20a2c14780b508823ffa057c067047a0194681806b1c6a016c05880af01ca0a2c71887fb055e1e7c716840906d21eaa47fc5511a5605dc0a18df691f301ac03480671c5e154474c48f18466085446248e7828633f2462c06b00ce38dc2a88ec687f718c41fd83d711910fee4b280cd017e019c2bb88c507f644b4738817b215a3b4a462c0630b25230e12882bc8f3718147df47878eaa164a394c01f002616340a1463192f625944ae85c300c63e8c2e1824112ed17662da896487f701ac0338e571ea2151c7a2438d82f63b4a10bc38d0e7e033c066821707f50e361c68977042e00d44988749071a15c43a891e10b7625ec48e890300d2019495792a9113d153638b878722b10e3610b838d019e03344bb873f07f71d141f0438d842e24c44b2838d0bc61ca45b2438d92ca085c394871501a203343ad88991f5a0fec29f854d0e9e1d2c2ef838d126e24f46ec8ce9008624e449d869d0d1219fc2da84bd12690e361c087290eb6229441c806900ce01941f383e504120c741c68c488a9b15344814289851218da2a6c91d0e5215343ad889b103a24bc12888a5107201a403292a707c9153610b893087f71534066821712ca0fec4ae87490e521d6c44c8fad000e1c64068806b00ce16e431889190bb2239a318c0d1019a01ac033902512b623e42ecc4e716ba17722a6c9650e2e034406687510e96177c2dc88f122b218c2266ce571c8e359a1fdc2410eaa085c1fd84cd077a4b7c48a88e10e922342266c7510e96262a1fdc217017e033411989650e520344035806900ce019429f83fb0e9e1d2c4d6893d0bbe244446188e1042a001c71c8e9f1d9234cc69d814d0c5e11040bb80e50f36354a1fdc3fb0a7e) (ReplayFast.packedGroup 6 0xb4a5b2c03316c924463a68910815f1a24057412980d204a211fc755047d35b60ec8d7e99e71a2c88a45d38e92174a64bc68919e5323e0328f8a82330d8408c432781220c9a5f9c72f048d2cae1ab8b2a96bb369c5ae48b59d1e22d2404c017101108fe395823e97a71e3c84646698cd206225e6c09d17e52f165e28bd30b862f3206ec0dd057d29560ce8f7c88fb0fd43b74475862a19ec8a64291860e0a4221ec717087911be52a8fa308fa11d42378d7094ab29546478489090235ea647cf5f091e35b252acc971ec1276e38a871d191d26fe895843a841b26fc106821514a926fe4df89daa3b70c7428586eca3af3c94011504382a2410a16fcfeb05be36a286fc72524790a7e25690df0955093e14f824ea3a7479c3ac51cd8a121b5a32cc46d0cb1472e21688d48f8f09743e3459b8afa166a7bcc31d1a7535f618c82be8cb317cc32c8634992f35f47bc4c95992a325c3538c9c992b1a843518c94993f326c650869f193d472634b84b90856137a2a8c4fd0aa113ce3a6856a852313cc31982908c6f17ec35386368ba317440ff85ae8403080426080d919bb173466e42df89fa459c07f82dea38f17fc0848685885a4b122bdc6850cfe0c5436c45738ae62edc4f8857b17f9471602b8434a3870e941cc8140a38315ac086896aa37b0a0c80051b585ae093a74ace951c8205ec69f4317862e0a828d5c1ff07c1407680e8384a34f16e45114dcf8b96373a8a4c22b19cd448e34591488e13172c891461784ae21ac40e87090c2d1c162f88705246a1a028cfc583205546762ba8caaa3373dd487746638cc619845fc4ce7868a0ffa0bec17b02fa339a10cc1ed0431465e38e836106be10a49624e538bfe3c5434b9149001a090c02882ef1ca5464e2168d06997b01ac65e5189a24a118200cc019005604fa8c3c13b026605e28c1c05721e9460653789f5024e2c2221cc6a10871414e1d68376824711cc0914843a0a61394421517f83ca013c0f150b180aa01440f34123a162048a6a0c1131a814106115904099070e9464148e7876646ba2f2c35511ce17928bed15d04f6189285dc10f039535fe08781f50395323e8928464990b26541178eb499070a7466245c98b1242ea11aca891905073e0e782350b92199432f8c848b9308d42e48c8e8f271a346bf45c98c2208d42e444ef8f2613ba603c3b1180d3dce34782cf05f124ce2c4893284f304ec13c46c18276453a19ac78f066a1b026a8cf731cfa45742148d50a03324bc80c8d28a2f71ac43cd4da98f2e1a546d450f98d6e43e2852cca906f90e6e8528fb286f70d541cd813906f545e6105927ca2e7115c8b7c29d0c99410e3ae81850f62228a324c60708ba19227cbc3550736304279cc69b24393cce13688209b871a6c17d427984f2453a6dfc5d517f536de53981271619021e04390430b062ff216ec0910a0247fa0e9c1d31b8636dc16e8dbe8dbf1b7c7cb86e11e651b7e36f86e31e7131762de8c5c988f311c2e18c6298cb319455c8c7093f731e42df8c98912727ec44989f09afb3e8c2428d7c9a4f04047e741838306349a8b5c35b0266464232ec69f0cba1b9a312c6990c493dfe1d88f7e8a8b03a48244387870e15148124dada056229462688390d3a36b41f24d89883e36228b2c69d1899455e3478e3105ea1a74929488d911a06a28a9c68f059e1a1278ac4bd222d394e05680c301ea401416c4a759ca629d276dc68d0d36008a76cc76d09b2137c6acc0f50159302e34d8c0a8fb31a641388e1c85c3085c6ac42df863648020e9c1d31e2a0b8476d41d385c60b7c76c41cf839e1f640e98bf4a2a302e436c85030d0900060718000a29f0d5c1be511f8aea2e2a829c479223d0a3e147803720a545262ff86248f0b1e1439046438d1a44d231ec63d0c8543ee23690fa8aa31bcc29344498aa21122234c6450a0e11a20b8c20302e1450618d81f91e6144fe3aa8598a0a7414c02e438382fa0e0a89ec06501f20362899cff1238944c601b911f81ce017235fc78f01b21afc88f84fb0dfd3e8e7d18d7308f23da27d1c46d08e6362a610cc2118a331442c28fa2a25b0ddc8188055027d38ce2c18c1886a71a5419e83528abb02b426e45578aba155c39040dd81ba0b02693ceb51a4e05fc71948ff91fe2b3a891c53322d9059e0b387510ad144864e38a23024e2a7288ed2cf1abd009601282f88f3b1ac43ce511983fe0f0a885c251016d44262ee8e7f01b1441e0fd82329efb03ec7be48518e6221424b3c3470581169e2d385b512cd43c606480bd057a43c415f5105853a0afa879c1372455258e1cd917a8b4f169c4b14f178122023c877495f92be15d44b34de78d2e3c5a556c08b011e1a5491348ef8116023c913415782ae2ab200ec08b011a00740f0802791de16e44b34025802a009c879401d803a022c0148025002a009c09f8de7028543ce19e82809b771e3c3498dbaa1e309b41a650d98d1e43f2868c091011e4a1a859c7190e3a1922856c6971f1e10b477f50a58e3a188a851c6971c3912c638c84b09cff032c73f50998f2e4872849c78d1b69421e1ae8880a107032c0648091011e48da2d3c091011e02342d385b0a0ff023c04691929c571a5c7155079a342448426e506f84da301a832cb8f0b722932740ce8124d10bb6176830d078607fc06c50638b7229b25cfc4e109ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ec3a3929300d6019c034864f1c520e34468817f05fe1f920bfc06700ca3e6473a817f1b2d0bfe05d84eb0de623ac47d8747252601ac03380690c9e38a41c6857711a2142c2f88d0b0c9a1a7400380650a8e3eac2be8661113622846c88f0b1f02267c43b87af0cda0bfc37548d191ba234446b86610a8d1e2605d8931127e23722bbc06b00d21bcc27588fb1a161e24326438d80d6019c03486f309d623ec3a3864f1c52342c89d864d0176237c4c4857711e21e2489d80bb11be033405f806700ca39c46c88233071923c689d80bb11be24c406680bf11e225922bbc57712c923ee034806b0c9a034406780cd1d1a3e32433c27508f51bce27588eb0de623ac275886722761bce4d5806500d6001c4a784a9135202ec46c8931019a02fc4b28233042a160c2168ed5028a2672275c8eb000e01ac03284eb1d1e409c4a744eb91d602ec01a800700d6019447d895912b626b447084a909563f0437984c709d534de034806b1a6d256647580bb000e01ac034896520522564124894f0b0634de8b2864c89d7033405d80bf04662594475800712620854275858312ed13ae0358065243234c47638ecd1d560bfe27582fe91d723ac89d886790ce39b2475c8eb12ed24fe10a896491f740b41d9821691d702ec46680bb1262033405f806b12ca08cc2c1821524323b1c3178ed48c6715f410590428a1b01ac03284a8817700d41d280ba869f1cb41a743bb867a2fba05dc007017624fa1a7c69f23a502ee05d8251123a00d41d883bb069e14344b48977120625d4330901e8a1b00d41d880bb123a0d3c1dd8251122a3a3c4b48977120625b432b901e869f00d41d8825100d6019413889971262240c78792be8357196c4ce41458cc219544d540bb817624741a78977126223ac3988965042224c401a801f00260ec42868145063a06ac2b88d3a817702ec319833d0a1918ce05d834f12ee00d447d83b1122a240c747896d004611ec43f8968817700d41dd897725d2247405d86330e62240c4ba8d370eb2198432d89690fb225b269bc9311136229440e8839202e0fac0908d36817700d405d850c9e1f4be447d4dc3863a2fbe0558dc292bb06848dd4915842e01ac03386310b123c3c27347e58cc24a4c4c041ab819a02fc0338065046206aa319c3b100690d3e1dd80358c662334498921312ca24545f787ef12ca25748ce889b103a019c03280350352048409b89030c62405c1eb891c806b08240cd80351ba6240a01ac96512ba46744528839006a01a4032836707d6085c18e834f123a1f946bb4befa426259448a895d233a229441c893100ce01940d8820907cd24564b288bd019a02fc03580670b12139c48a8bef046204dc7d190351f69245603380650b1206c2461c13703510d3e034806700ca0e541a788c31af118ce3198173003e004c0a189148c67482c06780cd00d2019c032920f03063a5494c857124263f844bd83e11fb218cc4b64fe180ce01940c181730b2640d47f05213a41625da907c173241d48462be895c8c6718cc626511d80ce019488e520f819a02fc119520d8b1a161c02d520ba56a033c066807107c1482628589e0a40b01a403282bca4071a5490e4f878d3e1b9a2a3c06b00ce3e647c385471ce948061dd83b300b5342e03580690c0a1b0c68551ff8f261c6c8b651498be6195430a4e158afa40aa5adc22916b5327638f91e905ae0f0a646c0571c292fc61db914897df019403381ae96373f8c37a4b0384a2464a545c7251e36333a53ecb03158913c6016801f222a206441040019eae3d1c2788f471d723d3c72c80011ad129e653e8a790b8e2a2a58acbef191a2fc464e490f811a243a589cb13162a2c6a8fbc94b1ea547d63b583fe997302340ff91ed21752d863a8856b1c521c7c4494b338e5e2d82449cb331971021e0438892a3db1c848f4c53b23d133ee2e4853519f547a629c80309b2b03f41f9834c851b044c14642398e5a1a7c6ca8e2d12c2474c45082390f5e03b43734e2d8e5a38b2885c31d221530f67d48c3ca3cf2e1c532821117b14786347860d059a1a0282ec2cf20b9477e0e491d78a76047a8e5cfdd12e531de06080d50a4d2c5659185c71629313e6278c76979716fc2de8bca9f5f3e9c7d78d289a4b34947ee515b838a17340a341e1825e07828a6c5791581328629985689937073c7cc4c939936328432a8c92a2633cb482f4c9f8202149a64acc95193d44561cc90308133137404c84d8a1f709c431250f7897a190a848c7330b7e1dda80ed01d07cd2c762db8b1ca11b16e45904c6380fe16244c64a83950616dc631506f8d8644d24ddc5b513750bce04582f2982f0f9c848908a9743305c53b412793fa29dc0938b10963f2c7c51e4b7f96fe19945d04d259a4a38a2711c0c918ae388a82dc1cf1ea54106130826f0061388e3a8905a963f16dc58f4c178b6e305a5d4c3e7106220cc40e889d22b5295e52b85b9175138867118a30974f388453b4a858e3a0d8487b4a0d865a0cec884420d841a2e9c542820b14193e8e10b8f0e822f045c0b84b618e621cac5b04c73951231ca31bc7330c6d3e2e86691d68b931d342e4439b84ea0e6a7b0c3b7208111262788448893f1a4424f4f5f892244c24edc70f13b5154608085509aff1a6c8e54d7b89ca43ea324c74d0c9134ce1d8906e8f131e2469942d38c12) (ReplayFast.packedGroup 6 0x1d8a003c00f00420ee400f8013004201ac033899b0e86259403185bb0ade14cc0038908803f004c00780210f2a49141288069241a007c89c898a803f003c0108795248a493c4c18f05213a261c2a4898080270084007805d002648348d9401380ba019400780210f2a1c8c00f80130166020c7598f8b027d020e0108071010502ce00783f302fd01a601091b3001d0176032853f004216447e8805c80cb003c0108795019a085c3b2920d117901760108063209a259202dd201004100e62fd824a8043016c007838d0492008497083f51f150086010805d0072003c1c6805b03d2135c23e4021801e016c1fc8dd3007222f4216800f00b60fe419c806900ca004c010834e80bb004c393805b001e0ce40108725050201a403283ed057900e6007805b07da22f4235805b001e0ce4067806b00d2019c0328021028a3fa425480bb1ca239046848e591c9e10043178039017e034468582d91c962a544019059109a1edc22280b300b903467e0806b00d2016c0078347049203440678f8d0e9a164a05fc05b035626aa05dc06b117a019402d8145017612a42b884a70a16003c1cd846b068e0344067806901b635a46af8d611a7e18bc2008123084a0a4405f8fd90db235aa091c06500d234fc0358d61117a11ac1c681cd02a2052c0a78447108a212c3f5904f152a353c1e081b51a31036e03588bd00ca016c0a2850d01763fa42548571094e142c007839b0e4e0924034806702f605dc275842502a2151c74a8eef1dda37fc1fe82f100721dbc6dc84c901b6048c7784547817622f4007814507360194035850d1fd2129c28584a90ae205ec27584250296054402d814501761c9c45e846b001e0ce4067802107e60fd488e92991d7200e4200862f088e21143e68ea3219a0b62275c05b001e02fc7ec83f309d606ac75c442580b6003c1a3831d12562494494866108e102ee45e800f028a016c1a38249063a01ac03288df11ba109405d8731094e12a428585710dda47943ab40bb8492237c46480bf201a404405d450d84a248120a2c50d0ae2004c124801f028622f402d800f067201a40328021057a094414081451d660ff484a4145801e092446f88c71aee0512286c50d1179051646483d1201a051205dc0bb028b003c034805b068e09240358ea5028913ae02d800f068e26c44d389b30a9226aa212c24900b6003c1a388dd075601a40328661057a09d446b44078afa410a1a7c281057906ae13a800f068e101c1a781ab080f195c33089a88493003c12483ad01990d3e007834704ea268a124c8bd122a0f2c007405b80b6003c0348065076e0afa02dc06900ca0afc4bb806500d20aec0bf805b0ae20944007839f120635dc48e405b80ca01a415d805b1c8a4a5412440cd819a0e32170c79723310a3e68f83fe84bf09444b04249801e3fd4170863082ff003c034806507560afa0a2c8df11ba238467b88d881cb1a4c84c40cd801e019c0328227118502fe1e8800e81774844466408392ca018c2dd8ff7207500d634f90e6801f02ec466800f010624c40bf80bb006a033405f801f12ca08cc10a814511560a3c0bf80e50ae224c4034806512da1cb4124414580ca097c4b6862f0289097e0358065253a34aa0a2cd351bf9003e041828f0eaa039405d80071262033405f806b00d201944b28233042a3a6469081771be6051474d800f1d2e00e420090031085003e06680bb017e08cc03480651a4201ac74c828f0eaa039401a8007003e3924750859311560d9c29f8e89006e3d7c3fe88430f72195c00787f504bd051606680bb017e08cc03480651a4201ac74c828f117a05fc0728007093a3a8474b803908020d3c3dc883d0a3e1d542128657028a26a21a7c0cd017602fc1198069117a039424e8e971d4201946908cbf071a001c0678b65226e36ac749910f09962be41a642ff8cb60d3a041c06900ce020c05d80cd017e4a6c1198e2e8107020c0bf896c810724c449f80bb019a02fc0358067010608cc71a40838176033405f862f0466020a147c8bd01ca0a3c17f438d8fde25920bfc8bd02fe0bfe07280bb006a016c1d9859282ff05fc072828f8b0e25da0bfc17f01ca15c403580690c9a1a741478e8f05fe344c6f485bb008625ea17fc06900d6193434e8c4d13150a3e034806b0ae20bfc3a3864f0be24a4c147896885ff01a4035864d0d3a03440678f8d0e9e1d344908faf13150a3e2b882ff00d201ac326869d12ea19843ae889b114221ac3d7828e85ff001c69b894312b640d42ec8944851f01ac03286610c2a3ec437342499ef20aea0bfc0e50eaa02ec80140e589d623ac05d800700d601a403380650de6193434e88fb1a161d1c949864f1c520e340bf84ab049225544a18951129a15f43978661102239cc7868d9323a60544072828e82ff0e34035806700d21bcc27588fb0e8e193c7148d0b2526193434e800700ca142c0bf82ff080e250c4c289810fca12a4373841f19d5101e05d806b00ca1cbc203824911b6235c25486611d05101e2858fab11421ebc373866112d10bfe05d80cd017e23744c387890afa08cc462417f8aee0e34035806700d21bcc47584eb11f61d1c3278e290be2342c949864d0d3a02ec003806511a205fc4aa8987135e12a47d5857d098e226c7388f0b1f023e4443b8151080e19bc838904a82ff15dc05d84eb0de6)) (q (ReplayFast.packedGroup 6 0x2ee4107825b0d3625545de425b84b60cfc53085b917ad0cfe16788070f3643641fc425b91421ebc44d886b0d461ef48858cee820302bc4a8889b10d62ee412d81011779096e107895917720cfc167868f1f1e092412d825112fa240a3d6c2510e790cfe86c833e8ca30d5c1d591ae867f1a3c167879b067e0fe636286ec84b70fe434e882a841f2cfc12d894712b2083c74f892a841f1cc48458899114a3eb441288390f5a19444ab8953170e2bec5328d29204a21a469183e707ca13d40f9820f10f919465be908b114a20e444c88251f5a226c40e87311a5240946cd91a9182e0f9434e84f50ca207bc80f90170bb6075c4748e6e8f5b2f843d68b82928f2df4764825b12b22efc84588a5107220ac34e86a30d42305c1f28323156e251c10583fd13c5251e530879b14c51eb6845882b114a1a7435186a110722f745ef83e50f360c8c55e465192f63cac54d425b929e2ee44ac8b3f015e096c764908b11323eb444d8877103a070c76290250b76456431686510e3e0b0c257905f228a07e4222917f0242001c192d0171615096e76481cd16fa422c44c88251f5a1cc4694902509ea096c5e88af3128e366c80f87ad1a46176c60b832503da3e2212dcbbf15e2422c44c8fad1e06209444d881d0e6225f43d690171a46305c12d832502ea354a4bdcaf70f362c2a4a7cec912b22df44a7908a87f30d5c13c83f8929f229441c83e5063a253c4bbc26d17dd0fe68b881bf07f125d61288dc292db070c1ab808312d3081c82f49658d2646124b0c6b1230911760a3853308ba44ba4adc4c30cfd159e5e285bf0b8e2f1a22ec5991b9a15b42b3845d234125660578bc292ab1a8410b4663815e2f943318bf692a31d648458731168d253e5df8b7d1e562ada4a6c6c50d8e03620acc6c502b213fc89a49458b6a29724a1c3b705bd250634988b4927f1acc37c493b863a02da498c20b0b8124ae52f85b917a924a6196833b01b10c66061831901020aea492c0c31f9924866bb873104a2370c69d491da3b63e7248cc92f202e094409089149107220c7554915a376398c5f747798ef22c2a487c2bd121e0ae2026c2bd05720134487c0f9010124261878d7c92072bf442c8af691f70ae489e82bc888b07fc7ae40af879602ba198c0ad09b5097e00c837c815f11142b8913b088a097c5db894b015e0cc2222c25f0f1e11143918bb71f160cc2222cbb706622ee45e0825f088a2bc41eb8b3f1bbe35dc55b88f184a20eea475c78f2345001e0038c9c91c3001c48748df800e2d8246ec0071971236e00391ec91b3001c8f44893800e224a46bc00719f523460038a8a919b001c82048c9800e2832463c0071c45231600391309187001c5424201800e080245ec00722810b7e00382de9157001c6e04885800e465a440c007214921b6003917c85bb001c16e484d800e35020bcc00702f1064600381909097001c8c34845800e24ea2f2c0070bc9210e00390f8907b001c8334819800e44ca204c00708111afe00386be85db001c1764803800e33223fec00722b91fbe00391088fd7001c66747e5800e3dda3eac00718911f360038ce08f73001c798423d800e08f2208c00708211ede00389188f13001c6a84765800e2de2389c00719651bce0038db284ff001c13f46ed800e381a374c007195119b60038c56864f001c193464f800e343a19bc007066d18c6003886c8c5f001c79645e3800e38aa214c0070851176600392628b4b001c8554587800e47aa2bbc0070fa9151e00390a88a27001c85a450d800e2062275c0071fbd135e00390b6888f001c7e140d9800e0362018c007006102be003869307b2174c3c78f8b1b4e1c4c387888107b6036429180a1207a137420684c5086a02bc1e08c8c888b097c349878f2439109634a88b48313062426e414b84a2052a12fcb7d176e0cc42008007176e2efc5dc89411782198412f899315e237dc4be8ab704a2242476d80ab17de070c17c8309219e310a12fcbbf178219845db8c2113c608543ae889b114a21ac41c85c1156e02ac0808bbd013e3dcc12f8bba820349a4914841f04a2040220cc2110b8110063c687231f150ff61ab83b1235d0fe605d8fbe87eb0cc45db43a984a248a21c6c69b1fe90d3e00380ab23763e7457c823d03cd0d0e161831d08610cc62dc8a5885e31c9c1aa918885231e3c901424b8d360662124c69b01560be210bc7af1c021ba2080cf9d15f22fbc0808d5c83c3001c2ff84bd222e0b5c0d591e9036b10cc67941ab800e45d40e4916d097a1a241e0919b0d063f7c291809d09b905fe1b2815d23bd053e6ea80f30699052e1d88fe88247048c1e09174828b142486141238d1a12f478a86830c0a43b2068d16d0e36034206dc88521cd034625e8f15078216ba067c00723d2178c01840cd8ca2144c33b862c817f08444f440bb800e3dd2059c13100d5027e361879a810709e4010406b800e0ea2034c00704c621b430591ec80cf027c82e40658d1a1372031c68f0edd01760df81e080b70b2c055805b081e10642d2405b800e00c41e08e768043001c3169159059647a200fc007027632ba009c00701562fbc19883432376079c487851b181612dc280914f0311003e08090a6800f003c010879500c616ec45e8ff700b6001c10b920d0ec9001e01080630b7622f47fb805b000e003c3ca83770e32) (ReplayFast.packedGroup 6 0xf5414a82df202a45a4229805702d621342958c6903563c42331c583042a455481545cd819a195c3328bba8a8f169c34a85470e050f3660685b714d90e861e683cf0742169c27e80d91ec203ec83545698cbe32222afcc4f18c111862998cdc8887059c1ca43b581823a4216fc51d0a4a0362126c24d183105ae1e983d501b1059e1aa838b02d604341bc409d89ba16ac04e88d8819b1d3c03685a7053a11844888c83019a0e7c1a3844305be0ae4882804b0cda0a041ca86090abe254c07b91f521b903361da86e1134e03341da846119063142066c06d0b4e25041b380cd076a26243a7829d08c201b41da916502ce25cc4d1879d0b6a2dfc38d8f1e819b0ed433185cd019a059e2dd8240819b01b42308c830eaa166414e864d08be25cc387871b12221d3c2d3856902ce0594455838b019a323c15c46b98dfa3f1415d46638d3a31342e6455f8e36157c75245cd876a261a258c059200d0ed603684610e9e0a742d3845722e61b4c2cb869d0d721af437084b10b760ed406c807d0a4a12ac2b880431622169c06c807d00da149425585710cc62e6a1dac5cd0769198e03685a701b222ac03e85250576129c12889390146379408144b1a2e61af44a9871b053a1b4c22b85a719962fec3ea80d9115601e429282bb00b2129a230c06d08c2198c2584937981215f44fe46d38d7611543264663853a1d3c2d3839f068e0b7c557910500961b4c49b866301ee16741404937873e0d1c8828aaf00960a743a785a713020f3c03d8179079a24dc06c46d380960e7c14e874f062601fc22186630501118614e874f0b4e1ae436983df07ba192c32686070a0a118429580d8934f2bc43328b06896312c44d386e11609269e25889a713521b842dc8a3293531f9c58049a7924612c44d386e11645269e25889a70dc23af24d3c7e71621268e5d28665170112c62588b8b134612c44918b8e93472e6c258c4b11346269c5ff86651765269e4918e42934712c44c3cbc30cca30b2258c4b10eaa021c0368987116f40ac4528839116e31324c3c4b11846302465588a5107240844fe44b1930e12c44cfcb910cca2df24c4cb890cca2eba258c06d074a01fc71c9105067a0d242588a57171e248c2dc8a4e930f01b43aa89871296261c3aa858f1311261e1d2829d00fe38e488282bd019a0c7419e834904a215c41f284b1106220741b88121130d198e015835f0cc60e524c6c51f0df926261d28cc3053a1d3c4c085a7019a01dc0bc86711d4a0d7489240cd853a441415e831d04a203324c3d1cf036512c63a7835d07aa008c2c3868902b101b603684b113351c361cf85a702c2162403f83cd1ec2263411180d908a634e4289901489630f14258806d0cc21b3e60f85b914e512c6258898900d912c60368661053a261c22b84b115b245cc4a9871b0e1a169c4fc8c1f172e3d94940899f233e30fc3678dbf05d6036432781c100fa129c2178190933f229441c9020933b16dc636498780da261c4cdc6611c8d264e2da8c6c930f01b44c389898cc219945df4987930e01b433085b9183d261e4c3806d0cc22624539829d00da19843a789930d3a192c38d8c1f0ee2262c4318ab90481264e626898b9316314c2be8a0e9317160c2ba8a048d9b1b3415e498980da19844c48a8714f60f5c4918a98931301b433089870eaa0e9403f829d057a1d3c4c085a70626233461e829d0e9e008c30291650c95261e036866107ae30fa4c2c07f074a169c4c082bd103200c489284a8930715f44f9498186c2346a4bdc7991f1501b60368c1890674a141fd48098382475a3f3c74f0daa0d542d3911509e20e64410829d0a1a0e544888d8280db30a4036865b184a1b861cc88088cc70f3c0b541878c9e129a066cfa507c901b61e2806d0cb60e9406686e1175503361eb866700da0e941b781870cce1d543f380cd0cc51f9e6168983042a26020c3cb8307ae25ea036c06d030d1b8650a86e107ae3222370c5830199061e32d8c24819b40ac4528839189a1b841f2406d8cce03345dc874f06ba0a741ca814907ae25ec1b7829d130208544c18b29204247ec41982510fce0af403681869307313481586e12135260650b8923189a280c34e917292f72ebc4c089d922e6160c8b240cd853a199c3aa8cc512f60f5c14e8cc50e9e0d741ca815b0eaa1e641ea83d3129e169c189807f220a0af4466834d004603142ef80cd13ce248c2da8c4493032ebc4918b9c92f7198c4918bc890133fa41398f330e4e0d742d3874f053a0e54404806b02f2449475246cd8d9a0c4c14e874f00f201f4336839507ba446a366c4550d9a45ba221c3550896110c086839492af04646d74953853a41a24a8c29504c60af21bdc27306f5170e2e185750085110e3188442929f418c60c4947815e2f948428f0304222f245e791ef14bd0406764810092570eac6e983571ff2098c13986510e4e2134474819110961814098886891d3213473c425b8a6a0642080c25b12b204045dc8ab709a22bc212dc25b015e254444d8101177223a4107490391323eb48d448e986ae21ac474905304a248a45de48e9804621a61ab8ff90756201e1398ffd1ba60cfe087813e84b72efc1fa820f015e25644a888a10f5e2ee4395868d20fe0d5c7fc83ab04a2374c8f9850d083e038425d869d1a1a1362080cbbf020202bc4ac89511142))) (q (q (ReplayFast.packedGroup 6 0x11a6618865f085a2efa22fc06d19e611ec13b868b1cfa17fc0da804d0e4a169c3a7829d02b2212424b840b0cda19c44c289f8871301341f681b5183e30fc61b8cdf07111046253841309b10fb6026806d0e9e0a7478988490a0e249a1c4c5c318090c661cc821384ea3fa20dac06d009a06d41f6827504262c3432d8b08842701b40268389042606d418c865b1cca30d462686a1185d0c66026806d0712084c1d083ed04ca09d41288319036a169c34b88c30f120594618872d13f233540908db7183e20247b243ed8632464c03643a1983e160c4fc43898ea21c942d3868b08f633cc1d08e7d06ba2062109c161074a1d4403687250b4e084c13b8265063201fc72a85890362213446f92310722113c0fd866d118e17746eb85130c3a12b218cc04d00da06d418c865b0cce2eea18ccc310cbe2efa109c161074a013403687250eaa084c03f870d0b120fb415e81b10f320a647bd8fca842701b434b806d0426258c098838884270e940b0806d0c4201340da89a90ae2180473e85a7063200c4208821308be197c5ec8bf70ec22f4222fcc9918da27ec120441180da188438e8ad905320e940b0804d036a26a42b887250b4e4a048ad880101b216ec03d824105822bfc07e80f308fa322c02e8989024230d45d4865f0cb6479a18cc6270e4a1d5403b8057058206a41f990c48427196c3338213189a2fb20dac7510e4a169c2fe829d1e26254c424891108be31040da8411087a1a2c18c86d6887b09dc132803086330c3c83b84b1063110462d38e1d1cfa09dc01841b58ea20a74424845f1e26169c1d28845036a249a17ec62b0b760bf2146c57f183d0136026806d0eaa0a321f6c07f074a0b021d0c7250bfe31020e8cde11d0a074476943918b1240da1c5cc230aea3022170d11f171d0a362d388850d2210b467c86852326147c38a878909b20a3425684a505660a9c76e8412851b10b4348851f19f2464c6798a0b11aa1a141b782ab09b2169c3c482e10e36221439285930716332c095828c87173fec2ac8b4086df1a4427042e18d0a180438a851f232610b403f83a522d2265c4c08589054611a437e42ab815a418470b415b8ea23bd20abc79707da3afc626404d93061d54036810902b60aac1d089e514160b84117804d2386140c0ab838b19f9055e34882b301020ab415a862708f631a435c404d93060e8403686911cfa282c20887550212056c15582e1045e27942d3843d022a043402682710a06125402391f90562055c29186fd0d3a31a46428eb500860dbc4dc8a78809b01b434886270722013221ec06d0d2239f4505841106c21d54084815b13060aac170822f07422794275827504e205042818b2f008e0ac4153843d023e0f047078dc72241140e4f1865f13e910462d3841089d73fa403686910c42056c38e871b07121d540848141023e072447942e19416169c1cf834705c2148c0408e39079e268a24acd651c1e060475a43a18556260c3aa806d02121a442d38e7d14160e840b2841180621ff421592c48743282c3488e7d0e4a169c4d488df258a102c24a43898b4e189c21585e28557056c89f428d8ea2076a0adc75500da042434885a711a2163c30f842b086619b473e83a50062056c1558389051a06bc0d6807b054e223c21e811e851b1d5403682ab0c3e10cc21585a70cda1044084828d114e140c03d82b107421bf427585ad11e5140e3aa806d0212187c21986910b4e10ac468858f07120aac1388e7d0062056c1d289831c7206c444483a1117a1bf426e85030db60dbc47943a180da0aac3aa861f086610ac2d381090cda1044453828d112d0e263488797068e0e241d08702855701b430f84330856169c3488e7d0062056c1d2866d08221d54468858f0212188424f8715130226ac03d82ab135e473c0d649af8eaa1a44310871b086604242d388a7112e1bf427589ad9a0623ca4d5c2c1036222f61a491ce912f131c2d888f28f871f0c2d38feb117a36a230fc75511a201b4348858f0b4e341c30f871511aa225c1d287fd1302056c14c82a7036206bc44481f913461382468c06d130605843aa81090d221c942d388d113524b1421584331cfa125446f49a98c023492468c06d13061d443aa81090d22169c4d4842b086619b473e8ad900620a6429b8495140e081c4d189ab0a1235242ff88d093571a442d386fd069222ac19e8501013112568d0849519da0d2419e80989353260c03686910eaa169c683861f19e61c6c38e860115b20a641518ced140e081c4d186fd0a1235224d1c5230a3603624c4cbb10cbe2e224c1c989130601b2118c0c501aa08c24c4c06d10c241b402c85a7085619b402c85fd0e4a169c1328892930721842fe842b0ce125ce8078b8c8dc3260c5ff457d980215f44fa406d87ae01b2331c5b5181d17368078c4088a722ac15d406d8b9a30642e68c2d0b9a01b44918bfe86df23648b684bd019b0ed404c406d8b9a30642e6806d06de033403686630e5a17343ad88a5107240844f940cd8b9a1b82036c6630cbe1734066806d08a62ee2370c3c51721198e2e680cd184917360668657186a195c0668c1b0b9a195c06686e10cc627d2370c657078a03345c945cd8cae03342e68c348da723642d945cd819a195c60d85cd00da03342298657019a248c6004453874a01fc71c85a70ea205842c48e55198a) (ReplayFast.packedGroup 6 0x477a1b7c6571835014628f9193085a01441b742ab9b5a4192028c05105551a2e71989f28217008c085454b8c5609cc131854a8cbf029c5f4464b88c214cc5a08ec28c7f14a40ab462b86ee0dfc09d86e88a831d3422b85970a82193415285a70c9242cc00f837c8a97007c37483788a83169c32490b3003e0de2275c207040615b218fc42708a2129a085c5a70d2622d45d3804d063e419447981570a3e336c3aa85a71b5a15c408580870e9a115c8448533250201f42b5896b02c60362085c31f009a055c2d38693116a042c1d884ea89e71d3422b853303b60d2e0e3834a823b1d3422b8597146e3734279811d0ad913ae2d383571fd2374c1c18ffd021e1af414d8f670c610e0e1ab8fe923563ff218fc10b02ae16741d581f910d20d1c3cb85a700fe2fc415f829b05be13ac06c425f86b2097a085c15719f2388402681570b4e1a4c45a85290a9623b45208a7714da29c45118a4d06a217d412b8ddf113e35e495f885120320da418f85410d56042c1c1454b809a169c34988b50b722d3439883510c5624bc6bb881b0ae220944a78c1d158a308c44f85f50a06348c3d5854b17f918ae2dc87cf129d177668384330e25176e34a835304da0cf47cf82fb05760ae41d880468b3f1cbc3988b5e82af055c2ed859f0bb6055c3aa85dd1776195c2e18bb88bbb0fd42edc1570cce197c61885db02ae177432f8665184a189e19e861f84e22fba2eec1570cbe16a22edc02307ea197c0ab80230b51170e6c681088b3f2eec32d8bbe89d71aec37e447f84ea301a23bc4771ac611fc7a0446998d616f462c415782ae1f6427581571bce11a43338b0d009a2d543988157214609444978823114a462c60f454587ca4aac8d4446982ae41b413a84690eaa252c234815720da09443aa85a70fca0424026874d0ae21d546c08ee70ffe41541b485bb02923284479446982ae41b413a815720da1d542d387e504a204240268468897f2c446bb8b5888d3116c6bb8e2088b72d342dc8a40884b3ff40ff834a838b11a43f5417591e623640e285b082af055c05786650cce30a40ba8157884a055c4c38bff12463062212c66502ae261c5d98923176d0db62ce83ab165621a2120c3571fd209047fe43378cca0fd2120c5a7075a0d5c1bb8dd300aa04c40bc87970b3a0d1c03583371ada14e422d84bf0d76107437d84d30df907be2d3842482af055c05786670cca30a40ab81758b4e25020abc36d02ae05d43aa83fd184105d64c38157009a167c0ba8b43065609020bac59f02ae0db416d804d0eaa199c0f78b1516e626944d08fa711323eb43288bad1f5e4094356817483df07bc0ab872706da1d3402687550b4e15122cfc1ef02ae1c9c1b6874d009a1d542d386650202151634a835704da0cf41a9914f05f60b2c0278047109a23a415d863f0b324702195c5a7125509065c1902b113209047d685bb23c6251c5ea41ef86da0ff40ab41759f4e229441c8faf09ea478c1f281ef0a89055e4c3832b18a20cac1b6804d0eaa167c2e185dd2056226c40e8899104a27cc583815702ea267a2cfc32b06da01343aa8665020240ac44d8899103a20942cf89a713c6055c5be8175a02e348c0ba91e28657261c1b6832b0c3e176c2cf86651cba2eda2edc04d0eaa19940808a010b4e250a2cfc665009a2cfa195c17306da0b6c29f804d0b3e176c2ee902b11362264452881d1f5a209441c8627041e199c1958bac8c4f167c1b685dd2056229441c8899104a3eb444d881d02e60b6c29f86dd0c4e0cae8128faf09ea478c1f281ef01d20c0419588170fba18ac486890b209118ae80b81551a45189e1b6859f0bb62e422eec04d169d176e026875502ae170e08086671851167e1b682db0c5201343aa86610cca04040ab902b1136226445288771f5a20e459f899f1f5e409427a91e307ca03a4180832b1026213c357914b205622647d690251f5e13d4452883923c60f940f780e91c4a2524824432790ca0c9c5ae41578d2a055c3e1436d8b3e31442cf836d0b4e1774495804d169e27cc4cf91e3042a30622cfc36d0ab3169c1d8872706ae3fa46e9826304e604c40bc88e886db261c1b68c5106da18a42ac859f0bb6170c57a459f8ab2167c4d345db8cce1564626869d0b86259459345c3809a15648158899104a09042dd8c4d0d3a1d343aa8b4f0bb60d4414187b30c9605242cc8fdc8ab319942e1436d86da156430fcef317711566332855886db05cc31485dd009a269c1b68b4e8bbb199427545c3809a40ac44d881d134e2cfc58b8ab68b3f01343958b4f06a240e45c8836d23c605d43d94559809a1d5459f90550ae22adc281c35104ae2c5c80c889f06d2206c34e85bb029220948de91ca89d7008c1fa436da05622644128fad1136207429f83511aee0db469490251a4640040f981550fbe214a19bc3ad07921bb4115833689631804234404d87ae013224bc0c5069911a621591d888bf2e3409f43ed80a201540f441b58eca07a2036ce650cb60e82026c04d0cce196c0da806d07da33cc22f842d1775117e2ff845f19e50fb6026865b07da30d461786a1036a196c60085c31835117e3a7829d1092102c67c8670871304bc404404d836a013403687250b4e0e242ff868b08f633cc73e827708be30fc6028e1511320d74234874f11b6167c609445f80da0e24679804d08be)) (q (ReplayFast.packedGroup 6 0x265222ec3d70796117236dc27300ae0dfa22ec45d028e0d5c83f80230db60ec4059839d805e00b400d860707391b6e011870d0e5e1cc436d8f288e1b005c37d8023015e1d5c45087af20ca1c342dc85111f42288a386c0170eae229441c802313e22b144988a6a8df71d544a546e3969616dc52046db8b72290a36bcae10b7228a222ec559028e1172369c3570d771c9c87a918304e6453a22ec755004623cc2e5845c828f005c0a3874f06aa0a741898399072a1aec36986d700fe0dec4c08951006243c4225818f12be3d4a36bc3550e9e0e6414e83950406059a369c3550e9e0e6414e8395062605948b98927019601aa35dc3d7028d129e27e84a68d732cdc8508b58828f008c0a346af969a273459b8ba31551051e0a383ab20fe0d5c4348fe91ba602cc7fe83c90262165c0e545258b263d4a0a3c425028e149231dca7712622b422a0c3e50dc63eba292c3570e4e005c3aa822f08b623cc832873109e61d640438593114a3b5441c89951206399c1f2832315c1051e2128357002e1d5411788f320ca051c04385931daa14947ca85ed13e2082c53545258a32148422bc3db07b2161a0a3c74708ae14cc0a3442586ae41fc1d880b31fd200bc016801b0c0e1144212839d86ae3fa47fe907f0e4e1d1c46d83db03950c7e4038fe882bb0ec4374854080db1944011404385363c048e68ec2802f010c32d806d009a2d44292806d002e0bba0abc2c3251901b603680430cb6198400b815702ba18ec612415d82ba0c7c03687310086196c3308157009a0e7403f8b07184a35dc5f3875b04a2048418a88a51072192c5c889150045192e1db822711190e760ae831f00da1cc4021865b0cc2055c0268c250eb622647d68b07183227cc6138351228e0e745ff84570e9a192c2dd85cb1e3a30b21cec8252025057603680430cc2005c0ab815d073a18ee369868a873b1abc0ae806d008619840ab85a7063e30644f991470b2e152c1d5839d1721165e3038451084e14e466b43898d423eba0aec06d0086196c3308c2480db055c67c815700da01fc021865b0c760c7c2d38597085a1a5c8ec85710f121c7430090d702ba306c1c4866280db18ec0ab80170086196c0368597a32609446bb8b088087005c026804316a907e60fc83151c99010e0ab80170086165c72686d3002e1ae436b831f0b2e1cc43ad86bb1136082440e8b0d172e30a44908a088daf010c18f822702ae005c2cb8e4d0d761b4e18a81f88d77005c18f85970d721cc43ad889b103a2c346148ea7162e04848dd8acc8d73010c357c31f0c8b34cc011459782ae0c7c6bf8022821716241d8807f22d240540858cbd0a831edc015806a8a1f09d431e83b106ed061664886571931010e2cb801702ae19141d082ef1852307c32b8c311eca010c5868be71aee377c0908251159a2fbc055824923760ce4184833b03ce2dec4704043874201340c2874d08ae1504325869d0b76172c0218c3e830b0e843aa89f91f4e228c3d88c1f0b2630140a886af07562e5c10a850f03091abe02685a70a96166c016816c8d5b1a9c7d74645802e0e840ab804d16aa18ec5868b031aed18f638e835906b610a4894463b82ae18a613a91928c2716dc5b445d58b72283a2cbc0170d9d153e0d882f502e102ce1d880b31ba513ee27d84fd24dd151e1398139231d1126224865b1519149667c81568a3b2d342c189cc89db2d342ba8b4889cf31d432b8c78828f172c480814688932a4c32b8a8e863f005c0ab84490d9e33e418f44bf809a2dcc32b8b7488931b3c32d85a8862b1d3418a431f8cc2253a18ac4570b4e24cc2cb8427085e00c40ae88d685eb06cc08681b085df01345aa8661169d07e67d486610499025e0ff8fe6802f01440ab8097002e07be28f8c0b067a3fbc21886fd1c121e3c85c401782ae025c028851f1f3a109c02681ef1b52169c19e8bef002e2332076c5d521a9005e0168017037e0d9446283c303f203b20c4cd671f3e0bd20b1c4991e0d03b617781e4812f01440ab804d012e030c06080c50a4a151c6d4878f07c1025e026809701aa035c028869502ae2f4c28e8da907c1025e02881571afe025c3c78fee812f055c3aa85a70312147c04b857106de021c56e8cdb0e9a115c213842f01b2165c01881630a9d025e028833d02ae14a40c4851f0dfa1a747f7876b045e1a5423585a7063e0d4c13690b9062a0bec31480d9015207ac1ab914f027e081c087802d021a044c04b863b0c7a136415d8c4d094226547698e371d563b3c74e8ec709da11240769290863f01340ab8051067a147c37e869d063e094462684be863f06240a0804d02ae01442948755077a0cf428f86fd0d3a08bc1608c4d132a32146fa8e8b094249dc3098eae838f071c3694195838e081c2d7418980a20cf40ab851f0dfa352402881570a3e01fc7bf86950b4e0c7c66d80d9032a09bc3179119040e0bbc0c4419582ae147c03f831f00a20cf437e86950b4e491c15d82fb052e191405490150c5e00c40d0819523be23ca18fc51f063d057e0af820709cd18fe0ae88b880a301443c781570b4e1a4c3e48bd307b622aa2cfc72d0b3d16fe62385bf199910468b4807f0b121042028c02300a10dbe73286570d15042e2c4897080a3042c0ab80510d5a055c08580510c7e013422d90651cce0dbc4a746ad986a195c61646ab86ca) (q (ReplayFast.packedGroup 6 0xe745f9843f04b2094c354863905161fec3cf852f029a154a11ccb3f16922d4466c8b54846f2ba45a78df715510606924869904ea177201eceeb17de00f415482371e1900ae0158fa711421ebc3aa81510b2a005c04a801d048e08e40c08334848f091c04a801d1f4e22647d68151002e1a4c39387550b2a08bc76a876f0f1e265478c85a8848f008c04a826d0d2a0cf417d8bef048302a44798f3906ae453c3c7824083df17ec01a869f156e091c56040958eaa02540a8c02b051200740a8845b16a2005c2cf875711421ebc0f78b55006a0d0c554425d902217d42108e8083131f6413886030d32002412e818905430c2c150415182a200ac7d388a10f5e005c144801d0a4a08e22cdc69f042d0b7e13a92490d320b7a0fbcfa7113621dc39881f68473301460080351c5a0bfc11c8ac08a4b0a240a8801d03de299c143c5b917f907de00b81f682a300ac7d388a10f5e005c144801d02a20a1c19a4495863a094440a433593ea27e401a8e2d05fe271c11cc2c3063a08e20f7c1ef00450a1e4fa828706533f5c4db42df8c7a0ca2143cfa7119e22647d68f19004627f434a833d0f1e0f6c19a82df0e0507de40885f51d021084011415182a2005c3c3898f1ce506363488fc880572cdc5c589d5002e00ac3aa859503030544143816f9ce605bc0c689c503ee389c6c981811da90a1e14389c50b3500ae0158b36886f09d43488329a24e1c4a144c0170eaa0ef4292402b971600ac00e89d50eaa005c1de8151131e3962015c02b171508e6136881480571d542c98289005618a43aa8593002e2e4c5cb82390d3e05447cd8e7301720f6c0b74239802e277411c89d88513005c3aa83bd1ea50a1e2cd816f132207dc24a425da1963d4a015c0170eaa164c7a983bd0056097473983291715097613a85a30e3a06341be402b802e2ce43ab889b10d62e4c015841f24d22e42015c7550b262e2c00b87551ea60ef47b68b390eae2284437828904ba17ec1438437082618d47c9866b1e4200ac739832982a22752143c51f094909761b386dd05b609b419e83531dd63cdc7cf804506523c3440b828704b913ce27987568cbb16dc59d42898bf61aa41444659884249a2315c41f080d0d0e716834305fd05b648c8b0a805705b40b7802b01a60b6230ac69f0cb21972059c357016504063aa81008c0f0e644a84021a4860082041d2430105178e25885e2861b0c346ca45f781fe441a1c7c0af17c9045e1c78116870f1cd41c345e584862dc22bec7270bc915661aa912c85db022c17642018a660802183c57d1865000e183800286970d2c5674545a49221b201cc739007109fe13f862a89e7226c43b886b084b17d493492290843107c1288407849219cc57c439d884217dc30a4095877a005c04a43639e7e3d1c2368f4e86972adc2bf8ac4856f0eac2fe827522521d7c02b9100818f264479a816c810b005c60e8b5313ee0854203405b837e18c200ec01d07fa016a02fc29b065a0ada02dc01d04da1c9c3aa907f06ae19448a7805f0d8209247928bef1096016c19e87210e8e1e6202fc01d0d3609b48a7865106ae41fc79982db0e4e005c3aa825f06961b7419e80c705f608bc054813f06c6043c08680870b26417c7438ed51ce63cdc0f58207010a2654074805f1f32411427a887c869700741368f33002e0aac1a5436d8d36028c44542aba29e1b3c479845b1e721cc4155813f0f06340a1a5c01d0ca21d541a543638e9a04fc474884d021e043482f820706c63f721a5c7991e710aae34d80a900ae0bec270831d2411090609f810f12d2340a0edc20b07cd026e88c83e0807b0b6c0e680ab1bc600f43e3809a82cf021c7a9411da116255445040c78d2a2ab445a401d9bce007204ac5951ea5007600e854502cd007604a801d0762090400e83b1012a41fc1ab855901663fa4483802f005a006c3038ffd084a0e741c180d301ae1af414d81cb1bb623642ef85aa803b02541b680950e4e005c3aa801d06ae008c063822f08b623cc3ae8693113222d43b78fad023a164c7a98ed5132a0aac812851f0a361bbc2dd83f503b61c5c2d585ad1fc60d2a0edc3570e4e1b4c8c4878b1df50476011822f0e9a14cc27981db0e42166438640c7804615c4043811d1841007605e80c704660072325c07f0c951bee539917913f116165b485b516dd025604a854180461b3a04ac0950a8215161cc8fe920fe0e64818826306aa1d3c14e898106f61b54393817911ba28da2a0c1670129117655a907f00d5059e1aa874f07320a741ca820320fe3fa40b3814786aa1d3c1cc829d072a1c9c0b28ab50c61025622e8147002e1d540808545166616143b080951b8a1bec3ab89031dd102563b083b11666005c83f835701663fa41c18907005a3ff406981cb0a7202543ab88991f5a12e42d585bb1e3a15045a9409593fe453404a8a528ec32ccc3b043a98752301a3b0c3b1002e3fa412887610eae226c4358c3b245230b23b0c57918111ae62db8b6a8b0b15140a3845d13ca008c43485850ec2116a2a2c559028e1d54080845d002e41fc49585450b0a1d8435c8b528ec3005c92f872b1206150600b925f114a20e445087af172a2b2c2a08fa08b0b2d6400b87310eae229441c802313fa18ec5cd45458b0a2b5456989fd13aa0c8c39585448d731ae4554470d9b9a3f742dd8ed5204a) (ReplayFast.packedGroup 6 0x12cc03081510a5a14bc8714213963a28ea0edc8ab0dfd06361d882128027004c83241258a3e33e421686910821004e5c7818d024a001417080170e621d5c44d81db11421ebc40e8b7d002611fc5764013802e24bc128802300262fbc5cb831d1175063609282e1000a076c8c982511aee2bb4011924904f645ac8c8871d06b210a431241258e620b84002818d1722005c092418d802e2e443988757113621dc40e825d0319076e090813717ce2bb2092c757113621ac1d44005824a27dc0028583183a0496002851d03b6049419441db800a005c09282370e621d6445288390b06076c53541258046049411c8328824b00142c18239171e160c535820b002e3c22008c7310eb2226c40e9017203e010444c882506a2018443b85f52296397c12a8107112204942db84050f4a004429888410af2108a11cc7310472001462882df000a005c3ac889b10ee09643454239802e08e41208252820f01043ac889b10ee17d48a58e5f04aa224408384050fae4752129c25313950a263ac889b10ee0962120c00504721cc400b87591136207445288390b06090212cc5f51cbe10847dc42538e621d6445288391136207448c424192322c1211cc9d5046f0014106c583171d05b62e1851f1a85049e0df8445118900f67ce86f3181500ae48e8bee800b00145a9800508b6001400b820d00561d74452883902d900ae1068127007a00aa106c023024e07fe13683ba83132d345a88b5921222d2a093c127004505b63578b54829b005c11b4127802e00143ae889b0eaa0ef40c4887710d6005c2128b4e800b00140a6812702da07fc00b87310eae229441c820d0472170436b41ff82da049c002814d03fe007413680170e621d5c44c8fad0472229441c8017055630ec6cd8a9103b6286211ccc7d0b722a5a0ffc16d000a005c398875711362074585908f202d05b6011816d0056053401ec0170eaa09b45f7832d0d3623bc12480ab0e4e0d9c1ab82791fd23e2c70982cb0f3200c401e874907b63fc42cc864f1f3905b60938005002e1cc43ab88a51072226c40e816c8303403c6b7414d800a05340c08126829b008c0028127029a06020e2c973027d060610691e2829b0cf44bb833d002e1cc400287571132209444d881d0eaa0ef45858351125e094415c82830709049e5ca8005800a049c00e81810056005c3aa822f0b521ab431485990472265476a41419afe176a093c181000a1cc401580170eaa0ef43ab88a10f5e094c1208127029a3d4c0a08e1105164484873869d213e16620a6c0170e621d5c45087af029a09641c48288829b1b3c2d488f3029a33fa093c181002e1d541de80050e4a00ac3488e7d024e17f43a6906d04ee050470889050389049e0c08755077a00ac00b81411c2246043568127002e3d4c3aa81ff0b310a2e6db89f884a7005c3988757113620740c089d515da48b45264181800a0604129428995a200d461a4259987e1ab461842538046090600b80050eaa0ef40c4c189010906060c08022842b166482d4095877a02162cc8f52800b005c04a8727003a00140428fa711421ebc10a8ac7184a1ab401a8c2d05d230a210ac02b012a007400280850e62005c3aa88111d0201140118215047216a43568ba684731664479830323420fea10ac0171f4e229441c88a10f5e0074015821504720cd437d83890c7508e645b8ba6842b11ac00b81ff0b52085436741ff804e1e3c2e988f30f920bac0ff88aa842b00d467f8f87158a16d4402408580464192002c095003a1cc400b8085042a3e9c450886f0f5e0964740800504a608e412086fb0712185461a424184da0cf434a824105f508e6148823884b327cc8bc8a6c800b3e9c450801d0e62005c4088e81000a08e636785a90d36166a10ac085012a0074398801717222e4c526875711362284435886f0f5e49a410a8b7d0bb618545cb4215913621ac9149269008a22843d78b9308d600145cb8cff1f0e16dc4024085812a09b400b82391f4e229441c808513e6085460c425397761ab44ac4215842a370c1f5400588d6226c43b88a104da0cf41a9869505863e7c220914505720aec34e84030da2128c24c8f0d000a3e0a123cebf088108e61368731172217d43ab889b10d621dc3159268812b1cc401580170eae226c40e809504722c1c80b802324ed08e600b87310eae2264412889b10ee2074435853f24d248a40a880231c41054658b8150831b2e445598b1715d9053625783fa812b005c3988757114a20e444d881d005602540a682db0e621d5c44c8825113621dc40e886b0a7e49a491480851c420546022914b0bea1cc41a8901704aa12cc0308405020e1e9c3d2880b0a6216843809145060a0b120a6cb07125e405c1288121122a49da04ac7310eae226c43b881d10d62e4457689d50bea49a4914922d083e09442038a4c810b1cc4279402b810a00ac5a940858056300c1448095005609d40428b9481071c9c04187830edd025600b8289003a167c0158757113621ac04a8017184e27dc5ca8c03185e46dc1288023229e29c40908632812b00ac1448b9504da300c042d14f02420212015c75502a216540158095003a053411c8017031a1c2c7c18b3f169210fc5a8414d802e025400e802b02a208e42ed8b3f0b3e1d5c44c885d114221bc44d886b139a246c48f8b49169e2d4455488110bea))))) (q (q (q (ReplayFast.packedGroup 6 0xeac43881250e1606da162c55101c10aae4a680e082df05bc6c9428da2a21a020d7c1a91ea1065e3408683012202ea028c3af0f2a0ffa000c00100a2065c2ce83ab03373fb41bf419780a200041d58966829b3db47b484911ae50146136886900020eb4028819701df0eb43cb814d1ba501461d6800112ce000407783ad0f2e0dcc8d7859d17e2088c0cd912b12960a1c0288a7481df0eb41bc871901de045c111858f035d045e1d68116832f0dfc0cb9166835f40c40d7428b8f2a3f4a144c3ad0ed248fc0cf8719237100060008ee882df05bc7134259875e1da20f7c39703dd06be7a181ae800300043aa8259208e165400b828787563d4a142cf6d1b263bec2428b191f2905de205807282df05dc0b7427b805a006c09f426b875a163c2a742698d2e10ac8ca425d8e4e41fc1ab88da84b300041d680170eaa47dc00087550b1d00061f1800084ab031c1aa815084a70f3c1aa874f088509061aa872705e244947f241ef8e4e07ba11bc409081a09ac21a41a98ace2f145e58bda822f0de408b81a8845b0c5c15f421d90ee1c02106c7e325d907de62a84da824b04940fb84910906357a0fbcd69090a3cfa0dbc477036d07c64448ce7015906de6b48f4f08f23d1a0c6c18d036d05fe2dc8a46800300040bf41ef889615643a78b8c82ff1944434413d839e3d6a000c00114e900ce3c884fb03dd00061d68769075a493c0bf80b9027a1e541d6817320360d5c7f483c90262066c0cf818f07fe07c483083c1039600040fb8ebb1ad6396c6e581ed0066425a0fbc69f0f5107be64f8cf507fd04f6438813c836f314c64085c718c9063655c8c5d18c904f60bf80b90b720fa43ca83ad02e648fc38c905306f2066c0cf818f07fe3aec6b58e5b20c2038c0f68dcb027a0872000cbbf247e1c5c3ca83ff017206347f1812b03321324000418d850a16ac8df8d2708ed05fe1d6807082db16cc479415186ee0de402a8fd4800311dc000414d832e489209cc057238a04a6016813e824f3fcc67a41259e9e358c2458f3c82131d041d98762820f0a345df4045982616dc539402b853a1b32009ce5502c21d441ae8cc507860a54094884d0721004610689d4800b00445a98013002200143aa802b08b6360459b8cf9024a2d445aa834305fe0c8c554402b80260044002801708b6008c682845b0eaa05b405590ad239200ac13e826918ce00c2015c75508b605b45aa875d114a20e445087af17de00ac18e842d08e22cfc28883e51679004e0228011169e17d4008845b000a005c60380131bd901160228011029901160088005002e011422d8d0503de13b2022c75d113621dc435845b169e17d432c81b6802700741df401180223ba401180111dd200443988005002e1d6444d881d0026463470c4013824204dc1924011800a00440c68045000a004c0088127020e1cc400b875911323eb444d8877103a1b3c8758e2111e642b480f901704a204840bf810902a2308a084c8f30a661a5c3a483fb1e3612bc25c9255006216a4219822c808b008c00280450272005c0028013024e01140fb87250e621d6444d8877103a1d543678e2111e642b479290170a661e64090874907f605fc78d84af0972495401881090b5107de0228005046e04dc0fb4237820e001400981ef002e1cc43ac88a51072226c40e891919c9049e0088107002600140c6812682a3399c2dc8a76824f1d540a88731002e1d6445288391136207429f8173046e049c710901703ae0f9a11bc8f307f6172c334414b811e022c17c41278e621d644528839113220947d6889b103a23b45188a77202e0f9460b8d291bde348a008c107000a011400b802300221cc43ac889b10d6052c4a74011802e0042022c00507fa005c0028107024e00460b98e21129e004402241278e621d6445288391136207448c82891a662c1a083c127000a0634083412797221cc40028107002e049a0a5c14b245104e692481f7027204c42a2842b02b907de13d869b06fa07dc38e8e7a83ef09ec924837d11021c7443d4107a0ca008c0839064821317f443d41078212041c5cb83430fb22e4a083d065000a05cc00b8aed06a21cc43ac8899104a018444d881d039a2bb45c89075020e24ba0f7c533064d042683280230eaa0424002906502a304942e14109802e4194398875911362e4443b886b0eaa09749348d891401009634a808f0116009417b4013800a004c08480170eaa05444a5895f0a1d0546398824d024f17d40a58fb8821300140098109031a1cc400b894f02962042084c0050c8a004a01cc1270061004e0098239002e407c128801303ee1d548c9894a802705447108151021207dc3988013002e1d64450901f04a200e42a086970f5e464c70e81ef0b5100e6398875911421ebc43786cf0fb235fc2d483f51f0e00e42888bfc82a304240fb815100462c341a187d9161104260fb80050212049471084b10eaa163c00b901f04a241b42328f8307ea16a421f828714ce29bc21f8a58821307dc39280050eaa0494174810883ef001400b81f7046e08e65808575160908de0b98011049907de0fb8e2103ee004c00b800502e6253c022c7310eb2226c40e9017008a075c93e41f783ee2c1c0a8c0130e62005c3ac88a51072226c40e89190045011639888111d0201143ac889b10ee452c2fa8899104a20741a8901704aa) (ReplayFast.packedGroup 6 0x45d20b6c0491ea1058e0b6807d02c6161c22a84a482db0afc32384a882c701f44a6816282bb1a2c42c8e6482b7062460d8f03181d015683f81b300020ac4199834500aa14341e480d9089a01ce213818680ab06cc1a2907f00aa18c4089810f00e61bb427f850502d904a66b48eb902f63962039c1b320fe0154318826304e60ccc158800100e612a425584c702ea193a039c1b320fe0154318811304da01cc09485d7024621a2094c1b320fe0154318810f022609b41a288690dda23cc26085b281df03bc09386551a9611a2093c5bf18de16f462d40ef81ca19542af40e58b7e31ea040c18d099a27e2039c0730ab606cc83f8055135a18c2039c1b304da41fc02a863104c609cc08783730e4e21a41e187eb0cea11f202ac1b304e604a2024ca89046a31cc2de8c5e808f47e4040804906fd00061d583c501de03946e2907f0a96006c01680ef00aa000402380730102030c1a283ff0eda1e447f481e504da008c19583c101760a32077c59d00aa3fb403980ef06fd0396072805500021c9c83f8fb304ea1d7c22387190e3a049c0cf818b0ad605c431141278092117a072c6511ba6000402a8fe902b6098c158804b04a241fc7f6884d07fe1db43c880e50e2a049c03d819f02621edc0c5815d08b21bb20aec055009600042b68fcf02ba08dc04c415d883a140437641278e9a1fe47be8081018a049c0948462824f049c0e781b706c5049e0808bf517d62fe42a48be281cb01547f4804b20fe0004131884d06e61c9c072819f0f6e062c892856a81cb1c9c02a8fe9009641fc0008263109a0dcc0ad8f7d0102434c062832b01ca118c2cc856a81cb3fc4942818280ab039402a872902b9015683f80550756049c13f827504d1049e0cd907f06ae00041d5805506f204cc09d83770e4e0f1c093819101b9049e29a850c80b3049c02c41ada50a136a0cdc34702bb41fc1ab805507560de409d813309aa0004393854b04b6056c610821480ab0eac000805502b71d0c91f4055878a0152092c60b0e36057405d859902b50156072907f03360eac1ab837704c608b400083ab06ae0ddc1bc80551f66073c0d6815d04c646bc1a29061024a0b140488064824b049494086ec835b16646108f5283370cac000418389b2136c3b6869b03ee42020bbc56f031e15920b8c6db1979049e0bb843480b301640938493090e12346b8414d9df61f8c982820c826f181407b41178d121c0a07bc1df04b600c2063c9bb137901660938059091212046c740599aea123c7b5400180b20eac0008289051501ce07b819a80030eac02c80010b1e01cc09b813302763fb47be804701020d141ff876d09c2137411b8fe880e70eac02c800108960dfc1bc835b00e607a40b881ad008d01ce11380f680b3000402c81170b21016612c80e5000205341d58059085642b413f4059800205341d581af208e06cc02c80e5086a00a4016840f00e615f482d4073818e05340d98059000210d4206840b081e06bc82380e504d601cc2698c77243a1e440e840c78e4e00041d581af018e060c1fb8f8a83a3377476585ab10bd05f66d1817d1b6105361cd80011296053409380e503e20e5c0f78f52829b00040a6894b01ca1db40e88efb03e20e5c8fb81ef8fce073a0e8cfe309f2137c0508526835f04dc72b414d80021c9c7c54127829a049c24184851b25049e6c5848b1f29045e1138137022d04961ab8a37079242ea07dd061210100061d580011fd100ce8ba88f2800300cc1d5804b056209d413687f9000247e407b81d101f60a3a000c03304da1fe4000812507e9024604884bb02b904960778275051204940e7894b0b1e01ec025868d024e06bc0dbc435081a13720d7cf951eda136c2368fe31f05049e29380cb09fa03840ae412580f6012c83f815d07f20382019c0010e4e366411183ab0582049c019827500020eac092827303a206dc05790050ae606a62eb81ae824f04942c8403380020eac092827504e607440db80330b22049c27b80af097a15cc63b85df118206a464d4127824a088c1d5827504e609b40e88ed9024e0ffa0dbc00107560494019827304da08ac0f781b708dd08ae7f1846508ce47f44ed802d01ae1a1c09f85e4836f098c1118125075606dc2ca41ef80662c6409285910ae63bea019c22307560b040928871000218140f782b7075609cc0e8803303e304045e041d1886a00b409f8dd2806700cc1368273024a21c42ca846f1fc60eac26d8ed903e2374a019c26d04e6049443890470b2a000430282b704460eac12a8727024e00cc1ff8183136e374c22f813f0e2e00b4087843522ea3b6426585d703a1088e1d58fe9068e0eac092827504561654823905b07e60004092822b04460ccc1a283470756095413a8595030609ac120825284d704044f542538b2a41840398fe304a5074642f81d084a709d432184db0c821b4a120cc770aa220f4321422b875604941454223854609d41a383ab024a0e8c1298595208e416a092c12503670eac7f4412580021c9c6cc82630a8e0eac0008125057e06dc2c7894b036609ac83f822b04460574155831683670eac13181b704ea44140d941b7874621c4116412587e604920d9c1cf050d04961d581b703660dcc3938275207e153c1c9918304c6151c17a8241024a252c77d83f4836f163c092c3f50002151c83f815d058a)) (q (ReplayFast.packedGroup 6 0xbc06b8003018f0acc3688a55229d000e06b8689015a000401783b106ae04241d9812b06ea09cc15782a50dfa356405f822f021230842cc8cfd000502fe139907f0d5618c405d895a80071664610822f0d12031c0709079086a053405f80028257453c01783b30002035c34480ad06ae0ec409c827b0b3204ac232814d07e906c651b81b72175000e6988eab1dae3a747638ec10f7e11cc001412b821209ec2cc8d250cfe46842b682070256417a056c0d7036207fc0d880ad004501e68a7835720fe097c51b81b7067e22ac03c41b781a60b6488c41b1800200bc1d98185015b00bc05681b1076629d2056c02f01ae325c35880ad0366453c302907307620ecc0af859308a2103432682ad095106ce157898c8363181406b86b1015a41cc599802f07660ec4043875b114a20e40d69033131906b60009064815b00bc1d880d70d62325c3028ddb05520a948a78867015a03840af40ad82721bf426580ac83170b2c0c5419b92da39820c5c26d06ae000404d832d102905c60e080ba82bf0d5c83f802f00020dd409d8133003e02ec0af40f786ae000413682cf01ee02da0afd1b505ae0a4c04d41099b9a080c82f4057897a40140ca805702e1033625080cc80f301e415d40f7865a026a06ec17d1c7e0b8c44140d7805e0ecc00087990e4e43343cc8f8b0309033625184e0815b003447940479bba0332017c02f20fe0d5c2a591af0046011c070409381ae353203ec5351661011e0178357235e008c023807d0d12330203ec001035a011c34e802f20fe152c1ab91af0046182c7f4827304c6094439386c50d8e04243a0876d04ba3fc447a90ff0586137c0498d051b4a29a439b82e70eea3eb44064047808e00bc1ab91af004641fc2a58fe9000202b40cd86890d6e01f442181bb078611d485f407d80fa0d2406e40ad805e0004393897a808f00bc83f854b06ae46bc011860b1fd209cc13191b100021c9c0c5815f01ee042c02380ac81ef3f6c07b8590835b439418d8d4c83170d5c01791b1235e008c7f4826320fe152c000872712f6066c34483171f1612ec37786f109ba02842f0415f915e40bc0af8719236106266128c2d0d4630a20bbc655042d049e8798f3a8217030c06286d881cb0c3c1a640ad92121b6424b80dc80e7284c4e78faf142100be1ab872720fe042c059802f224a10540bb802d07fa000405680e10706034c03980e50ac216aa056c02f20fe042c05983570e4e141c0568207082e177a056d07f021602cc017841502ee16ac479406597da2fe432b838e805f05dc83f810b016600bc1fe81890002019405680e5805a0d5c03985390b56177c06b850901c20e0a060c12701c902b610381ac80cb05dc83f810b016600bc6e983fd0312000442680650182109c20e860b0309019683f810b0312374c059802d06ae0ff400080ad0e2a1d0c032819f00f6062c0d9856d00e64a043f78185035f0b5402840658002042c0c483fd20fe02cc0568dd3005e21340bb802d06ae06bc0d980730b56158c0d889251aae1e8403283828367081c6a341af82ee41fc08580b3000206241fe80ad1ba600bc426802d06ae156c0d785ab00e506be83f810b016600bc0bb8189035b071c4794177a0fe042c059802d07fa0d5c0c48001012212e41c180d300e502b683f8dd3005e21341ab872711ea3fc40bb87211db2182c1c180c30ede02b43498fcf0359066e35886bd07050646191885a830701fc9238183057906261399206818301fc77c858d126a13bc060843b137e08c407f829e830f0b0415082bc826f04dc649415b82b630d20c2c00514e9060e185834c82e30cfc82f40c181a6030406e410b9e5e042c1ab831e817f02fc4e9415f8b2216643a1902e82173fa4139835706f204fc089810f006503ee4628ca509d5030606980c1069901ce0e5905e80db1e64866400187960002021c5b715b50006021800100e601b41fe8547075641fc0598fe91ba60f2401683571ffa072c25c83c701f5033e2a485ef185d01ce1e2907f008602cc305802f0a8e000403991b3019e05c412e85970ea5033e02180cf02e103ee21380fa819f000483f80b3089e057c017832b062e00042a3802f005a01fc1d582bf0216033a0b8c0431b8a23ca09bc1850cb6198464440738756374c7f4907f008602cc0178dc507fa0d5c2a3800100fe1c9c2c4858d02e20f241e38073062e1d4c09b88f501f501ce228807282e31a340b8417b81de06320b8c72708f905b64af897882d3182c028410b8a8e000419984d70215010e1d580431ba5058e2eb816c80ab420c4494043878a010a028c4bb222d010e0008529036609b483f826302e2007c011860b0792010c1b983170756058c02a80010e4e05a48d9923f00a208b409b871703b202d424d841d0cee0f0a0b4c3c70ea63fc447a8edb0c9e13620b1c1b304da41fc1318171003e09cc426802302c6130c432416382e206cc136907f00aa098c00f802302660f240b48043062e000422783ab02c615b483e80e082c7008c305844f026e12ec71e413789420afa021d07f036605c42868133000201541b9826304da09cc1d58727249e05e422880430b26008c1e48137078e109c0b14175919616b209bc4511fe241ea021c84d0faa1d3409b80430c9103ee76c864f01f6136a0b8c1b304e604fc087837304da23cc7fe810f0226) (q (ReplayFast.packedGroup 6 0x15ec253867e80af16b41028174809f41fc46c402f805e0d540a88394808b16440fe4019803206c201bc1b700463ff40e580338a6e060200ec0ed1155001e00080071e66000c002809f000e09b47f480370066007201bc0071e660a440014033800e0004799800504da007e0558f72803b001c0008f33000a000c02b8001000e3ccc002868f076208bc3aa801d11de09b416d836704be164c043801f056a0aa401b914f04f6435c2178031067e044c01940378eaa083c0e782851dd63b547868d93027200dc3f080e302de1fd42a1401f800e0004799800504da02da00ec00700023ccc002826d08f5001e00382751042001c13a800108f60012003c04f000e007c00e86b10d12434445a802f0e9e0a743ce401f800e013c393801f06aa011483f8fe91ba63ff41318273021e00c40db80f70ea24a1440c83d30d26268c26c40f7808a007c1aa804f1fd2098c0db8dd31ffa043c83f82730062001c1eb8693004606c425c88d9008f011c2d540cf8ae20004043894b0daa0dec28f807f22d2181c14f842704620bd47f240558be2457a022c007009e374c83f80cf04e6098c022801f06aa1d5439380f700aa04ac09280bb0546147c08786fd0cf20f0a07bc755009e03dc00f804d021104ae139826306aa1c9c3a88055072a182c0b2907f0c6104262c9816681ef011400f80c70daa033c1398263000e1a2483f80b30122182c07081af0d6a0f544d180d90bbe027447940c7818e41fc01680b2819f013c7f440c786f60d543938f9720fe0a5405d889280d3031c78b4045800e1a2400f83dd0d661e3c88883df13461be2003c007003e0d540278727008a1d3c14e801d0c0a0464034845d12ad01a600e829d0e9e1c9c302811906aa1d54608907f1fd218c4189894a808b001c00f804f00021c9c0228069019e03dc3a88fe91ba609cc01181c481ef37e407b40cf808a001c2b8801f06aa013c39386d506f641fc7f48dd30166098c0d888d9019e1d4407dd1251ab5033e022801f009e01a4003804d047e3fa4128838b049a033c7d440f78eaa24dc3708ae511f2262c0c88306808b011402780071fd209440ae4045809e007c83f8fe904e60f5c36a80b30c161a3404880e10af6042c27e855c800f007c00380010e4e0f5c011875500d9001e0008069000e007c1aa804f1fd2374c2ac82630226043c51b9175079a294406a804517421cac550406987ae007a003c01f009a0d54027872706f641fc7f48dd30166098c09883d700d21d3c6c2829d003a05e489288dd000e194c34e9045174101a6000804f003e0dec6e983d71fd2098c128907f016601341aa872700d232ec0d882c30c16224c11f87571136203c52880d505ca0112034c01f06f641fc0278fe90002374c09883d704a202cc02683550e4e03dc3a880690b52253c774872d102103de39386cf047e1d5c45087af01f603dc5c840fb8eae226c43587bd1022186c20f84b91db2433461740f78312439c56340d7883e142c80240d5944616dc56140c78e363bf203cc6131491015e38488f2809f0e6400fc001000a000c39388eb20fe000c3938057003e01e42a5401f8006007c8a7804f04a200041ab8057120e450c71d8859015b198c60d401f80ae1c9c001907f06ae04ec09980bb017e3414398801f00b73d9460f401f8e4e41fc1ab813b026602ec05f8e3b14d20dd405686610646016c8e9801f0d3a038205fc54d0386001c39040ada0fe04ec09980bb06ea0d5c00087271722198402d801f00f34334039c78101c1016e8da82d705520f0c0e181dd03a629a202bc35720fe000c393805b1fd2374c13981ad00ae02cc09888f3219a01a43bd80e080b7000c1d881ad00af015c4a786cf0cc220fc02d8a45155216dc5508b630e123ca202dc661107e1cc47848aa10416289202bc9f3139a1cc402b8aa10baa270202bc9c90b7226d2027c2a51bf500e6358860520e5002e25e927b0401000e06b80ad0006050401783b3000603dc000800520fe066c001826d229e035c34a833d05f6013c0c580f7015a0d5c83f802f07620ecc000872704f60cfc09f860f20be2e3406a87531a9226342cc80fa80070d5c83f80d7000610dc00180230002000c06b835700ae002c35b809b05ae19ec06b868920fe000428f84d9085e109c0af803880af000c005800106ae035c35b809b0cf600bc1d983b10e4e1a242cc80ad021241fc88186ef09b2137435d90db01421d4c42182070ad9002e001907f005e0ec400080e102be453c02d8f62800702b4000800300ae219c005405781263522005c00101ae1a24005800306ae1adc04d867b0a3e00fe41b8098801702b4000835701ae000c35b809b1f3e1a7401783b102120ecc1178c210b32015c8a782b3055e33f4039800b1386286c4e889df042200fa005cc21045e16645bb875b11323eb44a783f50cca3b540058d291329015e01783b10002000c1ab80d70d6e026c33d80ad1f3e0dd409c80570576154475684da80af1fe452a84da800700bc02b800301ae01e40d9914e80f3000c05680d7005e0ec4000837500320c5c049807880af000401783b106ae042406b868900ae0dd405f88f280af035c0018001005e0ec41ab914f0a3e015c4794003815a0d5c83f80d7005e0004063800304ea1a4423d8e7d0255000e01783b30002000c0c2412b862e024c0db84528007) (ReplayFast.packedGroup 6 0x1563ac88a10f5e226c435868d21ce05047d0869d097a142c3c9805509b104963988759114a20e444c8fad0d1a04941678aed07ca0c743828ded016d04963988759114a20e444c8fad024a16dc576902507ca34a42dd83230d3a47fc54f4125a04a34a42dd869d23fe084a084ca2f147a28ec1f28d291b360c8c34e8a390f36287207cc047000a2ba46fb80f902122ac449680c70d7104260238ae91bee03e409280052116226c452881d10722aa4084897d03ae094449d83ea82130dc41288108824b00145538917018e197207cc0471bee001451f8a1f1496422c4be88a504a220e4084409d945a238c5158d9b01f10246023800501220274167911307b60f6425b8124813b23cc0238005026202460238005012223cc88886b3013a1e4a077c0ef15d50246099809115a104ce0a3804720ca116c0998e671449051e2688e20828337dc58f413b8cc2195c09d413f802e184433280af027a1a343308709097a3ea483780f6827b1acc6dd413b98da16dc5494047808e198436780470a520cda077c72f0e6203bc55540478796011c5d341399be23602098ce7f018d03be12b81d4808f422c4508131008e03bc34d89550d9d03be34d834101de1102023c0471dd104c60008131026716e47a28e2082633c8c710412b815210bc00640c7897a454c04ec71b018d011e0008047013a28d46fb901f04a21cf406a412995c616e4515409d808e04a484588a10f5e02742c28a3512fa0944439812b059e455a095c17f1505027655484d11469011e023845b1c421eb480f40478ee239fc25e81290d1a422c45087af008e18143218f150d3a25fc2dd86cf0dce065416b850b013a2532023c1290d1a1dc4023871b22da16ec84588991f5a1b3c67485a882531e5c4798127a19a1c44387879322da1a7460a40ed81da28d2091c2cf0f361b1c04d411b9f5a20941c341138d124852085c69d0cfd042681980b681f728e45968aa308322c8207cd01f06a22b5c69183e5204a400435281f31cde3c2207bc6570cc2221c25f8ddf15cd03ce344896081df1a747f540ed9bee0352032c75500ca19942b440e5a0ae0782071c3a518c501ce3048072817b48ac0da409d817a0272067c00121b9031e0d5812301a102fe1eb8862816703cc17640998d1e0b3c7df9119129a0a32048cdf71621020e8db8b09186a134456440818eaa4154268834a80a741b42e2829d1e260af407c80e4802b00543b2805280fb07d4445823280e70d7c127406d858638b2035c4bd22a5014625e87931e2a0b3401888d90b6245b408d8784809f1bdc88640498e9a1faa023c4bd0f2615ec08584fd0131011623d8016806f193c2704033896e0362017c2d501b1006636586c901b1001e6c9806f1bc5000e25e91750b5e1c6c3bf87928003001c000907f06ae000c1cc874f053a382c8188821021a098c13981471b5e15f436a818f009e3f6c5404003800644e4028400180021c9c01983b3005e0064093854b06ae01f447380ec803300cc017874307661c9c83f83571fd2374c1318273109a006401b80b30b1603ea01bc03300321c9c017874306ae41fc1d98fe904c6374c139884d0e42239c84e81c5067e0f0c6da89350cfa04e476c40198e4e00cc01783570766239c84e80031fa21e342c590cd003100be01983b30e4e41fc1ab8fe91ba6239c023874507ae00bc811854b02663fc489288f501c500be019804707ae1d141d98fe904e6098c1ab88e71ba641fc393802f1ffa06dc0d8810f0092236425c8819006e16aa017c033008e1d141d98fe904e60d5c4738dd320fe1c9c346802f016602443d18ed90edd00be0008033008e37441eb87450766374c7f4827306ae239c83f909d0e4e00bc022855902a2117c19f822f05320a8c1538113078645d41ea86790bae193c040806d0dbe01aa036c85f01de04a2035c5d71eb605ec7ac404980664274393826304e6236430786e90e41011e01983b300e2000a019c72720fe0d5c0288f331042098c1398047112600cc27880bb004500ce83f8051104209cc131872706ae011c4498399206221343a883191e66001c1eb80330b9a06c4307841b10324a048928ed91a921dbc3498c9504f6356c2c4813c8067014483f882104e6098c02383992062213400380c7067e00ca023c05107323ccc83f872700da1a4c02391030a96008c07084bb0d6a1bbc26e80a102d5011e02883991e6601b41eb8693104209cc131903106ae41fc02481b11ffa06dc46c810f00d612e4023404980a201b41eb882104e6098c83f80730166038435a804907aa23642ef916c809301b483f807301660144410827301220e6406783d70d26001c2eb8049217e163c7a8407380a20e6403688212062033c00383d704e604fc2c9833f022645d40b1406d80a23ccc000872702120f5c0368022806f0ed46ee8330806745d454040198e920d5c83f8727006600641318631106600da00cc3570e4e453c12f827b01ee0062028c003000e0424028869b01063982028c1090046042439380030d1a1dbc83f80bf00a201cc2864051800204241ab8907017e09cc83f8f63037e02ec31883c100a102fe1ab800320fe001c393914f0d8204cc05d80bf1cc10496349878f0d6644444d181da8213001c53a40f78a66183c6b740ed8c16008a071c7451ba236bc01182a70c1636d43b3876d0b22)))) (q (q (ReplayFast.packedGroup 6 0x143aa806f0e620efc09c80ee80df027c00287591136207402787090145013e11c84ed162e29f2003c173013e00640e68755015e1e6406e82db01563c940038cd301aa32c40378ca700ee013a003c07f000d037e0d090bd034a06ec0f480a10065037605780a3018b027c00c8005008745dc38d8042815f027c002868d00321d5430880af1f1e031405580dd0d86387c83791e101c20b2425b80bd025e04d401840dd800e01dc027905b05660ad45f7404f8346067c8dd400781560b6c0b981cd000e035402740af82e600640e6846b00fe02bc06282db01562db406ac1a512b9031604f8005003202cc05140c390b225f458440b38d1a02cc7dd9176816f1a3487e86050e8e1b0c6fd815905361d9401f809100b902be03f8173003202bc16d80ab009f35a40278dc8815f027c0028019015e028c059c1c3000502be00c8cc71f15028e5348df719c9027e0008036810312ec213860b133101ee290903c806f01ec01b80170b4e0064308809f01561a3465180811cd5027e03d809f006e005c33286570a5203cc6288abf168a377c57b409f80f600dc33083a1006e02763308b0d0c220bbc3308ddf159901ee00c893d006e19943308611020207e41db8019006e198430886650202089c03d812116aa2f9c5864091837e04bc0f1408b8d1a12dc27e84d880f741443254037879600dc03d83f707de331c7924083a1161d643988b58810308a4110869b01560ce465184310592036425b8af9181614643dc80e11c0501ee00c8037015607941e08339086101e665687c5196900de01b80230031017607091d105ae00c2019c94d006500fe09a8580806f00fc34680190c2200dc02e870f0169017611382d104520884019894d07de0c346d0868d222e0b5c3e68f9f09b224e415c40378d1a006430880370e1e40243068605062e0fc423e82b907da0a0201bc3c9003200dc90f83b7007e0174017807f010200cc34e894d16ee47c403d8df700f101ee3ac88a110de01ec586408181420d14290810280f700cc34e894d23a62c24041831d0be62c9202ec037076e006401f875d1136017404080c3018a02841a2807b017a04841608a9d04a2211a040c03f006e017400c921f00661a7403cc82b15a101763ae88a10f5e006490f868d1bee01e406180c50142402c1a2807b017a017408181350782142c5868f71032d01e602180330d3a20ac6d2403780c20f2401b40618eaa23fc6fb80479ffe272a01bc01905a21d5434683e3039a1d7444c8825008e030c050900b068a07a473581bf1b9a39244eb80370b3201844e38aa9153a38fc0be88830e620d4444a838480c337dc06e89ca80671a348e8867f062200ca023c01900863694168868d0dda20ac25b810a808712f43c98d9d038606540a2403f803236643aa8529127a00bc2cc8cd2805f1d5404087fe8033000400c8611007e011c3308657000a00bc0218061013e02ba030c0610122011c0028019007e19943088101005e010c330813b0c0a361c0948fa91bbd01860238005003200fc01780430cc2084a021c5a7018e04fa017c0190c2200fc02386610cae169c0028755115a022c04e807901460d4401782cf016605a4128892f103620940308043026e23341b2812280870b6c1a892bf06d2406444f8d7903da1a7418084f501d21e6c4b79048805f198409d8043005e2a62021c6570cc202dc0218351162e377c40d85710b6e046c2818c4a816f0d4447b8a7f14562c5c12b80df10364afc1b49019113e35e42fc8825064207b427a87d1070902be4ce84488147027400c8661007e084a03cc09d003200fc3308078813b006401f80470cc2169c00284bd018e02445868c3f0cc2266c321869d2032095c56640918032184401f82ee8117006401f8661008e2e5a01fc0190cca011c0028611007e015609e80ae807f011c002803f0d62181464b917b0f26015428f80390dfa0c7404586e301224afc12b80d481232c4c9578ea88117011c002803f0d6218143c98a5080ab011c00286050f2600643328ddb050629443718731146a01545d08351200240744138211103a2c5c55d4055928a296a01fc0190cae169c023800520ca015401f8b51011631ec2da8c6e8117399c32b8a82807f147c34684bd018e00fa02ac0470032419432b866517da2d147338bd6805f16dc6384019808e0014048805508b6022c04e87310eb237dc80f82510032028c07688a10f5e226c435868d097a00bc837841f229216e456f40a3808e001402a808b08b6407c12880191bee0244566409d8e621d646fb901f11362284128886b0f5e006451580ed0d1a12f4017906f083e4524513408b88b61cc402380910eb20154002808b146a22843d7889b10d61a3425e906f161a00bc20f9149211900be25e868d200a003477f850b01ea1b9c34e91ff0ba21a0c2e7802e8117116c398804701221d64452883911421ebc02a8005145e28d44728a3b0d1a12f4063906f143a03ec7d080d70075006634682cf1ee602a40518169011618bc88c8457003212dc3414055808e001404880f900aa1cc402387591bee229441c8005203e4b9c12880b3013a075c1f38ab281670b3c05b8f7302d2022c054862f012602ca04ecdf70e621d644528839113220947d6809d144101563988759114a20e444c8fad0212049459a891315de015455280c7163d) (ReplayFast.packedGroup 6 0xbc308809f000a002c001866500aa195c2d38007001e2dec00a80290d6215dc37e4015813e1d5430880050016000c33280550fda195c003800f16f600041de8019002a164c00e8d110d6214ac2ec400b800e0004030809f0eaa000400383bd000600143f68f530b26027c002868d00323cec00580a2801f001c001809f000a1d54308800f003e00be0438c2100720dba00fc611013e001400780030cca015432b85a70eaa000400383bd0032007c2cc8cc3008606a401486051a221ac468b874d05ae038437e88ab0fd606ec8bf402980ca36b45c2401f813e1d543088005001e000c33280550fda195c0008007077a1b7400c81cd002a164c5998f4b1d6a1d6c07588a5107200743028d110d62325c29586fd1eaa1e4c25b831d0b4a13a42eb85151ea2215c2f387f303d60f9410d401d8086175c0608f50802b006404f80050d1a1844001866500aa195c2d3803900162ddc3ad88991f5a056a007c0070002018404f87550002001c1de8085013e1d540008007077a000c36e80050d1a0064308865f1ea63ae47a7859301d614fc01c800f00f2007a007c46b0942126c79f8f4709ca21546bd40078006027c00280190c22001c10f80290029001e00785710002000c04f80050eaa184400a86650cae0154003834b129641546c087ff0a062eea003c07f001e15c400a84ad084e12ac00c809f000a1a3432f86110006199402a87ed0b4e007400380310c5e014200ec571013e01ec00c4015801e0004001809f000a1d5400a894b003a00ba00ac09f000a003c00080030d1a006409e80830fda226c40e804f014601a4005400f8006027c00280190c22005410f800f005319943f6805507c1003e00c809f000a000c00a821f044a00043468611007e003c42186f90dfa22ac02080a724ad003e04680290192032c0078efe8083027c0028003108603843088435010100fe10f813d0fda0f8200ac0030032027c0028611002a01dc02e80410006006404f80051ea600fc15a819d0da2045c04b81e2807f000c00a804102e61b7400c8611007e016403a40778d1a1e3c49f4041802a000c00c809f000a1d54308858f003a010402ec5a70cca195c048803f0176017434e86b100ca3ebc5a240418eaa00542c7853f02e600640e68611012a01dc0cf81a703263ae46638f4f1c223964075810503da05543ed87dd0fa61fc410c85e71eae15542ad80cf1dbe01040964095802a000c04f80050d1a0064308803f013a10d401480e109761ac426e801f0142025485e409d8002020204ac1bb1085020604f8005200a028a00ec78f02261acc2e99111003900560b980030dba027c002868d003211ac03f87ed002a45a480a8081007201d42d38657001602b203acd931f2a3b5407380750f8220b42f685168103169c03dc005027a01ec3588c9708aa1bf42678d15115501ee3f68d4d053d01e625e80a2802b027c0018005027a1fb400c80790b4e195c00a90bd03760f8200ac5890d1a197c03f807b0c0a1ac464b86fd096e22ac0dd801503c501ee346865f027a184400f84bd0bae030460d8eb70bda3d3200fc001003e0af40c38f9f0c1a43ba03cc09f0006001409e85890fda006403f846b02e6000403c90bd0032027c1f081bd014501e636e8d691e9e039c03a87c1105a145427484e509c63d6c7a38f490d62104a02fc0a7190d014616b809a803f0a0412190e0802b04bc02e400f802a10d2003c12f0c7d000e3088001000e19940808661000607e41d04003813e001400c8001000601ec05585a7001e39ac5bd80c4801f006404f8005003e01ea001c01900f602ac16d86110eaa027c0028001000e199408085a7039a05cc03f800f097a04ac0068c0b084e127403c8f250f32000c0b88050801f18443aa8019013e001400080070cca040403f817300f602ac16d85a7039a0204302805f17de003c15480d51bf601e43cc8f2480bf02ac130905d22a60cb404e400f80fe02ac1248bef00be1eec166809d18162be428c800f084e10bc04a409d815612dc25d8765125200fc04ac1b90061020632b86610c22264c273407b8002001c330807b0742000404e800680f7184400080070cca040433081f90032027c0028001000e01ec09f804280f71d5400c809f000a000400386110cca040407b83150c0a19842d3807b016e1e642eb818d1f16037c668407b813e00640028001000e1844332810101ee0c542d3807b0d1a18140408281007e2f3410f803281031a341698297048a090c6fd809a80f7181403f868d057a491c0c18297029e03f42908bcd00f63ac426e812f0de5001e0038019013e01bc0558755077a001405984bd001a302c0408095093a3d4a059c0b300de027c00280e901b902ce003809f0eaa025404f8755000e01bc1de8005018602ca062c57720b9030e3028cc71ea63c942c98d870f3102ce04f875500de001c1de8005003202cc12880c2816702ac3468249059a3d4c0668186815f02cc021406f8146027c002801901660312003c00700de020600c809f0eaa0014074875901ba02bc25e870924424a04230912f21821e6446481c1024e2fbc3ff8081119903a63aa872b0e620efc2768d811be22d6206ec7590032027c6828ce5114a20e444d881d12323512057c8a51072226c40e82e104722464276406f800e027c002801900de010c051406f813e)) (q (ReplayFast.packedGroup 6 0x7401391ad14e9009e00e86970e4a009c8b086ce804f001c22d8009174e1cdc479802700964092013c009174e001c22d88b11166207444e80011c42422c4978251008900760048ba7000e23cc00e8a75000a12f4028806f0d3a0fd4415866701ca1b3a00ed065000e116c0008e2100122e9c34b873711e639fc8d286cf001600742d48d9b0d4622c445990191dee20744148251063a0c8c80b8d230c4200fc090814901320f0440a401d8d2e001c22d87d91c3a00fc1288323257d002600486cf000e116c479801d129e1c9434b876f0f221e348328a750e62001403580510d8600fc34e85a90646196c8e9401d803a0f2c832401d80023884003801914ea1c8c3c6876f0d3600fc22d80091da21b3a005c4b1087a178a004c78f0012437c4a74009800e00648d28a74800f001c8d28a75009a002401f800b174e36344a78df70119002e0058007234a29d4395804d211622647d68034801723cc00391a514ea002401f80271b3e0004710808500ba253a004c8f3004e00245d380c700150026004894f000e469453a804d004e1a4c148874b07ba388419e897d04a20db41ef86be801700244a78ee90bea001c8d28a750d26020c128801d001602a4697401d8012253c4798007234a29d4026908b11323eb4450886f113621dc2fa802f0b5218dc353801d0506055c337402f859601ca005c8f3000e009c8d28a75009a422c44c8fad113621dc450872b11b200742d4800b02f200bc01ac5bb0eed00be6cf88f2803b0bf43b9400b91e6001c013835d0012253c8d28a75009a1a4c3a788db0ed60cf4123400991e6001c8d28a75009a009c3928d8d174e422c44c8fad003a3ba400585a910c217f4258800908662364401401d9ca617fc78a82cd107610cc46c400b800e469453a8d8d174e1a9c0334007801629d4026801d0b521cb43ac88991f5a1b3c0038d9b174d001e0058a75009a00742d4872d0eb222843d7889b0d9e00047108007007e185c4a7803507a24192003c00b0002388453a804d003a16a4396875911421b3c479869b005e253c01d897d00ee0c741288ee9000e031a017c00b14ea00742d4872d009a1b3c4798725071a419402182ff00aa474a00ec0011c4200bc367800b14ea013402b894f1bee00fc34d897d04a2052c0208ee9023a007202bc697215a33e470e805900ad00be1cf802e8083031c479402fa0ca002c53a86cf11e600bc4a787250d2e42b43b787990e96010c032862123b210cc020807c80cb17fc2fe8ee905fe16a2021c00b14ea1b3c479831d064600fc03587d904e22054774806d0b5100be0058a75009a1b3c47980011c4237dc4be803f04a21a6c0a583d7174e422c4508955018e3ba200ec3d7174d002e0008e21074e010c4a786cf11e60e8c03890651cfe2e9c1ae800b003a16a435186551eb6022c05c80c7007d00761d380711cfe07f400e829d07aa0f4c15e88fb03264a04017400b874e01c45d383a320ca000471088f304a215242d4801d00160f94418882f103a3eb41b587070eee012e8d485bb01a23ba2005c8f3074e01c473f83a320ca07f418e8323220a00fc0258193005e24d400540438d9e42b439188f30d2e1dbc3c68ba7074e010c2d486a30e6612c40cc90651dee0c74191803f1bb2180c032827105f61c6c0e484cf0b6102360008e20807723cc39682ff13c200ec06b8ee8806b23cc01a90e700ab0154774402d94d238ec6a28ce51cd2341200dc01b218e02348dd810f04e2178a00dc8bf003600b4055869904e2052c032812f1aa900b6215860121f5006e31380690e4a42b45bd809b013a4324000801b098a01943c18b40803701a434c802d003610ac7c2823301a6050c1a7409d8c4e01a4392897b0c4e01a45bd809b0962027204dcc0b01fe026a04ec627215a01940348b7b098a01a45bd80ab0e4a070429d8b4103ce1f2c2fb81fb02221d0c7ce91dd0e4218745f7409b98162be4216852681331c6c38e811e812f1c9491d40918962024421e409585ae0b2c011408f8866448c7b7408b8c2e036a042c04d09a1020e00b88d281032c6c671407d84ca236a03dc97d0ef101e61f690b1062208f203bc69f02ed01d6167868f065a0ce4146871d013501be21685ff0d0a33e434b857b01161bd2035c5ff00d501a619c861e80cf01344154065801200c413e85e2805324d46da800b0eda00a413780a503ce01f40f440618e461e34792405380b2014a015c74b00560c4c14e8981087901763488e7d141612c4018405984ee0a74488866d1dc610f202bc5fd096219c202ac69d00a317fc3c9404f9a8a0c8c53440438e8a1d8c3b692591c3a17f4391829d10920464205843c808310ac219866c801b107c006403fa34e2b1201cc2570a9100ce1ae83d722e20f4c01980990676019a019c60b037e02ec46680a51ee500a614e8001005222a44eb82bc805f0a74017811500ae1d14391871b0e3e255a017c29d1c1900a61b0810d0039007e2c581fc803b0a7470540158eaa41542e48b08801f1184299800e80170a74488890f0cda002c46640139caa038c10f81d9044a004a007c39101b1002e0b28e0a800f023c17940038032001c0558003013e001419e905c800f000c00385230a3e006404f80050016169c33286571776181464b803309963472005c00100dd001e001809f000a1d5430880070016) (q (ReplayFast.packedGroup 6 0x1416d8007000200241c084011cc2000c71d8d8d00b6013c398869d0d86474c32d80ac80170b5c18891630bfe415c392868d01c219fc25b800b0c5e00c41ed83c10efa115c5c680a1017a03c2005c08f00f223f2000c0090702003400282db000e00840058e3b000639848d2805b009e0004016400b8012001c00282db0042369439b800d1a8a3b1434687250bfe458c005805b0f32013c0098fc71dee02b434e925901c202c40408d0108660122005d1a5238d00260048007000a0b6c0108d048013001416d80070012003c010800505b6001c6d2802300b6004473083a7001a001416d804f1a8a002c00a8e3b00ae02b435187331ded00560088e61074e1d143b387230caa02b414e8605003e04641ae88750aae449429e400b80b60044730800d000a0b6c027800119ca35140058e3b0c2e43a2005c3a70e8a1c8c85685ff00163c9c23d82a302310046006800505b6013c0008ce5009a3b94770869d0d4638ec78980ac801f00446e880091b4a001416d80071cc2000467280851c76471c01140098012013400740098012003e84980111cc10026004800505b6003c3c78005002a37dc8b18e3a8013001400a8df70eaa003416d80170eb21d743968019001238ec05690ad19f2014c1d28c20803315c43aa8087049a252c0b683a5005601fc21684b121ad00262b887551b9e00247324017914a20e4002800d05b600446a2805b009e0f9200ac001000a0b6c003802119c9004e39d86a31ded0046003800505b60082006c005001a0b6c007c021000d00360038edb00023394002800d0332398400780ad214638ec01b804d1bed003e0008ce503323984006800510fe38ec04b849f008a3694439805a801b00340cc8e60801b09440008ce5001a38ec01b804d12f900363aa825100023394003800d0b4e005c0268cf31a0a10b46bb8c21044e0242006c00119ca407c1e28d04800b00341e28004801b003c0028007003a01a40068e61013e38ea007c0050796001c0e18e7f000e007400290c716b6003c008832f0fed004616e85131815003e002801d0d3616b438880b4801b003400283b911822b2c391879522062b340078ac90d3e4324563865524ba1cfc05c8f5a801f21c4002400d84960012004c5711b9e32dc6104005801200740138007000a00347308b99001e2d5c0008b0f015e070c8c680391871003e004800d00320072006c0350012007400280070156009c0018001001e0044478897d001a33c2008c007003600942da869b0afe160c00887b5176a27bc28f865f074a004a008c00711e225f442c8010801f001400180070156009c019800f04a225f442c800d0023011c00a8238801b1d747db800c801f009c002800300661a6c003814b04922fbc18e830900522e5c1b6800f0eba11c444d850b10d63e74605841f097a49a45ca400f9402004400782e08053001c1248bef06120c7434d814b005e00a41b68089187a041c1d0800f8ea205840074033800e3514672805b12fa25d4019403580120074002803500062d5c5cc8e61000a009c0038001015e070c8c68b0f18fe00e6863812116ce082480b8251103a2fbc4188d3c806b002400e8035003300645cc403580120074002869b004e001c843835d006a000401c82cf007609445f783d70f323ef401e81c310c6431c9408576807b369402d811d1c3100d60038035000e23c401dc97d160900e60038249078609440e1897d19c900d684380ab1c2609e401a803d04ce025412440358a36148c0b5400d8c36003403d40158a66058400a4005800e006c0138b9118560014003801b1c76070c1eb90c7185a082460b4005800e006c6158e3b015e0012019c029005f17b42f4823a805311c42f590ae804f009c5cc8029003300045878e61000e070c1eb918d06ba431c09083d5078608241f38831103a0dc412880188053009c7308b99000e2d5c0e1918d218e04841048001161e207c80b4027809a001c013801b000638ea013c017015e001a00ec007004229a2004c00700120074010c0af0045007600491a500c200740138007038600a4010915922fe1c7c70d4029800e0b1c16581c31cfe1a6c86381fb1c36144c00c836500be00f2013ce7f003a001c3168093040e24a4218401d800e007439180630f1a39fc019401f8c0a381200ec01d04e20984137800700c239fc46c83a710ea02fc432801f0052106a00ec00703860f5c1ae83d5078600665f7836d0b4a12d46f58c0a801346945348d4500c23b1402d8da5000e006c71d80ab0d36002470c8019173e2554285883502a625d41f240198d42001c00d8e3b0002339400c801d063a0f944f686ea803b1a845f7843104a20b0c21c87e91b7a21e200cc50b0dca302c1f284af043a20c2004c05b1b4a001c00d8e3b01561a6c7b982cf20ba094418e83e5106220d4417886b0f5e3eb438286191a5a001c055905d063a0b3c375869d006638c403a4007800e00744a7801914ea00248d286ce8013009c34e8009174e23cc35186a10b5243dc7744027800e00744a7801914ea009c8328009174e092c01f81990d261b3c00088711c4200e42d4402780122e9c003845b1a52009c01f8737003a253c0178ee90fd20b0c0008e212032125477b402f800e00245d388f31cfe116c063803f1a52009e458881d003a253c003845b162e023200ec7250d2e) (ReplayFast.packedGroup 1 0x7000a0b6c011800505b6001c010800d000200241c08007080239840018e3b001e002c058400f801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34262 : (runProg 6 (evenMask 217) (s34262,get4 s34262 0) p34262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h84 h93 h94 h95 h102 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34262 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R Z4869 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R (R Z5756 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z7100,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨Z915,Z5034,Z915,Z915⟩,⟨Z1829,(R Z5851 u112 112),Z1829,Z1829⟩,⟨(R Z2767 u125 125),Z7378,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4262,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R (R Z5373 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6746 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2929 u116 116),Z7615,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z557,Z4598,Z557,Z557⟩,⟨Z1341,(R Z5591 u112 112),Z1341,Z1341⟩,⟨Z2260,(R Z6867 u116 116),Z2260,Z2260⟩,⟨(R u95 Z3246 95),Z7827,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,Z4924,Z787,Z787⟩,⟨Z1715,(R (R (R Z5772 u42 42) u106 106) u112 112),Z1715,Z1715⟩,⟨(R Z2608 u116 116),Z7157,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),Z3862,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z969,(R Z5201 u112 112),Z969,Z969⟩,⟨Z1859,Z5872,Z1859,Z1859⟩,⟨Z2827,(R Z7421 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z440,Z4334,Z440,Z440⟩,⟨Z1196,(R Z5398 u112 112),Z1196,Z1196⟩,⟨(R u102 Z2069 102),Z6780,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7683 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z588,Z4681,Z588,Z588⟩,⟨Z1426,Z5626,Z1426,Z1426⟩,⟨(R u46 Z2300 46),Z6910,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R (R Z4956 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R (R Z5788 u42 42) u106 106),Z1779,Z1779⟩,⟨Z2656,(R Z7217 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z3967,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5268 u42 42) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1911,(R Z6542 u28 28),Z1911,Z1911⟩,⟨Z2860,Z7464,Z2860,Z2860⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4476 u42 42) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1223,Z5446,Z1223,Z1223⟩,⟨Z2190,Z6810,Z2190,Z2190⟩,⟨(R u121 Z3046 121),(R Z7749 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4748,Z632,Z632⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5670 u42 42) u106 106),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2406,Z6985,Z2406,Z2406⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),Z4997,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1813,(R Z5817 u112 112),Z1813,Z1813⟩,⟨Z2677,(R Z7270 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z338 7),Z4046,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5294 u112 112),Z1082,Z1082⟩,⟨(R (R u102 Z1976 102) u110 110),Z6724,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2885,Z7541,Z2885,Z2885⟩⟩,⟨⟨Z529,(R (R Z4558 u42 42) u106 106),Z529,Z529⟩,⟨(R u121 Z1277 121),Z5480,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,(R Z6841 u28 28),Z2232,Z2232⟩,⟨(R Z3118 u116 116),Z7799,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z700 u110 110),Z4837,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u95 Z1604 95),Z5695,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u46 Z2455 46),Z7031,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z4877,Z758,Z758⟩,⟨(R u1 Z1675 1),(R (R Z5760 u42 42) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z7121,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R Z5040 u112 112),Z935,Z935⟩,⟨Z1833,Z5856,Z1833,Z1833⟩,⟨(R u126 Z2800 126),Z7398,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4288 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5377 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z6754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z7625 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z573,Z4614,Z573,Z573⟩,⟨(R Z1365 u28 28),Z5597,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2277,(R Z6872 u116 116),Z2277,Z2277⟩,⟨(R u95 Z3257 95),Z7831,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,Z4933,Z798,Z798⟩,⟨Z1741,(R (R Z5776 u42 42) u106 106),Z1741,Z1741⟩,⟨Z2613,(R Z7170 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u102 Z292 102),Z3868,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1001 84),(R (R Z5212 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1868 u116 116),Z5998,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2838,Z7437,Z2838,Z2838⟩⟩,⟨⟨Z454,Z4358,Z454,Z454⟩,⟨(R Z1204 u20 20),Z5407,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2083,Z6785,Z2083,Z2083⟩,⟨Z3018,Z7707,Z3018,Z3018⟩⟩,⟨⟨Z593,Z4698,Z593,Z593⟩,⟨Z1430,(R Z5637 u112 112),Z1430,Z1430⟩,⟨Z2339,Z6928,Z2339,Z2339⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4963,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5792,Z1790,Z1790⟩,⟨(R Z2660 u116 116),(R Z7225 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3990,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1053,(R (R Z5272 u42 42) u106 106),Z1053,Z1053⟩,⟨(R u102 Z1953 102),Z6602,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2865,Z7471,Z2865,Z2865⟩⟩,⟨⟨Z493,(R Z4485 u112 112),Z493,Z493⟩,⟨(R u84 Z1227 84),(R (R Z5464 u42 42) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2200,Z6814,Z2200,Z2200⟩,⟨(R u121 Z3056 121),(R (R Z7757 u28 28) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4777 u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5674,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2438,(R (R Z6999 u28 28) u116 116),Z2438,Z2438⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R (R Z5013 u42 42) u106 106),Z897,Z897⟩,⟨Z1817,(R Z5822 u112 112),Z1817,Z1817⟩,⟨Z2719,(R Z7276 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4075,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5317 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6728,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7559 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z540,(R (R Z4566 u42 42) u106 106),Z540,Z540⟩,⟨Z1296,Z5485,Z1296,Z1296⟩,⟨Z2238,(R (R Z6846 u28 28) u116 116),Z2238,Z2238⟩,⟨(R Z3123 u116 116),Z7808,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4842 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5699,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u46 Z2465 46),Z7046,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,(R Z4887 u112 112),Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R Z5764 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R (R Z7135 u28 28) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),Z5047,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z5861,Z1837,Z1837⟩,⟨(R u126 Z2809 126),(R Z7409 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4310,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z5381 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z6760,Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z7631,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z579,Z4638,Z579,Z579⟩,⟨(R u95 Z1384 95),(R (R Z5611 u42 42) u106 106),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6878,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u126 Z3294 126),Z7837,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z808 u112 112),(R (R Z4942 u42 42) u106 106),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1754,(R (R Z5780 u42 42) u106 106),Z1754,Z1754⟩,⟨Z2629,Z7191,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1008 84),Z5221,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u38 38),(R Z6062 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2852,(R Z7446 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z469,(R (R Z4430 u42 42) u106 106),Z469,Z469⟩,⟨Z1212,Z5412,Z1212,Z1212⟩,⟨(R Z2105 u42 42),Z6789,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z3022 57),(R Z7716 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z597,Z4722,Z597,Z597⟩,⟨(R u84 Z1434 84),Z5646,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6942,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z4983,Z864,Z864⟩,⟨Z1794,(R Z5797 u112 112),Z1794,Z1794⟩,⟨(R Z2664 u116 116),(R Z7250 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4014,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1060 93),(R (R Z5276 u42 42) u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1960 102),Z6690,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2872,(R Z7481 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z503,Z4498,Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R Z5468 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨(R u121 Z3060 121),(R Z7763 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z654,Z4811,Z654,Z654⟩,⟨(R u95 Z1586 95),Z5684,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2443,Z7016,Z2443,Z2443⟩,Z3388⟩⟩,⟨⟨⟨Z163,Z3783,Z163,Z163⟩,⟨(R u84 Z903 84),(R (R Z5017 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,Z5836,Z1821,Z1821⟩,⟨(R (R Z2743 u54 54) u61 61),Z7287,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4086,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R (R Z5353 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6735,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2913,(R Z7591 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z545,(R (R Z4574 u42 42) u106 106),Z545,Z545⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5493 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6858,Z2242,Z2242⟩,⟨Z3211,Z7818,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4861 u42 42) u106 106) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1639 95),Z5703,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2507,Z7064,Z2507,Z2507⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z4894,Z780,Z780⟩,⟨(R u65 Z1703 65),(R (R (R Z5768 u42 42) u106 106) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7153,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z3858,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z948 84),Z5055,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1851,Z5867,Z1851,Z1851⟩,⟨(R u126 Z2816 126),Z7416,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4322,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5389,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2057 102),(R Z6769 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2957 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z584,(R Z4666 u112 112),Z584,Z584⟩,⟨(R u84 Z1422 84),(R (R Z5615 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6883 u116 116),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3315 u112 112),(R Z7849 u116 116),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4947,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R (R Z5784 u42 42) u106 106),Z1767,Z1767⟩,⟨Z2637,Z7199,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z316 7),Z3895,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5250,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1902 102),(R Z6194 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2856,(R (R Z7451 u28 28) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z480,Z4454,Z480,Z480⟩,⟨(R u84 Z1219 84),Z5434,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z6799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7730 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,Z4742,Z626,Z626⟩,⟨(R u84 Z1438 84),(R (R Z5666 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6961 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4992 u42 42) u106 106),Z883,Z883⟩,⟨Z1802,Z5806,Z1802,Z1802⟩,⟨Z2669,(R (R Z7255 u28 28) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z333 71),Z4030,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1072,Z5286,Z1072,Z1072⟩,⟨(R (R u102 Z1971 102) u110 110),Z6716,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2876,(R Z7510 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z519,Z4506,Z519,Z519⟩,⟨(R u121 Z1270 121),(R (R Z5472 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6833,Z2220,Z2220⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7767 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z679,Z4832,Z679,Z679⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5690 u112 112),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R Z2449 u112 112),Z7021,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3805,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z907,(R Z5022 u112 112),Z907,Z907⟩,⟨Z1825,(R Z5844 u112 112),Z1825,Z1825⟩,⟨Z2758,Z7300,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),Z4118,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),Z5359,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),Z6742,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2925 u116 116),Z7607,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z550,(R (R Z4584 u42 42) u106 106),Z550,Z550⟩,⟨(R Z1337 u94 94),Z5505,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7823,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4865 u42 42) u106 106),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1649,Z5707,Z1649,Z1649⟩,⟨(R u57 Z2516 57),Z7078,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4870,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u1 Z1666 1),(R (R Z5757 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z7104,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z5037 u112 112),Z917,Z917⟩,⟨Z1830,(R Z5852 u112 112),Z1830,Z1830⟩,⟨(R Z2769 u125 125),(R Z7381 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4274 u42 42) u106 106),Z386,Z386⟩,⟨(R u7 Z1141 7),(R (R Z5374 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2930 u116 116),(R Z7616 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z564,Z4602,Z564,Z564⟩,⟨Z1355,Z5592,Z1355,Z1355⟩,⟨Z2261,Z6868,Z2261,Z2261⟩,⟨(R u95 Z3247 95),(R Z7828 u116 116),(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,(R (R Z4927 u42 42) u106 106),Z790,Z790⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5773 u42 42) u106 106) u112 112),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2610 u116 116),(R Z7161 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3863,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z997 84),Z5203,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1862,Z5958,Z1862,Z1862⟩,⟨Z2830,(R Z7424 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z443,(R Z4342 u112 112),Z443,Z443⟩,⟨Z1197,(R Z5402 u112 112),Z1197,Z1197⟩,⟨(R u102 Z2072 102),Z6781,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z590,Z4682,Z590,Z590⟩,⟨Z1427,Z5628,Z1427,Z1427⟩,⟨Z2310,Z6913,Z2310,Z2310⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4957,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5789 u112 112),Z1787,Z1787⟩,⟨Z2657,Z7220,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,(R (R Z5269 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1914,(R Z6554 u28 28),Z1914,Z1914⟩,⟨Z2862,(R Z7466 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R Z490 u106 106),Z4478,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1224,Z5448,Z1224,Z1224⟩,⟨Z2194,Z6811,Z2194,Z2194⟩,⟨(R u121 Z3047 121),(R Z7750 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4749,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5671 u42 42) u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2407,(R Z6990 u116 116),Z2407,Z2407⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z4998,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1814,(R Z5818 u112 112),Z1814,Z1814⟩,⟨Z2678,Z7273,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z339 7),Z4055,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R Z5295 u112 112),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z7547,Z2888,Z2888⟩⟩,⟨⟨Z532,(R (R Z4560 u42 42) u106 106),Z532,Z532⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5481 u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2234,(R Z6843 u28 28),Z2234,Z2234⟩,⟨(R Z3119 u116 116),Z7800,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4839 u42 42) u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨(R u46 Z2458 46),(R Z7032 u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,Z4880,Z770,Z770⟩,⟨(R u65 Z1689 65),(R (R (R Z5761 u42 42) u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R Z7126 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),(R Z5041 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,Z5857,Z1834,Z1834⟩,⟨(R u126 Z2803 126),(R Z7401 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4289,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R (R Z5378 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6756,Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7627,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z574,Z4618,Z574,Z574⟩,⟨(R u95 Z1373 95),(R (R Z5608 u42 42) u106 106),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2278,Z6874,Z2278,Z2278⟩,⟨(R Z3258 u125 125),(R Z7832 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z801,Z4934,Z801,Z801⟩,⟨(R u102 Z1744 102),(R (R Z5777 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2619,(R Z7172 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u102 Z293 102),Z3875,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1002 84),Z5213,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1869 u116 116),Z6002,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2839,Z7440,Z2839,Z2839⟩⟩,⟨⟨Z461,Z4362,Z461,Z461⟩,⟨(R Z1205 u20 20),Z5408,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),Z6786,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z7710 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z594,Z4702,Z594,Z594⟩,⟨(R u84 Z1431 84),Z5638,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6933,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z4965,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5793,Z1791,Z1791⟩,⟨(R Z2661 u116 116),(R Z7228 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4002,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1054 93),(R (R Z5273 u42 42) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1954 102),Z6614,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2866,(R Z7472 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z496,(R Z4486 u112 112),Z496,Z496⟩,⟨Z1228,(R (R Z5465 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2202,Z6815,Z2202,Z2202⟩,⟨(R u121 Z3057 121),(R Z7759 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z647,(R (R Z4789 u42 42) u106 106),Z647,Z647⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5679,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨Z2439,(R Z7000 u28 28),Z2439,Z2439⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,(R (R (R Z5014 u42 42) u106 106) u112 112),Z899,Z899⟩,⟨Z1818,Z5827,Z1818,Z1818⟩,⟨Z2735,Z7280,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4082 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5318,Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z6729 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7562 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4568 u42 42) u106 106),Z541,Z541⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5487,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2239,(R Z6847 u28 28),Z2239,Z2239⟩,⟨(R u126 Z3200 126),(R Z7810 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z705,Z4847,Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),Z7049,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z776,(R Z4888 u112 112),Z776,Z776⟩,⟨(R u65 Z1698 65),(R (R Z5765 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7145,Z2576,Z2576⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨(R u84 Z944 84),Z5048,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1838,Z5862,Z1838,Z1838⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7412,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4312,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5382,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2048,Z6761,Z2048,Z2048⟩,⟨(R u121 Z2953 121),Z7636,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z581,Z4642,Z581,Z581⟩,⟨(R u95 Z1386 95),(R (R Z5612 u42 42) u106 106),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6879 u116 116),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u126 Z3301 126),(R Z7838 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z809 u112 112),Z4943,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u102 Z1757 102),(R (R Z5781 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2632,(R Z7192 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1010 84),(R (R Z5237 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1894 u38 38),Z6074,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2853,(R Z7448 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z472,Z4434,Z472,Z472⟩,⟨(R u84 Z1213 84),Z5414,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2121 121),Z6790,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),Z7724,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z598,Z4730,Z598,Z598⟩,⟨(R u84 Z1435 84),(R (R Z5663 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),(R Z6944 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z871,(R Z4984 u112 112),Z871,Z871⟩,⟨Z1796,(R Z5799 u112 112),Z1796,Z1796⟩,⟨Z2665,(R Z7252 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4018,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1062,(R Z5278 u112 112),Z1062,Z1062⟩,⟨(R u102 Z1962 102),(R Z6694 u116 116),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2873,Z7483,Z2873,Z2873⟩⟩,⟨⟨Z514,Z4501,Z514,Z514⟩,⟨(R u57 Z1245 57),(R (R Z5469 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,Z6823,Z2213,Z2213⟩,⟨Z3069,(R (R Z7764 u28 28) u116 116),Z3069,Z3069⟩⟩,⟨⟨Z657,Z4826,Z657,Z657⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5686,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2444,Z7017,Z2444,Z2444⟩,Z3413⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3789,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),(R (R Z5018 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z5837,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7288 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4094 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),Z5355,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6738 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,(R Z7594 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z546,(R (R Z4576 u42 42) u106 106),Z546,Z546⟩,⟨Z1322,Z5496,Z1322,Z1322⟩,⟨Z2247,Z6859,Z2247,Z2247⟩,⟨(R (R Z3232 u61 61) u64 64),Z7819,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4862 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1640 95),Z5704,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2509 57),Z7069,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z4903,Z782,Z782⟩,⟨(R u65 Z1704 65),(R (R (R Z5769 u42 42) u106 106) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7154,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z272 u38 38),Z3859,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z950 84),Z5196,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1853,Z5868,Z1853,Z1853⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7418,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4329 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5390 u112 112),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u102 Z2059 102),Z6772,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2961 121),Z7667,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z585,(R Z4670 u112 112),Z585,Z585⟩,⟨Z1423,(R (R Z5616 u42 42) u106 106),Z1423,Z1423⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,⟨Z3317,(R Z7851 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4949,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R (R Z5785 u42 42) u106 106),Z1768,Z1768⟩,⟨Z2651,(R Z7200 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),(R Z3947 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5251 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1903 102),Z6202,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2857,(R Z7452 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z483,Z4458,Z483,Z483⟩,⟨(R u84 Z1220 84),Z5435,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z6802,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7741 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4743,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1440 84),(R (R Z5667 u42 42) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,Z6964,Z2401,Z2401⟩,Z3353⟩⟩,⟨⟨⟨Z88,Z3703,Z88,Z88⟩,⟨Z884,Z4994,Z884,Z884⟩,⟨Z1803,Z5810,Z1803,Z1803⟩,⟨Z2671,(R Z7256 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z4034,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5289,Z1076,Z1076⟩,⟨(R (R u102 Z1972 102) u110 110),Z6718,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2877,(R Z7520 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z522,Z4510,Z522,Z522⟩,⟨(R u121 Z1271 121),(R Z5474 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6835,Z2221,Z2221⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7768 u28 28) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4834,Z680,Z680⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5692 u112 112),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R Z2450 u112 112),Z7028,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3806,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z908,Z5026,Z908,Z908⟩,⟨Z1826,(R Z5846 u112 112),Z1826,Z1826⟩,⟨Z2761,Z7303,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4214 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1128 u94 94),Z5360,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),Z6743,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2926 u116 116),(R Z7610 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z551,(R (R Z4586 u42 42) u106 106),Z551,Z551⟩,⟨Z1338,Z5507,Z1338,Z1338⟩,⟨Z2251,Z6864,Z2251,Z2251⟩,⟨Z3242,Z7824,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4866 u42 42) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,(R (R Z5753 u42 42) u106 106),Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z7079,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4873,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1668 1),(R (R Z5758 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2544 121),(R Z7105 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,(R Z5038 u112 112),Z928,Z928⟩,⟨Z1831,Z5854,Z1831,Z1831⟩,⟨(R Z2770 u125 125),Z7392,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4276 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5375 u42 42) u106 106) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6751,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z7618,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4606,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5593,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2262,Z6869,Z2262,Z2262⟩,⟨Z3254,Z7829,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z795,(R Z4930 u112 112),Z795,Z795⟩,⟨(R Z1735 u38 38),(R (R Z5774 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2611,(R Z7165 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,⟨(R u84 Z998 84),Z5207,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1865 u116 116),Z5962,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2833,Z7427,Z2833,Z2833⟩⟩,⟨⟨Z446,Z4346,Z446,Z446⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨Z2075,Z6782,Z2075,Z2075⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7694 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z591,Z4683,Z591,Z591⟩,⟨(R u84 Z1428 84),(R Z5632 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2334,(R Z6915 u116 116),Z2334,Z2334⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z4959 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5790,Z1788,Z1788⟩,⟨Z2658,Z7223,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z3974,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),(R (R (R Z5270 u42 42) u106 106) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1923,(R Z6558 u28 28),Z1923,Z1923⟩,⟨Z2863,Z7469,Z2863,Z2863⟩⟩,⟨⟨(R Z491 u106 106),Z4482,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1225 84),Z5449,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,Z6812,Z2196,Z2196⟩,⟨(R u121 Z3048 121),(R Z7751 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z638,Z4750,Z638,Z638⟩,⟨(R u95 (R u93 Z1580 93) 95),Z5672,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2408,(R Z6994 u28 28),Z2408,Z2408⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),Z4999,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1815,(R Z5820 u112 112),Z1815,Z1815⟩,⟨Z2680,Z7274,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),Z4060,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5297 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6726,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z7548,Z2897,Z2897⟩⟩,⟨⟨Z535,(R (R (R Z4562 u42 42) u106 106) u112 112),Z535,Z535⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5482,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2236,(R Z6844 u28 28),Z2236,Z2236⟩,⟨Z3120,(R Z7801 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4840,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5697,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2461,Z7040,Z2461,Z2461⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,(R Z4885 u112 112),Z771,Z771⟩,⟨(R u65 Z1692 65),(R (R Z5762 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z7130 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3832,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z5042,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1835,Z5858,Z1835,Z1835⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7404,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4291,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5379 u42 42) u106 106),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2035,Z6757,Z2035,Z2035⟩,⟨(R u121 Z2949 121),(R Z7628 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z575,Z4630,Z575,Z575⟩,⟨(R u95 Z1374 95),(R (R Z5609 u42 42) u106 106),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2288,Z6875,Z2288,Z2288⟩,⟨(R u126 Z3291 126),Z7834,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z806 u112 112),Z4936,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u102 Z1750 102),(R (R Z5778 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2620,Z7188,Z2620,Z2620⟩⟩,⟨⟨Z294,Z3880,Z294,Z294⟩,⟨(R u84 Z1004 84),(R Z5215 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1870 u116 116),Z6014,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2840,(R Z7442 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R Z462 u42 42),Z4368,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),Z5409,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),Z6787,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),Z7713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z595,Z4706,Z595,Z595⟩,⟨Z1432,Z5640,Z1432,Z1432⟩,⟨(R (R Z2344 u110 110) u125 125),Z6935,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R (R Z4981 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,Z5794,Z1792,Z1792⟩,⟨(R Z2662 u116 116),Z7244,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4010 u42 42) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,(R (R Z5274 u42 42) u106 106),Z1056,Z1056⟩,⟨(R u102 Z1956 102),Z6638,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2868,Z7475,Z2868,Z2868⟩⟩,⟨⟨Z497,Z4490,Z497,Z497⟩,⟨Z1232,(R (R (R Z5466 u42 42) u106 106) u112 112),Z1232,Z1232⟩,⟨Z2204,(R Z6816 u116 116),Z2204,Z2204⟩,⟨(R u121 Z3058 121),(R Z7760 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,(R (R Z4803 u42 42) u106 106),Z652,Z652⟩,⟨(R u95 Z1584 95),(R Z5680 u112 112),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2440,Z7009,Z2440,Z2440⟩,Z3385⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨(R u84 Z901 84),(R (R Z5015 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,Z5829,Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z7284,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4083 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,(R (R Z5342 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6731,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7589 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4570 u42 42) u106 106),Z543,Z543⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5489 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2240,Z6856,Z2240,Z2240⟩,⟨(R u126 Z3201 126),(R Z7813 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4859 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1637 95),Z5701,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u46 Z2469 46),Z7050,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z777,Z4889,Z777,Z777⟩,⟨(R u65 Z1700 65),(R (R Z5766 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7150 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3841,Z268,Z268⟩,⟨(R u84 Z945 84),Z5050,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,Z5864,Z1845,Z1845⟩,⟨(R u126 Z2813 126),(R Z7413 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4318,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5383 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u38 38),(R Z6762 u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2955 121),(R Z7641 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z582,Z4646,Z582,Z582⟩,⟨Z1391,(R (R Z5613 u42 42) u106 106),Z1391,Z1391⟩,⟨(R Z2292 u106 106),Z6880,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u126 Z3303 126),(R Z7844 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z810 u112 112),Z4944,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1762 u106 106),(R (R Z5782 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,Z7195,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z309 7),Z3884,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1013 84),Z5239,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1899 102),Z6086,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2854,(R Z7449 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z477,Z4438,Z477,Z477⟩,⟨(R u84 Z1215 84),Z5416,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2123 121),(R Z6791 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z7725 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4734,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1436,(R (R Z5664 u42 42) u106 106),Z1436,Z1436⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6954,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,Z4987,Z873,Z873⟩,⟨Z1797,(R Z5800 u112 112),Z1797,Z1797⟩,⟨Z2667,(R Z7253 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z331 71),(R Z4022 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1064 93),Z5281,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1963 102),Z6714,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2874,(R Z7484 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z515,Z4502,Z515,Z515⟩,⟨(R u121 Z1265 121),(R (R Z5470 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,Z6831,Z2216,Z2216⟩,⟨Z3071,(R Z7765 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z663,(R (R Z4828 u42 42) u106 106),Z663,Z663⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5687 u112 112),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2446,Z7018,Z2446,Z2446⟩,Z3415⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3801,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z905 84),(R (R Z5019 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,(R Z5840 u112 112),Z1823,Z1823⟩,⟨Z2752,(R Z7290 u116 116),Z2752,Z2752⟩⟩,⟨⟨(R u71 Z364 71),Z4102,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1124 u94 94),Z5357,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),Z6740,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2920,(R (R Z7595 u28 28) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z547,(R (R Z4578 u42 42) u106 106),Z547,Z547⟩,⟨Z1328,Z5500,Z1328,Z1328⟩,⟨Z2248,(R Z6861 u116 116),Z2248,Z2248⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7820,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4863 u42 42) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1641 95),Z5705,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R u57 Z2512 57),(R Z7072 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z783,Z4921,Z783,Z783⟩,⟨Z1706,(R (R (R Z5770 u42 42) u106 106) u112 112),Z1706,Z1706⟩,⟨Z2596,Z7155,Z2596,Z2596⟩⟩,⟨⟨(R u102 Z286 102),Z3860,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z952 84),(R (R Z5198 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1855,Z5869,Z1855,Z1855⟩,⟨Z2825,Z7419,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4330 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5394,Z1182,Z1182⟩,⟨Z2062,Z6773,Z2062,Z2062⟩,⟨(R u121 Z2962 121),Z7668,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z586,Z4674,Z586,Z586⟩,⟨Z1424,Z5619,Z1424,Z1424⟩,⟨(R u46 Z2296 46),Z6897,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3318,(R Z7852 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4951,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,(R (R Z5786 u42 42) u106 106),Z1770,Z1770⟩,⟨Z2652,Z7201,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z3955,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5252,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1905 102),Z6206,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2858,Z7461,Z2858,Z2858⟩⟩,⟨⟨Z487,Z4466,Z487,Z487⟩,⟨(R u84 Z1221 84),(R Z5436 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2131 u106 106),(R Z6804 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3034 57),(R Z7743 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,(R Z4744 u112 112),Z629,Z629⟩,⟨Z1443,(R (R Z5668 u42 42) u106 106),Z1443,Z1443⟩,⟨Z2402,Z6966,Z2402,Z2402⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R Z4995 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1805,Z5815,Z1805,Z1805⟩,⟨Z2672,Z7265,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z336 7),Z4038,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5291,Z1077,Z1077⟩,⟨(R (R u102 Z1974 102) u110 110),Z6720,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2878,(R Z7528 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z523,(R (R Z4554 u42 42) u106 106),Z523,Z523⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5475,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2223,(R Z6837 u116 116),Z2223,Z2223⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7797,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,Z4835,Z683,Z683⟩,⟨(R u95 Z1597 95),Z5693,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R Z2451 u112 112),(R Z7029 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3809,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z909,(R Z5029 u112 112),Z909,Z909⟩,⟨Z1827,(R Z5847 u112 112),Z1827,Z1827⟩,⟨Z2764,(R Z7305 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),Z4246,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5361,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6744,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2927 u116 116),Z7613,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z553,Z4590,Z553,Z553⟩,⟨(R Z1339 u94 94),(R (R Z5588 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2252,Z6865,Z2252,Z2252⟩,⟨(R u95 Z3244 95),(R Z7825 u116 116),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4867 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,(R (R (R Z5754 u42 42) u106 106) u112 112),Z1652,Z1652⟩,⟨(R u121 Z2535 121),(R Z7080 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z4876 u112 112),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1672 1),(R (R Z5759 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7116 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,(R Z5039 u112 112),Z932,Z932⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨(R Z2771 u125 125),(R Z7393 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4286 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R (R Z5376 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6753,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z7624,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4610,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5595,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2276,Z6870,Z2276,Z2276⟩,⟨(R u95 Z3256 95),(R Z7830 u116 116),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z796,Z4932,Z796,Z796⟩,⟨(R u102 Z1739 102),(R (R Z5775 u42 42) u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2612 u116 116),(R Z7168 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3866,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z999 84),Z5209,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),(R Z5990 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2836,(R Z7432 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z452,Z4350,Z452,Z452⟩,⟨(R Z1203 u20 20),Z5405,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2081 u112 112),(R Z6783 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z592,Z4686,Z592,Z592⟩,⟨(R u84 Z1429 84),(R Z5634 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4961,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,Z5791,Z1789,Z1789⟩,⟨Z2659,Z7224,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),Z3986,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1051 93),(R (R Z5271 u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1951 102),(R (R Z6562 u28 28) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2864,Z7470,Z2864,Z2864⟩⟩,⟨⟨(R Z492 u106 106),Z4483,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1226 84),Z5453,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z6813,Z2198,Z2198⟩,⟨(R u121 Z3055 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4774 u42 42) u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z5673 u112 112),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2413,(R Z6997 u28 28),Z2413,Z2413⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,(R (R Z5012 u42 42) u106 106),Z895,Z895⟩,⟨Z1816,(R Z5821 u112 112),Z1816,Z1816⟩,⟨Z2683,Z7275,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z341 7),Z4062,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5304,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6727,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7550 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z538,(R (R (R Z4564 u42 42) u106 106) u112 112),Z538,Z538⟩,⟨Z1288,Z5484,Z1288,Z1288⟩,⟨Z2237,(R Z6845 u28 28),Z2237,Z2237⟩,⟨(R Z3121 u116 116),Z7802,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4841,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5698,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2463,(R Z7043 u28 28),Z2463,Z2463⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z772,(R Z4886 u112 112),Z772,Z772⟩,⟨(R u65 Z1694 65),(R (R Z5763 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,(R Z7133 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z941 u20 20),Z5044,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1836,Z5860,Z1836,Z1836⟩,⟨(R u126 Z2807 126),Z7407,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R Z5380 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z6759,Z2036,Z2036⟩,⟨(R u121 Z2951 121),(R Z7630 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z576,Z4634,Z576,Z576⟩,⟨(R u95 Z1379 95),(R (R (R Z5610 u42 42) u106 106) u112 112),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6876 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u126 Z3292 126),(R Z7835 u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z807 u112 112),Z4939,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u102 Z1751 102),(R (R Z5779 u42 42) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2623,Z7189,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1007 84),Z5219,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R Z6022 u116 116),Z1871,Z1871⟩,⟨Z2848,(R Z7445 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z467,Z4422,Z467,Z467⟩,⟨Z1210,Z5411,Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z6788,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z7714,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z596,Z4710,Z596,Z596⟩,⟨Z1433,Z5642,Z1433,Z1433⟩,⟨(R (R Z2345 u110 110) u125 125),Z6939,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z4982,Z859,Z859⟩,⟨Z1793,(R Z5796 u112 112),Z1793,Z1793⟩,⟨(R Z2663 u116 116),(R Z7249 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4012 u42 42) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1058 93),(R (R Z5275 u42 42) u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1957 102),(R Z6646 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2869,Z7479,Z2869,Z2869⟩⟩,⟨⟨Z499,Z4494,Z499,Z499⟩,⟨Z1235,(R (R Z5467 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2206,(R Z6819 u28 28),Z2206,Z2206⟩,⟨(R u121 Z3059 121),(R (R Z7761 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z653,(R Z4806 u112 112),Z653,Z653⟩,⟨(R u95 Z1585 95),Z5681,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2441,Z7011,Z2441,Z2441⟩,Z3386⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3780,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z5016 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,Z5831,Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7285 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4084 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5351,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2912,(R Z7590 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z544,(R (R Z4571 u42 42) u106 106),Z544,Z544⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5491 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,Z6857,Z2241,Z2241⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7817 u116 116),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4860 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1638 95),Z5702,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2479 u64 64),(R Z7051 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z4893,Z779,Z779⟩,⟨(R u65 Z1701 65),(R (R Z5767 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7152,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u38 38),Z3854,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z947 84),Z5051,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1846,Z5866,Z1846,Z1846⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7415,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4320,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5386,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2056 u38 38),Z6764,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2956 121),(R Z7648 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z583,(R Z4654 u112 112),Z583,Z583⟩,⟨Z1421,(R (R Z5614 u42 42) u106 106),Z1421,Z1421⟩,⟨(R Z2293 u112 112),(R Z6881 u116 116),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u126 Z3305 126),(R Z7846 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4945 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5783 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2635,Z7198,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1017 84),(R (R Z5248 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1900 102),Z6138,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2855,(R Z7450 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z478,Z4450,Z478,Z478⟩,⟨Z1217,(R (R Z5433 u42 42) u106 106),Z1217,Z1217⟩,⟨(R u121 Z2125 121),Z6798,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R Z7728 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,(R (R Z4741 u42 42) u106 106),Z621,Z621⟩,⟨(R u84 Z1437 84),(R (R (R Z5665 u42 42) u106 106) u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6957 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z4990,Z882,Z882⟩,⟨Z1799,(R Z5801 u112 112),Z1799,Z1799⟩,⟨Z2668,(R Z7254 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),Z4026,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1067 93),(R Z5285 u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1969 102),Z6715,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2875,Z7485,Z2875,Z2875⟩⟩,⟨⟨Z517,Z4503,Z517,Z517⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5471 u42 42) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2217,Z6832,Z2217,Z2217⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7766 u28 28) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),Z4829,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5688 u112 112),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R Z2448 u112 112),(R Z7020 u116 116),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3803,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),(R (R Z5020 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1824,(R Z5842 u112 112),Z1824,Z1824⟩,⟨Z2755,(R Z7292 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z365 71),Z4111,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u94 94),Z5358,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),Z6741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2924,Z7605,Z2924,Z2924⟩⟩,⟨⟨Z548,(R (R Z4582 u42 42) u106 106),Z548,Z548⟩,⟨(R Z1336 u94 94),Z5502,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2249,Z6862,Z2249,Z2249⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7821 u116 116),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4864 u42 42) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1642 95),Z5706,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u57 Z2515 57),Z7075,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,Z4922,Z785,Z785⟩,⟨Z1712,(R (R (R Z5771 u42 42) u106 106) u112 112),Z1712,Z1712⟩,⟨(R Z2607 u116 116),(R Z7156 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z958,Z5200,Z958,Z958⟩,⟨Z1857,Z5871,Z1857,Z1857⟩,⟨Z2826,Z7420,Z2826,Z2826⟩⟩,⟨⟨Z436,(R (R Z4331 u42 42) u106 106),Z436,Z436⟩,⟨Z1184,Z5396,Z1184,Z1184⟩,⟨(R u102 Z2068 102),(R Z6777 u116 116),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2963 121),(R Z7671 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z587,Z4678,Z587,Z587⟩,⟨(R u84 Z1425 84),(R Z5625 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2297 46),(R Z6899 u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),Z4953,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,(R (R Z5787 u42 42) u106 106),Z1773,Z1773⟩,⟨Z2655,Z7211,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z3963,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5253,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1908,Z6298,Z1908,Z1908⟩,⟨Z2859,Z7463,Z2859,Z2859⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4474 u42 42) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1222,(R (R Z5444 u42 42) u106 106),Z1222,Z1222⟩,⟨Z2189,(R Z6808 u28 28),Z2189,Z2189⟩,⟨(R u121 Z3045 121),(R (R Z7746 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4747,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5669 u42 42) u106 106),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨Z2404,(R Z6980 u116 116),Z2404,Z2404⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),Z4996,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1808,Z5816,Z1808,Z1808⟩,⟨Z2674,Z7269,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z5293 u112 112),Z1079,Z1079⟩,⟨(R (R u102 Z1975 102) u110 110),Z6723,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2884,(R (R Z7529 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z526,(R (R Z4556 u42 42) u106 106),Z526,Z526⟩,⟨(R u121 Z1276 121),Z5476,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,(R Z6840 u28 28),Z2230,Z2230⟩,⟨Z3116,Z7798,Z3116,Z3116⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨(R u95 Z1598 95),Z5694,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R Z2452 u112 112),Z7030,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3818,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z910,Z5033,Z910,Z910⟩,⟨Z1828,(R Z5848 u112 112),Z1828,Z1828⟩,⟨(R Z2766 u125 125),(R Z7358 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4254,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5362,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2928,Z7614,Z2928,Z2928⟩⟩,⟨⟨Z555,(R Z4594 u112 112),Z555,Z555⟩,⟨(R Z1340 u94 94),Z5590,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2259,Z6866,Z2259,Z2259⟩,⟨Z3245,Z7826,Z3245,Z3245⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4868,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1658 u94 94),(R (R Z5755 u42 42) u106 106),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2538 121),(R Z7097 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34262 ok34262)
