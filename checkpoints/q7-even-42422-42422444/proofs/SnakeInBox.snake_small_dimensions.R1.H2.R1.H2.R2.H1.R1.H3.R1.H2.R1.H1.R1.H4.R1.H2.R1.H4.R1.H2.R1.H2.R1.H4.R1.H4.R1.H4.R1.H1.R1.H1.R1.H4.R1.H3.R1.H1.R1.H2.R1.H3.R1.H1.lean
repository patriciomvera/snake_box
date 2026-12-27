import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s32324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 810742499382820908) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1117004865827602496) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906463915) (lf 7010555456314998652936) (lf 15906463915) (lf 15906463915))) (node (node (lf 221195) (lf 1035926877187244043) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 8486529189186280128556) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1008922871206690900) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 738672809240461334) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1035944471588290644) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 8265123228703135580212) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653250196) (lf 1117024657439916144) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 111061412429856) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845061103626) (lf 8486313005409049673752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622837) (lf 8855464076158700388406) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 16443015204) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440961) (lf 909834889216999492) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8412553061706957799468) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 8456421440) (lf 15503777987) (lf 15503777987)) (node (lf 16175177901) (lf 87970325725196) (lf 16175177901) (lf 16175177901))) (node (node (lf 139275) (lf 1026920777309929483) (lf 139275) (lf 139275)) (node (lf 3288703019) (lf 8264961099116549947444) (lf 3288703019) (lf 3288703019)) (node (lf 16040845519) (lf 9150666041026793046100) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 855766399552307222) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925125) (lf 8456421387) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 9150620987438333214772) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 16442785800) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))) (node (node (lf 14832328853) (lf 837753102030815256) (lf 14832328853) (lf 14832328853)) (node (lf 532533) (lf 1116994970222854202) (lf 532533) (lf 532533)) (node (lf 15504007331) (lf 1103503966308384816) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 108864402407486) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 981868290710913048) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 918828887755554860) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 1080990361923141696) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 9396092940) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837191354318982) (lf 102263037575179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 837768495193604148) (lf 3288719403) (lf 3288719403)) (node (lf 16174948557) (lf 1080990361923141718) (lf 16174948557) (lf 16174948557)) (node (lf 141303956299961) (lf 8191210137324945391642) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 100615985504407) (lf 123154363039840) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296204436) (lf 954863182198341686) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810645) (lf 134702523645972) (lf 1810645) (lf 1810645)) (node (lf 3162407) (lf 999890383721447462) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 9150539907251877609496) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192414) (lf 954865384040333370) (lf 105015844192414) (lf 105015844192414)) (node (lf 1099008066820014244) (lf 16443277380) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473755) (lf 122059079008326) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 819754097288069172) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1008900880974135340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 8486484170782192386124) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1153054011731837136) (lf 104463537258516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879587985) (lf 131950455947328) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 918833288486420532) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1035947769519194202) (lf 14295916739) (lf 14295916739)) (node (lf 17249018097) (lf 93469226123296) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954929301) (lf 131950456062064) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669463) (lf 8855392018564662329398) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 1103473178908606496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 1071957878195994672) (lf 3375413) (lf 3375413))) (node (node (lf 35736342749209) (lf 1035911485635477528) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235326147) (lf 8855464078357723643962) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 7010429355525432049672) (lf 135805726941351) (lf 135805726941351)) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 7822239236948668891180) (lf 3422871587) (lf 3422871587)) (node (lf 15369674949) (lf 1008922871206674496) (lf 15369674949) (lf 15369674949)) (node (lf 15235375275) (lf 999900281473581064) (lf 15235375275) (lf 15235375275))) (node (node (lf 9887652990688889487364) (lf 98965107228724) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218878664867) (lf 8855473077860397006892) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 1117009263874195540) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 828755799991205910) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 1117009264881107028) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328720) (lf 9150566944242804670516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672326) (lf 1103466580228128776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 10738270240) (lf 3195149) (lf 3195149))) (node (node (lf 14698143899) (lf 6863008534118911098904) (lf 14698143899) (lf 14698143899)) (node (lf 1531963) (lf 1035927978309894198) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005126304) (lf 1103496269055787046) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195205) (lf 108864000032838) (lf 3195205) (lf 3195205)))) (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 837764097147093036) (lf 12148056227) (lf 12148056227)) (node (lf 13356277897) (lf 1080983764853276736) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 828759097855049740) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 100064618856502) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 9150404814656219037748) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1035947767908483158) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 122055857782806) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 1035947767908483083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6863008549520194945170) (lf 1116991672091082804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999920078253867210) (lf 1103472078054785036) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490073) (lf 1071957877524906022) (lf 3490073) (lf 3490073))) (node (node (lf 87971266199692) (lf 981868287690801176) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356244535) (lf 8043699252721969889338) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264581) (lf 134703329247300) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375445) (lf 909831585313407038) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 1035911484024225803) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 8486421102795223040044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698520779) (lf 131949851967552) (lf 14698520779) (lf 14698520779)) (node (lf 62129856913457) (lf 828750302298767380) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 116557292929088) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 981883680853590068) (lf 3154468903) (lf 3154468903)) (node (lf 16175079633) (lf 136347898544214) (lf 16175079633) (lf 16175079633)) (node (lf 140754200461496) (lf 111061009776666) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 819738705199775878) (lf 1080989263955099748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437260579116744491030) (lf 1026920777310011446) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034767) (lf 16442884116) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 104465013653546) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 1026904284635775000) (lf 10805829787) (lf 10805829787)) (node (lf 4362592305) (lf 1080966172667199546) (lf 4362592305) (lf 4362592305)) (node (lf 61029942616135) (lf 16443326538) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375457) (lf 8781650087062056714310) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 98960341893127) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 1116987273641639980) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082829) (lf 8486511192379956658252) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011731607728) (lf 111060607123476) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1204243) (lf 8456241159) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 8412670159695316156468) (lf 62126769446959) (lf 62126769446959)) (node (lf 981901281160872082) (lf 8855464099248444571744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 96767761055776) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349911) (lf 774702703086764056) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925158) (lf 1026920777310191670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177917086) (lf 1103489671583268896) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506485) (lf 111062486171696) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293649) (lf 6715425585324827770924) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 9150620990736868098106) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 7305586267904576503816) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211625)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1117009263874179136) (lf 117111747289221) (lf 117111747289221)) (node (lf 129757540335786) (lf 122054918258696) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112709673787525) (lf 100064618348598) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234467) (lf 1080958477025542188) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 8855446078252865290324) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 792716004769005590) (lf 2040053) (lf 2040053))) (node (node (lf 12147925139) (lf 123154362794070) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 8855446060660679245876) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1103475376321282056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211535) (lf 96768029491236) (lf 3211535) (lf 3211535))) (node (node (lf 102815008776339) (lf 8855256894083166552088) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 918836583665762362) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 1103478677137915946) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 13960151120) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 136348502523915) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 981879282807078956) (lf 12148121765) (lf 12148121765)) (node (lf 114362498449544) (lf 1035951066443415616) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438291535) (lf 909828289194442764) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 102263641784378) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 7822257255745224917044) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078771728) (lf 1035951066443415638) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130743) (lf 87971265249306) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 119855223881739) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 837769592020877366) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 1103496267310956556) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 8781505954281794551846) (lf 3244315) (lf 3244315))) (node (node (lf 120957017686156) (lf 1080947480969347096) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216672815) (lf 9150503897146556252218) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727339044) (lf 2007224) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539285) (lf 12751536190) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 810742494416699403) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 954857684774584364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 9150539935839179931724) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662138928) (lf 7010501419716539875348) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436088337) (lf 119855827861568) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1080962874132135988) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 122056126218266) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768341) (lf 1080990363466727526) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503480342) (lf 100064014368822) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701903) (lf 1103496267982045206) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 114360618450986) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 981868290106933272) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 8412697184591615311930) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 56631493189671) (lf 1103512764549021776) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 122059750096976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188963496369373188) (lf 954862086109429812) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879620745) (lf 8855419034664868462636) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898132676) (lf 9150611993433217990732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 130851816718356) (lf 974899) (lf 974899))) (node (node (lf 5570224147) (lf 1008918473160097803) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 954862085505450036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 1117015861346893920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 12349341728) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 6862999526919656341528) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818464) (lf 134700912672800) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424567) (lf 130853695766576) (lf 3424567) (lf 3424567))) (node (node (lf 10805829785) (lf 7822230229749414133804) (lf 10805829785) (lf 10805829785)) (node (lf 55531042021443) (lf 1116994970625966138) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 828750301493461000) (lf 62129454243941) (lf 62129454243941)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 7527109346167288709164) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 125351037157440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941709) (lf 82472767504396) (lf 1941709) (lf 1941709))) (node (node (lf 13758472325) (lf 954863182198259723) (lf 13758472325) (lf 13758472325)) (node (lf 12550758563) (lf 7527091336166825705524) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 999900282413105174) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 126450683002891) (lf 12147957909) (lf 12147957909)) (node (lf 12550840499) (lf 8855464075059188760628) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275530) (lf 1103489669972656136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 111061680865316) (lf 3178773) (lf 3178773))) (node (node (lf 10805797013) (lf 837753099346460696) (lf 10805797013) (lf 10805797013)) (node (lf 102816283967642) (lf 1008908577555349562) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 1103490772168654896) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 15973417070) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 819738704125280280) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 1080958476085624876) (lf 15369412773) (lf 15369412773)) (node (lf 13960249480) (lf 1035953265466703936) (lf 13960249480) (lf 13960249480)) (node (lf 16175194343) (lf 107761535320076) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695879) (lf 1035930175722176523) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 8412553066105004310580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595533) (lf 1035953265466703958) (lf 132505178595533) (lf 132505178595533)) (node (lf 206716307161192) (lf 7674638252865355120666) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517438318590189256710) (lf 1035951066443415563) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 8855274924974350483510) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305045) (lf 1103472078591655956) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 114360350015526) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 918817895323631640) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 8412670162993851039802) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099008066820260036) (lf 1103496270666399806) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490135) (lf 122058944790596) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73735) (lf 94567060389932) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 8855392013067104190508) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 1080976068271849548) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 93468420816916) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456909) (lf 125353386082368) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8043699249423435006004) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 9150612001129799385178) (lf 5704933395) (lf 5704933395)) (node (lf 69826438225983) (lf 828753601639006240) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527685140) (lf 126452897923174) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424664121374) (lf 134702523695130) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 855785096081817648) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 8855464059666025971736) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8855446063959214129210) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 134705073422430) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457381) (lf 15972810856) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10268844169) (lf 981883680853491723) (lf 10268844169) (lf 10268844169)) (node (lf 96768164659336) (lf 8486511174787770613804) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854109071898083468) (lf 1035940072937799756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1666396739890462770) (lf 828750302432985110) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 981901273039798283) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 1035926877187522612) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1098999269653364932) (lf 1080989263351119972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3547567) (lf 104464342564896) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 810731501582188568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 8855446061760190873654) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 1103489671851704356) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244351) (lf 12752191550) (lf 3244351) (lf 3244351))) (node (node (lf 15100813465) (lf 8412526040109193527340) (lf 15100813465) (lf 15100813465)) (node (lf 13758931139) (lf 1008918473160097856) (lf 13758931139) (lf 13758931139)) (node (lf 1621357445551800420) (lf 7231862342004387381256) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 6863008545114027376684) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 112158642372672) (lf 14295867589) (lf 14295867589)) (node (lf 16040878283) (lf 792708308187611144) (lf 16040878283) (lf 16040878283))) (node (node (lf 352267) (lf 1080962875676033076) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8855464070661142249516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1026937269984608340) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1035944469373550603) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 8412697181293080428596) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470487) (lf 1103458883646619656) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 114359947362336) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 8855247886883911794712) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280857) (lf 9150611981338590085174) (lf 136901614280857) (lf 136901614280857)) (node (lf 1153045214564942032) (lf 1103503965503078436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 936856486981271620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8486340038001930223660) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 1008926169741606976) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 647185) (lf 1035927978913873974) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1117009264277127252) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 108861718052886) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 1008926172358901850) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 1035926878798266420) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 1103503963624030216) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 12349390886) (lf 3293463) (lf 3293463))) (node (node (lf 14832328845) (lf 918817891968090136) (lf 14832328845) (lf 14832328845)) (node (lf 532525) (lf 102263037624378) (lf 532525) (lf 532525)) (node (lf 1859779) (lf 134701986414640) (lf 1859779) (lf 1859779)) (node (lf 3244369) (lf 891817186803892286) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 1008889888475185176) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 8043699245025388494892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 1117019159478976576) (lf 13893214411) (lf 13893214411)) (node (lf 1080995317645164718) (lf 828744804740546580) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 112159246352448) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 918833285130879028) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 126452293746774) (lf 14027432081) (lf 14027432081)) (node (lf 140754200477940) (lf 855768598575562778) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 100615985488019) (lf 123153758814219) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 100061330014262) (lf 1499191) (lf 1499191)) (node (lf 1810637) (lf 1103489670777962516) (lf 1810637) (lf 1810637)) (node (lf 3211559) (lf 8781650069469870669862) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 954846692342661144) (lf 4228112407) (lf 4228112407)) (node (lf 105015844126878) (lf 1008908577555529786) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892455) (lf 1103503967650562116) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 13288407110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 819754091852234763) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 1026915279752052780) (lf 11879637157) (lf 11879637157)) (node (lf 1495237412451287052) (lf 8855419052257054507084) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1153054011731837104) (lf 8191210134026410508308) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14027071633) (lf 131948912050187) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 954862082821095476) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1080983765792981082) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 828759099197227040) (lf 17249018081) (lf 17249018081))) (node (node (lf 84122774184073) (lf 131949851967499) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 9150539923744552026166) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373598) (lf 1103478676466827296) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391797) (lf 104465416306736) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293663) (lf 9150666008041444212760) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 9150611983537613340730) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 81372987424776) (lf 131407143297191) (lf 131407143297191)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 819749695953223724) (lf 6644097059) (lf 6644097059)) (node (lf 14295801989) (lf 1026937269984591936) (lf 14295801989) (lf 14295801989)) (node (lf 130857723248842) (lf 101164197412872) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 9887797105876965343236) (lf 98964502642699) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816082665643) (lf 9150620983040286703660) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 8265123246295321624660) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 93468555034646) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 116557293273172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 981883683269722164) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1103469878763061256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 130852622024736) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 819738699360550936) (lf 12550627475) (lf 12550627475)) (node (lf 34638576050203) (lf 9150666024534118629430) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564843680) (lf 16443031590) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227973) (lf 1071965575314260038) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 83571943604235) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 918828887084367916) (lf 15369281699) (lf 15369281699)) (node (lf 14027382921) (lf 1117012562409111616) (lf 14027382921) (lf 14027382921)) (node (lf 69826572574823) (lf 96766418878476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 102263641604154) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288702989) (lf 819754096684089396) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192721) (lf 1080983764853276758) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798647) (lf 10067181590) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1080983764853276683) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 837769590544482358) (lf 1482805) (lf 1482805)) (node (lf 999920078253867162) (lf 1103475376589717516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522841) (lf 7305766428382346068006) (lf 3522841) (lf 3522841))) (node (node (lf 120957017735316) (lf 1008889885857677336) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823350956091) (lf 8265060181606887161914) (lf 69823350956091) (lf 69823350956091)) (node (lf 55531981545509) (lf 134703463465030) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391829) (lf 114361960628286) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 8855355984270085161004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 136347898544192) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 7010483405318030360596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 116553870213131) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1008905279020466228) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 8412724223781565628506) (lf 15101206673) (lf 15101206673)) (node (lf 2105589) (lf 114359544709146) (lf 2105589) (lf 2105589))) (node (node (lf 819742003801809030) (lf 1117018060974129252) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512784544503578662) (lf 1035927976698970166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 134700107366420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 107763548586026) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 1080947480969527320) (lf 10805829783) (lf 10805829783)) (node (lf 4362592289) (lf 1116994970223034426) (lf 4362592289) (lf 4362592289)) (node (lf 61029942616103) (lf 134703731245130) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 114362765934666) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 98965106720820) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 94566456410156) (lf 11879637129) (lf 11879637129)) (node (lf 121509793849541) (lf 1008918475173527628) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153054011597390000) (lf 114359142055956) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1543675923) (lf 9060728896) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 8486457135990288580660) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 1026943868799320160) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 8781442900588476366880) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 7822194189957278826520) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 1080963973643943990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1103496268653133856) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 114361021104176) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808763408) (lf 6862999537914772619308) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 1035930177333149754) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 82472499068936) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 9150404810258172526636) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 116556688949312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857051963562) (lf 9127657480) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11611021453) (lf 100059853537291) (lf 11611021453) (lf 11611021453)) (node (lf 12550774955) (lf 1116987274044571692) (lf 12550774955) (lf 12550774955)) (node (lf 14966989007) (lf 1008922873220038740) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 855785094336987158) (lf 2007269) (lf 2007269))) (node (node (lf 14295408787) (lf 123151745466379) (lf 14295408787) (lf 14295408787)) (node (lf 3691405347) (lf 9150593965840568942644) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 1103478674856214536) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 12349374500) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 9150404799263056248856) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454634) (lf 954865381221597242) (lf 104466155454634) (lf 104466155454634)) (node (lf 6778806307) (lf 16443064362) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 1071971072872398928) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 810731499300257799) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 1008900880973955116) (lf 11611185285) (lf 11611185285)) (node (lf 114362498449544) (lf 1080987063388209216) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438291503) (lf 936849886958714892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 102260353220619) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 837768492509249588) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078755344) (lf 1080987063388209238) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577781943) (lf 7674611231267590848538) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832446984211) (lf 1026943869403299936) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740197) (lf 8264979114614571089974) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832853205) (lf 16442818572) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 108862791794726) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 1116976278525181976) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 918836587021303866) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603336999258325028) (lf 134705074077790) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 130854635290686) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 94562295316491) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 8265096202707324796972) (lf 11745419427) (lf 11745419427)) (node (lf 981897982156300482) (lf 954875279644983372) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1657386792661942320) (lf 7010510426915794632724) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436219409) (lf 119852807749643) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 1116991671687970868) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1008926171754922074) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 130852219371546) (lf 2007261) (lf 2007261))) (node (node (lf 13745439023113) (lf 1080990361923141643) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 7822338321638029361206) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701855) (lf 16442900502) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260715) (lf 936842187961401386) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 8486511163792654336024) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 8486484160886587736122) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 16443490398) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 13959495760) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1188963496839159814) (lf 98965106901044) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491657) (lf 9150566939844758159404) (lf 12416491657) (lf 12416491657)) (node (lf 8117504253868195217548) (lf 1026932873683042380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 7010456384819777716246) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1035940071326973963) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 981883680853770292) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531270608053633044) (lf 8855473108646722584676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 999900283084193824) (lf 3449251) (lf 3449251))) (node (node (lf 6789122479188201341064) (lf 810731500105793560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 9150566945342316298294) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457250336) (lf 1103475378200330276) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473719) (lf 891817192172601406) (lf 3473719) (lf 3473719))) (node (node (lf 15100813471) (lf 810742496698466348) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 954875276826345536) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 7010483398720960593928) (lf 66527500755045) (lf 66527500755045)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 7822257251347178405932) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 126450683002944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941677) (lf 6272586616372495335436) (lf 1941677) (lf 1941677))) (node (node (lf 112711552835717) (lf 100064618528822) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 7822239241346715402292) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714443) (lf 1026937271729553492) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 101165136936982) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295441557) (lf 131950455947350) (lf 14295441557) (lf 14295441557)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 1103490769484300296) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 114360215797796) (lf 3227925) (lf 3227925))) (node (node (lf 10805797005) (lf 8264979098121896673304) (lf 10805797005) (lf 10805797005)) (node (lf 532539) (lf 1026922976333267002) (lf 532539) (lf 532539)) (node (lf 15369789603) (lf 1103492971191943216) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 122058139566174) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 837753102634795032) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 1116987273641459756) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 1080989262411497536) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 108861046964236) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433759) (lf 1080966172666970123) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 8486340042399976734772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206735) (lf 1080989262411497558) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161192) (lf 855785094605422618) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517546408279848181766) (lf 1080987064931844192) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296319140) (lf 9150422830154240180278) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305037) (lf 1103473178103300116) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 122056931524646) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 8265096191712208519192) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 8486457139288823463994) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099008066820260004) (lf 16443228222) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359067) (lf 130855037943876) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 1008900883591462956) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 9150539918246993887276) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 1117004865827684428) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363537) (lf 96766955749396) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940557) (lf 125351036977163) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8265060178308352278580) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1026940570264436826) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 7010510433512864399392) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261021641035644936) (lf 126452293746699) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091735) (lf 918834387998048310) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 16442933274) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 936849889374634032) (lf 3260721) (lf 3260721))) (node (node (lf 14966841503) (lf 9150611964845915668504) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 9150593969139103825978) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 134706147213416) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506533) (lf 1071978764487688286) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1187977) (lf 1008905281637974068) (lf 1187977) (lf 1187977)) (node (lf 101166211170440) (lf 8855446056262632734764) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 9150666036628746534988) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 87970996813846) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1080962874132316212) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 1117018060370149476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 8781505950983259668512) (lf 3383707) (lf 3383707))) (node (node (lf 828750302635278472) (lf 8043591147639215128600) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 1103490771363348516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277119) (lf 999903583229689918) (lf 3277119) (lf 3277119))) (node (node (lf 15100813457) (lf 8486313016404165951532) (lf 15100813457) (lf 15100813457)) (node (lf 14295802051) (lf 1026932871938015296) (lf 14295802051) (lf 14295802051)) (node (lf 1621361844068098150) (lf 738665112659066888) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 819749694476828716) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 116554004594752) (lf 15369609413) (lf 15369609413)) (node (lf 16040878251) (lf 855785093397463048) (lf 16040878251) (lf 16040878251))) (node (node (lf 614411) (lf 1116991672695062580) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 9150611975841031946284) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 1035944469373567060) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 91269531746326) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1080980467862077524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 8486484157588052852788) (lf 132503030833297) (lf 132503030833297)) (node (lf 47834326425623) (lf 1103463281693196296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 8781587015776552484896) (lf 3293449) (lf 3293449))) (node (node (lf 10671579283) (lf 9150395792063801491480) (lf 10671579283) (lf 10671579283)) (node (lf 16711622809) (lf 1026920779055136822) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976714698912) (lf 134701181108260) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522881) (lf 13289062470) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 8855274919476792344620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 1026940568519524416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 90169349013516) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 1080963973643681803) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 8486322028001467220020) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1008926169741606998) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 111060741341206) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295670933) (lf 1008926169741606923) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 9150666023434607001652) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 134699302060040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 999900283486847014) (lf 3326231) (lf 3326231))) (node (node (lf 10805747853) (lf 954846689523925016) (lf 10805747853) (lf 10805747853)) (node (lf 434221) (lf 7822338323837052616762) (lf 434221) (lf 434221)) (node (lf 1859747) (lf 1103512762401538096) (lf 1859747) (lf 1859747)) (node (lf 3293521) (lf 8781541996272953114686) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074084997) (lf 1026904286984699928) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 126452293746752) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 82473304375316) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 112155286831115) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 954862082686713908) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1117024657037197398) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284664) (lf 108861986488346) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6715326495144419672198) (lf 1035953267681312868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 981884780365217846) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 1103492969312894996) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 96768432144426) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 981868287690981400) (lf 6375596055) (lf 6375596055)) (node (lf 105015575691422) (lf 1026922976333447226) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029942616163) (lf 16443293766) (lf 61029942616163) (lf 61029942616163)) (node (lf 3162463) (lf 130855172161606) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1368199) (lf 837768495797583924) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 1035922479141011500) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920055308) (lf 9150566957436944203852) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1085498367919390896) (lf 855765300040679444) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027202705) (lf 136348502523968) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 8043735278220454035508) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1117012562812010586) (lf 14698569923) (lf 14698569923)) (node (lf 17248952545) (lf 7010555469509138186272) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715094462613) (lf 136348502573176) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 954863185017077814) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008928926708908190) (lf 134702523744288) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 855780693203468336) (lf 3424565) (lf 3424565))) (node (node (lf 53328528744465) (lf 1080947481909264408) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 1026922978078392378) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 666607518621007880) (lf 135805189808295) (lf 135805189808295)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 8043600165833586163756) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1035944469373550656) (lf 15369543813) (lf 15369543813)) (node (lf 130857723248810) (lf 104462731952136) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81000834017446539126980612) (lf 837769595309211702) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 1035922480751755308) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 8412697198885266473044) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7010555464011580047382) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 116556688949259) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 8412724202890844700724) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 1103472077786349576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 1071944679627227168) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 7527091320773662916632) (lf 14698111123) (lf 14698111123)) (node (lf 11584834533905444192282) (lf 1080963974583681078) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1153045214430625952) (lf 1103503965637296166) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 9060220939) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 954857684640202796) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027366537) (lf 119855223881792) (lf 14027366537) (lf 14027366537)) (node (lf 69826572574799) (lf 855785093665898508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 102258876825611) (lf 1187975) (lf 1187975)) (node (lf 3020201997) (lf 837768491032854580) (lf 3020201997) (lf 3020201997)) (node (lf 12396644407632502292496) (lf 1117012562409111638) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 130851950936086) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 1117012563415990362) (lf 30238247673875) (lf 30238247673875)) (node (lf 29140480991253) (lf 7527109351664846848054) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253801626) (lf 1103478675124649996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162395) (lf 104464745218086) (lf 3162395) (lf 3162395))) (node (node (lf 120957017735308) (lf 1026904284635594776) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823350956087) (lf 8486421110491804434490) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731139018789) (lf 134703731900490) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 936853183077679166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 83571944439832) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 9150503889449974857772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893198019) (lf 8486457149184428113996) (lf 13893198019) (lf 13893198019)) (node (lf 62129454063665) (lf 87970862596116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 9060401216) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1026919677798383668) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 8486511200076538052698) (lf 16174948497) (lf 16174948497)) (node (lf 2105581) (lf 936833391868379162) (lf 2105581) (lf 2105581))) (node (node (lf 819742003734659206) (lf 125353386295396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 1080963973643763766) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1103478675795738646) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 108863060230186) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 83571340132376) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 102263037804602) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 16443375696) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 122059347443786) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9739988966106397196292) (lf 98960341893131) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 8265123224305089069100) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 8486529206778466173004) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 122055723565076) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 8456241163) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 8855392017465150701620) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681647172) (lf 1035951068054077536) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260675) (lf 855785095008075808) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 8486276976612030644248) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076626847213796245654) (lf 1116992771199778870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 16442982432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 122057602613296) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884619280) (lf 810742495222071340) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 9150666026733141884986) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 675614717875765256) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 819749698637578284) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 119852807929920) (lf 1630279) (lf 1630279)) (node (lf 1974509) (lf 130851011411976) (lf 1974509) (lf 1974509))) (node (node (lf 13758505101) (lf 918834384642424843) (lf 13758505101) (lf 13758505101)) (node (lf 11745452195) (lf 6863008549512073887796) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 8486529211176512684116) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 891813891356016662) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 125351037157387) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405331) (lf 1008905281033994292) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 134702523547656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 104464611000356) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 819738703521300504) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454618) (lf 102260353269818) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 134701583761450) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 14899675230) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 810731504870522904) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 1026915279751872556) (lf 15369347237) (lf 15369347237)) (node (lf 13289160840) (lf 1117015860944044096) (lf 13289160840) (lf 13289160840)) (node (lf 13503521126143398363182) (lf 12349177868) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 981886979388424203) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8043618184630142189620) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 1117015860944044118) (lf 14027448525) (lf 14027448525)) (node (lf 136356019617974) (lf 93468823470106) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 47832447049751) (lf 1026943867054456843) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740181) (lf 8412553067204515938358) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853197) (lf 134699570495500) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 8191246172719034187814) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 83571339952152) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 8043735281518988918842) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727093284) (lf 16443179112) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408215) (lf 999903577860980798) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 918828891043889196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290339) (lf 8412670155297269645356) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 1026932871938097228) (lf 1679437) (lf 1679437)) (node (lf 1657386792259289136) (lf 91269397528596) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 9731940489) (lf 123154362794048) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 98964502741044) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8486529214475047567450) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7010501426313609642016) (lf 1941725) (lf 1941725))) (node (node (lf 18143619768329) (lf 1117019160485757030) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 1103503964563554326) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 11409358890) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 1008889887871205400) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8412724206189379584058) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 2007144) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391845) (lf 130855843250256) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10268778629) (lf 98961818288139) (lf 10268778629) (lf 10268778629)) (node (lf 12416589961) (lf 981879285223211052) (lf 12416589961) (lf 12416589961)) (node (lf 8707854109071898132620) (lf 8855473095452583051340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 84672461881366) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 112158642372619) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1008905279020646452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 186922681532436) (lf 1035953267077333092) (lf 186922681532436) (lf 186922681532436)) (node (lf 3482023) (lf 101165808025632) (lf 3482023) (lf 3482023))) (node (node (lf 720660063086346376) (lf 7527082313574408159256) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107974297) (lf 8412724203990356328502) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556703776) (lf 1103478676735262756) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522871) (lf 909831590682116158) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954585) (lf 8043591158634331406380) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042021381) (lf 112155958018112) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642343) (lf 87970057289736) (lf 66528037642343) (lf 66528037642343)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 837764094462738476) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 131948912230464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 84671790792716) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758734477) (lf 981884783385329718) (lf 13758734477) (lf 13758734477)) (node (lf 1417261) (lf 819754093999734836) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 8855473099850629562452) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 104463671476246) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 136348502523990) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 1026919679543509044) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 1103492968507588616) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 122056797306916) (lf 3162391) (lf 3162391))) (node (node (lf 14832378011) (lf 8412553050711841521688) (lf 14832378011) (lf 14832378011)) (node (lf 483381) (lf 1035930175722225722) (lf 483381) (lf 483381)) (node (lf 1892579) (lf 1103496269726875696) (lf 1892579) (lf 1892579)) (node (lf 3457357) (lf 130854232637544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 954846692946640920) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 94566456229932) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1117018059967332416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 111060070252556) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695903) (lf 1116994971229945914) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 8855274923874838855732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948559) (lf 1117018059967332438) (lf 16174948559) (lf 16174948559)) (node (lf 25233924214) (lf 12349292570) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279781031942) (lf 1080987063388209163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296319124) (lf 837769594705231926) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843421) (lf 1103475377126588436) (lf 1843421) (lf 1843421)) (node (lf 3195173) (lf 11140923430) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 8412670144302153367576) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 8855392020763685584954) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099004218327990436) (lf 1103503967247908926) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 111063962566726) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 1035922479140667403) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 954857687458938924) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 112158642454604) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363505) (lf 855785094202769428) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715081) (lf 126452897726528) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8855355988668131672116) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 8855473103149164445786) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 91270202834976) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261025489527685128) (lf 1117024657037197319) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505339063) (lf 8265096208204882935862) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195679) (lf 1103503964831989786) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 12349472816) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140627843104918) (lf 1026904286380720152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 1008908579568877626) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 7231754255613330292744) (lf 131407143526567) (lf 131407143526567)) (lf 3539301))) (node (node (node (lf 1253513) (lf 1026919680147488820) (lf 1253513) (lf 1253513)) (node (lf 101166882275464) (lf 9150593961442522431532) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 1117004866230616140) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 720658410730946582) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1026937272333533268) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 1116991671688151092) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098995421161226388) (lf 1080990362862747750) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 108862389141536) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635262088) (lf 8264952076524132401176) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614297241) (lf 1008906380545622070) (lf 136901614297241) (lf 136901614297241)) (node (lf 141302345490593) (lf 1103492970386636836) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309887) (lf 104465953521726) (lf 3309887) (lf 3309887))) (node (node (lf 123705863905425) (lf 8855247897879028072492) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369543875) (lf 1035940071326974016) (lf 15369543875) (lf 15369543875)) (node (lf 1621361844068098148) (lf 828753600028393480) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 7527091331768779194412) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 981901273039798336) (lf 13758931077) (lf 13758931077)) (node (lf 16040681643) (lf 12349145096) (lf 16040681643) (lf 16040681643))) (node (node (lf 1155085) (lf 1116991671687872523) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 1026915281496997932) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 1080980466318360660) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 747680008495218710) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1080980466318344203) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 8855419039062914973748) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1103464381204840456) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 122056528871456) (lf 3326217) (lf 3326217))) (node (node (lf 12550660251) (lf 810731504266543128) (lf 12550660251) (lf 12550660251)) (node (lf 1116994424628740248) (lf 8855473083357955145782) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1153045214564941984) (lf 1103512761596231716) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 9150422824656682041388) (lf 11611185315) (lf 11611185315)) (node (lf 14027382981) (lf 1035947767908483136) (lf 14027382981) (lf 14027382981)) (node (lf 15906480301) (lf 93467883945996) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 1116992772206690358) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 8855256909476329340980) (lf 3288703013) (lf 3288703013)) (node (lf 53331750395921) (lf 1026940568519524438) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800631) (lf 114359276273686) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 1026940568519524363) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 1080962875072053300) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1103512759717183496) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 101166210678822) (lf 3408153) (lf 3408153))) (node (node (lf 14832279693) (lf 83568655597592) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 918836584336949306) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 134702926594110) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 111063425695806) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 1035911486239457304) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 8412634126500250615852) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1117024657037197376) (lf 13758980291) (lf 13758980291)) (node (lf 62129856913489) (lf 675621314945531924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 116553870213127) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 98961818386484) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 131949851967574) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905708437688) (lf 7674755346455666966554) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 711652314142883974) (lf 1035953265466703883) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 1008906378532094006) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1103496267847827476) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 12349423658) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 1008889885857857560) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 1035930175722405946) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731273482311) (lf 134703462809670) (lf 57731273482311) (lf 57731273482311)) (node (lf 3318163) (lf 999907975907491910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 837768490630152203) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 1080958476085805100) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 981896877409255500) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818464107209818288) (lf 8781505944386189901844) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7674638256168252833928) (lf 136347495432203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 8265096207105371308084) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8486529217773582450784) (lf 14698569875) (lf 14698569875)) (node (lf 141303889133792) (lf 7674638256163890004000) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 88520954929289) (lf 6641602569237720039448) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010591510958326464662) (lf 1008906378532274230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 1103486373048336416) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473717) (lf 108863462883376) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 1116976278928293912) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 8855473085556978401338) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 828744803935240200) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178857)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 8264961094718503436332) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1080980466318344256) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857723052202) (lf 855758702970912776) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 9887797121270329483274) (lf 837769590141796363) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 102815948431523) (lf 9150666019036560490540) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 8412724220483030745172) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 96767089967126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516071190675) (lf 119855827861590) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 8486511179185817124916) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248573974) (lf 1103473177297993736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162383) (lf 93469494558756) (lf 3162383) (lf 3162383))) (node (node (lf 14698373275) (lf 8264961083723387158552) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276715) (lf 1116992771602710582) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 134701315325990) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 13557497930) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 126452897726475) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 94563771875372) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960265924) (lf 1026943867054456896) (lf 13960265924) (lf 13960265924)) (node (lf 69826572574767) (lf 882806691430170636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 918836583665713163) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 7527109350565335220276) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226540220432) (lf 1026943867054456918) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130791) (lf 6272613645666841002010) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 119855828156506) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557072917) (lf 7822257256844736544822) (lf 3557072917) (lf 3557072917)) (node (lf 990912328639266970) (lf 134702523580428) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 855775195645329446) (lf 3195163) (lf 3195163))) (node (node (lf 120956615032972) (lf 1035911484024553496) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705591) (lf 8855355991966666555450) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727339076) (lf 134704134553680) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490133) (lf 122058542137406) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 810742499986800684) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 918828890439909420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698537163) (lf 8855392030659290234956) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662138960) (lf 720657311219318804) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288604689) (lf 5771886603) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1035926877187342388) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 8855446081551400173658) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2105565) (lf 8781587012478017601562) (lf 2105565) (lf 2105565))) (node (node (lf 1253401) (lf 125352782102539) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 1116992771199598646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001951) (lf 134702523662358) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195179) (lf 111062083518506) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 8265123213309972791320) (lf 14966595743) (lf 14966595743)) (node (lf 4362477601) (lf 8265123232001670463546) (lf 4362477601) (lf 4362477601)) (node (lf 61029808365639) (lf 134704133898320) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490145) (lf 130855440597066) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188959098322862084) (lf 918833285130780683) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 8412697176895033917484) (lf 12416589989) (lf 12416589989)) (node (lf 114912724033677) (lf 8855464088253328293964) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 9932963860) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 9150539922645040398388) (lf 62126769446929) (lf 62126769446929)) (node (lf 186922681647124) (lf 1080987064327864416) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293443) (lf 891813892027105312) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 6715425574329711493144) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 100064014549046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818512) (lf 1103503965234642976) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408183) (lf 11812012080) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 7527082324569524437036) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 1080966173606936634) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 84671522357256) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 837764092986343468) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 123151745466432) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 81373255860236) (lf 1941733) (lf 1941733))) (node (node (lf 11610988677) (lf 954863185621057590) (lf 11610988677) (lf 11610988677)) (node (lf 12550791339) (lf 819754092523339828) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 8855464092651374805076) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 12349259798) (lf 2007221) (lf 2007221))) (node (node (lf 10268876933) (lf 126452897726550) (lf 10268876933) (lf 10268876933)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 1103486371437723656) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 108862657576996) (lf 3293455) (lf 3293455))) (node (node (lf 981886983952621714) (lf 837753097870065688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104466155389082) (lf 981886979388473402) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876195) (lf 134702523875376) (lf 1876195) (lf 1876195)) (node (lf 3342667) (lf 1507432) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 810731499300257803) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 1035922479140831276) (lf 12148056197) (lf 12148056197)) (node (lf 13960265864) (lf 123153758814272) (lf 13960265864) (lf 13960265864)) (node (lf 110621361578709332299202606) (lf 104463000387596) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 1026922976333217803) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 8264979113515059462196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 123153758814294) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 8191120065332397817882) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 1035951068658057312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 8486340043499488362550) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810651) (lf 1103464382010146836) (lf 1810651) (lf 1810651)) (node (lf 3326235) (lf 111061815083046) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 8855355973274968883224) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 8265096210403906191418) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 130307497435301) (lf 134706147819630) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 1071961172301643838) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 954857688062918700) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 8486457131592242069548) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 1035940071327055948) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107217) (lf 7010528441314304147476) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805715085) (lf 123151745286155) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 918833285802065972) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 8855464095949909688410) (lf 5704933443) (lf 5704933443)) (node (lf 140753864851676) (lf 738678306798600224) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 18143619751945) (lf 1117019159478976523) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 8412634131997808754742) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 134700241584150) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 130853293113386) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 8486529178191163850776) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 8486511182484352008250) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 16443621486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424613) (lf 14899019870) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122437) (lf 981883683873701940) (lf 1122437) (lf 1122437)) (node (lf 101166882275492) (lf 8412724198492798189612) (lf 101166882275492) (lf 101166882275492)) (node (lf 8707854107422429315212) (lf 9150621000632472748108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 8191048005539336503318) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 116554004594699) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 1026919677798563892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 9150666049822886068324) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795))) (node (node (lf 828750302635278484) (lf 7822230218754297856024) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297269) (lf 8486511180285328752694) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025212113) (lf 1103486373316771876) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 936853188446388286) (lf 3391803) (lf 3391803))) (node (node (lf 10805780625) (lf 8264952087519248678956) (lf 10805780625) (lf 10805780625)) (node (lf 11953940561512599404548) (lf 981896874993221696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 720650714149552136) (lf 66528037642341) (lf 66528037642341)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8264979109117012951084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 136347495612480) (lf 13893165251) (lf 13893165251)) (node (lf 16175177933) (lf 7010483400919983849484) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891648401540) (lf 1008906381149601846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131685) (lf 8043600170231632674868) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 9150621005030519259220) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 8191210135125922136086) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136316053) (lf 9060728918) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 8855473082258443518004) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 1103496267042521096) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 11006705700) (lf 3227927) (lf 3227927))) (node (node (lf 10403094669) (lf 9150422813661565763608) (lf 10403094669) (lf 10403094669)) (node (lf 483373) (lf 1080966172667019322) (lf 483373) (lf 483373)) (node (lf 15504007363) (lf 16443113520) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 107764890763326) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 83571944112152) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 7822338316140471222316) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175202411205714526218) (lf 125352782102592) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 122055186694156) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 102263642112058) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 9150422829054728552500) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 125352782102614) (lf 15101206733) (lf 15101206733)) (node (lf 25233924200) (lf 7674701303260138422298) (lf 25233924200) (lf 25233924200))) (node (node (lf 100615582834835) (lf 1117015861950873696) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 918834384642506806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 1103478675661520916) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 130853024677926) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 8855392002071987912728) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192430) (lf 9150539925943575281722) (lf 105015844192430) (lf 105015844192430)) (node (lf 9003074083391570215076) (lf 134702925938750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440987) (lf 114362497499206) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 1116987274648551468) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 981879282807259180) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104516) (lf 8412697194487219961932) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507191877809) (lf 12349243412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940553) (lf 126450682822667) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 9150503893848021368884) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 9150621008329054142554) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 747685506053357600) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527668744) (lf 1117024658043895920) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107859607) (lf 8412670160794827784246) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 1103472079396962336) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326257) (lf 999900284157935664) (lf 3326257) (lf 3326257))) (node (node (lf 1318945) (lf 8855473066865280729112) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8486529196882861523002) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383)) (lf 3359079))) (node (node (node (lf 106507) (lf 1026919677798285323) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 1008900882987483180) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 981901273039814740) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 90170020102166) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 1026937269984591883) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 98964502921268) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 1117019159881777254) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 891800694129475616) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 8412526029114077249560) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8486529194683838267446) (lf 12416622745) (lf 12416622745)) (node (lf 123709890896033) (lf 1103496268921569316) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 1071961177267748926) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821472912) (lf 9150395803058917769260) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 1080976068271767616) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040960171) (lf 91268592222216) (lf 16040960171) (lf 16040960171)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p32324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40322ddc6930b750cfe34b833e84c3019413044fb8d2a13ea0a2c0630289052e031814a829b018c0a6414980c605220a3c063028d16e634985b88b831a4c2e045bd8d2616f22dfc6930b7d140634a850089fb1a5427e44f98d2a13e227fc69509fd0cf634b833c86831a5c1a0433b8d2e0cea363c6910d8d1b1634886c4a17b059485e510d8d5e1b0a80bc697202d3f860328fe0a19f0b9484d50b380c6072c0b4814480d7425403547398b4600a20f5c73903d5420e16280cf079a0bc23a7d0830e9d418e0df805d068e42ca039c0cb00e5109603384248efb186c15d47798f8e1df23a2c2cd00ba06fc86790630e8a201c3bc510b8a9a297a3cbc77f0f2d44261fc8749898211c2396c8170e591bbe00986ef0e91441e0758151026d44160128412a2070754879510181ea00a287fc06503960d7c0a250fd8396030287dc027082543e632684b08e2b0aa4062905e8497017412540ab8e2a02aa87bc45918d943d60728491018143ce07290f189260302877c2ff018143b632584aea1d70c0406050e98f1a1bf2873c37906d11f862ea88010fc143961649062a1c70b4c060470f80b202ac38788170dfa01bc0029064a1c30c14060507f81ca43823c7c0ab20fe04e2389c0ab0e1e1c4c40b88070dfa1e3c03680070831434e055870f0e26205c40386fd0f1e434c20c50e180ca0b540604723868e1c8a86fc4c30181437604e8478a1b700b4046508788fa016484350d980b2106a3d0c0ab0e1e205c3d084aea1ab016486a50d78e1e02aa86ac0ab0e1e205c37e806ea0cb419412550d3800e01ba400c81b100219e2868c3af172d430e02c90c2a19f0e2c1da50cd8e021d62865c15521930324863c05900e5431625f858ca18700c4035508582aa03241618722a0df0f3417b472380b21c8c3e3874904920034002906e8e470164382872321091dee3f8877aa1831c7c39850bb837e020485d478b900e1e2a85fc20f057542f607990988f271dfc3c950bb876a06043be87c70e6942e616c8660a12b42540f550b780b2030c044806d216b1c0438550b381de04da858c4db0a8e146a857c54719d541c60e990708507020c141477790361dda3c0c80d0f011bbe3e386eea15b135482c46f78dee1eba855d01b0ae142a634d86baa14f20843dec81b0f792036407880c8e2f1c5c05550a58f721f4441347ab90361eaa851c1d307854286352854d0dbd0f1e0e983c6a13f17cc7fe446f88de027a40ec81f103a414284eca730aaa29a284dc4950181426603181d706b60512388c28501561c443a7474d902e1d3284bc8070e89425639c8701900e1c02849c74f21060bd2384c8190e11417682e82f4a1133fb43e9507b8b6241a633c90690fa51d0e041805d040e4224142874310321d3a3a0c05d21111bc6026809e8dd31d043a486e90de21bf43c8907aa1231c4c055507ba0f601ba847c8070f1d42363a487c70f21422e24c8568a113081c125508787b2106a83ec0ef20f942160358003026d420e40c8756a103123c060507da0fa02aa38fc8070e3d41fe38f88070e2541f638a9019026d1d76378875ca0f7001c20d471d902e1c723fdc06b01561fec37e47338fe21cca83cc2dd078541ae8358740a0ef06f409b5075902e1d02397c8190e5d41ce05780b107851e3640b878c8e232064388507185ae0f0a3a3c1cd07851c8639087f10e8d41be09b806b20db1c74835c8170df941a640f87fea0cf1bc43a450658e9202ac3788716a0c7081c124506181f6065a82fc2f120bb02ac3aa87fb902e1c3a37ac6f50ff53fce7f786b887831a6c7f943bf878202ec1df47758d2a100c29f84f88df31be43ba505b842e0864347505989de415e3d786bd0def1bdc40946fb8df6207282ac07d04f9414e04a8478a0a31a6c36f504f90161d8e40d8762a09b1a5c82646fb8df6202435e504d862e0cf2825c0bf0acd4126510839b146940ee81d85708d871a4437086c2a08f1a6c35e5045842200a2821c7ad09dd410635386dea07f046481f476d903e1db281fc69106320e0c19e503d8ade40ee3d5881b0f9540e608d81aaa06f136c28d503580fa10da819c1310699200e40186788f5b203c3d647298dee1ca23ddc81f0f7540c634886c28de71bcc3b8834ca05f1ea43d9c81f0f651d964078764a05b150c04a81fb035940ae35690298262142a813c2dd05354096341867d0dc61b0a811c6190a6a112423850218db6193c80fc81d103e1fd280ec56f2037203440787cc98eb1a4c2dc86d509f131c635383ad069531be26984ec8b030f8c2c04c6d98da31bc2f885f718ed31be63d85f318e931b66388c6f0bea31b2364c6e30d9140663f88720a02f0c6419d4213817200a2108c21104261a3a80ac0670d861abc21250138cc219ac16c901189420302274c0f909d1403e29d8474a01b1abc36347c5902e1f12805c53b08f1402634886c8a00f0384184500585b2190a2c0c49708a515fe2c0857f0dad15de2bc85770dad158e1ee90048abf158c05e855ea00b119c801c48f08a540062a186d69fff085414d4ffd8d7616c47fdc80b0fab206c3ea4ff98a761b5a7fbc0f9020606aa7fac4bb099603027f9c6bb1fe31b747f7c8091fdb207c40e4feb8d3e1af27f4c6a10d793f9e60783a314b13f9627084e300513f8e17586549fc3085416d82609fbf151c7eec4db0a31) (ReplayFast.packedGroup 6 0x240c8e5c3f308c524663de8918905f1ef428e882f120624668c884fa8a431554290482f8f7a02040428e77125224641f7882e923324648e4c4d3238f1eac27651c589be13fa8e0c51d11be0e841d1839b1102470442e51c3847e0cfa8e0c8b9047e46fe18c833ea32702748c951bd8a6a02748ddc18f035d404e0708583039e404a8dcc6e50dad467603e817ca2fb1b94264858c9d3f0c341d6834c905f12fc811451da2fa14744948107024a468c481451da33a147449c853112b61a6c74f88b911be0e84440818f024a048429589030a8a20ba8dbc6970dad46d60c791b1863246b61498398a33b041c4ad869b09a2137c82c8902a2db165c305451da2da240c083919d020e14748b68903235a468c494808500fe15bc2a291b110161e6c23088f3236714d42248528a03714dc80d51b1a08e256a8d6c95b09a213bc48c91a18f5615348d0516d8a3a256c8b684df232224a43de854b23431f2c2b7516d8a3a256c34d8541024a220435e88130f9e0e742b788b90a8a152c494901b831e14aa63ac57520361af2424c40918e914768d0890300fe147449488490a8a15b429984df0a56067c0cc8e2090934684481895b0d361af440987cf0ae2046c8d688488a3b256c34d8081010a152c8b6851ca35f150427c51ad83ce237a8d5c9292353152c28e51918102021426884df2321468608391a3234224a28d3c07d0871469640986bca34702040428e772087135482187bea343041c4ad869b233e128c3d584f507de468481188f2905f20bc35e51a187de12941f98953128e187487e482f820e256c34d882f101620243d58fed09de1b7c26883a70a5e0e5407b832508a200a28cfc80b0d7946763e587cd0f562034277866f0d79466e0f38574a333048c27f51978b3616640145195894615ba8c9c1b108f2077c2518574a1c30bf487051918a3e24a28c7c1fb03e603028c6c125067d462e08d84faa31308e419d5187881213e28c2c081010a14c429c89291cee240a8c1c2930c1946061498392a2ff1b5c34b917d91020e8446f517b852645e618c8392a2ef021403f9170a2eb186c42e91738746237a8b8c4a508c145be858916d8f7e419e40686bc9d83049427d4e9f8736237a73bc4d50a3d0f1e16e8391078d1e4602e8791211e419c8488009049539ce29a852e837f06fc0de8e9e837f06fc73981c51d8106fe0e181bf038e39da74fc1c1037e3a7a8b5c3d922d3106c874806ea1e3073c07190f0a2cf00cc8b2c0cb00dd458e2ce860a811b031422d80390119458629e81b0a2bf43a4036458b8c4e11da2c2c58b0d9e16128aec3cd037201aa8adc1c3068e04da80cc6172031424e14f8205212545660e581fea2af07340ff51558cbe0c2239cc5a50e71454e01280f701f210948a8c5db0bbe1a3a8a7c5410dad453616b8308a2970f9c1f2868ea29341ac125514789aa14628a2c3170675450e24e8424a283018c0eb80c0a27f15ec0ff513d80da44ee85a808aa273186430850fd8b2e16e2143c06321f900361c582cb0e5a1d3489c800d050d44e61c581bf030144de1e183c5063e0e6289ac1db202144ce321859d0c2144c61ea8418a25f18ec060512d81e60532867c1d700c6433a895c24b0022106a894c4a1222d40461729010a033165c3084fcf8b3a17b27e6c6150c211c867e7848d1f9909463908250802740640094703816202bc1e241ed8e061cec0f651278046090a892c111045200a2891c1db2119448630885970b4a090a88fc3db0849446e37e872d22360602872c06f20d6439288ec03100dd446e1c483bea2331a5c3488386a22f0b94321511589221092889c1d7222303cc0a24ffd8b223ff2883c4c90cd543fe30d82b8a1eb130433550938582424c14250ed8c321b5a86dc02301fa0cf412150d98f7219e20dac1b521af00bc035446f81b611ba85bc3e107be1a3a846c2e507891d4606582c100620a7c1028285103e1d42842c6e1201141de3e7856ea0df022440f870aa0cb055483b436fa0ce1c14037436786ce1a1c1b75015a11a106a40fc70100dd01ce02c80728e2b01fc38a481b80ba419240cc0d321d91ba602f86e8902f0b14837480f80fe42da403c691202920160db91069007019c87a47ff836e42123fec47f21b11fce03f90da8e870b243a1406f80b201ba038c05900e101b602c806c830302040c0424980ba0922046c07f01190a160418284830702040c1441b80be106a044c07f011110fe042843e8833017c20c441d80be1072126c05d0499094602e8250849f0174127413d80b604f209cc05b027104ee02d813a826f016c09b443d810a10f2045c07f0115023e03f808e8fe3129422f428781060a1a3f7c16921fd1fae40788028fc7203c3f147b7901e1eda3b8c80f0ee11f5e40787d68f37206c3cd46eb900e1baa3e8c8070fd51cfe403873e8e37201c38d4787902e435a3c2c7870f091dae3c3876a8e571e1c39547cf8fa21f3a3e1c7d10f851ee63e887b88f5f1f443d7479f8fa21e7a3f2c7fd0fc91e763fe879c8fb31ff43ec46ed903e1bb23efc81f0fbd1dfe3bf87ee8f4f1dfc3d347c78f8e1fca3f6c7c70fd91cee3f8873a8f1320643c4473d90321cf233cc8050cf11bb63ff867880271bb400946eb8dd6004a035c0c900b201aa872c05d21c941de077805b20ed443e35790308d931a44364500d8d22)) (q (ReplayFast.packedGroup 6 0x48e637c8814a46f1ebc4098fe8a16b152c28d47f3805a01b485a87f2a46b19b433985088437086c10e868ea4671ef43e58570a463159c05784cea45f0394267522d859a071c848522b84060892914c11d0681489e1f28424a44b0364158809ea4471a8c36e522181c247b290fc0e1243b073c060521b85a60abc90cc20f0535485e61c83a31501485654683a31889484e54383a3187d484662183a31515483e623920d87462a3a40ec81d1011482e7ec8f3d0ba63f0a904c4d50a35481e2fb85b51ff61aea902ca930746312a539ca731855296e52d83a3182129ce1d18a72a4071944900c6f5102147fe40591fd8f5613ba8afd15f083147ee853851a86a3184c30c845286930d243388350a3f3013c09451f78bc609828fac1bd01de06028f8c2dd018147be30c860ca3db0734060478f80b61e3a8f5c0530051479e37190308e9f1acc347428385820bc43a78282a3cb122c2e4841aa3c7074407d814ca3c30e448134bd38d620ddc362493981b2027a2e7c543013a06c208fc11f0b9e24e41cf839d07361a1c8f0867b13da2b2c29e86e312b7186c36b49398d62047c34391e10b9e0e6c1ce8ad5077e2b1c54b854d075e0c4485088211046209c3d587bd0f6e1f3c49c8ac70d5e2b3c34c868509f62b1426988010a12171c7d849398a82150c29b8ac51586479456447eb894240122e7c6af023e2f4c34391e10d621a6433d83bf23d6173c1d183a113d62acc54a83ad12722adc2a690a11042209c3d587bd0f9e1fac4ad86d70d823de24adc5410a8614dc5588aaf23ca2ad23f5c6210c4e189455e8aaf0fd62ae249cc687023e47842e783a1074627ac8f586af17a61a6433d86e30a7a07e449c86d70b1a1514310862509462af48f18ab88b9f1a1c08f91e123d62ab41c285cf17321b8c4ad45cf874a285c3588b2b061a2e543578bd30d321a142a685cf0db6208441188270f561ef43db87cf23da13ec5c984d3100214242e38f968fd717c48f345cf972a153434c86830cf618a43158b9f0dc2188430586d70876150429b8b93172e134c7ef87bf0f6e173c3f551ed8a82150c29b8b9317222e5c8f2c4d309da3f7c22b856e92b71a1c08f91e1155a0e9450b91eb0d5e2f4c33d853d0dae18845cf862b12b547861c1833c92b71b8c357811f23c22f4a08fc699020e047c4ad91e523d647b48f783a1172a2e7c08d862b172647cc5cc86e323e147ce8ed854d0f523fb436d51f1823e256c8f291eb23da47bc1d08b9f0c5647861d28a170d3219ec29e81f912721b5c2c685450c4a128c8f08b9aa3df47b44ad91e523d6047c08386b10d322acc54a8abd155a0eb431586dd1042046c3d591db156147b64ad91e523d6041c358867b0dc247b45598a95155a0eb41d189eb0c42046c36b8ab10a7a3b0455b51ed8dc2256c8f291eb023e041c35886990cf60e941d08a1716562e5408d8621061a2e4c36b84d30a6e14f45cb8b990a8e476c3d48fed0f661bb436d85cf8b9e14228f5cba323d30e8456051e78c56479a8f2c95b23ca047a8f3c4a5204147961cf839d0736041c35886990cf627b454b8ad5158e0ebc08d8ac51d822b2c371853d03f21b5c2c3858d0c4218942a284a315a22b348f1c62b23c317c4810495b8d0e256a8efc5910b61476e26984eea2eb175c3ef87d29d83134c760503b89a6153481d84eea0f7164483d411f8d5e1a1c08f895b22e9472e2a690a122ef15c43e78826a2eb0e741cd8ace9d8342842778bc78f5a208a49cc53d0b0d047e35789390d5e2f1c08f8bba97a72f4c46f8bba97a724e45e3c687178e0e0419e4bc7978e134c3588b3717d6041c27787a91fda2f4c82083ad17392f4e5e38beb0d0a15142aa854d17a62f5c298852b0dc606642c3495b8706255e08c833c92a708c419d494782320dfc19e4939957624a61d08b9c92071a142a08ec091e714e436b48df8d0a22e62a084fa910314e427c485d8dc21b1228ed1750a391fc629e882e8a3b1fc449c853d0a3a255c417c6e30d221b5a3f8c82f125214744ab895b010202148d487bf0f821eb43ce88811206135445c885d128e237c37089530b2e16e41f784050fe223ca46fc51d12ae40c434185b907de13b242ec82f12520214040895b23521f043ce88b91102240c03f885d0a86472c47948b98c2a18644a9917711e52176042808112b620bc49491a90f821e7428e89570d2201fc04186d70dc2237c4a9839b074645dc45c885d11e60a4c04e8e2691030214040895b105e24a48d487c10f3a150444091daa3bb13e434485b8a3b7021403f850107de100c23188f2a3b3137c3ba51d785ba0f128eac4df09f1474e34886e123a3185436b51cf8942190a8e6c0db099d470604e82bea36b1b8436b51ab8c3a19aa440c8df07420494440519381b6027a8c8d0310d0616ea8c2c7c10f3a118a8bfc53309be13ea28ec95b0a3a202c82351738a7e100c27f451d8a3a18543de917312724614372917ea2e71ef44ad8081010a46a4494882fa2e6217446f839b074222e48da88808a3b1ef44ad8081010a14748c289390a6e46aa28ec9530f7a1e6c28e8085105e24e48c98903232213fc1f787f1080623ca8c9d1c1128e17dc3cd851d12b61a6c8bb86b922e623cc409885d0c321f3c48c83ef232524663d587d50b5e19cc276482fa382251c3cd851d010a01fc41788f31232) (ReplayFast.packedGroup 6 0x42b29bec3a118594dee1d08c2aa6f305fc73b537786060afa9bac6a7075a1b729b9c1f101814dc60c381aca6df1f0c41386daa6db13cc9b5c7af0fb54da61f583dd0b714cbe2fa9355265e208a936c5f524d94d9e2029266a6cb0fbc2dc53638b2a179a9b0c62b0bea0f029afc3ef24cd4d7633b84eea6b717dc328535990161afa9abc3a702fe0e52821d043269d4d56351862b0db54d4e1dd836aa6a309f4157827a9ebf1abc2f34ee39eb63b8c2b68f5e98ff152c2a68c7ea69f1354930534d8aaa30629a5c54b20a132c62aa8cb0a6932464405534781a61e828dac69123694d163728588a667134c9995343a0ae13d29a0c3a117411ba6374817aa67f0e845c9533d95620e6c562533b817607fa40ec81d0d794ce61d58bc8a66f1ebc40990a8a66b12fc2c153338d3e4162998c05308f14cbe40690a8a44718ac911532d83920302995c5cd1fe54ca611a85bea64f08d42e05325846a16ea991c80b0d714c8603e8174a63f35b42b68dd2895b03342565125846e449286dc0f321b545d62f89174a4df17cc93752b78d464ada916c05d245947ce35291f2a463124c9185153893e454a40cc48310314bb634f92eca5a3186c968526981c2456229ac53524d148ae018922aa4430b5c910452189b61482883c6e5220d43d630f90f4836b055c0da4817819e205a989c53726254bf629992fca5af075496b50dd8a864372932c61b24c905860e58160a63b17c48ef51f785c647da98dc3ad2081201602d8804a2db185c8b6437582320dd27ffc2db1ffd4c660258242a62f09d433253158ba60012989c18f0a594c460c7930f8a561a341cc530d89424c2e16f80c0a60b12942b7515fa60a457a984c3a1260f0e7445653058c364c0e1d083a510a54c0637b8feaa5ff1a7c82b9282a5fb063c96f52fb863e0da297cc3852011457e30d8851074621b2389c7130002002c8af52f78d1617b297ac5970c2e16ea1a8c3510c1945760ab802f22b94bce18c83948dd3052c896817c800b001437445658942076c2b252f1873a0e6c4b952ef8bee17d45ef52ed89a61432975c53909f54ba6354869f0d4a33fa4dbc9d9136e0fcc4df52e781b20ad418452e5993e0fcc63b480f805a203a808c06101aa4042971c203059a0922970c29105794b7e26f852aa5bb1a3c85b92db8b4200a27f9c69b1fe61b6a96cc1030a4e065a96bc4990a4a159284cc0fb21314b5630c85a3088e182a969c20d04c14b4614982b8a2eb16448ef862b22e949be34e859124de1aea40fc5d3103d4b3e2a181b0a59b14fc27f52cb89aa13b2963d2c710251bee37d86da8ac3144c2b052c98c7217aa963c7cf0ae91e0e3e78782a58b07142838138a5870aa410182c325861c2c39f9097245609241958343070d4b0e1548088a583070c2f751a58a6a11d23dcc69f0a121ee48d241ed836e03240f652bf8b721a2427f52bd868e1ffa0f6c15503da01b295dc8110d7d4ae61018248a56f18ac2ea52b58c560eb491152b38dee13b23c7c8cd074221ca001c0cb05861e1c3c786fd000601b23a0c2c90e814ac640e90a88e7b1cf43ab527f8c421b5a105c18f24fd082610582090dd91c8e2ca85ba8bdf0b3439145eb8bde1a0c2f552af8d361b6a956c4490c15437631390dc91070e8444152ab87564142954c7cf0ae145a61bd92a0800b00440029168a54f077c0b952a58c3a16e2866c3f70f121bfa7edc5910b5d3f260988ea89f8f019c03084369e83433417a4e499c923d027a1c3a706e137fe032806300c237fc74281551db93d060328f3b00c63aa47088f41016e02d40568f4303fe3c1c0aa837b10720d1c1e28fae9e870e147a04e1180c238427a0cf951c9302e405a85669bcf05446f34e439c9205540ab8e429c9339240a98e789de705547794f359f8e3d0479a85c91e853f1e7ed8fc70b963f227edc5cd0ba63f6a951c6df20ef41dc41352a1816e02d4032806306ce1ac41b6831f07854a7e29b818f03554a7643883a111914a6e1738278a5334a1c81552978742218294ac3a110694a4e1ce883aa52314dc36b528f8a1640bc276528d80ca018c18b836ca517019c03292898b2a17b2943c7b30f914a162699283205e40aa941c10923b54a0630386090bcd1ba6374824aa4ff0c7c1ca527d8406207e167824a8f2b46bc09444ad895a207c3d1478b8f161e5293dc63f0b3a179a93cc46d24ef0f7422940ed81da060a09ec1bd01de04f293ac3eb0d1d05860b081468cd314942c046658cca1b34334527381fe0532938d18f0ecd49be40587d50b5d49b634e86b8a22b10d488a8438a4d71ac41bd86c4a09f19d419847678a7a16221bac375209919c62fb86710fb216c433686750d76413c19846718ece204419886710d7547c60e691f089d719cc27585b2a4d3112423b52678b2a16e23cfc79f0fb549962cb828d0c19498e36786cd088611d208ac31d022a0cfa930c54b0a31497e313809d057549761fe840d0051441600b91048ff31f5c3fc525b820e0cc292cc2310681495e2048434a293452403752558f66142a929cfed0db9494633c87af09d9493e30e86d6a49b150c23a524b8c521b72924c6390cc5491e40a86bca48b0ebc1e0524389aa13ba72ace61068e3952819c6ad2065490626f852ea47f1b540d6523d8c420aea8b5c48522d51bce3798822a47348e41a6523b8d7a))) (q (q (ReplayFast.packedGroup 6 0xe84517550f89aa4d5e40588090f7a3fb49ab851aaa1b1eac9e7481d8d3620729d1c17f22dd1f663ec85b0a6f742849d18822a4ab49544044b09a6f62c22a85c229046e00a2a84c6b304ba167ca83c4210bd954161e282e505c217aa85ac54b216a429c820550387422a8a52aca551815540654283a3187953fe08391daa57701f421a47d98fb24aea239c543033e11caa7ec0d30c960b1c82e54fb860e133433254f987462982959c3f3256553de30f9000a4a726941d1896a8cf31ab4186867894ef29dc1d18c2e8feb494c3fa5403a8062c02a7ac6a509b615548fd86dea87f1eac8ed52cf81324b3a4fbd43f13ed53ce5a383a3141d53c654383a5163945de8bb86dea24f013c89354318a8650c2a77c3a5151153b61d28a90a9d742841e58570a9d3079c2b854e784420cfaa72c3a31505538e1c086c6a9c30e1436354df87425172a6ec3a113e55346a688ad0a9b7152c2a68caaa9b30e8458e510b8a96442aa6bc6a50d4e2a724e2c54b0a9a2712a23c54b288d53561d08c3aa9a70e84a68c3a5147129561d18a54a99f0c2413c54cd82ca05a40d554cb880650caa64c019004604a2a63cc25074629baa62c3a314c5437e25a90dea987524c90452418a82063c92053d9a7b20e849eb53d9a7b22b329fed3fd159153060c7944ca97f0e849fd54bda7922b12a5dca2b074a2b0aa5cc5470ae150e626d8547287242c2a5bd14b084952d60d581ad2967012409452518d52134c92854b18166159a7f8cff10d7945be34f916ea95f48bc07280bf061152b607f8148a5334a642b754ab81c607fca54c0bd099d50dea1b8fdea94f0e8c53f4a8d87462a329e7c7cb10424f3aa52c8e50746217aa51c3812311528611c85bc90b70e8c42d549f8746295a9bcc43b26f152762a5869b20ce1efc41190b520a205fc1d392f2a93729341d18c00a9332974a4bc3a3182552561d18c0884830484120833e94bf30541d18a5ea9271efc3d692caa79f1a942a693cea92315349aa548f81ae523602681aea057136c2a3902aa9170fbc965548986f61b1aa43c2650bd9475e1cc91d70729521620685bca4db5104900926ca907095c2f654818bda099c21a50bb85a242eaa3fc30d069951f630e8722a8f718742e050578d42415c965501da03a1af206bc1ab035e035c04f474f8d2616543a750b589aa42d29ffc23b0b814f0e9ff93c2a8f330441d08aeea81f4f2ca078ac4a8ef1bdc27854758d3a2c8aa39c4990acd51c62af8f94a8df3f4c784856d1fad51b6a298392a8d7153494254698d361a8434e8b88a8cf08e419f53e5a7ca27baa32c6a10d3e2a72a31c3a313d151864f983a3158d517ea2f8b0b0a8e2bfaa2fc54d0a962bcaa2ec9fd07462b42a26d44d072a516e0e681aaa8b315042805457a8a60e52a2acef91f5615b47d75453864a0c9c01454518d7a513e350869f168551360d581af01ae07faa25c23b0b7941f602d907ca8671504a1954498d6609742ca85e8a88f153460a53d18d664f42a22c555255d510e90190a8a88318ac2fa864ea6cf188c9b3543f874a0e84519543d82fe147aa1dc4db275550e63df87b7205550de3db87bea86b089c15e543382361402290c17f0a4150c630f91b4a85f0e8461c53a78a964e9aa16c3ad214150ae5b98c2b075a3392a14c54b2635509e35985a10d1d32d62aa854b1969509629f8099082211e2a11ca3314623f7c51753ad8a824eb2a10c3a5146d507e2aa8caea83b1a2c1c9541ba1561af2a0cc3ef09fd505e2cd822b0b75461e26f8533230d31e634d869d18f1505629984df00a6013c27f5357a6ae4142a09c3c50725504680e90a8a81f0e8c4f850538a86414a9d7d3af0d7150361d08a2aa7cf0e949f3540b959e50261d189faa79f1b6c9e7856ea7ff0e849ff53c3a78627faa03c53d0b0527de4fb8acaa80b0e846215403874a29b2a00c3f312314bee12e92faa7ff0e9451d53fd874a28c24fbc3a313ed4fee56493f9874627d29f9d3f327ef0e849fac3a514794fce50083a315a94fc61d08c34a7df0e8461153ed874230da9f5c67b0cfa179a9f4c4a30c5219929f3c3a114694f0e1d18ad28fb74f0c3ed53e587462b0a9f1c54d0db51f7e3ef8808a7c3088c84fc5910d3a427a9efc30d0d561bb285cd0b90cd54f7618f93db8d660db2293c5270d1d4f661d28a34a7af0e8c4fc53d58dc249aa877c30721dd4f4e2608660a7a30974873479f88c61e7c2d953cf894618a433053118a6e4c4293ac3e924e94f362648660a7970e849e4c3a514594f1e24d80c0a5f71acc97d53c586060ae29d8c30327613fee2d78ffb21514f0e3d784f4a7831a7c61053bf891e126c33353bda4ba16e29ddc4e7032a14aa275c4eb09d94ee6181866aa76f0fcc63753b58d1a0e529d9c42f008e10da9d8c23505714ca61ee9328985b30b47ef8c20a75f202c3de8fdea75b3f9427c84fb07ba044c01453ab8aaa14629d4c0bd0789440627c84fb07ba44029d3c54d194d4e9629f841123314e8e34d9066a7430b748515341873a4d029cfc025003604a29cec39b15694e6e1cd8abaa67f2adc1cd8acaa67b4cf41ce933ea7330e841ce8b98a72f0e849cac39d172d4e4e1cd8ac8a723008c0cb538f8742303a9c6c3a118494e2e1d08c28a7130e8461f5387874230f29c2c3a1188d4e0e1868330a7030e84605537f8212) (ReplayFast.packedGroup 6 0x10c22acc3732c3d078603380631d465894b1096252c363a5449f869f00c601844218deb2c4e37d473d8de30192587c1b9833911aa227c73f8feb03c2080c018880900de3fb43d981250dfa23ec83a87c509a642b440f850b26ea12242ac5627816a02b40ff562580c63a5ab11c06300c2046c0bc562186fe587e46a961d874221eab0dc06300ca3a1291dc30d24760d3a74ac06500c63a5474291692c36227a74ace9522d2227a74ace952c37392403389110a0e04c442183851f093a5603280612c3221ec1c0827b04620194030827d016e02b403380631d363a542e689370d5e582c362865d061158661d088d4a3ff47fc35c5617863e4602b0ac31107520d2ab09c911254a0fbc2048c6f11f558468e4880aac1f0eb446a560d8d664a32b05c06700ca17aab04d183052650728c1c61b2305581e2049266ac0b188432e82bea5c7080c37792e2a66b14ec99a51758d4645d209cc151027156fe29b95beab9b1854ae6555f813a557aa9ec5372a79462e2a0918a8e9314fc3a453278c4a4c9ab01c6e121e940460ed90108a6b186429a55538a6e554a117c625045d475629991d482c303cc0b052c381864b0a72ac1531ca940562e99015103d04e60db8138ac03096c2f455ff8b72505c92e55fd8d3e467aafdc0e3213557e611085b4a8970b6490f528b86460c84359928b0b2a542492e944b2aad397e72f8e0702a63a5aafbc54b208157d60268051035157ce1b5826506e157c609f836cabdf099c1b655ed8d0a1a1c08242ff85fe18f433255eb81aa027a2ccc599080216e2af4c26906e1579e345868306d5579612a821eabc707240ff55e18bc21a3aaefc4d509e526261d58988abbb076c1e155db8d6617b22cdc4df09c6065a117c59b045e16eaaecc0b12675575e0e48196abab06c40d680f523f133460288128996b0c8c0cb4cad996a32b466855a7ab4e312aae9c1cd03515746014818b28ad55460cb80b500514ba697495508f031e041e85493839a475a721d493269d379e31e860c93d70e6c4f54ddf9c8637c46f38ddeab9f046c8bf55cd8c721832ae5c61d0b75572608b80549f773eec7cf5391a7220a6a7a2cf471eba0a8c71a4f1183b60e52787c18b022206ba712ce251e8a38ac1528f109c4b389414f82a91c4d389671282a31e1d3c7678e8e3f05523db2ae3c3ad0756280aae2c52d2b87124c2b355c1823207faadfc111031a06ba7ddcfb90db23eeaadec3a91555554e0c6955285a70b4c16c860cab770b4c14d55b983a2051aadbc0530b7156d61cd8a28ab670c6419e4e4d83a203ec0a24e4587ba00a26f1cdf51c9a378c0aa8e44827303ac09c4df59bea37ac0ab8e7a9beb05440a98df4ab630fa422955af86da0da40eb8146aa4702bca9155ad8aaa307aad5c11902f156a67848e131ede3aac3ff8f3cab4f2fc41d48b8eab4b165c30e916d0c22083cacb55a388a245b2ad0cf791f2a1b647cc559f831214aa91cc69b2472411a4e7c9cf1cc12e8e1cf83a3174555ce35995570d1d55b6ab69572ab3b1874acb916cab37137caae559986da03fe07f868eab2f184431e829aab2b16ec34585990b360cfcac9c1110051564618d831d0051555e1909590a217019405b955688df01342374a6b94d6442c4fb4a6b94fe29d42a38a6aab230c8c0144ff18d363fc237dc69b0df5000e02e8002aae72e841d78b4e995b15346564c7f98fe55caac7c18d0a5d56365d1839d15a9562e08a833f063600a2ac4c125068124be4a0892f0a8e247aac3c5411fca00a408984faa37314f48dc55858a8a3fcaac1cbc1073a2bc2ac0c09d249955fe08c8340aafb0eac1d68b30aaf707e42c2557992f615544bc49cf939e3a72abbcf791eba0f34778557587522682ab9cc810aaa322a4e7c1531c1927164e289cf0aaa271a4e8c9d1139b151c4e6471380be1c4aab8c6b50d1d55be5c983af168155b61d683ab167555ae5e0839b182555a60c4852e985730ac2a58c34aacf14dc0cb40f9972e15545ca40f781ee03e43474b6d8d362db281dc1092075559605980bd03fd558e0e78566a6e707dc9b9556183aa06b2aafc5430b15557629b8528aab707fc0d455598b2e4c9630d9324aaaf018c05a83c306cd555604981acaaa7139c29555518d3a330aa3ac6bb215251d2994ca97075e2ab2987c5970c360a4c3069329031e14dc987839705ca076c89b5329aaa24ca285ac3ad2169554630d8293013a08d415e554f89b6147a994c2930b2e186c308860d09364ca4229554d893a10daaa5c43b201d55262fb83ad0781551e1d08ae2865b0cb427955458d361a7c66355438d361a845c6554187422d32a9fc5f30bee2c7aa9ec18f0a5d54ee34284f8aa7307cc0cc91d6aa6f07e42c64f438d4a3d0a814c555205154d6a3486b8995713542698caaaa6704c474b54df85ae0f12a68d4df29a154c61d08b26aa5f542c19d552d89aa134c60a502989b640a2a95c3ef24dd54a654782231649549e35290a50db52db635286a716d9549635791e6a3f71a942aa84db23f61b6aa91c0b30ad15486834931caa3f135426d8c88898b131425b80c0a8533fb4a14551d813e06b296dc59f25b51d2630f84030e91520e2d094829e871ecc7f684db0aaa142c36f812b1e85546e0c78394aa331354a8bc55526ad5456352813126364296852850aaa271a6c9ab86bcaa23)) (q (ReplayFast.packedGroup 6 0x291c42ac23925e9162642e8855148e17dc2c48a4a821f5644014810f0679203626486e50c2a19822c4ca2b140e1624411880d1fd1162652783ad148228fc98d942d0a8a15545228a4309921b942988fe90cca162440a82e703be1e141e84a3f8c524dd4527485590ba281c42a82390b2a16f41f7840d07fa1024ac88a3f067e041c7f4880b0f5613c42698a4090bb473452683770d624514826804f10ba292c18b88552946291c2f88a492a120974a8590db06d9473618b837324024734524520186e60c5c42a86b304ba0db48c49509067608dc86d950a90bb0ddc42e51cd8be64624523515b89a64cdc277513d899210e2858c125209941f629b91b4a0c712642294fc18c9e1fe63fc85ae9f132f541d78b749e7714fc23c4ef38d6639ee2ce85e89cdb3f9427c4e11a77e18ec3054df78fca209249bc4510a5124ce0e383b111f524be2fa90a8925b488c844931c921f178c21a490b9fc209da47dc0d30902417a468c0531c89230e23491cc917b1f2c410856f0c8e1b6a44fd611208d22262e985cb1f1121ee3ea87ab0b6a0cbc27948778392038c840486b81a60bd425787a70ebd219622d913c843b0a6c10e860a9063165c30647c98a664b7a3c7cf23068e3de2379c3871d2d17be061916a86fb1024312926684a316748c140578d4a1bcc8504013817202d42b381e106fa004c031806102f2397c42d8f9480270df405c80b50ace0784033806500c617bc009869b208e20247f6878f0a9a42847088fc11e763aa4736893f059a141447d80eb0386054c09b820904a1004e2f7837d017202d42b3806300c2004c48e8385107e589c6f1401383c2019c032806300c2015c2a686a51c9238447e08f3b1d5239b4418802f0a0a054c075884b02ea077c432890922fe24b42b887cb0f921ef47f682091fbe42c485083d90026418a432c5050d4a15342b887cb0f921eac7f6820918de42841ea801322b517be1be806300c217bc0ba81df10ca0e144b24865923e078403380611fd6202c40987ab0f9e15c443d917f103e242a2f7c0b5015a018c030884d03fe378a1bec0b9016a159c2f7888906fa046c426886512ca392443d92fd125d219648f80b9016a159c0f08063073a3fac45f881325fa1f3c43d8e11121e3aa21bec5ef123e222408381e100c6018400e8015121604a48ed87af0f56204c3e5837d02f6077c435857086fb247c05c80b50ace02dc1ce88bf1fd62594724837d10f60f1480d8841831e4ed22f7c107017202d42b381e100ca018c00e8015108204a40a7878f0a9a38447248f3b1d523e540b68f07019206dc2f7854d103a3b0448448418156219443d8e49108221cc48e881d1de60194031881d074e0dc418f89329083219443d80b9016a159c42080b9016a159c7088e49015a018c08d884b1d5205540ff8f0690831a940f080651e76018c75480671f82141444f8e11023622f40aa80c9036e2104352881d059a21da45ec1e10d4a506a432c0b9016a159c26f85330a56219470888bd00c63aa48c58199106a055478348bd9c22137c299852b2316018c754901b03323c1c0aa929290cb137c05c80b50ace07842a68873073a24da416c39b117902ae055882d10ca3924455c3a111092196055882d03c202dc05a806700ca219448e86b10d5e0f144218917123e0eb47d08f2d0b9a3ec2432c865015622141d0882c90d7019c0318f850a0e3a5a432c1e10a9a02ac416806700ca1abc4ac8865070a3e5c7c285cd1e45219635881e10a9a22a405a80ad00c607fc42d81e7026239ea416c1e111ca392447584a78a9a2332055c4a701561514342882d10d60e7480d88aa905b078446885471199129e1d084a6903f31bc40f8574894f02ac44481e10a9a21ca055c1e10d321a0c05c80b500ae1af4405880910261ef47f687cf0f1e48041a186b30ace2194435882d11ba23ac9aa881d0df6238431482d10c621854305843b1fbe234422488c30ade15c425381b901561dec6fb48658742219243bc6bd10261f3c40487b310161ef426d916f1fbe15bc285808108fa41f2432c6870d0a222440e83ab074e219480d8395274621da900c6990d7a20247f6920124aa222498d886089bb03ac26e850aa4ab0e84900d201103a23aa900c891017202d42b3893e9de723341d6889a9c133a647798e08a30f23ac1d088889d2b14dca604df7873a0ed24a0c43b0c1524fe03280631e760d1c754493b874e207249bd01b116103c607880eb09dd24ce1ce88b0925f0e7445f4923873a0eda488c4d30a11243e0aa857091f7174c995489f903a0d1c92a8fea90f70784497854d0a96243a42dc84d0a9a20fa421c89b0a9a22a23ecc54b2a1d07860f089108ab3480435d41e183c224dcb0c887b0fb2227c4a0960f0ab11f6635983732519156603281e1126e019c2f586291d2a24fc7f8894083c3587c42d81e10ab2227c09888431d2a24fc033806500c20dfc13d822104723c9c7c489330ba21f6242dc1e10ab2227c09888431d2a24fc03280610be624cc42d887b04720dfc13d485b8ab2227c74a893f0be624cc42d85f512761a7c18686bd101620243d596130b1e1bb242dc4d309b623ec8c389228ab3156442d48d582a605446fb485b816e02b4032806104fa09ec46a885b061208c4b0e485b91aa0194030827d0606216a6fac30f0dd9207e1f787c58946) (q (ReplayFast.packedGroup 6 0x45cc6498cd30d0a32dc34c8687101651cc67791ff240e0fbc1f98c6b204643ec8d984930312159a8ffc5f709a6088419f810723fd51ce65b8c9309a651cc67583ef07e631ac2609022a8e71eac2768c92a2e71a64342868719a651cc58a8125067e088427e83ef240e33bca0a81e10c72573430a962129f6083c8b98e4504621bc4adf5473873a2f7480d924127db37a4a394cd399a64fb458a4cd3ad76202c3d58cd3186e1a1c19f8231294d45ce342917299a7334c08381252486324ab5dcfeb196d5ae60ed8566ab03005c08880d6aaeb186c149861086bb0d741e252e3889244e2093c23d024e0cfa8f6c3ff09f914863088399087614824cbc6272b01262665686da8f2f1a2c34183688e6f189411a87228e670b948f6470d931255d41d683af132d10f6075834725c5022e24080c708b214540c187370e661e5c386843d000e022ab5bc6cf0361574e0e995d2a2ab0b648aa56b5809a3912895c64309361842861c0992ba141b630c9162826f04dc83690c2a1830b04860424d849a0dbe018836ea1f30b0c23f85cd21f21e8c847909722555ace30d82bea137039484d4249868e0922b58c5130ad157862ee95e0a1370b6484d56af8b3a181c2f456ad8bc65aae24f8424ad53075c0a656a781c20a1a9a3c64b268d03fe07e80fea0d706e41628786849f41ac12751eba16e47aab52c03123eb033403750f981a643e2860c29f05e900263e387a480030004004914883df0f340dc81ee827b04f486091f4ac37024c0d8558d880e01dc21c51e9ab1a0e6c8f44a3b873a2e4a513ca3b0736289aae3c621060659caad3d69d073e0e8c5564b85ac362fac1d48b88966f2e1461f83a917c92cd659a8b49075e2e6a59ac3ad07562cd250bd61b075a0eac59b4a15942a281450b83af14792856ae38a15075228a2abac9892aea26d24cad2d304fd26264c48994aadb55b4ad356a39fd22e12b50cb47075e2e6250dc39b14355a7e2a18478ab3f14dcacf569d87420e941ce8a16ad37150c23852f1a5e2265c1d089708433009c10c95cb08255a6602984128fe7030c3f95657809a1a4c34a83dd2cad1c3e167870e9cf718e473d4419801e1062b4bc39903a60e4a4c5c1f50b0d26264c4898aad2b0eac1d68b32ac9f2d945e083a91825584e5e68b6f07523082291c61505a6593a235c46b0a46584ab49c53d03f245f2b48c11b01ad5a3e12e827cad1b0dcc826568b84e210e2b44c42909f15a1e1818662ad0b189c80056838d0e1a2c2f356819dda055474952f78d0e4bda3a5c77f0e9559fe298852eacfb09742f6868b06d159ee31185b8acf308c4abf51b58c4246d2b3bc2b105ae0e640e980c0aceb165c0128293064e460c80c839909360654229567384620ae2b38c6d30d961632b37c64d1ae12bbe24d911695bf2b7c577566d8d961b44335566b8be6277ab34d53f162e17d458c4adf87e62b7ab33c0cd01963672126c2030499599624c84a10c15598e3ea85b4acc30e844d9565f81a60bc2b2ec30321e929161978a44a0d341a42d7565b84065966161824aa7e34fc4589565788da104a9efc59127bd595607082beaca70e8460b4de78cfa1b446f356518d261a4434a8c98ac9f18f4331564d8bea276264ccc99194217c464f564ba85e2c5a17bc75d07420bdab24d3871635591634986952c8a591e2fa85f71929591634986952c87325c2f98c9ca0271b4c36586d12025512ea258660a0271324883901322f95906266866a81ab036c06a843693a31b4c36584cb03fa16324e2c9c513a22752b1fc6b306e158f630d963b8b3a1832b1cc39d12f9453e34a914eac6f03dc014532392324c8ab1ac28f073158ce312823f0e45512e250944aac631124989562f8c3a1982b16c27704f201f41c34f11894212648b14de983aa3c4239ec05900b6017c6f4422585e21cf4112562b87320cd41938128ac53009c00f801928d957ae2a592aea14b1a9485286de9cdb134c35290a10a9a42923c5c5411cd910fe1eb843f0f160fda020c0412bd5589e02591928a4f149c1cc55cd8b3a57322e0c6230b8158961b99144a04317c431586a32041588631c9162ac3f0b7cafd561d8c2e16e2005c2c30b9a002ab0dcc45173a0ebc5a5531589164c52866c03307ae116c8669339818601ba80ac53f0a011d6e60e9339198d1cee7e7864287ab122c10183d5202915662ac865483df07bc39d875aac33381c0aa8e968437086c14d5613893249dab08c1b702aa01aab07c5390b0d37be01681ec890b37bc0aa8e74800b1734002441b87b2121420d55b983b2052a70dc75d102d0a0e04180811c350816102829f0505543e0138025065242daa60c42d0b1952263589488a947186c3f8540d92fa25e42a68986a77f03748ac53378dc61632995c1cb03554c0607d95b8a5bf010c094529381ba07fa3c8c49707c61092008c5cb24fa1d2c3bf85f880171e4420d800b0022206a418c6171061495602d805d069d480636682b8a39b188415c50fb889239ca316c62d0aa21b6a7fec165149f03cc0a44a4b83ae052a523c7ab2505291634e8ffc9487032c7a0806e94834c046374a3f80a643ec1214a0780a6090a2c4c58913df50344f745898b1229341c0885d148e281c3708a4b0be240345244a078b1229341c0900890bb0e0411c833b0d0e1a2c36286cd0b7516262c48a490be6) (ReplayFast.packedGroup 6 0x240aa25d44b0cd5521629f84f88e23020c388547381c207faa33c131069d3a0e14c821e9bfb3b6474181551bf9500e1708260a7ff0b840e983c4a7df1644647524b8c3240028cec11923390cb63d5832d100119b62c7866d249618320aec05b00b205723cbc7970bd14fb61d590a0a78f15040d84fcd8e723f32194c25d0bc2578482d832883df07bc40b43c385ca076c9e381ad09420f0c0c78568a78f14dc29e8564a6f3197432c86d6a6ef1a2c191832124ba4a929b2c6e12d0d37e620285c0806f00b401b80391bf14d4e19c91f8871703748f84205819e0f341c58204a5f306b402481aaa55b013c02581aea553016416187fa86ef0ddc82652818bee08e461f52798dca474291dc6972b221a3a919d57d168548762a592330a3547fe4c38aab162a2bfca1c8b0aa3e7184415e849b24f133c66568cf0a2e71574acf51498c324ab2897c02705360b7c96a50bb8b921422827c5a525c540562fb83c09ff31b8497c4fc18d4a4f8ca9391f3104e05449544fbb8c360a4c15e4f898faa1d8c82785b09d3f187c3728ff891e71b944794b7182422dc2671c62104664dda669c121237d333e30a96212b9a16049404ccdabfe505c8cb925d27fd32de0a0831f26a532d631c8250994b18f48974c93ab220cfa647c3f30b5d322e2ca948499031b3c23c4bcf809e01140bc4bc386062de631091068cdf19bc2774b75846258925b8c23d237d07f60fe858496bb2a3c53e84a514992d5603282e3278d2cce24c921c94ff0fcc7dd4a6d8a8e331a530cca90a9a3332529cccf29b6338a4ddc31f1969266e03f82c105464172481c5f10b223f02424d6191de11d3618f8c6a8e33100c80a45bf8c4a16fa33ac6830d0a212209ac629106104ce09986750d0e04d453f90470de61a14343813518d64fba099c1330cea29fc3428687026a31ac580855509b6544a099c90302651bce26d95168ceb1a1c099965315ea46345aa823114c104d609986751786237c09281348ceb04cc5998a7f0d321a142e187190e9a266c0988feb1016204c3ea87630e5226ec1f7840917aa1bcc2d9867514da48e2379c2210d3229fc59987190e9a266c0988feb10121db434386f314a60cfc55b4a539d3e2e624ddc4fd020e04940ac815b156e0324186923b066248e4166820300624522379c7190d5e1acc099874d1666266c0988125149e1bca3a6c1330d0a462a38cc133166629fc3428b672316150427d81252c7104ce343868502661d3463589bb0e322edc1cf8a53073a58cc5734a6d875a2e6238cc74d0d0a29fc38c8687026631ac4dd86830c2e4d9444f49bb97aa0e6c617474d8e3204cc53f86b30d0e26ec6658555208e20743a68f88937729fc82388090f663fb438c8b3303c21a6439b89bb09b6155495790512636142431483a7075e10542f5825717321a0c343839525ea185c305818b047639142dc49bba5ea08e4a01474d991e54646654719982e04cc657873729f1148679e83471d5504d61ce8af482671a648cf8b3314fe1a643bb87ab16ba14844dd8311075e29b42698b67208e48e440e8ff11002202409a81330aaa164c3b6834b059e0e748ed889f07ea042c38c874d0e5a0a140c1838c94db26ec1cd8c16937729fc5998b5d0a421ef43d589bb14da29845e18ca50d061a1c149957526f20e62536c7ab137629fc34384d3208e2dc45369517143d2dc63d593b70f7a29fc34391ff09a62f3c5d58555259614641f7843b2abd26ee343868513764edc343868518d632dc5d549bb98d62f0a290c7bd1902294c5b88c8b18fe26ec5db8521075a3022290c6830d0e4ac42fb8c910c420a4c2904b7199021a1c3428c6b176e26ee5b389bb16e20e745734b718d0e251a5b3c3af062204c491c4b5d966629fc3438685074a2d745738b6718d60e7c5db4b679902322c34c8687208e20243d99029128e26ea5aecb5d16aa29fc82384d3073e0e8c5b38bf90c32324c6114b678d0e15549ab8b9896bb1eac5aa93b729292d561d18c16966729fc3598b6716f242a440587d50f56334c5ba8b33141e0e945508b7116ba4edc5aa4b718d0e1a1409284fd067e0fbcafc4b558d662d545bc8a7f1666283c85488090f663fb44058b670d3232dc5ae84d30f7a1eac5b885552486146c957905109ba0e7c1d190ba96671acc6698b7514fe2de4854880b0f7a1eac5b38b3316ba4edc5aa86b316ba186c649917329162dc28b9c61b0d662d9c5ae84d3192645ccaaf51ff84a20a4c3148393074e3fc2599c61b229e1acc3578b470dce57341498b3299a729fc5bc90a910161eac3598b670d064d9c5aa8cd327da2d725bcc6b30d0647fc5bc8b7527db1024b0e4b79a3fe1acc3428b79141e22e409283a515412de635985f716f24fb48ff8621229e196c5a3825116654fb635985f716f253cc18186390cc94eae09289f6a3ff1acc5b38a7f0d062d74269904710161eac3de8cd316aa4d9c5ba85f716f2187c649962122e72dc421d93aa96670e6c5994cd389a613b41f783f32c3a2dd265bc61919271a1487d91b3031251ca53fccd3162a29fc65b86990d0e1af440587ab28ce041c09291db1925334e342868719a60e745ee8c6ba0364fb4a9e4a7f996e57f46759173192647fc58a8cd3074a29fca5383ef07e631ac04e8534a94f1eac65b8c6f192551ce7888566a3ff1acc5be8fe919d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bde1d084a6827b1bdc03684a7027a22aa458c4a7016e02d41a183ad078a3de209ec06300c2212405b80b500ca018c09e8343078a1e3e3c78e96827b129c37b929700c6018472f81990dee01941b3910b074e0e2403380631f0a3a5c75e813d0a0e20748c34871874221c237bc06300c21bdc424485f8632546a37bc06d0dee24740368dfd0dee242405a80ad029e392408381ff0a7a129c0328063116204c445383672c1a0e9c4aa896510be1ebc8ed485f904e488c1d1895f10be1b9446e48b183be0564a1f87268def1bdc1a180b51c92066425380b7078a4bcc45f813110b30e6c45846f79c9206640838dfd094e1bdc94683172c1a451434c910b0d7a202c3d583a311fa476c8d6885891fb08844808857213e08fc47e46f7ac6e226c44b86f70d79392603180611cbd22fe031839b1d260eb445f4dfd80c601840928e5e8def1bdc8ed48eb824a13f4346833c90b73de403283471e4501b695084a7016e02d4056806500c601841e286c903c2392442188eb10b607fc0f38dfd00da0d1c73c48eb91d6018c03095aa927f019c03286af1f9d23ae364801291cb17dc350920291bb18848db48cd80ce019490544a7894e23aa464c40921f922468a486892365129e25388c903c202e405a806500c6233400985670a9a3924472937b0df60e9c49f862b11223f1c46e48c9919223327e3c3172c7d2326253960b11ca1a6c35e880b0f563f1c464970291b3141c75648c980ce01842fb843511b20fbc2048c6f11915c0e03380631d56141c7e157019d223a727e3c4a72c16239434d86bd10123fb49aa8fc70db5582e32280b9016e019c032952511ba190c3158fc51e7e17347ec4fc78c52582c46e48e18b2217c42d744a791c25bfc0f084a711ca5c047e344a783c2129c724570189461a6c253901cadff13247e356fd8d1a3bfcb7dc29907315236028948cacf70a4c8d683970d160c7c0ed908d230558de34f86a11135517e030806302f1086e305861105be086a95fc623081e14fc95f51dd880a59ea7b8c10301ad38a620490310d9a1b3c8ee4b01804a0074b4691252c4926ee323864d1ee118dea2f96371601031e0638e3301a638a2063c0c5018e3d6a258c9bb0726065a004c4b10012120c163864b0c6d2dbe34f8b6eadf33f9427f56f7875e2e7a750c3f3240d3a467d785071f4139f673e8ea1079a3a42b7ac4db180d5b163478eff89ce13940144ee79dce5b141e68f5b0c8e3d82258c4830c9612c276fcf0d1dfe174c76f56f38b1a073c2c156f18b2e5bbeb6494948cdf1eac33756edaaea126c8c14285840e0b2414256eb8c361694148860cadd33f8430656e785261df2b72c1952dc7139c0824f4181963d048b3531581864c52b1bcb150aaa2bd2a0fd41f19d53fbe7f48fef26e93a1e02d805d1d0d3e7603080432c6d3c9e08681a891133e744448f269cb3385c72c82a31cb52a2e5428a8f152624b454553478daa18427b5c483268d34067ea86491ed533fe67f8d010be233eab70c3bf28a6475ab6fca8b151e17c454256dd8a62156c296509181060b0484856db852620c2b6cc68d09c2138ca85918c8fb70fcc3ed8c8eadaf1a1c34585e8adab126c93b55e585221694af256d38522087ab68c2910b4a087ab67c6a30a961b7ab66c40521f95b2e24d8452ad9319048b153bd845e4ef2b63c227046600a2adec3ad07562a52782d5bd15813bae06492c09c9f393c46a8e7c9dcf3bac77386491e093bae32686471dd55b167bb8f590c963dfab61c39b17c15b061368370a1d70bec87556bf8756207259bc3a116312cd659a8b36ad7b03f4b5444ad890612b23f9c4590fe5142626d85550a115aee1d790a0acf30ebc8204b6f8d421a6c5b7565196da1ab45c74ce5995a33926fbc5f11bed09261668248a7c71a949f1513f839e44fa708c6151c2107f626581fc871701841c555a7853a569a8aac0e522a959161bf9678a77f5914b285339805a4ce20b3c167277d1d1e16b87469187123c46152e98d6e4ba29e9c61f27a54cd63719334a1fb185c87e56218c2a5882141c07f050541860e89060ab330c8cacc55978c2a565aa7ec48329f940a63529028ad0f032c8b550db802e436a974c69b25d1431629d90c4a76318949d854278642509a9e9c6e127a54c2e3058611093e4c2ab40c99504f9411602790448803013c01491f9048610043c556538a721b8c2c156418246044c96d54e7a9ce16d2991c3f326454d269a486beac730b9c2518654a6d716449db85f126d6323a951c54d254558ce310914eaa2f0ea4a8b561d8eea1a1436155fd8ee20d2aaf1c61d2c81493e349924ea15704c4afe471ba1563faa26ec385201907aeaf181ae8217134c34f86bd2836202c40488130f561ecc3e791db18de142c26e856f007a06dc0a8810b01a21c6c0f55619899a57fe21c911f086d57f61d7831100ad57e620584fcaa33189c8e05517862240ca896d273225a13ea901d2030d75407eaea82be8ca71b7480f865291e718ac35187f48ff70e14364441d85c609f2123c69511e507be06781ee8277500c7f0839280db5a04702400f818600b403686fd0e3a1e3403f8059038a122496285070ff6003c09d82470839544e29b818f01ad53e60d391b6a9e7165ca53c405254937de2c893551bee4adaa4ac6110c16522e16f86428feb1fd432749038c56) (ReplayFast.packedGroup 6 0x18541c88fcd0c1e44d4263809123492106149941d2ae91806001818f24821144a2b457d89be1a540c792410afa18041cb483f908254f22bec0030a62063ca9e929108a215f497c9456907b0b4c06c8308907320e41c890fa907712842b348398c321124971860f0b3a44a240fc537103d20d69898607262120b608391be903f000c0c7881f20360484b7e482b80063bfc49b8028903f46fc18c818f2c624ab48d680d68ff31a3c39cc0030e711f16001952e8f07000c114950b0b465b12389c0932dcd1bde001931120360a3c77f462fabae06c22acc3ff290904de06581368973000c090959285fb000c04e951905fa0c142a185cf035e4cb425c8443132d146637293cc894f03cc0a340ff81fe051a0f0c4570a3102e618988008043008419f40b7824a463434684fc816b04940d540ad8a9a3e52055c61b0c1901b634692ea80cf14cc8e24065a3ce1a149754063a0ea1bf48b240618a26114a010c68d09fd007604f81a8802b08c48c6401383ce1c6a001c013003a019403385eb002a129c05c80b7016a018c39d893f0d660f14001884b12ca229c48e83ad02623a72001c015000624fc05b806700ca17ac05c873b0d660e1c342806100422582030c6b30d0a00540318021109a22a448f81311d5617dc42a894c804302dc05a83c500ca019c2f58629094e1bec7f78ff10a8a210c44d83ab03c21554446889d22f214c4303852880270074009806700c2254421a843707de128c4ac806d12aa411c40587ab00422514204890118de245a036c013003a2544033806112b202dc05c8643002a211c25380b500ca018c8b483c511460eb47d98f2d1d3a3e84706862f02aa395498a8ef9034a38da010c06500c21a6c90385f704424a6c2ac401f8d2618942bf401d8026000c010801d003e256200ed6ff03c2004c0338061086e128c00f84a7002a211c4aa81e7258e411a009c013003a000c010d6ff01550076009801d0006129c01083811055008600980b70b8602e43218003119a0e0425385f11105004e00e806d129652940308067086e128c21a83ef0b22170c032802104f208c4056895f2dfe004a056c90312c90086173830312be1f143fc8654803b01b400e891d002a212c00184a7004204c4453837311550086033806500c63a1475185cd1d55007637b84a7002a000c1c0929500c2019405680b700ce10dc21a84050172133c8f38683264a0c2413c8409002a0074001838119a21a4c03180211bc51bde03680032dfe02ac05a8015015a07fc0f084a700ce019442581e7103d02ae3618381015507a67db8f310b9a3e92036c69d03d201b437b85f50d76204437a806700c210dc251871328822532389c1e90d3a01b437b806700c2129c34e85f50d76204437a843709463f8c05b80ad00ca5564184827904721c4a036c69d233e1eac03681e907de00543c18845081220f4637883e8f07005425380b5015a019cb7f81e103fe079c3c18dfe903f3b743c1cefd0b9a3c2237bc06700c2252421a83ef0812241435e880b0f5631bc48d41e980ce0184a958434827b0494a2c406d80ce018421a401580060de400a401f80ce01949644015827a000c253837f10e2005403381e90006018421a806d04420dfc1c2813d103e0fbc00f86f72315007e25388ab094e1a8400f8783240e20ae1d0887c803f25449038944802b0054001837f03d2007c09e881f048609bc5bc8012903f000c1bf929d00ce018492b47c58bee17c44aa4783a4de252237bc6890d0a019c03285ec83d307a43c183030ded07a609e80b9015a019c031806103d24a7408d94cb02ea07e426784368f07129c09e83a310ae462c346918d0e270e8442746f780ca018413c45b78c4a1fc209ec06d0006129c0338061027a0dfc2db81df03f210dc0f084a311561a8463a45b780060dfc09e806d094e019c031806102ea10d408383ef03c622aa1dec3ad23950e0e3c183d083d30dfc00141e3a46e13d209ec385000501b6036806100c607e40ba813d094d01b603684a700c601840ba813d87420464430406d9136000c0b681df03c201b44538383002501b603380611fd6202c40987ab0f9e52e444e917f103e225a001c4a7027a000c0f1883d00da0e84475883480db01b409e81e31096000c41e83ef081221149378847027a078c0328063109a22c441c93dd2215078eb1184a70006517c08c88708007129c03680030dee221409e884b023256cc41640038dee04f42538003106a20fc41d93328043019c0308021002a10dc21a84bf0afe16dc2094003800622fc0f04003827a000c0f181df0f8a018c0328367074e20fc9bd884c83c715ac05a80ad03c607fc77841e3800615ac1ba80128007129c37b83bd000621cc08c95b310b1000e0f183bd0ad6129c09e80b5015a019c032806300c220ac0ff88391cf23bbc76c8df10d423fa41a3941b102a12240e2878500060f420f1c3bd094e1bdc09e81df03d2078c3e2883510723fa440588090f563fb43b687131077041cad9839b10751c4e09e8839094e02dc05a806700c213bc33b884d078a4c6c9ba8551075a31c470282cf0e263dca3e2c06300c205ea1dec6f7027a02dc05a806300c23fac269880b0f5613bc08387c503be05cc41a88392b663a5c1de885a8f8b3fac40587ab18de0fbc40987cf00ce01843e28574917f018c03081f902f5)) (q (ReplayFast.packedGroup 6 0x15340094bc9a4160db42fb825d0d66411c4048fed17b23bf43148bc918664f8c60e4efd8a82097435985e90d1237d677e84fa97b30db42fb904710261f3c5ec8ad116222bec4c1854d29d12f661b685f7208e202c3d583a1136230749418c0e97933fc437d83a7075639545ec854d179133ce1b685f724162a02673d38f15d93246673879787421d1e1cd8abc86470db42fb8cf306f201f4b47825d0f2e09ec97386b3064654247e690071bea411c4048fed21ce1d1c6488c87181e4fb45de50e784ba1acc97d859d074e463c2f44747a08e20243d9837904ba1acc3a390e72cfa0d9cb6b8415025618a4976875b1fe137d608d93c699e70db42fb86b304ba0de4191950900fa09ec4848a8099cf2e7c1ce8ad0966f0e8457d4a81aa623122284c5550d3e3fb43d992af0b92142249dc07d06f20c8c13d8df10052452c21a41fdaa4607f23cbc6b305ae0b643cb4323864657c21b6c36d25d22a0465d8cf319f224ec66b85551fd61bec40485c90f66142249dcc3b166e27647f5880b0f5624ec58c968d06e642c408391db192d24ee67c92ff192e137c49d4b3786ea2cda540c5f5197233d42fa8c391502335426d85551fd60e6c977831f26ad2a062fa8c3907364bbc10583a71fe20e841d18629162e442c5404bb99bea0fec8ea436d86da2ee461d493ba252406c105854512752ee69058b368f034e04574436d99ce0974359950906da306461f8c0b0d3e3fac6fa8809177230921b6d50906da339c401920b04ba1acc92b87812476097434d86b3208e0e6c4048bc517a22ee63d98f430a12105497b47818a7a37d43c0839b1771495e90594d8a4830e844d64df58d2a137c6fa9427024624da673cce72416490456692ff183149060a7920b04ba1acca6c91f1247739541d38ff107420e8c314825113f1395618f88bd07291e06105818f074e20743c0854503be4eeca5a4ce786da339c40189ac99cf482c67383a112fd339e1b6880386f207e412e86b32a1201f40be817b2d1e09ec08b810d0282246c72a802921ce576c2f4820f05ca1d1c2118803226e03042c2818f2a450db61b68ce7185d48de1ce8bd499cf0db467485f519ce482c910c3a1161922f6980837086db0db445e968d024a325c08393331975097e12f95daa43f0634b71520b8d660dd418b8b0106e60974ad74df58d2a137c27e840b07f625962ce89648b8b0c3c34e84d3241604ac0b9810723b61ea47f68df50b8a4aba905d5270a16171486c48bd86da2c641b694d4912f15348ed87ab11790db61b685f52d1a58940838897024a542464a93331971480e089802886db0db48a2836d23e30e841cd8ab8a3d7044c82251c5a0e62e6a8a2d1451735465e1d58ff08e8f0974a84807d2d1e1d1c13d5073873e28d23a3d07305ae1d1c838830925ce3c9c7e6436d8bea592c1b6837923d6536412e831f238a1e040f39196a3d7097418f9187238b0e9c1ca91a5a60258fa1b6c5f52c960db497d83a7230e465c0f394d90f033fc482386490f01465e4ee937b1391463e3148ff086db4bec1d3825d230e1acc18f836d027e542403e827b1f9a53c49bd94c4a30f30fc9bd8c18a2d3411c61f5145873a2b32287c4150a1d44d62a686faa2530e745f0512598720e6c977510b86322dc48d6818b10b5440e228860aa20318849e250f3813a150c0d640578262015a423c543108d43c631f8641018143be01881ec87ab3ecc7cf8f2d1e2a0f547d04f8d8c7e49ec24b91629f073a7470681551df13e0634a854123a138ce26d93de847b21cc27d402189fe008427184e1047a08b40144e318396052a717c54122fe13ec271862e88b7116c718845908ae38ba718cf8108ba38c222dce331f1a116c7c1462f8c5e06ba875c22d10e5438e09295b2a1c358e486e414d82fa05e40f8814ca1bf0494b4650c385b2107284dce5f113a030406d9160a103074ca2d400380065bf2822c0032df1404e001930c9feb000c9964fe580065b1277fc0031dfd3f8e00190449f9f000cb6c4fcd80065b1a7e3c00321d53ede00196e09f4b000c9854f3180064ef277ec0032c813bbe001944a8803000c2004edd800643ba76cc00326ed324e0018c929667000c5994e5f800649c272ac00325b53926001923a994b000c6524e458006430a6ffc003210137f600196b49be3000c8f548d180062342666c00321351cce001873296f3000cb3b4965800655ca4b0c003232d1e2e001878a92bf000cb0f4959800651b24aac0032025254600195fa90ef000c43b410f8006043a4a6c0031999252e00195d09293000c9b949458006565249fc0031c8924de0019586923f000cac844c58006131248ec0032b15246e0019556922f000c86f49098006542a482c00328a52406001945691fb000c88048dd80064eb2466c00325b922fe001925c9163000c8f848ab8006438a454c003243d229e00192209147000c870489d8006463a44dc00321e1225e0019124911b000c89a48858006440a441c00321e5030600180c090fb000c7fa4029800600a2439c0031fc921c629e927890c34c041b5485b8e72460a38dc5470e35216634f90668d531644354952090af0d6c525484f8bee131a426c673191d212e21d9620908f0274aaf81af087650f2422c627013a0af2421c62126c9131ea009358832b17fc36b4091800643ec0ca91b30892) (q (ReplayFast.packedGroup 6 0x505c2cb932521fa1a4c359825d25120f6c48d893b12d11d3e08481788e47004c2cb9325018e534a2dec8bf0b79166677e8b1e86cf08ec1158028837b1c8ca0b823b005105e635e880b0f561d8c9ae83308287189479840ff86c2050c07f4167816202fc26740c7802618740639107060e132428c894d0dca4bd431d8ca504de098c0a183670e66076c3b3413f8b321a4c2dc86890d0639ca063c0130c3a505c4a68017018e1024439811309f9031e009955900261d3c30e894d004a005ca79813f018e4c040798143037a05e40208167035106f626691932ab5031e3a792e900261874a0b894d004a2f7c00b94f31db22f642cb92f515f256943c886bd1016320c97a95a507de1874a0b8645020e03d453c8c6d05fe10dc14d827304e2010474b8f471f0a3af471a8f5d1f22031c02d847f037a266a636c4bd0ac6554c2a285670df602ec3148c6c95f3252c1dd83b923922be403d8271194a1992641d21f08a602fc31d8c6d853620c20bcd5ff086e02ccab296ab02f12f7e25c968c82f358bc04f96b6827f004c30e894d00fa0de409f810d02f12f66a3d911504e618742dc947b222a1a0caf74a21956e0eac565474f802618744a68017282e3b6434992670d6651f42ca94490e6e0fbc7f282390c521d3c2688a2127e52f167708e2105463ba257cd5ff086e02cc9504ae98c7649da53cc7ab09ea560a510d0470df6202c8e38c7e933b151c676432380f657fa009c323002625b629e885989921b948be85830c2a3bba3e6d1f12289171e1d0940a8a1328dc1cf8b9c861f0e6c5ef401392da0c3c617801321be4882187c01312da0c3c61f90df29b10c3e009896d061e142486f83a115ee2f644bf4509944229e44b68c19230e45a41d3880904161424612431786064b42187c01306f225b4ae7855f274e3e52009ca7912da0c8c0098ceb185e32bc1878feb10123fb42848ccb062e0c7c74a820b0e9a0e9c1dc83bb09ce41448e48545103e49c218bc53717aa48dcb5f8b0d0a8a0dcc18b968d0676554c090822910550c3e4b68013185e0dd4910401392da004c61f8c9b074232fc7f58b1d10165a343d594fe80270c3c4b68a7910b2004c4de8bd91905004e4b68a79061e216434e87cd074226742a685c7002625fa2e3c3730b8d26764e48af703ce506c2a2881f274d1f36574854d20ce1f3441194e927da2672574c39b178921664d68c0b18324bfc566837316ea171c8e245c5873e2e6a187c96d061e30fc1ba94d8861f0c3c4b68a7910b217146418feb26f620241d3850915f1171618f837914f21a744b6837507422bdc03e85c5074e0e54105817f22de2c0a42cc31f06f21a746058c1900fa17141d38395041605fc8b78c248b8f134c2a6869d2b66041c42c91db10461ea49f187b321750c3e4b6830f0b8e0e6c5f245c792da0c3c1d085c706ea2ba22e3c37914f21a744b6837515722bdc1d5807d0b8b153426990a51d8245dc083812b254d0c3e1bc8a7912da30fc5cd8c0b183201f4187837515990c3e269854d0d3a171418781df0ae21f2c3e688010f6e171c91a4af984163232510c96d14412a365f2839b187d288654683a107362ae45ba83a314412a365cd839d159a2dd48394a7992da31b4a178b1716ea485a4b6cc6d0be625b462283a116462dd4546496d8be631b44b68c3107422c3c5ba83a314f125b694b85f318da25b494e4a6587f624da4b6c96d03ce0e8434d941b074615345328b7515f125b61d0898116ea25b294ed29d0be631b460d831f0be631b4823937b074e082c3798c26a53b4a742f98c6d255f0e849cd8b7514470e6c1d18a2292db0e8c4b6529d8be631b45ce839d159e2dd41cf8a36a52f4a5c94e52ab87422c8a94ec5f318da31141d0837516454a5e6369297253a17cc1ba83a1161d4a7694b837525394a863c88fa4a53b1a6c2f98c6d2536153440e83cb28354a6e1d08af8a52f17cc63683231862306c1ba8acf0a9a1a6c2f983a520ce28dc3e68823060615bc9f493e2a52b0c0c149925ea51b31141cd8beaa507507c665421d843a183a938ccd125be10e292ec0af296143ae02681b0824f049c87552578d2a137c347523b82ea0d6c0be520b881610e40218500a39312f426680c0a3334724410518f8a521b4c347512987362ac2885c3b90776030250fc3a3143d439e98092f291fb2f2447e50b18ace07542974861863e21841ca4fe38d36152c80e4f438daa1b3c3314e739fc613fa64ec53d113a45f2636c32316031acc12e8e7a95130e745ca480383b60302239c3a315110db61fd802886471adc401836d1e8654fc1b983170bee17cc6608feb10161eac19195452d1a42c419d8b010f8a041c0908c9d045242b426993b719ba13c46368eff088a0fbc25f84731ce53d0e1b685f710062ee62f98efc966f1554955480386da17dc4018c1d0bee482c59b4803900609741b685f724162ee45688feb10121d1c7f6869f0d660c7c72a8b27074e3d0c36e881d160e18a42a285e90d12406a5dccbb906d933ce1d089b09773542412e86b30bee439c5dc8cf3074230a42fb8feb10123d0c62450e78bee0e844d892ff181d200e401832386da17cc2fb8323198231041b685f70be63fac40587ab074254fcb468107024a476c64e4efd87423102085c54d021533ce2a0868d12362f262059198864733cc1918bc897b3) (ReplayFast.packedGroup 6 0x4a0aa09ca6119d933c622384ce99cb504c7cb4cad995a33c467285471991504e7c88f951eba1934529540b8f220f7422684cf085d4ffe24a922ea4cf39bc9338e129c9f01546494e479c9e055c0aa8e46a7bb18543354deda4ee525246ac8d51bd914867d885212b514f3662d8c7d0aaa319284ed09d15253e2e13592f69e53111c0874f219e42172c2e68f8a9e433c842e48f28a2c743c412d9163089a0302873d12b0c19215e42b90e6a78f0b7c14d53bda75a401489585a304254eb639c860ca7373c2470981551d553c96159839899df3dec74c83471e493366017802d1c2d32ce249858694db32f466c855519f526ee4dd8fd91ede192c7e94a5394da32cc677855514a529b6a6d8a6d14a54e3e07184cea50f4a1c81547db8be216443ed53818d5e0e0436247df8fbe1aea9bbcc29183a1bcc62453738de2464ca918584a6cb063c29e953d2dba3bfc44e92f890f715143dc484d909a21ea76cc7d512323b642d85333a4864b2c423c107108d3b661f79332943f3b641cd8a1ea6bb0e745c8530d92964c3401453598f2210c2680d52d1a0108b61168c92a6af02ccb0c508b8a4a075484553338442438237bc6f7180d3b6676c8a32972f2e5c1cf8a30a65b0e8c1d0896695cf0e84573532b94762b1298acc0f26462ffa4b0c12302262582986c18b21023eda985d0dd127e265a870d0e12a314b6e97692db152d320e7f3924314e12866641839b07462862510ca2116294bfe1d08a9ca5db0e84a3142d585aa0982974c3a128c14b9e8e4866a928b0e8c4b342418c3a09044a2401d8296478c52780af0396007296ec14b23c6293c99552c38d2e46e2954c97323e70e944b451ed87de04f2106caa507422d2a01cc0c30071028634f96508003028400041c1841a07028ddc537237544fe071913e86c70d8cb5e50d389c247b2835c05f21a53dae8f9860c887b017421e470f8b961c3a4cdc02d25850316062899a90cb032c95440a5858e3daa01cc03910c9000605280008433033c83541c180320862045c1c101154b6e1d28a04991b0e1c7cb496b94a22824a99896a943732341d18a1aa593062c48452c7977a0e6c60752bf87da1a142f652a7ad2e504a4dcc9b918054a8685b929d80a2104a94bc89d0355320e6418a2aa513026402a4b2fac9e55bc1d6839b165d39261fc84071c9102de05b8ebd2319499e0a98eaaa46f088419c94190b6948d611b805106813dc624a84329a035bd4602410f86fe247c08749bb9376340265dc6d50d1e03dc7b845c78b8e5084a054c97a93e30325f0c8ab07252a0e5f385f317c120b661d8c9719763fac1d1839b10162a0c5f087ab046220b48ed519d84ae4672910c3a11691211e1f78846a43f0e6c620436d9c6254ca08ac229126d005600a80b7022a0c6c205836c8f8b1054488410f821e008c3e24cfda3c6533267cccf90be633f28f8c18f23ad24e6345831b063a22fca5042b5856a24e28e3c415085d471661d85f31881330665d85f319812766b3589d882fb05ec0be96a8a33b0a3c10f4c8b8476322a5c3c013170217cc5c3519787e629025b4c69f0d422da28c3c409264d17be7d08e0d1f663c5471b8fa7006217242f7417d82fa03cc0bd517d8d0a520c4394cf399e6260a5afc01316c217dc5af491d8a820494010840b07f608c448e517983a642328b4c5eb0bd2109ca9d478b8f1624da8a9c22710e622e40898fcd0f170fec3c551458be6285a883d3a72505437e97991792177061c14b80c09eef3ddc7ba8f7b1d76022c71650a5959a17cc56750738c6e51c2833d39b159d24a61ce8928a0933f8415c4fe58e1a3de2671c09719c53f3e21b84390842104a7a3c1931e8e14b43468de89e8f064c2974f319bd2475a5c2c7ed0bf1285e50b8b84996309a410f4a2387362aca284ca230a112986530854b19613bf60928fcf11713bbe19396e49db30e7c5cc48eb824a23ac19e8ebd88160fec48f4c5d8236462c271814c937326e462e951717653a5660183a91765396e2ae8edc9c6b396c11b82291c6939ce1bf919c9cb70cec1a08121123d38d625c891f067933ae21084b8947b2e8cada8a3c995f32bc1d1839b140532be595839f140927aeb4e95a713d627b2004c0d300113236516839f1725320e1cf8b90950f28d41d68a86881f472433240ff881e03fa636c39327fe0e625efccdb0a8e32fa5ecc1d50acd2be634d86dc944b2be41cd83a314492be651c839f173d29e6aa9836694af4b2c583491b81c63fd22e2d049074617123b3d50316911c8e31282b88b8302cc18441bd84fe0d6413c413f860e578a063cabd164e465c5684013818e232400940ff8a82188c95f85c1022604fa063c0c700261c8c3b3814f25ea08e452b8aed15e217d4575801325ea08ec87e86170b2e1a4c359825d289224ec944862907b63fc40de891b074e03fcb1f47678e46004c97a82390ece17d452b8aeb12ee0de449d4a57802643f41f792f50472165c992872327e6227ca30493ba1fa185c2cb86930d660974944959907b606f23b3c01325ea08e42cb9325018e5174391c0130e4617d43b3859725ea4c94110893b25d21d3c1d28a569277004c97a86170b2e4c9487e87670e461a4c359825d28924a2421383db037a454cacc826f27960424735864d1cb51d9e39185f500260e941d08597264a28dc97a823b0c2e)))) (q (q (ReplayFast.packedGroup 6 0x182c1e3923e90bf02fc9d4441f94aa490ca6342ab981e30449b08c0c832b065484280c5202e08e415583e110be0f9e2af945c855740340cac0c5063238d40ca86390c2a18f41f38ca5030e0e6430382ab0a864422155c0c50632254c80b81952b6618e431e83e7194a061c1cc86071bd2207c31d90df074e073471a895722260444083823721c61a5c04f81ad0d9e0aac1ef9456855718f431485a3083e128c32f968108560fb4268896b195a29f471f82ab1ed925aea348ff120b2525c4b5441fad164f721f3c07b060e5a020cac0c52b660c6434b86e7032a0f8418c89530e060b6434b86e7249638d431f84210bba0f741ef953d0abe133c6724195872a0e4c0d0819487c3445c17293a8818b38d406283e129f6006c012802725aa18542d1860b275a11441f3895304620c0c1468cf904c209da1f3c09f053656ec05d8f431ce50f8606292d519420f9c1f080c5083e006c01280270c16410c36a861b053602c405d8f489e57172c2e48f2a9f1702c4b4045e58d0a1a0c1f643eb87ba0fac2f58cf90bce0cec13382630bc9328600d8025004e03142d18ca10c16410c36a861b053602c405d80bf1e93027c7398567105539ce0cb862f2b8206b2650c3dd089a517c21740df81be133a5eccc4707362fb25e6c5c50be214225d1d469083a32545124b7d8f562cd4597940124862fdc5d483ab18cd1076a9a880b0b8a286ca008a18818b03141f0841d1c6a0f6c549441d9c6a03141f0802707ce47dc20e943f04620c0c13b441d818a10741f383e1093e1084a4a86cd2011107606283e707c2127c20e861b19411076062802723ee0f941f3801b004a0f8424f869708423ca435a821b0b82401436a914b013e09dc19b862e87c30f8c71a40c5818a0f8420e8a93aabe254671a85a310bb44bc9d346c58dce43b220ec3f91c690f8606284471c69031620e90850189086e29b955d0a5e12845ec40c5883a217406288eb0d8a48d4209802707be0f845498231043640243668950843708c434b93810d5e1b3410d4a93883a0cec34386c695172f341cd8c208fd72f7461b83a916f91b16a09833b067a08a411b81110e724aec34286c50d9a254c3f585ed12a3525405f8a928fd73ffc30845c1816202cc321441d8b82591403e8e73206a07c48aa841d12a119665458a250b8a14244968ba28b83170411886590606571c31c890a8cb317044a992590d1608c406286e7264a19643f596b3034e186c8db47eb8d1a3e2c3f5955d28b9196621b93ff04fd170677e80c50b8243dc03b946d0cb208a411c9471082533c61df8cf11ec638dc1518f488cb343dc2e080c528da10b402086970676430c34686870d16196410d546d8b820314a3682291c6a51c62d1943ea57f167c95f546d8676504e346868b25770fb471a50f78b82031421b915504fa0b8cb1096808b8303142e08077008201ec2ee842d05b2430c13392ba9f4f3e9c7d58fb121ee38da95dc3bf003a1e3c65750c399e209dc7ff8e2485b30b641844cf1877e28547d38fab1f6238dc22c85888bbb33c421745c1818a1a5c21a84370b8211bc24a915502ce133c972827f2432038c2ee85e10c2238d485b86d5066e06c2678c49528bd170686186430b825a02062c0c51c6a0f7495d40c5818a254c34394e3018a181cae392590462181c373861b29f20af2062ce3507ba126c3018697018a49d46789085201a190c0b3842e99e31ad421791550c7233c28fed1fd2c25031671a80270c0e0f7400d849b077e1a5c343801d29c624e4a09919322aa517c32286570cb6133436b85370abe18f4652863904c206cc0628e87a28a3de2062cfd71d0e3f0c7208f6f1eaa1224062545f899e01ec21a54139c6a0f7421752338d4e1b74afe8822a3fb48cc1d7957d17292986530941298ff1ae47f9880b23fa31fa5bdc6dd0db650ac615854b26ea2dea972c5eb2453455413e4f9f96be2d8a5f4cbe90736310a3f9ce371f563e9c3f98e0c9e530f8c20f949499431084a4a4a8d966a2dbc36e8a8c823b3c547cf85ad1f61043e9148f29023a043c11485a3278d31e6b218ca096b331e497286ab16b148a611b922885ab09fc16a827a823b0d0419d811d0d1a1a1c345945ea78f186489c93c70c15517e34b8f290c32086a87cc5312775436e86d814899ff3ec47b18f2d1f5643e47d04cf599ea33fa805cb352ada427c50b49bf897e186480549b7936e13d44df545d9f2e2f7c7ca545b8be2278a8a2cb35228a55b2a2bc7390c7255c2a29c5a3283a55c2662cb8b026233124cfc9b30736267aa25c0bf0b81507e18c891f225e507aa1fc6152b2e182aa13c0bb015e0c22889ce4d22260e52a10c55f138a3eba77bcee51df6192c77b541f8d164e9c48f4cf988425a0a67accf90bea17dc67a541b94a6506c2fb8cbf215f42bc66d4bdf97be294aa0ed0f10bd5506e52985f7220d2a4e14d90e694fb29a453e8a1315261ab49515419918610ca66fc55f19bd4e9e2239138a507126430750438b46184a5b9cb8f16c62dcc8218b7a9deb01ec13e4cf18d0a10842f283ed085e01ec6784e9b884242dca404cdf995a3e522f2c27d0bca10d266aca531f2932562fb85f5192a42b466a4c9f99be490c64f4e0b9c163bd40aa8e9a99c3133c7e74cc3884616741a84bdfa50629842f893a717bd29865308ce10a8e330a941d4130be2) (ReplayFast.packedGroup 6 0x108409086970b3a11d4092838106fe17ac2f68685071612b403d842d28a64afc0c386072c550e2e210859d0bda1a142f5863f0c5226cc0838fcf085e01ec13a804107de514c0c38de92c560e541d3838b0b0a1ee46568f1d16ba3f423dcc5850d3204cc7f8946f2686506c78e8a5c88eb04940628335067216741c086970a8643b437384bf137a12e412b821f1d060a5438a84750612235425f856b020e16743dc83ef085217b434c8939877e33fcab68b2f23fa1af426994768f7312fc30c8543085e11c44df9023082a181c0d285850a8a0efc4dd80112ada2cbc8fe8cab0f7100467d98fb11e2a3cb408e801088eb18642a180af012a40b423a8449272123562ce8257043e0a54a6745e18b3a1782424ce4d03551eb630d96728f070c7418d868b278e11241a047158b3a095cb6946b9875a33ea32ccfc704f1178612b8e828b3f0c642ce823125a2460c14983012d2e43c2256c4ad04f1146e2ce82571ffe178449f8612895b45542f541b99c823c247b78fc31e3e3f640dc83cd058a122c38a43e7998a278a1f2ccc913ce04c45c743d59c8e23546f2434187ca0134317433d8b3e289a19dce611c1a3ecc7d5802f09590cde939915085ab0b4c18442138b3a5b2490c861081cf039c1d783ad1721039e59683ab167d031634b80c50a7a49e40734173a296084ca5b410f82e618ba073c10f06321a5c71a80c50d92039c35a90b724ea452c80b95b32a7208dc4a989bd05aa0e541c98187052e21f421742d58e060f8404f896a837f318484f8c5e823306fc7498ebb01de3dda087c0c50d92043c19e80e71c6a044435a8125067608e408382370442254c34b90b724ea1e0c54981191746196208cc7ad2ad9043e07380c51c6a006c16a9645023255fc0fc810f0682458216ac0c50d92039c71a80c50a7a006c16a83e708a20c6c18e882b047208841df900b01ce38d400d8231283e0cdc11c80c5068245842bd8fa686830ad404f80411f150b5606286c912720d04073868b1c6a006c18e831b0d1a031429e82d507aa20ac228967f0ab60664a4a86cd2982504c215858c87ab0314073868b1c6a26f4ac48341020e0c741df86b90c363ca41ea956d133e2f647be851b19ea18ac5f4451baada0efc5ec8f7d19ea2db436e882110461eac3b88c9f0be22f8c61e8b832a2e32f21eac61b00360efc28d86290c164eb41ee8fe107aa1eb6a34914514f9146e28d91451fe233d235cc107174655b41df8bd9179a3df228dd4692a6a29f47f8880b10122a2c3d5876d23b62d945e08c132a2e270a1f3c33704620f9618e862f283e035c0b9c09f015e065a073c0c502e60c64ad99539202e08dc4a98e350a7a039c96a84210bd6212412d8267072a061c43e8436832b547c28d87bf0f5a13bc4e08f9f19463224a8a8c1081cf03140ca8173202e0c644a989572b6654e471a83e5046e14f407389bd07ce108442443e7949e26da073c6410c7e293ca9c89b3074e50ac1ca8187033e43c42b4887d00f6039c13183e719de38244c943e7a13a0e8cad68c4a87cb05cc71a80c5063256cc80b823712ae254c35c83e525aa1084a9c85eb04ce293c29e856b10920f9a1f2c6b902e6405c11b831912ae254c71a95b3018a1a5c4e483e522a12726527863f0c82227429e89bd109226de1ca89b7030e01ec87849bd87f2186422384bf2d3526de2b583e7872a067c1f348498e06541404f93708d7305cc18c83a707260a5cad983950332061c4ab90e3018a2dbc71a89b3149e041c80b82212312254c210887d142217ac96a826704c610cc1f788490d721af440587ab136e17dc77389ac8d731ae440587d50b6a26f44ee915b139121265b78e0b109217dc9a18a5490932dbc4248cd4942305cc18c83a7072a061c1c98297018a21f471a84212b6606640cf895721c62dbc4d981072312254c314863f21e2181c2ff856900f6403c073843305ce0fbc50886bd101620443d586f5136e4d6c27a89bc94232dbcad98a4f020e405c7058e09194233542fb8a87142133569a18a5899430c6442485f70746531c9a6928090932dbc35e83a326ed05ce0b98e348b3f0e7c1d18ba082e710840b98953067646244ab90db018a06542cf826704e217ac31f8641113a21225beca250bee17121f5d56d166a0fac53ec6b916fa202a2cfc1730676254c34b8ca11ffe167c74d84350bc229f2650d2e5086d29f61ee904287cf38147768e931bde38b20b9c0c50a7a0f9c08c81f90356478c03e817287cf0f9c71a484f861209da1f3c42107ce0d0492c80c525ee098c1a092f704ce5a0c171801b063a05241df85c30a7a18fca0f889d252e45846ef809f0e1a02bc0cb84511c0a39747b98f591eea00bcb4343e788425a0c97b82e3066e0c740a480c5032a18fc97a889d07ce09ac424c3bf2aee3f941df8f971ef255b459a91fd0bee54cc5a643eb8bee28921f3c31d25ee0314b4182e30c7e22740a483bf10923f920cac6e32701031634b80c5063238d42d1819507ce1854305927507d6421435a43eb87c60faa1f3c0c51c6a26cc80b8239109e0f9c4d9c18f0a6e1394228852e909f031418c89531c6a065496a855f109e1c0c42f914d099e26ec66a484f818a0c644ab90e31c6a065496a9017047256cc88983950332108480685eb04ce098c4249577136626944d889a3109e26b24b5c5a32086)) (q (ReplayFast.packedGroup 6 0x135483d83410746284c95a8a8e86832d3c623892d068a45d219dc0c5070207b410d81bf2a020c640088697020e0ce409081110e7206e425c81dd14e61354908859129360fcc9b68c8e83bb0774925421b8632063c798881e837f00440f6821b237e08840df9213213e48520dfc1ed002206fc19ac3350bee17cc23991c4866b485c2fa94e5238906fe0f6821b0d2e03141c091bf045208dc19a8221002251a435d81bf0a7a035c0bf880b0faa46fc11083190676539c84f8c9707e62ff41d18a488677204437a880b0f7a1eac18c8a55298e1bcc26a851f18aa32e441692cb08ae51020dfc33b213e325c99181bf293a31a219dca55298e527453b4333a37e08dc11483191212252c0c5870323ae027cae9421b802251a40f68319018a0e0434b8107067204840888739037212e4199821b28d20d04199833b137a084a1a0ccdb215a326a19dd46906661aec40587ab0dce492c20f82138d76202c3ea82130b2252648568c8f18cd0cce64a8c79215a33742f98cd6843751a410d89bd0d7620247f688110dea1f9440587d50636084c84f859100be3f9c8568c8f18c50c761f98c608637295485694c6843751a435d88091fda204437a87e510161eac373924b083e084c10d805f213d086e98a83a31905017e2c8932f0c564adca209223038e4d6c2eb805f059a0a9c1e4885311f5084e35d880b192e42b4a008c6083db0c64118829325a20bec95341b99d060a6412992a6820748442f8920e81cb39348eb81d7072903562f5826d086900765f8839b189500460628011003a167c118833f0d1a1a1c072838106fe005406a956d166a2cbc8fe8b6f0d7a202c40487ab0eda4edc07389b916b50356062837f00220074118833f063a052408186410b3e0efc346868701ca186c7c680150b3a06e464984210bda09a413696b31f9e0354267856b113a3c547308e9d1c1a3be401d81ec837308c419f861b0d0e0a7404b807700aa5acc15e82692d5e4bdc21381b882070c7418d8687046216742f48cf904d200a404b96b281cb08c42ce85432a32211404e8e4904d25abc2c5401d9dfa031410d826504e608dc11480e50022040c7e79627003a17ac21a86410c7e441446882130daa035c48d81b0803b040c10d8237018a09cc7e796270d2e0ccc008837f003a09bc072859d0702108421189092b7e114c1098cbb0bbe0d041df8fb11f663d8c74e8b7d0c920f9a081c697043608a40628333002209cc07283bf0b3a0e041bf84550a864f1c87686e70ad612fc21c843708da06bc726810306760d06ab6870d16fa499a10dc011067e086c75e813c8437004419f80c5043601dc136891f08424bda10dc011067e16740728195063a1a1c3468351123e3f3c2108cf9232617b493d84350c823ffc1ee86110daa0d040d8889d04350d46062837f067e16740ca831d0636006c1a886410c7e0a6c1c5804d07be09e42f1843707ca14dca4681b10312038c44e81fe87cb0c741a08453268d0f7e0269427200e06c4ab395f4871710d421c91f722aa09e21a8c01b0d0e1a342ce85e92d0609a412d8fff084618343098cc30d9a1b541a8948d1bfa109c0c486690362426c0ef8e251376285453d8a912396299a1a8c43900aa036c46191730181065619f831d0636150c42e8783005201dc94440e5802246fc114823701ca299409e40e5802246fc11b8697018a0e0411483352a260dfc18c885704ca09bc139859d1f9e128cb1380e50c824a9c3038351072a252c0bf818702063a6c95f887d12be0fbc6f181950a422714929893f298650aa1a8d5d30789039634b80c5070200448df8229046e0cd41398fcf06fe215c13285eb01ca10842118ce10e06252a19ac54324964c340eec9bd0dcd06e64e787f2832b378ca10411d8b3a47bc7ff85e882071a5c210915102062422072c4bb237e16742f585e90842242477795ed03220d4414b887c80230044062833506721c5425c842106fe186c527859f077e0e0409281070b3a039403d827504da5074b5987ad0bd617b40cf81a5034e181c34286990a5e07748db92bf0abe15e41f7856b1271039600880c5066a0ce438a84b908420dfc34b81210c36293c2cf8475024a041c2ce83811f9e10d425183ef07be42dc1ee86990c1618a4af0827905ce0efc072956d17b23a7432983e481cb1af4405881110121eac37a8fed151a4d6c27a92c6802311d409280c5066a0ce4083837f07020654072807b04ea09b40208011085610b42f585dd149e14f42ce85ed0d321a142f5863f0c82507444e9173035a07541df83eb1c6e3a7478a8f63023a3a441548a62802301040908125020e1a5c008841308520f7c85b83dd004e17aca2986990c8218fc14d91330daa55a41f58cf0802310bc2108423024a167434b84b9043e0a54060801122a217fc27492910a6e0624373889d0359004620a81070b3a17a43428699077e26ec008875b2ada2cbc1f584d310f6567a072c1110242049434b8fcf01ca095c67584350826146c85b40e584f212b4072842111aa12e20cac4750242049406283350672041c1bf83810d2e444c2f084b9084226cc1c5826904da096c7e784350e7a128c8c9856307be42dcaf087b9072a05fc0cc818710fa17bc0dc893f285632b40ca493f8d3204cca0d901c8f7354140e6896a8bdf17bc7d8438b818a0ce419a85e10972) (q (ReplayFast.packedGroup 6 0x55b4081869b02ba1bec9f4901c82bb040c096c54d23f904865b786bc806f03141c0801d006e04845ed839b1869048601b801100020c0c11896b3010e031400e837f02420e6c5ea8bdd208e54644058bab0f3604b4937846310962f5a096c3ef07e604f45db4121986e2e645a389ab16ce305a01bc0c5070200741bf8037133e04841cd81e716762fc435391770a9a2f2a090c99f169e312c5d0831100ae307a01bc0c506fe00740008011060608c4b59809d006e0e6c09089a117662f9459e81e71fd2202c40987cf0aea128c00a86652ad618e4a0085f317d504861cd829d103a3fc49bd90470aa6204c40a87290f9e1e144cc81e702ba15d41e888b329f900de0008011060608c4b59809d010e00dc61f8c0316a23fa4405879b01aa49bc231884b188903561f783f3027a304a01bd37b168603141bf801d0002004418195c7103a4dec4d3904710121db440587770a96154c2a8869b1fe20a0414e83bf0c8a2e541889239071a0d2c09682cf03061cd43ae87c705e618d42e58f64800303141c0801d00220dfc00080d52ada1c340818caf147a00dc3508fe92b9a18e44048fff23fa1ecc2f581310a9a143a081c7eb2d2a5a8206ac0c50702007419e80010022007451e8a1f103a3fc49bd85450a9618a401b95cd2c423ffcb5785eb0d0a297c21084232b3e554c4848edd04f210ac3324037803a171428485f324de47b420e4001818a0e0400e833d003a000450a8b35002218542a1803728d2285c35e909f24de202c11083ef0f5604f459784c12d36408c23c84470132247c19f810724860e8c5cb4037803a0044ae696210c7216747ff96af09825b5c34c91fd05fe1af490c880b231a06543d594ff165d000601b80c5002200741df800128d21af440488151fda1e142608caf0a1228f450f85f324de20747f895f71f5a0fbc314856d204619945cb82e707a100de00e85c48003170cae696210c723ffc221844929f613042af82ff262e03040d98fab1c1a3ec47968fb31f5e120406680010e1d00760f683190022007411c8240803b0c6400e8541231a049409e8229046e0fec986401d81aa048400d8027018a0e0434b80110c2a46e410d801d0632040ca8080370c52296c0df81b9020e46fc139817307de4b2c53941bf94b61ea47f681bf03d642dc34c8b7b240907ae2af8cad1f7106fe1f98c7d16b226220dcd24309ea0fcc6324037802204842d1861529f600dc305412183720cca01bc0110c2a031401b91bf066608dc1378025089a027c7a193ad21be0f1c0d740378436160421d80c507021a5c0088615237200741bf831901ca0e240838339022204840dc8b73275a027c1e983dd089a49d414b80c121be1a640d98187116206b47a182750e7a4844539859114b6135492191a30f521eec3768e7706260c540c087310dd600dc1fa8e230062377206ac3190022035431e92a70532181c0f54103818a0e0434b80110436007418c94690d7a202c3ea87ab037e18f495382990c0e07ac08191bf0666088411b827302e60fbc109909f0b6619cc2768c968427295496594c682e7009435a81730869040e10d8697002218548dc8319037e18f495382990c0e07ac3028629003a51a435e88110fca041c0dc831b020616442f9926f0baa084c1f7841507da134463f41eb8022185426085432d36101c1fc81b9261906fe00886970c2a46e4062837f01aa53ec0df8339046e09bc04f8f430cc607acb5b41bf8d2e004430a80c50702007418c91bf19a604440dc87390c161ad493a41038d7a202c3d58c972686490c18e40d58d2e004430a91b9063203141bf92d50a8606e48df92c92899017e30f84c108063cea00ec0c50022588431c95cd052e00748df81b908420f7406a401d863209bc1328f430cca17ac26091c90842400c6f493bb1211004642a80c50702040c008801d123a0cf200ec011123a017a008c103002203141c082ab046206fc5f4801d2ada2f649118821104a1f5437a822507361f545f18bbf0b2217c47ed8c8f07de43845d84225982230f42c885f11fb6323c1f790e1180106fe1558231018a0e04081801128d206fc67a928d044a2fbc1cd8c48844b1aec40886f5101608941cd8bc117ca49bc99183ef21c22eca112c7d5187e304c2c88c8f1db2300a0dfc01128d20aac1188103018a0e0419581bf044a0c3c19a85f32d850cd619d86bb10165b0c3ea833486770eac1d68b38866b0e6c1e086292dd616441188bbd191e2ebc96a8fdb2a32027425c83ef04ea393a187d1c5169a2e7c6078c3b0d7649141d783110b22202431492b10dda4c542a284d5112230a2112d21f17cd06fea34829d037e17d4497862b10220f043f286f5166a4d6c84f859124de0b14936803f0bae034c1e48203044906fe0df85f7224906fe50b94690d76202c40886f5037e0c3c1cd8bbb26464d2419a8bac837f30e460681bf12320cd61f790e0855703141c08103067a017e081801100be28f20dfc2ab26462ff202fc33528d21aec405881110121f543f286f51fda28942e2850900be4c7208ac5450c522242081c319020604f48c683fb08160452081c1ed043603141c081bf240a07b410d81bf018a0e04008950102060cea0dcc319018a0ce4090811109721ce40dc433b818a0e040f6821b037e54040088a5b067646fc11092110d46477c3e98a731fda) (ReplayFast.packedGroup 6 0x4b7c7268f131c0e43bc74b41fd801202743bb854303f21cd42e781ad01ea1ce425f861921ba265c98584490da9035644e8fc7051a497a004c6b7000203541c387770c32169c25f80090892408c8078407018e0c742ce92e3107a09dc0fe93131ffd031e121820f224100263bb84bf0d6e000406a83870ad6186418e85c30b3a3e44ac680c703e607ec87882d520da47bc7cc8f5d088622c400485692b41031e7cb85f70eee12fc7c885c3137a15ac30c84550b0a3bc42a28f1101a212cc3d287c7018e24146f48568818f0efc0638f7909060b4431a40c7818e1beca7644318132101cb4f431d800219a435b80d51919025630c900f0c1644e404a90128637062c1cc40d58eee07e400086190b4e26f425f957b0e6a07f406a85f70ab23c442b481d503b6240464841fd8c3211242ad855d201e025406096ef0d121ce40c690fa81ab1ddc0fc84bf2af601f4a6589bd0002186406a859d1e22469c81a81fd0ad20fbc16a81db03b20c6c4dd96ad0a410c6e35f880b0f560c741d2831a81ab1ddc0fc86bf10161f5425f957b00fa26f430c8543228610c41f785af0b1e0354221846d2ac215a206ac0d50c151dde41d8839000220543bb883b013a17dc2a1885504665754ab2881f1921215600088150bee20ec04e8fbb19211dde35b807d029e20ec04e829d0eee1b9cb42484d80025342425c447005120ee00088150bee534241cc5090a86100c3ba87191056048c422829110e520b649490669057089c11991eb1f99207e14996e70a1e229c4ac46c58d2a1adc2a186c48e531cc43448728902b1adc37386191baa40023f9d09f0b8d13ae1f984eb09e91fae29b955310551f6e26190528f73186422184952d351eb62108f288f0b048c967478381ea33423bbcd21101e34ca39ed2d523de0a640144735822e4b3a398c4492a791ca62a18449229258c47a3883a8e1f03cca5a462f8c36107431782b30c22183424d95b08cdb08841d3866d0b611806339894a80cf15040c786010246523403346f1872a0c9ca5a46d5844e08a208ac3c1022a4ac22eecfa30ba63cba06cc2930136177428783271f99026e14992d11f76143c04d890512b2217c06c467585264a9a339c29912b119a62f985f729de54fa2f7c62904a10dceaf5837324c10246224957510821a2404845e189be45248d986292b09177614982510c824a9a2cfc43b24c1146e192851a8b1747248d344f387e613ca2bec5130b0115e630a92488ab317cc2fb94ef2cd100de0098036852b0a5410f45538d1a22022a8c57d25f9146e2d28e8288af168422b443f8c2e10fa287c5a3274d1426270855889d319d4714432980020ca2256c5f3148911d6000962c88e714f494b443d807610f222bc3252339024604888392c6110fe05f96f0883f1a9495140d981b22de220ed5752dda114a1efc7d507bd0fb63508b6487d737a42b34111804a044464943e78c360a4c8c1969721e2439a1f2d5f72bd60e9c314960887bf0fcc42643d183f24dcc8b043cb812e57221c6c53d015e07cc0c386f103590e2e08b90ea8703156c227959a86ff32cc2c6437587362b0a1b9c62912810d4656b839d174d0d162cb86170c222ba441843418d12258427e433f8a82005c091862e867b159cae184a10ccd0cee20683fd12950cd600089ea86670a6449b40038a7a063c4d9948d1202000c8b98fb6863b29649658a708637295c57643158c3a1a4c8dc431385263daa188c1d501810c3e21d862922d90bce36b81b103f21b9a15ac5310a550aae30a86390a310a06418916d053602fc93b4239815e52a2116d1c90871043e10d862f0096043a114c2911ed500f601e843e844b1e44b55860e84374ab406b41dd8a6e0634ac041b9824a008420583fb045a00a2096c6ad0259060e02582b4825b436481540df9dae3a040aa8dfa818b10bc21a848f01bd004625f900280030044140831900020dcc359825d27b6413407983752b5d00563178015291d004606283810d2e004418c90172b660004358903f1c6a044485b81b8802303141c0801100022dd44a840c5843600041b9904d0632004434b80c50c3e53dc71a92d5088e18ec32d924d033e02540c140c580020dcc008869703ba38d2008c69700220a0418c90172b66438c71a89470472044409680c50d624a840dcd14b24ea1ac49ea95af04ce168c93586cd292a3dc4305412d80220a048719017047206e418c89532b66041c09682250c2a4b0c66f422584520892140c011018a086c35894e2843700440628b7504350906aa695fe845308a49064237a0061982112c225188d08c61f788808453296c90883a3149a1f6c5424225987a310c60087db1821086e0dc833c8427102c03341eb8c1a183c2d18452837f46b40cf8fba8373000400980111f2d0656652860c8307442c1ca4173a1465774295415d8e72440c014412d936638d2090c5910bad03562509494809b4d642384037970217d45bf401da5de2a0a00ac04d021d00461b9800190aa0004008853d0d2e49e2000c0c507020074008800104620c0c01b956d166a040c090880b10261f3c06a83cb073615d42b884a32a3204b45d980150cca2cbc31c9145280103560628011003a0e04000823106065acc01b956d166a0484405879b010e0574a8c8c0301aa49bc231884b142d05760628011003a0e040008303006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e4b1095cd0b3a150435b80e9021e39ec2f591690d0a10a4332918b24360e1c13d410f8816085446e40e980021adca198c8c808b003c30f84c103fa53cc3a44017928e441c65f400f801e1d240228053227a003c3a4804f0096005c8dd801b008a014c07486e1046e588488a40e9801e1d24027804b002e0a5c022805301d21b3cb5b8181255903a600b8297001e1d24027804b01d2005c14b8119023a043a08cc1f703b9043e000800f0e92013c02580172376006c11b96210306185414b804500a60884969810f04fa0c1c0ee9565027e5a9c4548ff5072a1a2c305915508b604643f9895083bb25240f881a9897a21ea0c1c001278504760078017023a0c7c30a82970e9201140299565027e0e540c0c1c9045904fe00787490096013c4c495d3114e1b3c973411d802e0a5c0078749009e012c074410f80020e1c0f8858a81d31854b5b81a9030e4724973830710f5005e31e800f0e92013c107829b0dca012cb5b80bf2ac618f4367800f0e92013c00b810f00a65054107829b05be409c2e28a1b143229fc51e400f8d2618748dc86930b4e083c87e859707fa22fc074813f2c4e133425e8427085a04741c482970676062c8e491411162442c0d995d303b606b407b95530d9e08dc007865f22d9003e32285790d6a4b4c35b81810bfa3f0c7208e131fae3cf4755939b001d06063f487e70e5e06047588ec51da239d42428418823b04fcb13820f21fa22fc029861d068218f4ad286cf0ac61fac0ee811d227e575209fd0fd041e04fc19d921b11f6199209fc61d041e43f445f83fd07de0d041d382dd23c2409c4c986290c76086c36785370cd615941388183114e06a479384b901e604fc137910b210a0d749e18ff107422aac585905715e10d769548e0906ba30ac625435d9fe24fca10dd0fd117e014c2cb869304364de407b835d015e0734a8e435da11a32941ae83651de9264e33086650d9e060c10d81ad021a0734a394989841e478410d42378c2a181c11b496b8c6e0e94535463d841e0a6c90d863d0c2a198a4b0d32d25511d26107800104851cc63a493548aef46b43459574812b14dc30c84490e6258c47a3867f0d1215dc04a443fa03210fc90c49578d020e6223ac303209211d24a9c54d09a63f021b9c80b10121ef47f683728f43462c34286c6800b032c16180048083034c82e87a1053a115402044198e3a1e34283848908324b124a8cc7316ae0eb45fd4947a20e42ba4a0d5650b824cec3214569a3e215a249fc28d057924e67728e8d02aa380248fc1b1123e06ba388d493072916fe73e83cd02aa380a27ec4fd0a021a143679030847f470c11f868b0b7d0b2624a8642840f004c1e0405d80ba081c1648710868310241a085b8925f152c81e9242923f0724a3942b79f9a0ada42ac85526822afa48ec4952929246606a90dc921314e42c648fb8c0a181cace48d5a05e490a448c2d327790f46a6595cf07a121ee30a8ca50cc1217626a921c90af43744cb83ef0876390a389c31f06061884b739181235a0a4c04983bb107a0652180c31f230246b41dc883d07ce0c04389485587360e74569483d8b46062c39c8fcd012e3eea41dc19b05751b5640a878a86430c8436a48398a82048ca4684fc903f110cb4d4815824657e23d2c407013214d2109c1230425104628489370822048c2804785964a17c45904783a3324f8a3bbc54d1bed13c63d784f08e9342244704735988e0e8459242d98b820b6236ac2272bc91afea06897d260a25d2334c04f048518be34d93c08aff43c48f7455d8c2a06522add3ad0c22126c3994559a616196c96a452185221faa114c61b0a82046ca1995cf2316102c1fd868909c621cc3178228867f025c19f44f5ac7a184431f95b089671a048dc4055812e08cc03b840b024601521e8d4330236102c1e844238a7a54da08ec017031a043406b40098012130408e80090606497c4cb86070cc9047600484c102390ffe0708ff485ff1864a1283ff0c010b4630c844707f25a6a08ec009023a186410ec5190c7a18ec64e411d8002002430c86b70b4e0874a1283ff05a217cc17f831d299647641c384230c72047434287748847157c1df914514c23dea1ffc61907fe111cb4d431d920a0ccc95342d1843a000400486b7299647643a486bf070e157c21d880b1f361ef431b83a50742508a10ec6b70b4e0b4400482ff0be60874211956500020e1c30c843116de0c7435e859d2b9a18e4b10880b229253ec96a843b16661ef44588f951ef21804ad0863702060e84616446d8e0622c2211c6b70b4e0b4400485f3000208741c38f911de20c742ce86392292157c7ca856d13ed0c7618e8729077e3a1a18ec55f14c23e52168c6b70002323410ec00905a207dc0f8861908620bfc4a48ca508864b5410e42d1801201f48d3903516de1af440587ab07f20fbc30c84310a860b442ce86392c42108c8a4866508da3b742af81b1035a061c0e98107023a04cca2a84f5165d0b4617f95ff26ae1e4405e821d994a0f14300821c83fb150c04c933081ab02742a185cf0f0606b2004c7770c32002406a86950a1207f42bf90dd132e50942248937044e169411441fd8a12173c3c28113126e3f34148884481ab002404e80010eee15ac30c86b703fa0e1c6d8968505a207cc2bf926301a90b4604e85430b9e06b4aea8ef101ea) (ReplayFast.packedGroup 6 0xbfa2f0c4df0aca17849d287388f0b2c9400980ff00122c622eac53b0c3e20ba2d7c9450e5e443c4c085910d461c9436e87f51042208c25187d50fc616bc2ea875587de471a392c3a7075a1c92397c985078255241d38725875625bcb0b89708e474cb44b940d58a86077c06a809d0c4e557c48c87db203e57540d6848f057a22ac0c392f08d3b135499945d78d3a1f7c2eb401b804e006c12141e5acd20792332c0970575197e604800115cd197672695b9295a14aa31ec49f092a10ba1ffc69d07fd18ee0b293528c6705a4a554219902e08643aa4631a162157a312c7250f2644c22fec90507310a06b6a82808b7b1284060416381e6010c0b185bc8bcf203c1d1806a8b8b1714b2689da8b8b17cca2d45bf90be229a2dec0010251162e02c81bb0902424438090c88af3144c93b45359a961b5a27ec09d0a6a1594224862722925bac30786890d1619f4341828d21f613f46f896b289bb063c14984dc8aeb3bfcac780288adf004c9584565831a139c87d4563839e51ca292c2270fd5148630d82bf21fe025c29044fd8a86265c442852889bb59ec98844b9887655d441e8576804315040928020868b53cc1a290fc82232dc418c818b1e1e3c94088446ba80a11aa242c6cf0d9a024cb2a961a88eb189c48b8431261511ae0008b2088b755b40048b34881f0b8c7f090e687ff1aac3518b8e878713547f5880b0f561ef48ed884718dd0d962a6907727c50d764c7898d094a2642129c52520c50706344868b020904ee4bf89871206260a06fc26904ca070406f837b04a604ea183cb110be22c3209dc0011fc204ec56783a321fe27ea09dc001060e0abc1aa839b02761e5c96894d082773f8412280010be24ad455c8823042e1dc409d830b18e10d5656685f115a10abe55185f1154d094e06f837b1fc20004134826504a61c8c4f542539fc2085c09d868b064e16f206fc0010382037c15781e4842f094c10b92a686a725fc4c085f113050c1e5918b270be22c720e0c3070dc23e04132830704da09a41bd96031fc2473437083850d2207021a0c6e10c3a46420e0c1c11fc20d4c17182610032464c1a043539e8647421a0c0010032008c12981292392574cb1489ea83831994171829704c20704219430781be099400093c3062e2152157c2af01be09a4132800127862154312932705720cec1ac8fe0855f000411793c283cb1e1458d40df8002037c132826915aa0e8c50092d123d1037e000826904ca037c97a9669002618547f081e50572171a0f2c00125ea429400996690c2a1adc2f9847527ad037e34d800104d209b413282450d76204440987e50f9e0abc1bc835906aa09641af830725ea037c4368973159a21a409086290c6618ac3188ad10c2a198c33286e509462b2c7f18ac92a362ab41cf85752822077c0dd81e50db2417449c40df8002037c97896172659037e000869b0d7620443f288130f9e037c1cd8341024218a43158353157a185433186650dca128c2ba8ab686a718ac314961700020e540c3840f29a10d061cd92f51572585c9ec430780022b3c9578001159e585ca0440df83be16fc0f380df1cfa43bc70742af8d361adc35d88090eda09147f08387055e2a94567961518e22aec1858c6c855f4bd47f0869b0d7620243b68fed10221f9440587d5048a0abc30a8307159a2a8c9ba961518e218a455c830b0c1a169409d4307848a1a6c35d880b0faa20443f288091fda4bd415786151fc20484314860d21fe1a2c2d2813b13d50abe34d82af0012164409085af0c560fbc56e8c8f28662bb2157cacd15464ad458c429b8d6e004c1c34297a3ee009cb56423781924254864422da0220f0a10dc5130abd084663b8c7b26aa31f20fed0fd0e9104de02295ca81d703ac09b41f7a2da16049b14177820e077c095817683e3079c81d41dd874e585a0cac37b25f5060e2838eaa827f137427084df0d121a148f39565206213f43668e2f0e32114c308840b066504761a98386801f187408e9369027e114c87e92f509360d1433282af001d04fe30e9369023a04fc33286030c0e4a942dd805312b20576000932513d504fe97a815d027e4b5c30e936914f10606341868b2bd2579a0aec61d0b2e16ec0ae865d0c3a1a4c948415d8c3a4da42cb90fd0c1a014c480921a827f047430e86e52356198485c849b0c064a942dd927700a604fc298852507fe4d1209fce5b056a08ac77f411da1fa4bd408e822b00a6123c3f59276800b122400241338d1e084408088d0823b047497a85970c3a13348e48ca5032a4994007411d891e43f493b852508d6047432d924e823b02ec87e92f500a60f742cb861d0c1a2404992921882370b0c95c41198d9a3202087c1b1035a03d496f40e981d2004cae6810f1cf6085408c8009199d046626f86d4821f03a431c86150d6e004cae685410d0a237c09281230226046c1c3810f02ba083c10a85eb2d1209ea087c69901d218e440686150026237c08d81250d7a204c3e780090226048c09986872c4257342a085810bd60854014844d29f6458c0878fff060619942518c7523d24bc42b781e7288d043eae68cb5030e027c1ca88b1035900562a0917f11725164271801481d32c0400086392c42573415580e900120a4c35b859d021e179cb418685231631ac1c3855f12d63e6a087c3e30b02084c19940e98002)) (q (ReplayFast.packedGroup 6 0x186c0908b0f0b3a0d2420686af080a3e3404b878b004e0a44308845309ba4cfa206c9f70c36453c18386e6880b27dc30d80550f160a44a1a43f58bde4dd21a9c7ab0f7a1a721a4c34902422c3c4fb80d9267d0d2618389f706024cfa183c9f702422c3c65a933e845f0484587873713ed0486090822f00265224589422f824227dc99f8353162608bc20283070c4241f431b422f82424cfc5658aa1162a4c6c41187b70ee20d4c58983ad0d561014117804d15ea40cc098867706921734288435393ee17d42f98b1105264ec4586422f9ff20c1a090c5c315962c540908b1328ea20247f6822f15424dd498d86290a8a0fc44fb861b05265b6cb049183161a217c3448009203607aa117c9f7045e2c44310812116262c5456583f5040e18a41f889f7063e0a4cb6d9183235a2c34344867d0d06427c11082bd0316025c3fc422f8b860484589947510123fb458a83f52445048658a8acb06a62c4409092b524460fd45504121962a0d4c588862b0d46208441188250faa1f8c37a822f080a2c3498e81210ca2088412282e706f609da202d55913ed08be5658b1506a62c44202865f154212bc58688250dea18ac2e189f7045e14ec20683fd117e194499f83cf0676062c482885f222e1c44786453ba64e27da257c3ad104a1bd441087d513ee24b447093ef04420fbc8708ada880b2c541a98b110c562b2ca448aa1256a208441188250faa1f8c37a84e9161a1644470864f256e0fbc25191c687eb27dc1d3961714410fc61cd813a86a71b844fb8ff92c66013457a89f70c422c54565865f09a641f431b951527aa2a82123d10b17c104ee000813a832b23843ea87f70fa63fb4315922312064d5495a89330ca104ee55b83a11731046631585f5288503fe00981e501fe11ac08485c481ff004c64c40f180022c2206ad28729710346a1b902a81730004b30804c81230004679404d812203c404880d11306261c274948912fe25bc4b983ad009a25f41a9897508061dd42b98685094640c408c809d2659013604884e9009a091a048c0d1130e02e44ba80d512fe02444c28247027503564b992f5046a4cb205cc45501aa261c05c804d8a76549425f93351302151407f897f0c4637e4202804d04e61b2207fc0d11306261c9aa88210faa37dc3aa88e081ab2614048880f12fd03464c380d101aa03fc05c80910baa261206ac0d1130e065406a8247017106560688987130a024407fc97f01ab0c5405c40d1930e034406a80f1930a0244464897e81ab25d4274897f048e16bc39240d1ac3a261404880ff12fd02e64bb897d12f2503426980d50d7e1b840ca897f017213b43d58615279d02e6370864509a61a9441b883307e20fd41f989750c3e4f4c9e786290f564f8c1b2952723b6208c41380f10f6e1f3c488857108fe034425787a30e3e1bac4028593017106564bc861d279e1eac0ca8c6e8d7f25e44c2809112fe065444f40d581aa25fc4c186bf08aa203a06ac09101aa261235fc97712f225d435f87cb0f564edc637897f032b0fbc87e40d5827625d44bc897d12e64bc406a83a7075a25bc358837b10c103564b983a3239603544b3413b930625f425285a712ee0fcc09d898125e21c944b983a7075a0652392c97912fa02444c290a110421eac9db897706a6260c391c6e11f0116be04889850d861ac44b783ad12e50d4e048898512fa12942b9940d074e40844c0897307560eb44b88195832a25ba123c97312fe25d44bc95251302091c4bb936b13062f0c996424792fe26044c386e3048e260c1a9862b0b5d091e1238621265915ce4bc90a1104e1f3c352856b281a15cc274897f204226044b983cf0ca618a439240918e46261c35b809125e11c969788251265902464c289730e4a02444ba872f130217cc93792b107e615144bb92fd108d1cbe1498985196a58f44c186290bee1cba423c9850be655e495840918012024400982070ade25ec85486290a962024128918312fa3fb44c0867d1d3e488c4c1480fad9a25d2406c35702911fd64d183a112e91fceadb85ba8fd33c8444447df8dae1a041c94475851611d22d4c6ed0b5213b23c9ca4f295a4b323c2c001154d1d1e87882508d8b000454e455181ce2d6a1e1c42d2d010dce5c585f117050456a68930f022908c6a689559022b0f0c588837315a22c6457d823115da3fac40587ab276e2b740048013012a2af459383ab02290f0e1b98b1915f608c45768feb10161eac9db8add0ad61ca4648437395a22c6457d823115da3fac40587ab276e2b7458383a3078627f217fc4d506e508c657d8ad104622c447f588130f9e0bfc4c181e70e3615c4583854509be406c64842ff85fe08a4a6842318d8a2c1c5938231074e2b441d58551157908c63a38b270d8a2c1c11892f5282a081c2b786290a8a20c410787ea8e8f2c9c3628b0704624bd4a0a8aa715a23fbc1d686170b2e18a440e860d2b4615141078029073643e455e42318d8a2c1c26f8231154e2b447f488091fda2c9c98d854520361e5a118cb1915a22c9c00986c5160e137c118858f0b222c7c3599257063e1d1a118c2311ff51b1617f8513164e411c3628c91063e1bcc57d46c5964e2a9c56894d119223fbc30d82930c5207ac42f96088bc303d4aa842ff964e1b1435b87850bc22c1c85488091fda2b4457d8b370aaa12fc55e92b1074e) (ReplayFast.packedGroup 6 0x1db440587bd016a002408586b7022a28cc5a38229070e26ac4758131024216bc1ce83a70276210403382930876308c2c984db2879045640487b30a8202d401d810b022a084c1428a05146245bc38d902b02fe077c81c8968850b084c40587bd101202d401d800904520b2c5a2828513510b2e8b784eb1fbd0a1635b800904520e1c475854125ba0a4c10983890f661db405a803b289e042c2c9813120563a24564830d0b5e0d3c1d382cb050a2104b04875325ae18a43bd8e99226a153c1db4115816a00ec00484d9022a0cd44048fed0d6e08a41c388eb152e5aec8f444d98a8202d401d80090d6e0e74b4e84d9165502d601d810b145e02d460a84dd09db2e541f2c39d0373000456340b5807600245fa8513016a301468092b328a102d601d8c1700122d0c0858a2f0d6e08a41c388eb1fd22b1c404839d1fda2e541f28c208077002408586b7007606e405a8a0b04520e1c47592fe816b06e4004803b09da084c35b80b504520e1c47587250d6e0024114838711d616241d08a9e8b131c6c1d081e7009902d62a0810b141a283c8b7871b02fe077c05a92ec837316240dc85a9800227da0dcc5a909da062c2c4803b03721c922d4c589007613b42d486770a8200249d580d68cef0a4c2c94589807613b410980090d6e162433b822905260e1c2c988eb02fe3fac4048fed285a0e848ff46778b123fac4048fed285a00ec2768213021619dc0bf916f14e919de2c982990f1616a62a08123102a102c34694332899164e1cc85930d1a20522c9c399064a1e2a2c4c10b0b120004a6e4589807613b400486b7045213741c388eb0d421af41d0880915e650a457f44ed8076002408586b709da0e6c50e8229070e23ac1d08ab289db0e6c01d800902161adc2768a0304520e1c47583a1152913b609d8feb10123fb401d8009021650b451485410d6e136611483870d3a4b74a994351873600041d08aae8077002408584d90be617dc01d858909da315c62c8001196a0d42276c009021616242fb85f309da0a4c26e859300023fac40587ab09a6202434f85a906160e841cc8ad9274604822c9cc4d196a313a276cfeb10123fb41cd8009165a04eca168bb2807717dc2f984ed0076465c44b403b80760004aa3403b89da0e6c1f98b3111661a8401d800123d113b627683f30b260e8426e919707e619dc36290571951164e1d08a4100025182276c10b0cbe164c7f583a110123fb438f867709da297233bccb503da08c22c9cc85190e32d452844d980021362276ca09285a294226cc39b07420024090886909b22abc56b84dd15b245bc2c984eb82fe10ec2bb44d98742519435d88091fda131c5718a9b285a2bc226bc5f700020e8411841e387420004552403b83c6411c7f7880b10121f543d5876d09d613b401d867709b2135c638925524fa080c377489780024cf2444cb91073a0004561463787360e8431b488587362e9243dc5f70be918de57081ed17650cce1d08b3e8217042c14e800127e5084e10989b3031e0ccc2fe410b8746042c1cf83a5022b0004556410b80020e9431b85f70be6042c14e811501d2171a31bc10b053a21ec2a086b7074a18dc95883a7110a22241ca868d063e20e40049691070d222614e810b074a048443d817f28c245bc9fd488582160e94839887b89be26cc0c78c6b10722412085c001053a4fcc1d28121053a0e8ca30810b281d21a6a078861898e4f9223cc5430c325a6c23c80991095212685f82be908f0004b244837804e20ce30d85a50522201a407c029120a58d2406d3990241201e30696cb0c2120166a086d68b7b073c2de40a196da028466447e39c6256e42c34571a95a15c434747ad893a201a2cdc59b035918f631e948a8ee35a6488a45f5800214ea28bc00102410db61b685f4825b50e40688517025917d600081e5270e11ac2f880010e690db62e287a30ee20db401bcb870bee00da1b6c7ad06da33042fa8cb886db1714009838706d91eb600081e50bee2ee23d1c7ad0bee1e8c5c347ad8f5a00dc0988cb88f5b17cc2fa80370f4704c46604771820e171400081e502121dc400987ad0f46000414d8e788f47171400081e502121dc408381df02a2055c3d180130f5a3a5c000829a8f5b150442447a388d61eb4a2c8deb1d2e09b43d147ad8a82077c98081aa8f4737ac74284290eeb1734751477198f2591c64c45c58b8a277c4eb87558bee11aa397c6e10c424ee2392c3a1024107de35781f68e3f000457546eb8316143c39c861912b245e4306438780020e1a21fc43f25e91afe00986ba8d3b000497846239f12202a2eac54d29d5078626d855520424d5441087d50f7a07844704177875a0ef476081771cd916be350947e8b431b8c08145938d3e4eba2b9c61b127d10462a08410837315040dc457181fa203212fc5a104bd025604a872888af089c22b453b84622c92223c447281512be35288968627186c189445f8b461eb21b6c34306d9101602b86772a29018e018806302350d2600990a886830a4c3408de70ce90c1e0d196e684e30e143d04235846a0d02117cb7719da0eb46184121a67e0d2456d84050cbe08bc58683f302422c3c2ce89f70c360c1c56591832aea2c54314864108760c04550867526ea0c9c19288210f36118c22f808709465b9c7dd827111a23f343d68432881b442cb0b440593ee))) (q (q (ReplayFast.packedGroup 6 0x12347cc80a9029e05a40b28f0b21ae39c2008cf9900563c2c07181cb050e57640a383e32aa60042015c02b01f603cc76981b51ce100ae0a4834306be0d5c1b08f3f00561a242f4922680571a3c3fc8609005643947ab433786860e1a165c48d1d5a121c75281d7053a45541658e8e86534d4c19c912683af0e8c24081d71d4d0c4607088aa83af12242408fbf090e3f2c1f18dcd091a3f547c880a90f22075cb5685df0bb63eac79c8311029e05a411b8f028623373498085711d960d0c3a286071ea10b2e3038e8b05460a7c70c8e7f0203012c080403582ae00d2142c0871c4a0a8c7a591d522ce1bf439682851cb203cc31d42858a2603b475a9301029e05a401a8ee085070a8c016845508ce3d2c89d9166847f3ef47b3823f1c760a8c3038f4c847f0a74080804b0c0e3c5c14f8f4c81fb0d5c07e90b283af0d6c0eb8363066d00d601a81bb0bcd068e0d18f610c9a3e4a0d1c6470c923d6a0cacf9b0b9a3e1a0c4c4930621021603f8194810718740c789b30b2e1fcc09b85fc81030d4c42b87cb232901fe03f80811016020c35f869f06922482041c0830312000404240838102202c7f4807e810300040408082810b0e84431408183120e840d187bd0102021426e88752a9e21e20f0c61908861ee430541a38312078400081a283c30e8c0c441a3874221420c4c1a32606062411f88e300fe0a0c4048fed11da0cfcb0b83a7040e488c0f0428380fe0a0c0c4c1a326060cac0c488db261e4c1a0c4c07f11261a8411f88e3010202142fb86bb10161ef40c484dd11a6147c26d88ce847f000443683a510a608fc142800110da1b9429e895b06824c1a142c00110da08fc372853d0c2a0e94429895b096619f418181891c225b9c8c0809322150a0e1a488ec847f235c03f823f11b600ec0858853000221b41ce88ad063e13748c088ed11a60e9c2a5856e847f068c1ce88ad261e4c0a0f0c5ef0a3901fe03f81e1050908f6089880e83c301fc1d088e680ff0b2c03f41978212197a03fc00100fe065c1d1930310a1065e03f885300020e944364189915a0e74436410188d2464a03fc10100fe062414996ed107a0a0a0c4d6e705260a0c0c38fc682030004041d30910da0e6c433407f82020274040808501061b843109633236a41f40d38189032e4c3c03f88f1118a23bc8d4854b0f86209c98d82dd112901fe0f08081010a01fc11e89250cbe39dc1f99184847b08f446983a1236221e211ec081010a01fc8d4854b0f821f0c3ce882708c60fcc465931b235a0c7c44c41e1926a236c1948377074221fa0cbc081010a01fc476893111ea243473b87c10f3a118c1d083ef07e6222c11f894e83130edc041862120fa065c11e86e1010202148d4854b0f86209c0c488ad073a59e44368bd311250626040808523521f0c413854b07364c6c9ea888e8107040404e8189069e020c0cb808500fe07843cc83e88107040404980970106235c8d683190e49020e0408083235a186c2bb82930d160c9c46193ad1d660e5c2ad888d1d5e15b475b434f8102021449e88e312c624ac27591a90a961f0c413931b114a0b7618f91ac831304040c4809d0a6e0fc416e88e309ba136216ec09d0102020c26e833f07560d3c7598ebf05660ac416e95dd0a410d3e252834e8757027422384a511ea0eac4574447810202140418ec71d660ac43038eb91d9e192476643f1918608e4ae2433f915a0e740d1c00110d9062626e819682030cfc3668101034606240c68093012e1ce430586110522404c3f541a3867e1b8404e808500fe068c0cb81e10f3213ac1f4d17107e107860f0823d91a60e6c45a41e18f76020404291a9076d068e0808097031604ee39c95748203040496b80970a4a04ec19f81012ab20884370819f0346025c04e83e9076e02040f088db116e249c48a83ab29e9078641b858105661b8446186cd0d22078428e86af0b3a13d4099842e83c3088411e81e107e30d3c46243e9813a20dc0cf81a30126025c0c3818b0e8e216c6fe851d15de41148bd961707d2236c46281e111d90fa61f483a111150fa619481e1074221ba194c081114223fc85a892683c3021403f85910f3e0fcc48388f703c223e209dc33f2ab21b84049809d11ae23c449e8943126a0ca4492839b0276061c3a3851d03c2244a194c8d7031e0fc2080c33f0dc21b340c08101032f0fc446b41818126025c04e84dd030e062c14992d10e8e20dc39c889082030cfc97a92d70dc2230c366819b0126025c04e8083032e040490090710a9e1fac2c0906108a6201c05f849b0b3a060428e82611e6a2f7c76f856d1ea5065e37086cd004a168c22f8451089a0fa40cb83290dc2181c366845f0b463d7c223432981761b843668691275a439c35783290e75153e049809d10665bac0c4844f21e24012080c19b0346025c3488291056218240148ff702021a3c35886af0d82242a275c8e309b30e6c45d43b791820e6c476434f873622ba19fc1a30d22256a165c00122be1fc2142c001110d045600092da816b0a4c30d88410aee45e430740678d12138c26f84e1106e107419f8028807700ec03380b50012042ca28880b022a0a14515919714590a163de8009050a222426e82cb17ed0a163de9197050a2e4c26e82cb180d0a161ce80011589045603380b5007600245fc91970cbd019e01d94511012) (ReplayFast.packedGroup 6 0xdaa1a0c3690606186c33e82d30da61a4c36586910d2a1a5c1a0889d076e439c15881af078209a440280ff1b690f0633d868111790ede33d8f8c86830c0c30d867d05a61b4c340916103560ac41a090e686d307e4369867b0d021b2c1bc836b06d205041bf907f0b190a3614682d30ef90ed629b8627013a11141fc84768103152c04043ab8126025cb0b831f221646b4b76818b0e7108ee11d92f4864b0c94b7d438b8c2e25321c4c0010f990ce6000833886fb1f34009933d098e0ce619c83a126b90dde00093fa86eb51841d2951086c700049ec407980f248ea1b0c86127b10d6e9ec84ad0b8d0d661d0853a86af00041a2d38d16050cbe83d87a9065e13ba143c591061a19e435487af065e476a11ac6830d0e4b4414996972dda3f1a00dc01b0ee1081e98c86691c2d04de09b834483d35c0410c8105840e07a2022c0450c3a1b840824191aaca0a1a082d19104de4022022c6e120621a0c291861d232208ec8048ff927aa08d487a84e925ce25341ab8191020a0114b1541058dc240c434386851ff24f54072810486af08d4176c3bf001e56920a1c5972cea050a10ccc1b00024a6a103cf2b0bb904b60008ac500d6303c042811b18220b2c40886f500260d0c463839d267a304c10c94430c9e081c7f982c501a612040e3812c84330d5c08c85ef1819046ea448084823301ac60781190c56304a08cc0850232046a0a3c0d30902075a08ccc13010a0d0c0358c0f118e0b2c1038811074e1bd444b8389063e04648c08a2c82334cbc0e3811928820b141768481025b08641da411ba9123042068c62b0be216441a182cb0bae4cbc08c909f040e204408d87e50dea425c95b944108fe034c11f4085810a0004aac940e810b000460580571822304c0428c0d00d6303c2fb8b410d421aec4048fed158a0e9451680d11fe641443148251165d03466058057182201ac60783a5145a304c0428c0d0bee2d0435086bb10221bd4068864f0c52094451d40d18a8a015c6088c0b00d6303c1d28b41061a304c2fb86a10d7620243b6800917e600ec46384a3090212a4abd89a501a240cc60240d187620ecc36c814711c902160358c0f0bee2d0435086bb10123fb440886f5118e51049aa92230232120406981c7076200040a393e11589015e0428c0d2a4a1abc000910f29c21b3c4d28c1316822b14186865f180a15348558057026203445c983a70cba063ca8d883f1d520c9c24c9563296902166098c0516820004562830d00d6303c3158c0b0be2164435588c7025a269409883590cbe02143f08d010a6219747554085882a0004562806b181e302c2f88b41118e0e94516808507de10d421780770946408447985450aaa1bdc5974359861a18ac2f894910a9a1ddc02b88252042105c1d883b3074a1bd425581470ca104b62f883851f2d01ae1ab83590cbe304c1ad806b00022b146088c13103a1bec1d386292c1228ea035c12d181a304c35183590cbe0d84035872f1086128c31490770db50d8660983590cbe0d6e2a68c0486b32f0c1abc001297904b60008ac5265632d49e440d1980a2b141868c0701a204b421d858f281e55d499e434f8a8e4a621a4d51b0d660eec1dc818f226e0a6412e8ef32d5e18fc41a93652d710d0612e93d123490cfe346830b24b613fa105c93b06f21cdc105969d0d661cdc105825d289218a419f80131caa0e9c1e093f4867f0e84105c20b0b2a581c9b3837d25ea1a4c359928b1916542465d836686730dd4557420b841600041d385950d660b2c40587ab002624ec1ac85e90c520f0430b83388417000439b93f30e6e0cfc10589ea867f0b2c4048fed10161ef49fd9461061f1554a22830f1fb90ce657f8af126be31ba165c001002642a435f869f15fe0e8431740758a7a01d41c583ca84331de40eb407f80fe0862020c07f00810ad603f8864854b01fc21e428580fe41aa052c07f01490a0e03f90d4849b01fca7e423f80fe48b20fec07f0f0d075e03f8716836b01fc40d416580fe41720a3c07f20bd040625096b881f758ec23540edadee3122054c85f2d71028e00094be80d70004a074049a72e2ad201ad38b160d00ae9be80011615004600882a505523642008cd73054635d2006c29d0746075c165801122aa121c244823f001a3e3c7b480a308f60a7401580491c7a0aa478c820f00d63c0400080351cd203cc0b2840080d7072c4af40498bfe0b7c30280db08de3e9414381d11e023b240358f19036a39a40b280492326000407981290f2a14243c992272d5a0d0c2e1824d1e6d01ae02581fc80570a7480c8f4f05460a7c71e8f190096589c30c8001018d00362448487047e0f8c054829d0c0e00340a796ad00563d140b4816519b201ac5e2402b80d2040413c400d8c06181c2448487047e01a423d8545005603ec00680ec81f7180c30380e30396051c8788ca50b02489c2679301056903b67158e251e8a3ba401a8e5901e64d4c2a09301035900ae1f1829d02025ab413c400d815215147a2802b01da119c2248e3922ce1bf40a38e21001a387407d81d1213212c4726400d9c4e06d472c90bd001a38da0a3c0e3039615fc3c840ed9c4a0a742c08513260238743e484271c7243f48b383290dfa396439680ec8057028c05482830b02109c14240118596075c1d1848709121234051847b0a8a1c846eb8fc50022)) (q (ReplayFast.packedGroup 6 0x19ec36586d10bf217ec01d8f8d113a15ac2118e5f1aca01d42a281ef103a27920fac69103ea090e2fd85f904031b2c34b803b08460a6a0fac77f0e0e01cc0a7838682eb35fc1328dae82a700c48b28a430e0a088c5c2401d9a4201c400e8d9e828319f43688013081e5ba201cc5f10ea9007600e81750072032c6ea806f0e0a1fb43ae8d811b8216b40a08dc902a6080412186491bae181c0fa42438d261a4467b90c100263f846c942018b86243c2fc86491bad050600e8d811baa05d46e085ad0072032c03786ff0f1210d42488071087643341eb8d3307ee036c22a84cf1b62050413c82db03eb1d446c941418da61a4c33e867b0d021b2c348867f018207d46e9918f1316050453641f58d261a0434b8de90f9905d60a9817503ea08046e441f5acae119c0fa42019a4201c46cf801d1b0200c48b286fd0f1a109c6e281531baa0f64b4391e50b8608046eb41f58da61a4c34a83dd03ea4a74a468877036105d61718174841f34342d68d18802301c40088d2d1a520a7c695420185c60b220bac67d0da20b6c3064153803a00fa046c7511b29022e03880cb018634b201fc07104f100e60458d19007e343201bc22315a500766d8801d04ca19ec33e8053084e17b40fa867d0da22474305401d9b621a4c33e867b0d021a4434a86d11baa054c01c8107011a0e9c1008379041e007401b8b5f0bd23e343208175072a116c8fe8b35232e154200ecdd5041e054c6d88379040202341d38039020e1a4c33e867b0d0210d4248801d0bd219040ba8395166a11cc01d4175a3c6246c0ba401d8d220e9c34986810d2e079467a83af003a46041ad420f9baa10d424881531b620de4100808d0072041c34986910d2e083c235824303ca0f2c34885f12709090e349869106e5083e1d386d30cfa19ec34086cb0d221b442f4956d0fbe0e5416f91e3129205d2100c2651b6102360a98db1011a1b4c1bc8cfc811b36ec01c8153020e19f4368843502ea12440718733009f22c4306403980721b4421a845f222900e60388d9f1a42054c6d882490842099401c816d009e170c0a780cb00e61bf438290750eba02341008d93041e04340144201853a0b043a082f1079e3582046c04f0d261a5c12182012cb2362a01cc67d0cf617a42e1814f00e21a4c34b8d051a7e350c69d916705861bf437f90750e121d041258d3d04020234103860700723512046c0711a7e0a741598e17011a181c6a241918b9a11aa0a9cdd51b6201c434986910d2a34846cf8dc1019600cc8b386ff0e12054c6a4826526a60ca46c580f3053a354c0448d33070e06941a187ff1ad9054e01986930d220db42e182d31aa6054c0c842d380e2367c369826525ba362c1a180ee849f0e8409642498cfa19eca4341f58d261a541ee8467082503be161824f22c9022e01980311af101d6077808a80e336c413a8d2100ea35b403880751b6207d4369815502ae09240d593011a6d092603880751b6207d40aa8d530da61a5434b93010e1d07d66ea8691032302e40a0c013223103be68a8d650da61b2c34a86d10d2e0f040ab81d10e1e2012045cd650da61b2c3688d150782055c253880480eb064403a86d30cf61a0433f81cd039e072c0e4836b1b6614ac0f983f080eb19f436882d30d221a5c03881911b6a038436986930cf61b2c34a80c102e63e340d4814100ea0db42e28db31b5e20140d2819902c24e7c6978d591a9e03bc3d1808b1b5a110c9e6929d08ba36a20c8c0e100e219f433d86810d961a443688269070e06440f982d303ea22720c8c0e10cf61a04a3995d9032207341b841f582e63e3418490e707ce41e41a04141817a02cc05f867d0da205020d4c67d0da259920b9c0bd016606a203ac67d0cf61a0433f844f231d01c603880bd016602fc33e86d100ea40d40a0cccd076d01d605e80b30cfa1b4424b8fa480e319f4368807113a2255416a807112aa01f4369867d0cf61a0436586d105f63f1c0fa898b218a07640ea817b02ea09a41378075035a0434b6892250052541c87340718d221a5c0388fc702824f0c34986970cfe4f644b589eb0e9a00ea0a0c0711f8e1a4c34b81730ace05040bec03b27b105ce0388fc706d105061bc8db280e31b4c33d86810d2219fc05d807106f232dc0a08db506d6004c0ed8173195a36ca038c0af017601f40a786d30cfe05f4134826f00e2229c8a081db03a614ac1f881db03a606cc6b78d551a46357486480ef223501c60a786810d2e0fe4038803b049236f440e8de923d1092605780bb0d261a0459a83eb072a348c6c691e31fea35547758d6e80e30fe434086910d2e01c46f4885480e31a043488dbd1a4636346c1956d0062080c1ca807123c61bf46aa907504910fe633f85452b3e0fc6349869107f105f605780bb0da61a4c348867f02fa07344548ff50a560fe4200417d80fa05f41f844018d261a043488da71b6637a41f443f9995a00ec00b43f19b4e1a4c340869102f607441ca83e882fb01f40be43c18782353a1f4d56d00762cd21e5c6930d221ae461e43c19a2a05546b243b79bfe182a1b4c6970d224f0a1a0c3030c361a048c0867d0cf61a5434b867f06d20d049cf83cb07820edc134825d017a45cc1b5949520c243cc22943c18d021b4c33d86950d2e0dc407983c129690f2e33d868103e60edc2538370876f19ec3408269094e) (q (ReplayFast.packedGroup 6 0x36c426684c900e21b443658663003a04ac0e380370066367c06582c5148600341414037884e35a4016c16922b100762138dc100e2367c8b390cf0e0a386c6dd4011800e01c4b36400780e2007401b805300b2599c03180750022053c86386fd005a05a400382e9007e37346a98dd3090207140fe403f805a00fc0e781a90acd00fe008801d0d96108a003c01d1b9a007403a801100a601c4b33814f218e1c143ae8063006e001c32683790d261b2c34886970846363c161965f053a05f49e1402d80e2001c13c802d00ea004400e967106f2018c01b8221007e0f3c34886950d2e04b40468ad3169e4e0c3b487af23b6307a046c695025a1a4c34b803b187e2b3434d8178805b01d4008801d2ce20de40a7806300a600dc00386930d2e00bc01f802d0076023461f8acd16920c348ae9611247102361e7803e805b00fc038966706d20a741e7802c807f59bc6b5402da18e1c143ae82f1014e0b0c11b8d60802301d40318071003a014cb338037000e0044016802f00de1c143ae8697007e19346b88d8f02ae0b0c02683a5079e597a01fc6930d2235ac6e781570c9202e4009820122ba3fc44ee402d802201d40318071003a014cb338037000e1b4c34986950d2e00fc0168d6b1a8e47e419495d501e603d41598d5112ae055434e402d8da61a4c36586950da21a5c326864b1ae214d46c78ddb23f20ca4aea80f30566024c6ab8d95257a05542c58dbf111a3762008c07500a600dc003801d0d22023c6c480111a8e00b40d28d7f133634c2008c011003a023c349869106da373a008c01d000e023c6c4807500a600dc2e18011005a02346a3402d80e2599c34986950652069414e802d1a61023e03180370c9a3752046c691005e0cdc077407580e2001c13e406380e2001c13e8037000e014c6c586910d2e14ec349869500ea44641a18063011a311c0968c3b1362004c16581090c450236348869706b101d634886970a7601c400e80532cce00dc0038d8b0586053c86382f70e0900b6016906e80a7014c00e843880a7007468f803700a619346924053806e00fc02980751a0602340038d0f0586007468f80d30d261a5417a87570e12023c11380cd08aa116488288d11a39033603886d100ea007468f803701a600fc6818053011a001c68782c305ea1d5c384875f0f4e023c15d886b103211f469386071a39023e34b86930d2a28fc22a808e811b1a4c14e82a30e92344203acd2500ea007468f96571a3a11f401f8037000e343c16180d30d261a54326886b05ea11543ac9699211e0f6c68d85cd083501d601f8053006e1a4c14e87490542344201fc007007d00de0388d9e8023001c00e80711a3e36246ce8d7f2cce0dbcb2d4007800e007403886930d221a5c01b8d9d1b9e07940a081750022088c67b82eb18790046038801d0022599c00386930d2200dc6e7807502ea4474382875d04ca367434a86d10d2e059415f82b91fc206f41bc80ff1b72351c84181a51ad501d600e8daf006f01c400880070da61a0436586d100ea0334046829d006e3f847ff8343037a0de41af839502a6368c6c28dbf1aae0aa40e18d35033e066c29a83d501d5054e03886930d221a5434b814101fe17140a98d4d1a7e05540cc8d6282a71a4c34886970c9a33dc62395291aee34e41e681991abd00de03886930d221a5c0a981e5028200dc6ba864d270900de0a083a3006d054e0388da31b0a0a7c6ca408d819a01d4038801d0022599c00386930d221a54368869702a63f840de837906be07bc0f2814102ca03fc2e282bf03ea19340468c471a7235dc1e681a51abd07d60388d3f1a9a06940aa8d62811b5a94382875d0c9a02320f7c071003a599c02c8da31b0a36fc6ab8031058a070c1268ddb0c0e372c23e828282a701c400386d100ea0ae40b2815300210596349869102825b7a0a9c0710cfa1b446d18d8502a6376c171912a819b01d4038827e811b0e8417c40378d261a4434b8037187901d6003807104ca365c1328db50282193434b86910e69004600882651a2900460038d2502821a4434980711a26007468f864d19ee257434b81e501a61b4413f8d0d041e54a411182bf0572595c7f08d1d037a0d7c23e8d171a0e0b140e18164800f001c6928071003a023400880070b861b446e781ef1bb6178c6e384331b6a099403a408d8022001c00e80cd011a178c6e78ddb03df054c6c282651b69054e018864b058e0a9c521408d803a033412b8011000e170c34986971b8e4fac2198a071b0a00c48b286fd0f1a106c6e58607011903360038d2480eb0afc6c29657006245946e590e9210d004600380711b45001e0088071000e09946cb4011802201c40038d13003a36742e18d752d4a1c1412e827f0fda090a008c071000e344c00e8d9d019a170c3238da50bc63664219807504ca35d4b5280310dfe45ac3848d9b2cae34b43038011011101d60388d97000f007400386490c9a37442f1801d086d001e69085c3003a09740a982c700ea099412180712cce170c3f3877f0f1a1c1c037911d000e05d46c387fd0bc635ea03ac153058e170c690801d04ba096c6d780751b6e1f9c3bf85e30f1a1c1c6d591f5000e1ff20a9c5c31a420074348825704ba096c34b853b00e2599c349815302ea07d413f80750fa21dfc3ac870705ea47d499c829d005e081a03ac5c3003a) (ReplayFast.packedGroup 6 0x20247f6800d2ab201242a08021184a329c93c8ccb27da00749bd402180920034029802080b30c842084053813a017a010c05b0042012407880670a820b2c40587d500260e841cd8ab511d648dc05b4021800a0124078800d01d2150460a8c2724f249bc61183ef26f600841d38ac92c2e4e5a024c00d00a6016494a80010091016600080532ab203c4165880b0026016402d8ab517520f7c5da405b8e26003202cc00d0e262f42029c39d00024e4a01ac00116050036000803501e2016c03180590056014c1d28069146201c4006901526c24ac43148c2704a20e7407c400d968a0e9c00690d080e3014c1d2806914620c049ca40698742014e03180f1005642a44048fed00b20004564837700d22a7caa4839b256a18a40298ab480d30ddc0008ac906024e7202cc05906ad018e0788059000217dc1a2405b80b20004078805b0bee018c612405b8442016c2a080f100b201a41d08c250ce2427c1d28107184e4e5c518859d08ae55d430d823306020a4c82283dd0012201a034c2210056000402c8b0301e2427c5828ac9215220247f6839b27f62ad418083f5153d016e02c800101e200ac34d805b00d20e845818ae51d422b62031c0f10bee018a034c05b000252fc000805900b601a41809397273901a6078800900c70e84581405b81e200ac34d805900023094564812d240e0e9484f83f314624e5c6138bf70602036202cc0012ab24ff4aac80a280a7094458240418b2e4bd48ee843f21fa08ac140403f8b2e04da01bc31f22160e4c85d8394805f12d440f402d8c5218ac07d401d83ba2f4200dc001159900460008b1c801b0a4c30d8397001706047dd4007a5ea43f4139842d0345001600380710d961b44331800b000e0014349867d0cf61a4434a8dd500fa058c6d88d4904da17a41b6400b800e01c436586d10cc6354c0388d9f000e375c00286930d223754324800b1b8a4fac2e4846b00fa1e8c4ec400b8022002c6b681cf000a03743488dd500d21a4c214849d0856030400d93bf00fa0db42e28db102be09cc393872b001a19bc923401b800e19f433d96008017001c6eb80711b3e37543248d5300b60b1c00280cf036e002c214842b1b82373424180a508ba0104699400b9baa01c46cf80071bae1a446e293eb09161724005846b0282362a008c0050036354c6e9842b1baa001c6eb8dc527d6004200dc01b000e01c436586d10cce19ec369867d0d0219fc6eb8d9f1aa6160c6e98dcd1b8a0b1c246805b038a051c32587c714a6463c3c885c30c69006e003841527d6375c6a98dd31baa004628385c90431001e0028db104e6001a006c0710d961b4433586930d22367c0088d80800f001c6d8800500e21a4c36586910da209b46cf8d811baa003421584290cd600466e68dc10c9a16b467b400d9b16375433e867b0d2237142f68190800f36c4002800702e21a5c14d8dd4800f1b4c006801b020e001c0d593010021006e6d88005003605ac0b79320803700340028db10da61b2c34a86d10022446400981630a6900466d880050cf61a0411696c1223100366d8800d00221a5400286d30d2e19fc003810f0036067c2958dd51ba6004c1f840118da6041c0d5800d1b620044002842b085a375400991e31aa637146b68dd31b82141c09c84890c49006e36986cb0da21a5c14d8534802301c434986cb0da2367c6e6931f0cd637543268013040233a2006c6d30d96161a003c07d000b1a0400d800700221324002800d0cf6570c0ec83710039006e00280070022132403886cb0da20404331400d800a001c00884c9001a0754ae1400d800e004426680710d961b44017800d16aa198a006c02f001a34240388d13000e004426480050cf61a0436586d11bd2076c0ec81cf1a2e342c00d836b04ca198c303802d1a1900be00380110992001424986d30cfe18c2016c2051a2100360068011003b001c264800509261a041f596b91b76006e349869107d100360038011099213340028493001a191403886d30cf61a0436586d10cfe0964331801d01820764af98631086a595c3038d9f1b02022c8498d92801b34840068011084e006a00ec2e51005006e00380710da21b2c33184cd000a19146e08d9f1aa6459c0658705111a1d746dd88171ada226c89f82e3029e4b046c5400d800e01c4b36800503b2001c03886cb0da2132419e4005803600340088007098236c469080590c8a01c434986950d2e374c6cf8dbb1b8a032c16281c7091207f437e84351baa4414039800500de0a1403f814f1b1600bc2838d6d19a21fbc69b401b801a004400384bd099a348403886cb0da2198c86787331aa6374c6b68dc502aa432c20c86fc801b34840088007084e003400d8dc100e21b44365866305ca12f42668733239206cc0e98d9f09821b4c33f852b0b0200cc03886d10d96198c8b386fd0e3a354c6e98d6d1b92356c0aa848720ca0ad41a182971b15006e6dd8011084e37046ea80711b3e348401980070022374c0e386cb0cfe01c436886630982132432286d30d261a5434b80cb058a3d04141829d090e18e400d87911afa14a42d68016801b001c03886d10d9600443318427099213346d88d210c8a433c0068da11b8636f48b387050eba205c0168d6e801b001c32280111a4236c426684c900e21b443658663003a00340168d66801b001c32280111a42))))) (q (q (q (ReplayFast.packedGroup 6 0xed4224806b0ae904f64048fed10161ef436d8fdd15fd01ae148904e80a700240368053252a0c02029c06d00120c8400082cb10161adc09e85f500a605042b2800d06a644a403541418606546467180cb0ab23f3209ec06d00120c8416588110dea202c3ea80130273191403680cb013a150c35b86e702720884a8c90e10ae60b9c9ad86550c52128c27e92d524c622740d881ad00a2178209cc09d0a86189c2d885b50b1e0fbc14690dd21c211dc0f0889d098a08cc42581850359049e294800c82171f2400640d18d6e21ea036c00127e61a6c085853d028e1aec068880b0012169c085853d028e01b4a078361021614f40a3806d281e0f7c09340d1859627ac18f810b0a7a4fcc42c94d101a2171c09c813d001904e618f8348821701b49f9940f13d600ec08589f700260b2c18f84c70fb2003439489ee80db00044f5806d04260032036d3f30a8205040a390a90a8205040a389eb10161f5409c83ef0b6a3f6c11085c700da048c3c582570a3501b64f5837500da1bca0a3c5f710b2534209cc139028327ac01d82cb063e04f63798374827327ac1ba85530de5039e1a180e71d2904de97a812b05d904ce58e8121075a4d2a095c083007d049e9f283a12975046e9ec87cd09ba016a087c4db27c647ec410817f0f7a167c2bb40ffa53e003205bc83d2ae90056092813d016e22e400a8ebd024d03ae2788768812b00740878045183203fc31086e1012a2fd488682190b220004563839d172a03ac10e82932c6600346808c17184204b42a586a307e605cc0f586290db620843ea832d0b65043e07f8095003a528c1f28b9505261374180805b0d1602acaba96d50b02031207fca2f074a06e204ac01d00022b1c1ce83a5172a28bca188059813a0a4c7dd96e70602143c11982fb120a19d200ecc1f003a269c02c806900022b1c1d28229145d016660f812b183203fc0008ac7025a30841d290a9145e202c40487d507be3fb45fa810f0011007608d812b1832016409684ed0596202c009940117ea1eac06c86cd012a003496583ef0fb6007202cc12b00b23062095c001158e0e94aac8a2e823704ac60c800102362b1a095d44f001203fc5fa8059264604b202cc6b700b1046ea2792f5044223243a7812c80b306e460f8541029e0164085803b145e0b2c009880b0c36046c7c4839d020e2e5414983ab123e0aea08dc11b060213b208dc221062e2a2202cc05912da307202cc059183d043e02f8a8880b30e94517810f00ce0164004410f8a820e9451792eb09f22f2408381130ce20e7439c8221172a13741894101821224ba07fc0130bee17cc01d8c1d0556086207dd52504310016002813281f300144b240f7800a256a078c00505e503be002927481d7001494840e9800a3e7206cc0052495034e00291d0819f001429340cd800a543a065c0052d09029e00280f6814b001493f40a3800a233204cc00520b5023e00286d6811b0014347408b877e07a48fe8103142e151c79a407f8d5a519a034c53f080614042088027080614fc034829110562112034c069024a27aa03ac26f196101a603a807f080614fc03484ff21a61a24271808b208a180419291790e79022e29f84030c321f6ca198099259e06bc0c381fe80ff1044091806905321bac192407588061c6425f89bf022611e40cf832480e7009c3c540698a7e100c034832100aa557c8228113109501c6000880c80d301a425a84c3006e0cd2034c0010a7e100c30c90dd08e2110c3ed803713d5015e30d96170526103444692828093041c9c1402fa1520fb435d402ba08e5a8a010c62b0ca50036006802f09d200ac0108c1502361a940248c230a9a015c9f1878306ca208c1f784a30f6e1f142174057801a01140108c29005618a43158c2726ce07da024c021001a00bc2748d01005601146148c150a7a1b8ca9291e7184e1a0c35896cd0c562d1403489a90262549c2a285830c2e43f425d8dec805f000401780211592008400683a5294628c2017c001009200ac2af83570042003460a8c2315922d142a6802f135204c494280570a824b74754402f804200340178ff9185100be0068021182a2d141c2900d0f42309c08d8d01050d008600083a1005e2c0c00684e915ca012454f802b075a2bcc010804d026239b409083a30b6e27d2010c3a115e6012454f802b005e2c0c00684e915ca01a4010812080d31fec006402f800200ba031d50d276d017e30d82932c2e0eac33682bc805f0e840178a9f00935224006402f80020e849fc83a100024e741d0802f00022c1c006802b075a1a9c1a1804915b2528c1498121094a016c34591832aea18a421d93750ca62084173879b0efa021c230405b8526186c1c992a710be0b940f54049805e0d0c04e80490d16189c06c96ed23060a343214049813a0d0c33a82fb2dcd00d68508bc7276d00be002800d01461b84b428621229e00ac1d080010e5e210c1818ae515b2128c31483f326ea20841cd879b156a119404396e680430e140bb401d805e00da006c02b001a008400e829d007e531a00ec021003a4e34aac8048803b00d40248021003a016c000930f1569016e58181ed17a100d60248021073a556401a40498042003401f8a6e80430014078801d001a21c401d401d800a0074078800d0c2a46e401f80210216531a010c0a31461007600280f10596) (ReplayFast.packedGroup 6 0x113c0868f3481c30eac042cbc305260214034885f09ba02d422995cd0f2202a435a813d004e0f7422880ef280650cc0868319023a06547914085852618849e28001252a0a4c5e183a70286058cae6813d0006164411086a3022e0e84042811907e616cc3e984dd1fda038436f41178b22045c09085b30fa613747f696cf001905a6193831a82cb000409a4163805e057e1d0805482af01f4949415383821ce20a3c18d0019000e0018846805b000c01640b9800602e2050c003014104f6001846a826f000c108413580062152099c0030e6904ae00194788237000c9f8411780062b7a086c003195903c6001951e81c3000c61540d180064f0a067c00315f9032e0018c348163000c62340a580063142046c00318b502160018c008107000c569406d80062aa2035c0030bf5017e0018b4e80b7000c5b140558006312a020c00318f900fe0018ca2807b000c5f6402f80062ca2015c00314d1007600189fe802f0e449d0400f9d863ed428a8fa88013554c006400789be0032001c0030012001c02a80690c36019c44092eb07f6044c3c58fcd00d500260038003230e000400487cd0006001c8c3800900aa01a42a080010d6e003c006861b052603dc0098837016a016c5b486e7002e24dc21d844d00560c5c1fd81eb101608843148763067e04f2007c4dd000f002400093d91192000e0079559000e000c0049241003a000c0049388803b003c000800900061a6c03684dd001a4dfc3c04007801e556400183a1073a003c000800917361374009807d000e016408d868b2dda55d420e927707c610d2003c00900060e84007839d1736004c26e800d187e186c00380012d264a54617811b00be00aa009c7130601003e017800f0026000c35b90fd07de227c1d0801c80274f2c001400fa7ee000a003c12d0742000e001803f000255649f94003800200fcaac940f0006003401e803f2ab2003c30b80070106004c87e894d0082062c193838d23ad020e00090a910162024a3087bd1fda0c3a003d6cd007d000e01e803f2ab200040078231010a15149978597010618a4ad1916d2292094c001820b0b8d000e000800f007e08c4ad1859722924bd41b388310476556435b90fd00063ffc90c921b0162027c046838704fa001c7cb408d83f23c9a041c03f010a151437d403d807e00040078231024200f400680830a8a0216aa9838a810700041188121007a0034aac932f0b8e4bd4b668c8b0456020a01ec69b208e20247f6862d10261f3c40587bd0f5600242a59243269e4b2c982803c810700049f280010242411c40987cf260a15143f5406d80120e2201fc00900021f340078001001200441188acd27b20c0402c84dd00b62a8c05a830b0d160eb42c0918326c218a458b9233048a4bda007c00f0a7a1b940528009001e0c541b1400f80020024036800f00222ae482388091fda00bc0048001159a1374389800d02662a8a017c00100124f62007d559005e0b2c4048fed010a1a6c97a861d282e5564b66803f0106003a042d559000204ac560406d800200241cd8acd2ab20e7c4f6405f8d160bfa029c61908620b44300403b811a5bb4aba95b12aea0a4c067400fab4a003c1d39027026a1b72017c597294e04da004c02f00760024033806c8077017c036800900a600bc01d88150c361e2c035c83705220e048b98fc70571017e036802f06421b52029c06d044e08cc3c5802f801201b4029803b178600bc02f85f700d6034202fc05f005e014c0368009010a300c854880b0f7a032c26e80b5001a10ec8a3855517e9032e01780ca810b00bc029806d001218dc02f802f00a601b400490a910161ef404281ed09ba02d4006843b228e15541d08ad6810b00bc004835080bf00bc029806d00762f0c004808516a6313c62995490c5618a46268251110900be029806d00762f0c004805f03da137402d868b230618a4070808501e200bc40888090dea3fb467383a126b62bc41e48af881e3014c070808500da00ec5e184d681c3014c036803b00be02d45e1861b09ba003421d81ed0a7a135426385f701a2550c9bf919f07e61adc3cd87ab08c613cc6798087020e03c202fc6b701c2017c070805307360212070c05301c202141d0800115610386263805300da00ec5e185f701a20e845cf40cb80120ce2035c3a117fd017e8cb839b0039014e00080130596202c3ea806d10123fb400485a706fa017c03583a1025a014c601406b80262bc42638ae080a7004c263400980d60024165880b002601b431386b70a86027402980cb044203c426090dd07de598a065c543013a189c17e80f080a701b402980090596202c03580130d6e041c08681171f12088442280cb01c21b9c04e8627097e403c98586072dd503860658221013a1304b0296eb261501ae02980090596202c009806d00d60c7c07081071f1208840df40e1863e01a42a1809d0596202c3de86270b9e06bc8de817f030e00340a080e1049e091c0ff8e77096e552a0a0c18703160274313925f109211d2035c06900a60024165880b00261a740358f8902730424127406b80120b2c405801300da01a4029839d0faa01ac34d869d10221bd411088452a320a4409c937f001a1e940a0413980da0c0c09c8bbc82830ed41488565005101ae02980090596202c036839d0d3a01a42a187ab17820424921800d0f4a)) (q (ReplayFast.packedGroup 6 0x50c0bf80030f7e208c05b9609087618a473b803f025a4dd402d40038fae1d94015930f0632020c185802d030e14f45e18003001608841988107025604cc084931d017204f40fc961b0e8d002e30d800a805b00b41498396805b59ec017802d107200ec0bb880e8077008c36a402d85ba00ac01d81fb005a475c42f868b071e1ccc055403b805600b401d83b910fa161201dc02b0a7a06ac08392f9005a0e9c8eb8327007500b601783a7005a00ac29e80bd03e60eec84090f3007a01842bb403d804a009c083802b0a7a4be436a803b81424c3c016800301e246b40f6885b0616020c314815f0dba20843b187ab10020cc42d595df025500be34691ac805b00ac29e802d005e06b40d781f92cf6002408591f91f7500be015853d012e59ec004800d026a203a016c53d06324bcc5b881110732203c145813502e600340b181db113a5554060402b805604640a1829301ee0e5c02b86e6805700bc0158293235a0e5c18c8057026500ae015802f0c360a4c8d6802d0632020c043810f02f100be01e80870002020c01d802b0a9605fc01788412c1210ec31491a90f860e8441386db0d4e017a017c02f0076061c02a94df060d00ee000803b008200ac01787c3104e0c7c2a581870106015409983a10a8206840ce84a526aa04b4080813d01721d1c03c918080ab1b9c07b404182fe00ac8d4843b016d00ee015854b005e05fc01d8069011a01048539036807700bc0bf802b00761b9c06c403b863e152c05292090f86209c09b86b30b3a00ea017c17f005600bc065854b00ae32d442096092c2e04f421d862907fe4dbc8d4402f821a0e84017403d8002020a01bc66510b500ae02a80010742020a00ec427081600ac2a080111bea0074205802b00221abc2f6809914c900ae008801d0d5e21cc2139482803b102c015842707f600742168011126e0f4412f82570bd60e1c914402b884e00441fd842d126e097c8be822704ae462c1c3827a803b109c205801122fa00dc01e8069245e0fec205842d0022007400080cf0f1622e4089825704f20e947e6802a803b00dc01e8069245e0fec205842d0022007408b84fb00d248c401c810b01ea23f4000825704f23f34068401d80d208e42b080f900ea0072043c3a1019501d62a3918b070e3e5201ec011092212542f5840b04ae1e2a01cc117024d00de008840b084e1e2c12b85eb0cb6195c8a7401d8002046a008c01101c200442048003003a00e4205878b044e02c41489100803b000400883a101060e8c00e40118e46004200dc54d075a1012008c03700360044213842d00d20d0c11c8167078a000413895c3029652ac01e80751866312404a89b10a9a3f2203ac3ad2a6100f6b808f831395006e0089489003655043c2401ba7aa1b84b1981148023004400d85f12912078c5a5401b80221914204801b29122d2400083a1055d006ea448b7e802300dc213842d081610241fd80110be2006c622800125550086003811709f5006e2f88645068601a411c8167078a0084324803d0036061201ec343075a00f47b188831f5d00f62a282192e02155408b912c80431a9c2f88645068608e40b383c50592128c0108185075a194c1e78f7f1df6226c3199701043100862f8834300370c7449440118c8a0d0c034823902ce0f141648011074230fc61c862b126e008c1388239295626b40a28f0b1d5a055470a40118c8a0b241a184a3003600040088b17075a00f401080df05ce265201ec105075a004201bc42709460fbc21684c9081610241fd8037007a01d4043818f003600048f386990d922c5c58e862b075a194c06f82e705d609e48a989f8831f479c34386c9204a17c400080df126e20b42e3828f044e087a0c2c001159d021e26491e70d0e12ec0008c9129a224dc113828f01265a5c32c4075899200f48f3868700d201d4a6a832b00ca041c8f38687204a50bc0c2876127064f9c04387cc830b01943718fed031e4ad49aa80950a8a15540c2960e831f0d0c03286c91ffa32fc3fd819113b901d603a85f104320e842f8830d00ca041c81283430ff626bc0c987610eda063c8194193874a4e0c51b8929010f088449b828f0126087a03ac32b00ca0d0c3648ffd204a128c1d08c4117fe02541d28a390ff626c40c887991922119449b8113010e0a3c03a82b6832304c4186876d0eea01fa01ec003000200e409940378812064426480012912079400180390992132c25d8037007906462648001041a0abc91082af0be255020c7c3a70c02285a0c6cc49198e2fbc5c683a92e0106162bd81838332042a0c0c1cf0ac105f6247806082f30e8404a4177804e1b52006c52b001905d6296800c82e714bc0064171888200320b7c193001905ae228800c82c7112c0064143831e003209ac4e500190476273800c823314dc00641178a660032010c6a30041024e10a8255042d020e017813480db12941b2402f852600bc29d8057108258241cb849b030e228c6528093247900be01784b9022d00be041802f1042186c149802d26ea004c036411789ba00343de802f2876033a020c0410a9a4f8c2f78136821b015c8bd40ef821a03bc2e48182821b23647e240ef9e66172c7e140e180020342042cb9d27de2e4201ec39d0079015e5e182932b9a04f4310808507760384b738fbb060a228c13180570aba32942d1860f044a) (q (ReplayFast.packedGroup 6 0x86404381310119013e02a8f951f2e013c778803b022a1a1c06b80cf013e05ec0cb8f7900fa03941c98fe129161e3c79181b11f3101f68fe8103142e2cd4386854d0be2079c6244055822a1a1c342813d0d9e035c06780371f2205ec0cb8493015201541f586311ef21e440d1403b81ae013c03e86e9006e3e440cb80cf047202bc05d80d7009e05ec03e803b2d0243cc184407b826a161a03cc3a10f0900de04f8197019e01e401b8f9700f630bc2f88c3280f700040678725006f065c06b84a3006e01e403d804f02f651bca2a885f222e024c79185cb1f31024e1df8093280501ee06b80cf015200dc7bc4079806e04f43678197019e035c25180bf02f6026496e8079015201547be86471efd01e60cb817b01ae026410c8037027a1b3403d8f9900f20f84b80407b8c8e3e5a01bc0cf02f602b410d807b006e3e5203dc0cf015a086c06b84a3009e027c063807b02062cd42f8946e80f7055c1d381150d0e035c0bd819700f5031e0568157074e045434380d7019e05ec0cb80d100f70e4c7f0807b0852447c13e9351289501ee06b817b1fc204f436684a3013e065c00093b3086e01ec0ce87e905be02d4063884e81a3086c3ad81030a8e3e52056c157074e04543438685027a1b3c06b84a3017e033c0bd819701a210a40db8127001a39340dc817102de06741c9875b015a06320cecfe10c0e1fa20b8c3a7033a06a4303839282df04f436781150d0a003409384a301a201ec1d3868701ae013c04f946f094a19342f88951166a05c41c9816f11563b8a0dcc0d7022a0e9c343817b014a285a0dbc197019e05ec02a8f851f2e3e642e48647013106a61d3819d045e0e4c7f087e882af065c251813d0d9a05ec2178791022a1a0c03c860a80b7217c02d405580aa473a08fc70322ad013e0bd8197000204f408a80cf01ae1b3c342804f02ae047c4a08e312bb25594ab181a9036e038ca558ff500d202740d794c9273e0984212808a836f05ec067813d0d9e0454342811f2aca558c0d480d71c62065c4a081570d9a013c34195ff292a035c3c8842f01ce15e4133826b238106a6ab295d9024e00340e48877252657fa0aec167047248c46ff8126823f045408f8157819e035c09e86cd022a1a1c027815d02f60e541c981c91fc2055c9a8415d877e1c0c42f88b10b7e20ec388404f822a1a0c09e86cd01ae06a40ae870310be013a0aec15d022a1a1c06b809f02f6065c19a8393072a3f848f181c9036e09dca258310836f2f3c3a441a982ba0454341813d0d9a035c0bd819705b2103c82a415d819e55940bd95d901ae065c8038001022a1a1cb4080dd22ae3fd41ca89ea813f05ec0cb80d7027a045406786cd0d06505c99285b90fe605748ee83fd117e06a405f809f2aca252c2368168813f035c0cb817b019e04543419325027a1b342dc91dd035202fc46487f30b761b3c00081b70e06027caea41b7822a04f40ae86830d9a16e4a0b833a8363172c04341ad8b9200da0d4c167295e0f0a0aec1150d0605720d1ca171f323e142e48f9681cf0efc07340ef821a3c1456a40e783d2285c8fe80ef1e69006601380190ce503860738550817f038405f41a1893a01162a08425223e138427c4003808a000a0cec5a1000504fe09f8002832f4214001406580ca000a0cad6530005064e4218002832346d4001418fa946000a0c5d337000505ee806800282ef479c001416b8fe2000a0b2d5250005058ea18800282bf4f4c0014155905e000a08fc11f000505368878002829740940014149a21a000a0a2c6c3000504f68048002826f40c400141358dc6000a099c6c1000504ae3588002823b1abc001411b8dc2000a08ac6c7000503ee07d800282230e14001410f801252d207cc0010242000c3718f91070a0dec02680f9221e043c1d6809502623a9cadc8e310b09043e0018f91070a0dec5528fd301be3ce42e685cb1f7e3f54b55849f004a0f4c9cf95ff029239ac1398ea7054a3c6a086d5bd2651004e0a18012820304b41d68a9a81f3000c7c8837b0dc640c4343853d0b065bcc7d580f1877e217c2b440bf80064214001900d29c201f481a8683087257fc3c883db017e02ccb408309264a265c882929d0299038603e8c5c81af52240014057a4ba04640a180570de10346001900d0d8e10dc80482410d0a1e443678126819f1b2400140398006045c00384f907f6443c3d687910071032e8e98002817b000ca9280b309960c8a05cc2cf036902de1bd8002816315142a5802f823200ba02bc057043604640a183950d1a05ca055c197024101ae3a5806a814b050c1ca40a195f62b44593801b154d02660008598811b274c4f0854d043101d603a89cd13a901d62aa8074810f08645bb854d1711020e2a08a4f295a13ea03cc45f2d5501d62a589c680bf151c783400381c2000c0b2405b83b65ac202bc055166500e6003803880ab02ec82540418ec24e0a01fc8d5205100f626986a50dd9002e0058173023a00a201dc1d1039205ea01bc2190aaa2672017c1430019008e01180270b4a00ba016c02d0b0d00be0148299275a184424d8060805b0dfcb58402b89b60d3a00bc143000e20e42a0814300160c9490180d680274ed4006400b826a05ac0b94003805a061c0c58003002e004c30d94df211a00da001c00305260e4cb14868d0da9000e8c0802d063e) (ReplayFast.packedGroup 6 0x8c014406780820fec2058600809301041fd840b0152003406b808300d204d408d823902ce10b400e83c527363ec4300870c80831b3c28081230d9e13e427084e30052010421c802700ea146c367800109f201a403389ea80831b3c05484f909c2138c09a8029008201a406b811b0472059ca55849101820f1406d80190b35010609a86cf09f21a24034807302361b3421a842f018a01d40b385ed0592182a01ac1e70706466a015c1450a8254ea008c0350022035c31580790002035c0088629005500d6008862b0c52035c0008b4d0057064c96d4011800200d4008862b0c522b4408d861502be146404a86610242128c2a683430152064c026802b2532107c26980ef002e04b201ac3a3006900e61a1804d0142048409a8afb02620eb426995150a7a15142aa87e3005e0efc74e40358c5218ac0088001075a0d0c01a81930c361e5cb048293230605a434587390cea0b5c3324035a9a2046c001861502c608748a793d927ca04844f8803513e500461d080110ba6172c1d280a70b220c341a1862b0d4618a402086d9068e012401c88010f6a144404a4041874200442e580a700821dbc41086a3061a1644042812d012a164418686a309a600f41974085a0820d3404a85030aaa41a4003811707de13e2020c3a10022172c1d280a70b220c3419583430c561a8c31487d51002477c11080410073046c01c4041947202ac648401187420e940538591061a0d0c31586a30c52004402083a7075e012408d815f00724f7c3e98085025a051434280b0810b170c9f780852c1228aa058c54109f20fbc8344039812a136c269812d004200e40468fc30a0a3aaa020c3430d460d2c3b7877310021f942ec80950a0a136c269812d1d5602340104011874a029c2c8830d0d4618a4058834b0ede1be4400882909a2004409684d30129004619583430b861504020809509f208848508011001e062c40680ab146502c605383a50b220c3431586a30c52012408d80b11f0204b2058c09509a620043b7807f032602a44b44049874e28e4b0480ec808316442a08095009216cc1f784f90a02134408393df008101263e987dd1c661dac0248020814f0e9405340aba5a258248c1829329be1a2cb4b40a78c5618a41d080a71876064c51a40a78006556451c406b9e5a3eac7d88f151ec63e842e6965b0c9a01aa045c0050b820b7c4a085bd059204d4a03400f815200362a0800d09f61a140a2840b07f60014007805b12820084ab280690a8213ec34281452956029c0e681cb0c02060400280d72bfe01d404540a78a8213ec342814500d252ac949843680b70034032400f87f6001421280652ac900361fd8005001e0034212842722860654ab2400d87f6058400784f70a82102c002800d085a009c03a80dd01ae00040cc80a70226016c0ca802922ae006404580cb1281016e10d805b02aa240430d89ea814f150408581730932558c599814b02ee23743438294806f0ca401b409f81be00da046cffd006d01d6136803680e704cc01b406184ea00da028c269006d013e1378036804f09cc01b402584ca00da007c16d006d003601b816d001a10dc89f8182801b0fec034800d02fa10da006c03700d20fec028816d086e007489f800d033204ac09980010a8203dc49b8325077e003c07783a5142900360a28177295500260e683c4800b00dc088811d026e027c3678005001213ec09f809d00cd0026002811d026e027c36681a50246044c00480291f9a4b82004c005024601ca002c001016e001408e859d014e49c2002c11d026e027c09a80b7000a5594aec86cf017612140ff8ff5039e06bc04b8025004e0184004800d00521a3438a4027823a04dc09a95d92aca027c06b811f016e001405d84851fea1b3c0ff81cf02ea06bc04b80250c0200040a48027009e02c2013ce6b1fa201d404680aa804b047404f800101ae009c01280bf1bfa02d406640bf816e108421740bb806e1cdc13982331f9d001609a86cf023a027486e89970176247c0d795190392050496c859d000902ee0008051015902de01b811d026e04d4ab295d9013e1b3c36681492956038c034809d1fea06bc000939f016e0afc4228269015a101cb57955e815b04740568128816f04747e680ad8b3a029a04fc037016e02b404f81250175027e08e8137015a1b3c034809e8177052405680a9023a04dc09a811f0d9e01a4a55920b0f1600644f540b1826a2032056c001281e035c00080ad03be02c49f992db01670ef497440b1823a04dc09a80a901ae000405692a925b6047cab293f313d600dc0ef80af072a1a3407e80b12ac63f2404a40af82fe21740a140ad823a04dc09a85a88153044401b409fa8b213eca47819b027d024e0498ac28133217c1e283c705ca47bc030861281271294568408d8a9647a2043c6a509a61534947407da8c204640c840558b22046c04a89ab025a134c928880107e64f3c30f89a2809f013c25287f5094a015403e83a1180501f619983a1012a51ac096405595ae2b8454c801b1585013e02780a10099013e540804f169a2dac1ae81f116c1013e1d08095025a51ac4d8403ba34231ba01bc19702f600dc7c880cf027a045436786851f2e01547ca803b016612d424a849102ba3e640d68f84807701547ca8f970076035c067817b032e013c88b8a4b01263e6474b8f230b96)))) (q (q (ReplayFast.packedGroup 6 0x2840108fb1001a3eca011c01d0016008c09081070042079c0128aff0d4e45dc2a580ff144500960f3801b0736035407f8ac08043001c0968ad500420252011c01d0686002c083814f026a14f401187e31bc5008e00e834300ee01d401381770d061a1c05e81350016041c29e85870b1a06ac1bf94c1211607540c4842b2d62179407881470052087c14482df020a008a00ec01701ae0072010ce6d02a2472a00ec12115562a5c0f391cb1539005e0c78016802704640094015800e0404578400d8c92191c01a400b801a000406b801d077e03bc7308007002a55640068001004a035c00e83bf01de00ac09080210c36053ca64939f253a00bc01b802700ea4b7c02196b3057203cc07a81a7011e01cc05680e90c7a18240058039007a04b456a8093125d00f60f38ef7192100e621582392b86039a01bc007029e003400a801d004200ac00080d7077e03bc012802f2ab24e7c94e8f83087208e4888402f800e5564000939f253a0694a5596b3004e10e2012c007001a000406b801d077e03bc0158021002a186c0a79519013a150c012901f000a559401b8941020a4b54212402b831e0052010c015031e001c00a804f00a2018406b8001001a007407783bf053a053c090802b056200bc01c81e7025a008456a40399db637cc70f8ed50062030c915873f0e160222017c007024203bc1df800528e6158cab28941036600bc9cf8037084a041201bc00520cd00be7288de11cca394c48f8e171cc6399c1018119018615242e580b8805700340008121009e005417d861b029e0af404b802b000a49a40cd81a502a6439a015c007002a186c02782bd012e014403080d70002003400e80ef077e053c015812901e63e0a015c0d70002003400e80ef077e0054aac829d1cca392c7298e5703ce0d543a1401d800e005430d800101ae053c149801d05f60144027867501363eec05582350d160c9cb76957521ce52cc39d80050afa03fa00ec015031e005496880272dce012c14981691f9a04ec1ee83e3283100564268001000e00549ec940f01ae003400e85f100464fcc09084af012a4b6c0f380b2804705942e3401d801a00740bb812b1cde0234755946102624b6a00ec015001a053c09093f300461f2c410801d074617544f940238f56476ca30401d8fee001c4f689eb1cde53249cf80371e3e0a9c15686551ede035c7208093284e537c72240198002035c54b813101290056000800727e6053c06b800d29ae00540968a9713da0254269803f0262476cad387a90f62050c08c87b30e56142c0ac854503be043a00ac0d725b60034a3093f3001a006c090861702d5003e01c8ad0801b035c007800d0656063c96d400f8742003c00680150032035c5a6800701ae0cac0a7839d1656007401183a7014a1a3402b802e8047001c09680219d82025200ec007025a020449784a5167d0066006832b002f035c96d40158742003406b8b46801f0e8400680d716a10036003830d074204b400688e9012a04c435684d3148e1c9c3b787b502b2056c819807f0a1614340dd80c9059a12240eb87791245003600383a1025a00343d491db0129003600386a7074204b4186876d0f66025401e8131206601fc2698a470a160ecc1d882090a1a1c9c2ab85d102b2056c06481b4800f00340a6801502ee04ac29c800f17922204038807b000e0fec00c80172246180200cc00f11020fec0348539179201940388023000e067c11e9192802f00540a58007230605dc007888107f601a409585391792052c0388007001a453c91f8601071a026400b4015802a001c00c80470f16009c03a851a8033003c8d74015801e001c0068541026e13e45e4812b07f6005400c95fe802b003c2a084f907f6003409b812b1792001c00a801990be180200ac541001a0054069800d026e1a1c0958069000e08e48eb4015801e150427c83fb001a04dc09584fb179201a400380f5005200540068f80802b133c3818018801f0034024400781ae00742b5800701525594034800f000a00ac022938f085d001e0348015001a00742a080410a8a15ac10d800709f20fbc01088c9166a053450b91e90e62023c00089eb0c423242010c01d0ad6010410d8021011a0efc02d80a90d3a1504003806b09f1010600e83bf00ce0104034801d23fa153400a91e8808300741df806700f20efc00e804100420234033806923fa02147834041803a0efc036814f0106017ca2a80411f05017e036814f0106007403491fd00be021675481e702622cac5a88015073a0432036c01d077e01e4033c05b28a901062a0800d085a019a00ec041020601b4011800d026e0194342808d11020074216939b00f101b602081030a7201b203cc0a90e1901c62a0806d801a003c033c04909f1016e2a0800d026e1a1403384f88083010403883bf00b6019e00e8fb080b7003444080498d0a04da020c04100e2001429c800d0b06068402d842e8083008c28b939900472424006c1350002008c40680d700460efc02480a90082003404180670d3a01ae7c1802700c201d4214806a80cf046c06b80690082008c1fd840b000247f407080ef074a285449b96eb0c5247a40368c908047008c03a80270082102c28d878a8047012402083fb0816035c3678073086e019c42f8045004613ec48281130145008e02083fb081601a436684e3000e) (ReplayFast.packedGroup 4 0x140af862915aa254c04a40098152013456a8007025a025400c80868007000c002c0a900125564002800112c10026002800112c2001434e80590002001402680090742001c09689b5135a268c1f9800b1356129401d80948017001c096809526d605944d74009812200160008007000a04e40054005800a002c00480d702420e9c08380ef002a00340078aff075a0252007c12109a6003c56a854d2532128c0298092801f04840a781e7004a0354ab29563002500365558a9703ce02bc1cb829328c5002600b8005074e002c083814f068603bc29e92dd00122bfc09881651646003c00680fe801f053c0bb86871d560e4c04f808b1d0a172c756400d8a7a04d40d5818700590026002834301de0e9c1d6809502ee04743438185072a0294008817f23f500160a7801d001a05dc342800f0d0e0d0c05e8023000a008442f85bf00120734458911705c203c400f89ba801f001c593800f15d9007e0a783431c62007c7eb8eab1fb23dbc7aa8f3d091a006409782ef05d6017200fc14f068638c40138131003d009e74786491d59007e07d85f115ee007ca304021800e00342b5814f004600741a18e310016041c4e78fb11d3a018409880191ec62bfc57d80fb0c9a0bac2f880f913e6007c57b400d829e008c00e8343000a002c090811f1282)) (q (ReplayFast.packedGroup 3 0x49040bc824f001f0424355830d09a604c452387270ede1ed40ad8159206601fc285850d0192105c11f870100de00c401980eb2705003606b80030ece001c004824f000a046c06b800d2cba4b6a006c009074a0024006801107e6003a008c0d707422d42007c005001200441d080d7140a02545e18783168d003606b833280170e84004c0090152035c0268005001604840f3800d15562bfc06a81190195003600480a9009a04840f380d729ae003436283ad22ee152c03e400d800e0024054804d0242035c00d8a9b12a60e8c314819313d100260048121001725b40024009800e000c56680a9009a04b400483f31586) (q (ReplayFast.packedGroup 2 0x2540078011025a002c0098621002a2ff4618806318890056006814c8027052400585c68023002c0b28c411786171a007c0050016052461c400d82360012005c011001a00240058007000a1aac18680a9074226d402a8bc323e5002e00680090016003c0bc400b800e002c0964011800e003400180a90012) (ReplayFast.packedGroup 0 0x2000c00483a1001a036400386450009001e0028007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32324 : (runProg 6 (evenMask 217) (s32324,get4 s32324 0) p32324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h84 h96 h100 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s32324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5207 u127 127),Z811,Z811⟩,⟨Z1746,(R Z5606 u96 96),Z1746,Z1746⟩,⟨(R u117 Z2755 117),Z6830,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4295,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5754 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z7213 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4570,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5390,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2188 u108 108),(R Z5872 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,(R (R Z7475 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z620 u14 14),Z4794,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1435 84),Z5496,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2500,(R (R Z6386 u44 44) u108 108),Z2500,Z2500⟩,⟨Z3616,(R Z7742 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5229,Z864,Z864⟩,⟨(R u100 Z1794 100),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2813 126),(R (R Z6942 u44 44) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4347,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 Z1078 30),Z5320,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2023 71),Z5786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7263 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4619 u107 107) u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1276 121),Z5410,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R (R Z6014 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z685 78),(R Z4825 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5519 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2548 121),Z6522,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R (R Z7778 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4018,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,(R Z5259 u107 107),Z910,Z910⟩,⟨Z1899,(R Z5644 u96 96),Z1899,Z1899⟩,⟨(R u117 Z2864 117),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4419 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1132 7),(R Z5339 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2068 100),(R Z5808 u107 107),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3104,Z7367,Z3104,Z3104⟩⟩,⟨⟨Z525,(R Z4670 u127 127),Z525,Z525⟩,⟨(R Z1340 u94 94),(R Z5433 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6130 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3498,(R Z7630 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),Z4866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5550 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2612 u116 116),(R (R Z6614 u44 44) u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3738,(R (R Z7827 u44 44) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4254,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5278 u107 107),Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),Z5727,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2925 u116 116),(R (R Z7141 u44 44) u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4458 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5372 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z5831 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3301 126),(R (R Z7430 u44 44) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z573,(R Z4726 u127 127),Z573,Z573⟩,⟨Z1377,Z5470,Z1377,Z1377⟩,⟨(R Z2449 u107 107),Z6298,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3563,(R Z7696 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z764,(R Z4897 u127 127),Z764,Z764⟩,⟨(R u65 Z1695 65),Z5574,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6739,Z2657,Z2657⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z5212,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1752 100),(R Z5610 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u117 Z2764 117),(R Z6845 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4310 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1050,Z5304,Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R Z5759 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7228 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,Z4582,Z456,Z456⟩,⟨(R Z1232 u96 96),Z5395,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2210 u44 44),Z5966,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z629 78),Z4799,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1447,(R Z5502 u127 127),Z1447,Z1447⟩,⟨Z2504,Z6430,Z2504,Z2504⟩,⟨Z3633,(R (R Z7752 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z892 84),(R Z5234 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1848 100),(R Z5629 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2825,(R Z6982 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R Z4366 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z5325,Z1088,Z1088⟩,⟨Z2046,(R Z5791 u107 107),Z2046,Z2046⟩,⟨(R u57 Z3032 57),(R (R Z7287 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z490,Z4631,Z490,Z490⟩,⟨Z1282,(R Z5417 u127 127),Z1282,Z1282⟩,⟨(R Z2342 u125 125),Z6046,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3437,(R Z7596 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4830 u96 96),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1554,Z5534,Z1554,Z1554⟩,⟨Z2563,(R Z6538 u28 28),Z2563,Z2563⟩,⟨Z3707,(R Z7785 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z5263,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1905 117),(R (R Z5651 u96 96) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2885,(R Z7072 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R Z4430 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5344 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2073 100),(R (R Z5816 u107 107) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7384 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z543 u107 107),Z4682,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1362 u28 28),(R Z5437 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2403,(R (R Z6154 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3505,(R (R Z7656 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R Z4870 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u30 Z1608 30),(R Z5556 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2619,(R (R Z6658 u44 44) u108 108),Z2619,Z2619⟩,⟨Z3758,Z7831,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R Z4261 u96 96),Z141,Z141⟩,⟨(R u84 Z1001 84),(R Z5283 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨(R Z2929 u116 116),(R (R Z7159 u44 44) u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4465 u96 96) u127 127),Z387,Z387⟩,⟨Z1191,Z5376,Z1191,Z1191⟩,⟨(R Z2131 u107 107),Z5840,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,(R (R Z7440 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z578,(R Z4771 u96 96),Z578,Z578⟩,⟨Z1389,(R Z5475 u107 107),Z1389,Z1389⟩,⟨(R (R Z2453 u107 107) u127 127),Z6318,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3569,(R (R Z7719 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z778,Z5193,Z778,Z778⟩,⟨(R u65 Z1703 65),Z5579,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6757,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z5615 u96 96),Z1756,Z1756⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6878 u44 44) u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z286,(R Z4318 u96 96),Z286,Z286⟩,⟨(R u117 Z1056 117),(R Z5311 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2010 71),Z5771,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7246 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4594 u107 107),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1248 57),Z5400,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z5982,Z2215,Z2215⟩,⟨Z3384,(R (R Z7518 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z637,Z4810,Z637,Z637⟩,⟨Z1487,(R Z5510 u96 96),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z6450,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R Z5239 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5633 u96 96),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2842,(R Z6995 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4386 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,Z5330,Z1105,Z1105⟩,⟨(R Z2055 u36 36),(R Z5797 u107 107),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3048 121),(R (R Z7303 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,(R Z4647 u127 127),Z503,Z503⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5422 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2377 126),Z6082,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z7604,Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4835 u96 96),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1571,Z5540,Z1571,Z1571⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3715,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4191,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z5268 u107 107),Z943,Z943⟩,⟨(R u117 Z1914 117),Z5715,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7086,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4438 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5349 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R (R Z7392 u44 44) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z547,Z4698,Z547,Z547⟩,⟨(R Z1366 u28 28),(R (R Z5442 u96 96) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2409,Z6214,Z2409,Z2409⟩,⟨Z3521,(R (R Z7678 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4882 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5560,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2629,Z6686,Z2629,Z2629⟩,⟨Z3763,(R (R Z7843 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4274,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z5289,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1971,Z5741,Z1971,Z1971⟩,⟨(R u57 Z2941 57),(R (R Z7169 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4527,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R Z5381 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5852 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3326,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z589,Z4785,Z589,Z589⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6342 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3575,(R (R Z7729 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z785 78),Z5198,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1720,(R Z5586 u127 127),Z1720,Z1720⟩,⟨Z2667,(R Z6783 u28 28),Z2667,Z2667⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5224,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),(R (R Z5619 u96 96) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6913 u44 44) u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4331,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u117 Z1067 117),Z5316,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z7254 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z478 78),(R Z4603 u107 107),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),Z5405,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5998,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R (R Z7553 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z679 78),(R Z4817 u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5514 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6506,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R Z5244 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5638 u96 96),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u117 Z2852 117),(R (R Z7012 u44 44) u108 108),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4403,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),Z5334,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2059,(R Z5802 u107 107),Z2059,Z2059⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7348,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z515,Z4655,Z515,Z515⟩,⟨Z1328,Z5428,Z1328,Z1328⟩,⟨(R u126 Z2386 126),Z6114,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R (R Z7623 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4858 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,Z5545,Z1590,Z1590⟩,⟨(R Z2607 u116 116),Z6582,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3722,(R (R Z7812 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5274,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,(R Z5722 u107 107),Z1928,Z1928⟩,⟨Z2908,(R (R Z7114 u44 44) u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z363 71),(R Z4446 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5365,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),Z5826,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3231,(R Z7413 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4706 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨Z2425,(R Z6254 u28 28),Z2425,Z2425⟩,⟨Z3547,(R Z7688 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z749 71),Z4891,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5569,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,(R Z6702 u116 116),Z2637,Z2637⟩,⟨Z3780,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4283,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5293,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1976,(R Z5746 u127 127),Z1976,Z1976⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7192 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4559,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),(R Z5385 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2183 u108 108),(R Z5861 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3339,(R (R Z7457 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z596 u108 108),(R Z4790 u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),Z5491,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2488,Z6370,Z2488,Z2488⟩,⟨Z3609,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u78 Z797 78),Z5202,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1739 100),(R Z5601 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6798,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5208,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),(R (R Z5607 u96 96) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u117 Z2757 117),(R Z6837 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4302,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5300,Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5755 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4571,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5391,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2202,Z5954,Z2202,Z2202⟩,⟨Z3355,(R (R Z7479 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z621 u14 14),Z4796,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1436,Z5497,Z1436,Z1436⟩,⟨(R Z2501 u108 108),Z6390,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3618,(R Z7743 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5230,Z882,Z882⟩,⟨(R u100 Z1797 100),(R Z5625 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2815 126),Z6951,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4350,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5321,Z1079,Z1079⟩,⟨Z2030,(R Z5788 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R (R Z7274 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4622,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1277 121),(R Z5411 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z6018,Z2323,Z2323⟩,⟨Z3428,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z687 78),(R Z4827 u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5520 u96 96) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6526 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3691,(R Z7780 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,Z5260,Z915,Z915⟩,⟨(R u117 Z1900 117),(R Z5645 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2876 u127 127),(R Z7043 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4426 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5341 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2069 100),(R (R Z5810 u107 107) u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7368 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z531,(R Z4671 u127 127),Z531,Z531⟩,⟨Z1341,(R (R Z5434 u96 96) u107 107),Z1341,Z1341⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6138,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3500,Z7631,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4867 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5552 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2613,Z6618,Z2613,Z2613⟩,⟨Z3739,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4255,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R Z5279 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5729,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2926 u116 116),Z7142,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4459 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5373 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z5836 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),(R Z7434 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z574,(R Z4727 u127 127),Z574,Z574⟩,⟨Z1379,Z5471,Z1379,Z1379⟩,⟨(R (R Z2450 u107 107) u127 127),Z6306,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3564,(R (R Z7701 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z768,Z4901,Z768,Z768⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R (R Z6744 u44 44) u108 108),Z2658,Z2658⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z5213 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1753 100),(R Z5611 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6846 u28 28) u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4311 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1051,Z5305,Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z5761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R (R Z7234 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4586 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,(R Z5396 u127 127),Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z5970,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,(R (R Z7485 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z631 78),(R Z4800 u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1461,Z5506,Z1461,Z1461⟩,⟨(R Z2505 u108 108),(R (R Z6434 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3635,(R Z7753 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3895,Z35,Z35⟩,⟨(R u84 Z894 84),(R Z5236 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1851 100),(R Z5630 u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2830,(R (R Z6988 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),(R Z4370 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1090 30),(R Z5326 u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2050,(R Z5793 u107 107),Z2050,Z2050⟩,⟨(R u57 Z3033 57),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4639,Z493,Z493⟩,⟨Z1288,(R Z5418 u96 96),Z1288,Z1288⟩,⟨(R Z2344 u125 125),Z6054,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3439,Z7598,Z3439,Z3439⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4831 u96 96),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1557,Z5535,Z1557,Z1557⟩,⟨Z2570,(R Z6542 u28 28),Z2570,Z2570⟩,⟨Z3708,(R (R Z7787 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z5265,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,(R (R Z5652 u96 96) u127 127),Z1908,Z1908⟩,⟨Z2888,Z7073,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R Z4431 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5345 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),Z5817,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3200 126),(R (R Z7388 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z544 u107 107),Z4686,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1363 u28 28),(R Z5438 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R Z6162 u116 116),Z2404,Z2404⟩,⟨Z3506,(R (R Z7663 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),(R Z4873 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1609 30),(R Z5557 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2620,(R Z6666 u116 116),Z2620,Z2620⟩,⟨Z3759,(R (R Z7833 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4262 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5284 u107 107) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1955,(R Z5737 u127 127),Z1955,Z1955⟩,⟨(R Z2930 u116 116),(R (R Z7163 u44 44) u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4466 u96 96) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z5377,Z1197,Z1197⟩,⟨Z2145,(R Z5842 u127 127),Z2145,Z2145⟩,⟨Z3321,Z7443,Z3321,Z3321⟩⟩,⟨⟨Z580,Z4774,Z580,Z580⟩,⟨Z1390,(R Z5478 u107 107),Z1390,Z1390⟩,⟨Z2454,Z6330,Z2454,Z2454⟩,⟨Z3570,(R (R Z7723 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z779 u14 14),Z5194,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5580 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),(R (R Z6760 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z5220,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R (R Z5616 u96 96) u127 127),Z1763,Z1763⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R (R Z6879 u44 44) u108 108) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4319 u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u117 Z1058 117),(R Z5312 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2012 71),(R Z5773 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4595 u107 107),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1250 57),Z5401,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,Z5986,Z2295,Z2295⟩,⟨Z3385,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z641,Z4811,Z641,Z641⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5511 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2516 57),(R (R Z6478 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,(R Z7762 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5240 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5635 u96 96),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2843,(R Z6996 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z4387 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5331 u107 107),Z1108,Z1108⟩,⟨(R Z2056 u36 36),(R Z5799 u107 107),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z3059 121),Z7338,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z509,Z4650,Z509,Z509⟩,⟨Z1316,Z5424,Z1316,Z1316⟩,⟨(R u126 Z2380 126),(R (R Z6086 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R (R Z7614 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z705,(R Z4836 u96 96),Z705,Z705⟩,⟨Z1572,(R Z5541 u127 127),Z1572,Z1572⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6558 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,(R (R Z7793 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4203 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),Z5270,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1919 u69 69),(R Z5716 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7098,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4439 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5350 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5822 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),(R (R Z7394 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z548,Z4699,Z548,Z548⟩,⟨Z1368,Z5454,Z1368,Z1368⟩,⟨Z2411,(R (R Z6218 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3522,(R Z7680 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),Z4884,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5561,Z1659,Z1659⟩,⟨Z2632,(R (R Z6690 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3775,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4278 u107 107),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z5290,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1972,(R Z5742 u127 127),Z1972,Z1972⟩,⟨(R u57 Z2945 57),Z7179,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4535,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1204 u20 20),(R Z5382 u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5854,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,(R Z7450 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z593,(R Z4786 u96 96),Z593,Z593⟩,⟨(R u84 Z1422 84),Z5486,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6354,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3577,(R Z7734 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z788 78),(R Z5199 u107 107),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1729,(R Z5598 u96 96),Z1729,Z1729⟩,⟨Z2668,Z6784,Z2668,Z2668⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5225,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),(R (R Z5620 u96 96) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6920,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z292,(R Z4334 u107 107),Z292,Z292⟩,⟨(R Z1070 u69 69),Z5317,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2019 71),(R Z5778 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4610 u107 107),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6002,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,(R (R Z7557 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z680 78),Z4819,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5515 u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2542 121),Z6510,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R (R Z7766 u28 28) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3994,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R Z5245 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R Z5640 u96 96),Z1871,Z1871⟩,⟨(R u117 Z2854 117),(R (R Z7018 u44 44) u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4411,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),Z5335,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2061 100),(R Z5804 u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7353 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z518,Z4662,Z518,Z518⟩,⟨(R Z1336 u94 94),Z5429,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2388 126),Z6118,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R (R Z7627 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z4861,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z5546,Z1591,Z1591⟩,⟨(R Z2608 u116 116),(R (R Z6586 u44 44) u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3733,(R (R Z7814 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4226,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5275,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R Z5723 u107 107),Z1931,Z1931⟩,⟨Z2912,(R (R Z7124 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z364 71),(R Z4447 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5366,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5827 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7414,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4707 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1373,(R Z5463 u127 127),Z1373,Z1373⟩,⟨Z2429,(R (R Z6278 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3548,(R Z7692 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z751 71),Z4892,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z6710 u116 116),Z2651,Z2651⟩,⟨Z3782,(R Z7852 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4286,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5295,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R (R Z7198 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z5387 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2185 u108 108),(R Z5862 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3341,Z7460,Z3341,Z3341⟩⟩,⟨⟨(R Z597 u108 108),Z4791,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1429 84),Z5492,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2489,Z6374,Z2489,Z2489⟩,⟨Z3610,(R Z7738 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z799 78),Z5203,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1740 100),(R Z5602 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6804 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5209 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),(R (R Z5608 u96 96) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u117 Z2758 117),(R Z6839 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4306,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),Z5301,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),(R Z5756 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R (R Z7223 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,Z4578,Z436,Z436⟩,⟨Z1224,Z5392,Z1224,Z1224⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨Z3357,Z7482,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z626 78),Z4797,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1440 84),(R Z5498 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2502 u108 108),(R Z6394 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3619,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z5232,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1817 u107 107),(R Z5626 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2816 126),(R (R Z6955 u44 44) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4359,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z5322,Z1082,Z1082⟩,⟨Z2044,(R Z5789 u107 107),Z2044,Z2044⟩,⟨(R u57 Z3030 57),(R (R Z7279 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4623,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1279 121),Z5415,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z6022 u116 116),Z2336,Z2336⟩,⟨Z3430,(R Z7594 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z689 78),(R Z4828 u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5532,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6530,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3694,Z7781,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z5261,Z917,Z917⟩,⟨Z1902,(R (R Z5646 u96 96) u127 127),Z1902,Z1902⟩,⟨Z2878,(R (R Z7049 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R Z4427 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5342 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R Z5814 u107 107),Z2071,Z2071⟩,⟨(R Z3120 u108 108),(R (R Z7379 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z540,Z4674,Z540,Z540⟩,⟨Z1352,(R Z5435 u96 96),Z1352,Z1352⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨Z3501,(R (R Z7639 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4868 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5553 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2614,(R (R Z6638 u44 44) u108 108),Z2614,Z2614⟩,⟨Z3750,(R (R Z7829 u44 44) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4258,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R Z5280 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5730,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2927 u116 116),(R Z7143 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4462 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5374,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z5837 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3304 126),Z7435,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z575,(R Z4730 u127 127),Z575,Z575⟩,⟨Z1385,(R Z5472 u127 127),Z1385,Z1385⟩,⟨(R Z2451 u127 127),(R Z6310 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3566,(R Z7703 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z776,(R Z4902 u127 127),Z776,Z776⟩,⟨(R u65 Z1700 65),(R Z5576 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6746 u116 116),Z2659,Z2659⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z5214,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1754 100),(R Z5612 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6852 u44 44) u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z270,Z4314,Z270,Z270⟩,⟨(R u117 Z1053 117),(R Z5306 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),Z5762,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7239,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4587 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1239 57),Z5397,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2213 u44 44),Z5974,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,(R Z7488 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z632 78),Z4802,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1473 u61 61),(R Z5507 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2506 u108 108),Z6438,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3923 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R Z5237 u96 96),Z895,Z895⟩,⟨(R u100 Z1857 100),(R (R Z5631 u96 96) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2833,(R Z6992 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),(R Z4371 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1093 30),(R Z5327 u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2052 u36 36),(R Z5794 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3034 57),(R (R Z7289 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z496,Z4642,Z496,Z496⟩,⟨Z1296,Z5420,Z1296,Z1296⟩,⟨(R Z2345 u125 125),Z6058,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3441,(R (R Z7601 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4832 u96 96),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1560,Z5537,Z1560,Z1560⟩,⟨Z2576,(R Z6546 u28 28),Z2576,Z2576⟩,⟨Z3710,(R Z7789 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z5266,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1909 117),Z5712,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2897,(R (R Z7078 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4434 u96 96) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5346 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2075 100),Z5818,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3201 126),(R Z7390 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4690 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5440 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,Z6190,Z2407,Z2407⟩,⟨Z3517,(R (R Z7669 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4875 u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R (R Z5558 u107 107) u127 127),Z1614,Z1614⟩,⟨Z2623,(R (R Z6674 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3760,(R (R Z7837 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4263 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1004 84),Z5285,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R (R Z7167 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4467 u96 96) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,Z5379,Z1198,Z1198⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5846 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3323,(R Z7444 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z584,Z4779,Z584,Z584⟩,⟨Z1391,(R Z5479 u107 107),Z1391,Z1391⟩,⟨Z2463,(R (R Z6334 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3572,(R (R Z7727 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z780 u14 14),(R Z5195 u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,Z5584,Z1706,Z1706⟩,⟨(R Z2663 u116 116),(R Z6762 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5221 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5617 u96 96) u107 107),Z1765,Z1765⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z6880 u44 44) u108 108),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4327,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u117 Z1062 117),Z5313,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2013 71),Z5774,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,(R Z4599 u107 107),Z476,Z476⟩,⟨(R u57 Z1251 57),(R Z5402 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,(R Z5990 u28 28),Z2310,Z2310⟩,⟨Z3386,(R (R Z7535 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z644,(R Z4812 u127 127),Z644,Z644⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5512 u96 96) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z6486 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3986,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z5241 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5636 u96 96),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2848 u53 53),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z327 71),Z4391,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5332,Z1114,Z1114⟩,⟨(R u100 Z2057 100),(R Z5800 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7339 u44 44) u108 108),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z512,Z4651,Z512,Z512⟩,⟨Z1317,Z5425,Z1317,Z1317⟩,⟨(R u126 Z2382 126),(R Z6094 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,Z7615,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4837 u96 96) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,Z5543,Z1574,Z1574⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6562 u28 28) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3718,(R Z7794 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,Z4210,Z87,Z87⟩,⟨(R u84 Z945 84),Z5271,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,(R Z5719 u107 107),Z1924,Z1924⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7103 u44 44) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4442 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R (R Z5351 u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7402,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z551,Z4702,Z551,Z551⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2413,Z6222,Z2413,Z2413⟩,⟨Z3545,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),(R Z4888 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5566,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R (R Z6694 u44 44) u108 108) u116 116),Z2634,Z2634⟩,⟨Z3776,(R (R Z7845 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4279 u107 107),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1013 84),(R Z5291 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1974,Z5744,Z1974,Z1974⟩,⟨(R u57 Z2946 57),(R (R Z7184 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4551 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z5383 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5856 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3335,(R (R Z7451 u28 28) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z594 u108 108),Z4788,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1423,Z5488,Z1423,Z1423⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6358,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3579,(R Z7735 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z791,Z5200,Z791,Z791⟩,⟨Z1732,(R (R Z5599 u96 96) u107 107),Z1732,Z1732⟩,⟨Z2671,(R (R Z6789 u44 44) u108 108),Z2671,Z2671⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5226 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R (R Z5622 u96 96) u107 107),Z1791,Z1791⟩,⟨(R u126 Z2809 126),(R (R Z6928 u44 44) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z293 78),Z4338,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1076,(R Z5318 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z5780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R (R Z7261 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z480,(R Z4614 u107 107),Z480,Z480⟩,⟨(R u121 Z1271 121),(R Z5407 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6006,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,(R (R Z7561 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z682 78),Z4820,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5516 u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6514,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3675,(R (R Z7768 u28 28) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R (R Z5246 u96 96) u127 127),Z907,Z907⟩,⟨Z1893,(R Z5641 u96 96),Z1893,Z1893⟩,⟨(R u117 Z2855 117),(R (R Z7023 u44 44) u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4414,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),Z5337,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2062 100),(R Z5805 u107 107),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4663,Z519,Z519⟩,⟨(R Z1337 u94 94),(R Z5430 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6122,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3489,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z4862,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u96 96),Z5548,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2610 u116 116),Z6590,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3735,(R (R Z7819 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4235,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5276 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R (R Z5724 u107 107) u127 127),Z1937,Z1937⟩,⟨Z2913,(R Z7128 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z365 71),(R Z4450 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5370,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z5829,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7419 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4721,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1374,Z5466,Z1374,Z1374⟩,⟨Z2431,Z6282,Z2431,Z2431⟩,⟨Z3550,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z754,(R Z4893 u127 127),Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z5571 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6723,Z2652,Z2652⟩,Z3783⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4290,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5296,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z5752 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7200 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4566,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R Z5388 u107 107),Z1212,Z1212⟩,⟨(R Z2186 u108 108),(R Z5867 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,(R (R Z7470 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z598 u108 108),Z4792,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1430,(R Z5493 u127 127),Z1430,Z1430⟩,⟨Z2490,Z6378,Z2490,Z2490⟩,⟨Z3611,(R (R Z7739 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z802,Z5205,Z802,Z802⟩,⟨(R u100 Z1741 100),(R Z5603 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6808 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5211,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),(R Z5609 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u117 Z2761 117),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z247,Z4307,Z247,Z247⟩,⟨(R Z1049 u53 53),(R Z5302 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),(R Z5758 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7225 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4579,Z440,Z440⟩,⟨(R u84 Z1227 84),Z5394,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨Z3359,(R (R Z7483 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z628 78),(R Z4798 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1443 u96 96),Z5500,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2503 u108 108),Z6398,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3620,(R Z7751 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5233,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1845 100),(R Z5627 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2818 126),(R (R Z6978 u44 44) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4362,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1087 30),Z5324,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2045,(R Z5790 u107 107),Z2045,Z2045⟩,⟨(R u57 Z3031 57),(R (R Z7283 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z486,Z4627,Z486,Z486⟩,⟨(R u121 Z1280 121),(R Z5416 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6026,Z2339,Z2339⟩,⟨Z3433,(R (R Z7595 u28 28) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4829 u96 96) u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,(R Z5533 u107 107),Z1553,Z1553⟩,⟨Z2560,(R Z6534 u28 28),Z2560,Z2560⟩,⟨Z3696,(R (R Z7783 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,Z5262,Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z5650 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2884,(R Z7051 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R Z4429 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R Z5343 u96 96) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R (R Z5815 u107 107) u127 127),Z2072,Z2072⟩,⟨(R (R Z3121 u108 108) u116 116),Z7383,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z541 u107 107),Z4675,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1358,(R Z5436 u96 96),Z1358,Z1358⟩,⟨Z2402,Z6150,Z2402,Z2402⟩,⟨Z3503,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4869 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),(R Z5554 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2616,(R Z6646 u116 116),Z2616,Z2616⟩,⟨Z3756,(R Z7830 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4259,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z5282 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R Z5731 u127 127),Z1951,Z1951⟩,⟨Z2928,Z7144,Z2928,Z2928⟩⟩,⟨⟨Z386,(R Z4463 u96 96),Z386,Z386⟩,⟨Z1182,Z5375,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7439,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z577,Z4768,Z577,Z577⟩,⟨Z1388,(R Z5474 u107 107),Z1388,Z1388⟩,⟨(R (R Z2452 u107 107) u127 127),Z6314,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3568,(R (R Z7714 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z777,(R Z4903 u127 127),Z777,Z777⟩,⟨(R u65 Z1701 65),Z5578,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),(R Z6754 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5215,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5614 u96 96),Z1755,Z1755⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6854 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z271 u14 14),Z4315,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1054,Z5310,Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z5768,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7244 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z469,(R Z4590 u107 107),Z469,Z469⟩,⟨(R u57 Z1242 57),Z5398,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u44 44),Z5978,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3382,(R (R Z7508 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z635 78),Z4806,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1484,(R Z5508 u127 127),Z1484,Z1484⟩,⟨Z2507,(R Z6442 u116 116),Z2507,Z2507⟩,⟨Z3645,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R (R Z5238 u96 96) u107 107),Z897,Z897⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5632 u96 96),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2834,(R Z6993 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),Z4379,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z5329,Z1103,Z1103⟩,⟨(R Z2053 u36 36),(R Z5796 u107 107),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3046 121),Z7295,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,(R Z4646 u127 127),Z499,Z499⟩,⟨(R u30 Z1305 30),Z5421,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2346 u125 125),(R Z6062 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,(R Z7603 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4833 u96 96),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1566,Z5539,Z1566,Z1566⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6550 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3713,(R (R Z7791 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4190,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R Z5267 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1911 117),Z5714,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7080 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4435 u96 96) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5347 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,Z5820,Z2080,Z2080⟩,⟨(R u126 Z3202 126),Z7391,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z546,(R Z4691 u127 127),Z546,Z546⟩,⟨(R Z1365 u28 28),(R Z5441 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2408,(R Z6194 u28 28),Z2408,Z2408⟩,⟨Z3519,(R (R Z7674 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),Z4876,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u30 Z1620 30),Z5559,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2625,(R Z6682 u116 116),Z2625,Z2625⟩,⟨Z3762,(R (R Z7839 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4271,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),Z5286,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1963,Z5740,Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,Z5380,Z1202,Z1202⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5851 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3325,(R Z7446 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z586,Z4784,Z586,Z586⟩,⟨Z1392,(R (R Z5480 u107 107) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6338,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3574,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z782 u14 14),Z5197,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1712,(R Z5585 u127 127),Z1712,Z1712⟩,⟨(R Z2664 u116 116),(R (R Z6775 u44 44) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5222 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R (R Z5618 u96 96) u107 107),Z1782,Z1782⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6897 u44 44) u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4330,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u117 Z1064 117),(R Z5314 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),Z5776,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4602 u107 107),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,Z5994,Z2313,Z2313⟩,⟨Z3388,(R (R Z7548 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z651 u69 69),(R Z4813 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5513 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6494 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3670,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3987,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R Z5242 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z5637 u96 96) u127 127),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2850,(R (R Z7005 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),Z4399,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),Z5333,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,(R (R Z5801 u107 107) u127 127),Z2058,Z2058⟩,⟨Z3071,Z7340,Z3071,Z3071⟩⟩,⟨⟨Z514,Z4654,Z514,Z514⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6102,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3449,(R (R Z7619 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),Z4856,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1577,Z5544,Z1577,Z1577⟩,⟨Z2605,(R Z6566 u28 28),Z2605,Z2605⟩,⟨Z3719,(R Z7796 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4214,Z88,Z88⟩,⟨(R u84 Z947 84),Z5272,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,(R Z5720 u107 107),Z1925,Z1925⟩,⟨Z2907,Z7109,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z362 71),(R Z4443 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5364 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z5825,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7409 u116 116),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z557,Z4703,Z557,Z557⟩,⟨Z1370,Z5458,Z1370,Z1370⟩,⟨Z2418,(R Z6226 u116 116),Z2418,Z2418⟩,⟨Z3546,(R (R Z7684 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),Z4889,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5567,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R (R Z6698 u44 44) u108 108),Z2635,Z2635⟩,⟨Z3778,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4282,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5292,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z7185,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4555 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R Z5384 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,Z5860,Z2171,Z2171⟩,⟨Z3337,Z7456,Z3337,Z3337⟩⟩,⟨⟨(R Z595 u108 108),Z4789,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1424,Z5489,Z1424,Z1424⟩,⟨Z2482,Z6366,Z2482,Z2482⟩,⟨Z3591,(R Z7736 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z795 78),Z5201,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1735 u36 36),(R Z5600 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2677,(R Z6791 u116 116),Z2677,Z2677⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z5228,Z859,Z859⟩,⟨(R u100 Z1792 100),(R (R Z5623 u96 96) u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2812 126),Z6937,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4342,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1077,Z5319,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z5781,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7262,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z482,(R (R Z4618 u107 107) u127 127),Z482,Z482⟩,⟨(R u121 Z1274 121),Z5409,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6010,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z683 78),Z4824,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5518 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2547 121),(R (R Z6518 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R (R Z7772 u44 44) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4014 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z5258,Z908,Z908⟩,⟨(R Z1894 u53 53),(R (R Z5642 u96 96) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2863 117),(R (R Z7031 u44 44) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4418 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),Z5338,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2067 100),(R (R Z5806 u107 107) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7365,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4666,Z522,Z522⟩,⟨(R Z1339 u94 94),(R Z5432 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2391 126),Z6126,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,(R (R Z7629 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),Z4865,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5549,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2611,(R Z6594 u116 116),Z2611,Z2611⟩,⟨Z3737,(R (R Z7823 u44 44) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4246,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5277 u107 107),Z958,Z958⟩,⟨(R (R Z1945 u46 46) u54 54),Z5726,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2914,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z367 71),(R Z4451 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5371,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z5830,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7421 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4722,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1375,Z5467,Z1375,Z1375⟩,⟨(R (R Z2448 u107 107) u127 127),Z6294,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3551,(R Z7694 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z758,Z4895,Z758,Z758⟩,⟨(R u65 Z1694 65),Z5572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4291,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5297 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5753 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R (R Z7211 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4567,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R (R Z5389 u107 107) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2187,(R Z5868 u127 127),Z2187,Z2187⟩,⟨Z3352,(R Z7472 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4793,Z599,Z599⟩,⟨(R u84 Z1434 84),Z5494,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2495,Z6382,Z2495,Z2495⟩,⟨Z3613,(R Z7740 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z809 u96 96),Z5206,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1743,(R Z5605 u96 96),Z1743,Z1743⟩,⟨(R u117 Z2749 117),(R (R Z6814 u44 44) u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32324 ok32324)
