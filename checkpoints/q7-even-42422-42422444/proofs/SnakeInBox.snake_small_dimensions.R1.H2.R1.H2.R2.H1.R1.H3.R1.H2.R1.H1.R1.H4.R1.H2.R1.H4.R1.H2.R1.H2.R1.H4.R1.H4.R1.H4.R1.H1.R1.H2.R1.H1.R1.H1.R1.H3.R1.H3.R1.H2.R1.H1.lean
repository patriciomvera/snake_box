import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s33756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 8560226080294565445652) (lf 90117)) (node (lf 8338730055520019054755) (lf 810742498040643628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 131953878499386) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040041) (lf 1130512368859136032) (lf 2040041) (lf 2040041))) (node (node (lf 112711552835717) (lf 1008923970718318603) (lf 7305766428382346068006) (lf 112711552835717)) (node (lf 59926672416805) (lf 9150593961442522431532) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 116555346772040) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056403) (lf 972891876976427088) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 1116976278525247512) (lf 8191327260602071187536) (lf 1237015)) (node (lf 3691307031) (lf 954862083894837300) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882133) (lf 1080980466318491732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 6272640657369000624136) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 819740901202378780) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 954863183406465078) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102422495310) (lf 1130514566271811592) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3342661) (lf 6125039685380314759180) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8191210135125922136086) (lf 1597587)) (node (lf 1351813) (lf 100067101294636) (lf 1351813) (lf 1351813)) (node (lf 58829979623499) (lf 918839884214009920) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 1130507971215212582) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 6641602569237720039448) (lf 7969885246033140170794) (lf 5435957261)) (node (lf 7449485359) (lf 7822239241346715402292) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 123152416637000) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 5682227753418909384712) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 3691421721) (lf 119858847760436) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769369) (lf 1080981565830119510) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 7674728314962298044424) (lf 3293467) (lf 3293467))) (node (node (lf 121506840682637) (lf 7822284264148849655836) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953452704) (lf 1008906378935009334) (lf 12953452704) (lf 12953452704)) (node (lf 123710025212113) (lf 1130514566540247052) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178833) (lf 7969759128750899150860) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 1008892084880637963) (lf 7674566195271317061658) (lf 13221568645)) (node (lf 15637733541) (lf 8265006130714777223212) (lf 15637733541) (lf 15637733541)) (node (lf 12249124497688531386436) (lf 117660629778496) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 1130531061228175402) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 810731502924365848) (lf 8560262132181328658494) (lf 12013723795)) (node (lf 16174817457) (lf 8855274923874838855732) (lf 16174817457) (lf 16174817457)) (node (lf 121510599237829) (lf 8855401037858544992332) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 8559955857719852957704) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 6641602571436743295004) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 837769593094619190) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117012018962530456) (lf 1080987063388258400) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3260711) (lf 8191327221019652587528) (lf 3260711) (lf 3260711))) (node (node (lf 999903581619568790) (lf 8265060165114212745244) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 46734143692867) (lf 7822284280641524072506) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859747) (lf 1130493676490096662) (lf 1859747) (lf 1859747)) (node (lf 3539291) (lf 5903633724897170210836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205138888510980100) (lf 12214255627) (lf 8560289137286418513952) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 8855355984270085161004) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 1116998268758081600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 104461457276990) (lf 974965) (lf 974965))) (node (node (lf 86321931657349) (lf 7527136356769936703512) (lf 8560289157077627813956) (lf 86321931657349)) (node (lf 1482805) (lf 963869282075738164) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 13691076684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 6125039683181291503624) (lf 3293443) (lf 3293443))) (node (node (lf 972865490711117960) (lf 6862999529118679597084) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362575917) (lf 981884780365283382) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 137999850315814) (lf 14832853205) (lf 14832853205)) (node (lf 3211577) (lf 7969660049559096819724) (lf 3211577) (lf 3211577))) (node (node (lf 106113677893785) (lf 10469818396) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365607) (lf 1130496975293464602) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391851) (lf 7674611227969055965204) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 972858890755178516) (lf 286727)) (node (lf 1315075282931302404) (lf 6863008545114027376684) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120437257) (lf 963875879145504832) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801099) (lf 1130525562998865952) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112161729912964) (lf 131948912394251) (lf 7674728331454972461094) (lf 112161729912964)) (node (lf 97318390292621) (lf 1116987273641771052) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 981902372551442504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1044949471014486096) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238889312262) (lf 8855355973274968883224) (lf 1044949470142070864) (lf 10256777044238889312262)) (node (lf 65425170161703) (lf 8043744285419708792884) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348761) (lf 14227947604) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 7674593206973476683784) (lf 3260687) (lf 3260687))) (node (node (lf 33537319477269) (lf 7084387479601361141788) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738356260913) (lf 116560447045686) (lf 35738356260913) (lf 35738356260913)) (node (lf 14967070935) (lf 137997836992520) (lf 14967070935) (lf 14967070935)) (node (lf 3260743) (lf 7674566187574735667212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 864774695634010119) (lf 7674728322658879438870) (lf 872488965)) (node (lf 12148056197) (lf 8043618180232095678508) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385788735498) (lf 7896161332227578953792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 1130517866820010022) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 7895981166252251250712) (lf 936845486898937904) (lf 3288604689)) (node (lf 4228243495) (lf 819754095073476660) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 7114375240) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120623129) (lf 9150593965840568942644) (lf 8120623129) (lf 8120623129)) (node (lf 136903762043093) (lf 9150666042126304673878) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490077) (lf 7453376393276635529224) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 864776897207730204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 123157516910646) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 1130485979774369812) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473749) (lf 8191210129628363997196) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 1080958476085461003) (lf 8191291202118238208026) (lf 11074183301)) (node (lf 11879620745) (lf 105564659515436) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 8855419045659984740416) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 1130514568956166192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 6863008534118911098904) (lf 7453376426261984362564) (lf 1220629)) (node (lf 3959857203) (lf 7527136372163099492404) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573217476) (lf 9150566957436944203852) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1711434936395595836) (lf 7231799291609604079624) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 88520954929289) (lf 774704902646890524) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276715) (lf 7527136373262611120182) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 131956428636256) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 5534689831825006821388) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777233) (lf 9150539909450900865052) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931139) (lf 864793390150582330) (lf 13758931139) (lf 13758931139)) (node (lf 15906709701) (lf 1130507970141470742) (lf 15906709701) (lf 15906709701)) (node (lf 3342687) (lf 7231817312605183361044) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10201669764) (lf 1080966172666970123) (lf 8560054952304818077732) (lf 10201669764)) (node (lf 90068884532267569981440010) (lf 8855392013067104190508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 136352327729216) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 138001863524420) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 864774698184474648) (lf 8560226107782356140102) (lf 117108257235077)) (node (lf 4094074901) (lf 98963160629300) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881943) (lf 8043744303011894837332) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 7453205256490795139080) (lf 3514795) (lf 3514795))) (node (node (lf 10404224881745549475850) (lf 7822230220953321111580) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4094009373) (lf 1080963973643829302) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 138003608412254) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 5903633720499123699724) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453062808) (lf 131951865233436) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630402) (lf 9150539925943575281722) (lf 1630402) (lf 1630402)) (node (lf 1908841) (lf 1130512368456482842) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 7305631311597431685142) (lf 286739)) (node (lf 1351843) (lf 7822239236948668891180) (lf 1351843) (lf 1351843)) (node (lf 57730333810761) (lf 105560230395968) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261609002) (lf 1130496975964553252) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 139271) (lf 6346382606463792283672) (lf 936839989340799014) (lf 139271)) (node (lf 792728653582860428) (lf 11543593004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16107839692) (lf 1117010363385823304) (lf 16107839692) (lf 16107839692)) (node (lf 958517) (lf 1044953869060997208) (lf 958517) (lf 958517))) (node (node (lf 118207768879251) (lf 8265096191712208519192) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 8855401024664405458996) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 981902373625217110) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 7231979435594699227144) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 8043618171436002656284) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 8855401025763917086774) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 1130491476795719692) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457353) (lf 6272631652368769122316) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 963853888912556043) (lf 7674755344256643710998) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8855274919476792344620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14631403723) (lf 8855392024062220468288) (lf 14631403723) (lf 14631403723)) (node (lf 62129856929895) (lf 1130500274902138922) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 7084360455804573614104) (lf 7674728344649111994430) (lf 1543675923)) (node (lf 62126769446957) (lf 100067638165556) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 136347495776328) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 8559919828922833928200) (lf 16712122584) (lf 16712122584))) (node (node (lf 48929945346057) (lf 1080947480969658392) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120705049) (lf 12080431156) (lf 8120705049) (lf 8120705049)) (node (lf 136903762043033) (lf 123159932829786) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244321) (lf 8560181037701221892104) (lf 3244321) (lf 3244321))) (node (node (lf 1564833) (lf 105563585773596) (lf 1564833) (lf 1564833)) (node (lf 15235326147) (lf 1080963973644107830) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764496) (lf 1130496974890811412) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408215) (lf 8560181039900245147660) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 98960878764043) (lf 855771897513099296) (lf 188423)) (node (lf 96768164659336) (lf 94565114118188) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301381) (lf 1008911876761583680) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856721) (lf 1130511271360757822) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801187861) (lf 819738702179123224) (lf 8560181070686570725444) (lf 46732801187861)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 990910679573102740) (lf 8855446073854818779212) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16779149532) (lf 7969669054559328321544) (lf 16779149532) (lf 16779149532))) (node (node (lf 119307817394325) (lf 8043555121041219354652) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998013082) (lf 8265006136212335362102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12765696389844703002650) (lf 868454) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211569) (lf 6124985642184786214924) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164750401552) (lf 9150548916650155622428) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758931077) (lf 954865381221662778) (lf 13758931077) (lf 13758931077)) (node (lf 129757943185604) (lf 1130517865746268182) (lf 129757943185604) (lf 129757943185604)) (node (lf 3514795) (lf 7231844334202947633172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 123151745351691) (lf 7674737337554715590692) (lf 614411)) (node (lf 12483657899) (lf 9150548925446248644652) (lf 12483657899) (lf 12483657899)) (node (lf 5302214727) (lf 112157300195400) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1130531063107223622) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 105563317338136) (lf 8560289158177139441734) (lf 117110136348821)) (node (lf 12148162724) (lf 7896125296833490157620) (lf 12148162724) (lf 12148162724)) (node (lf 8191327264458147414166) (lf 9150548947436481200212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 8560009900915381501960) (lf 3227913) (lf 3227913))) (node (node (lf 12550643867) (lf 9150395794262824747036) (lf 12550643867) (lf 12550643867)) (node (lf 35738356211759) (lf 8265060179407863906358) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832738461) (lf 1130488177992351752) (lf 14832738461) (lf 14832738461)) (node (lf 3506491) (lf 7674521151578461880332) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 7084360466799689891884) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 9150566947541339553850) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 1130525562596212762) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441009) (lf 7674737328758622568468) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 6272631657866327261206) (lf 1204357)) (node (lf 11611185285) (lf 819749697026965548) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877828) (lf 7822338327135587500096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584194667) (lf 1130525563267301412) (lf 7584194667) (lf 7584194667))) (node (node (lf 9961593105863934033926) (lf 7895909108658213191704) (lf 999890384124100646) (lf 9961593105863934033926)) (node (lf 1062946280693858444) (lf 6863008549512073887796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1080983764853276744) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 138003608354910) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 116558433779736) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 981883681659109428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48933972287513) (lf 1008923971389489238) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 8560145008904202862600) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230805) (lf 9150422815860589019164) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624206496) (lf 981884781439172662) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315872) (lf 1130500272888872972) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391821) (lf 7231871351402665394188) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 774704900767711243) (lf 8560262110191096102934) (lf 4630814725)) (node (lf 12282290339) (lf 7527136367765052981292) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 963875880219361344) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897071) (lf 1130514568553513002) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 7896017195049270280216) (lf 8560181067388035842110) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 8043618184630142189620) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308434414017740820) (lf 16643981384) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007723) (lf 5903624711100845686792) (lf 1007723) (lf 1007723))) (node (node (lf 1677893641) (lf 10201415704) (lf 1677893641) (lf 1677893641)) (node (lf 1405189058732654616) (lf 9150666023434607001652) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 136904298930329) (lf 1117012562409242714) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326245) (lf 7969930263337716285448) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 85768752660508) (lf 1826971) (lf 1826971)) (node (lf 14161633475) (lf 131953610063926) (lf 14161633475) (lf 14161633475)) (node (lf 1013430876934635680) (lf 1130525562193559572) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391835) (lf 8560226075896518934540) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271621) (lf 12080021511) (lf 8560181050895361425440) (lf 13745036271621)) (node (lf 127555161325704) (lf 7822338316140471222316) (lf 127555161325704) (lf 127555161325704)) (node (lf 121509793800333) (lf 105560230641728) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506990739664) (lf 972881980969123902) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 117108257235091) (lf 837753100688637976) (lf 8191291225207982391364) (lf 117108257235091)) (node (lf 12282388627) (lf 9150449850652492824628) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1080976068271980620) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 7231817306008113594376) (lf 3219847) (lf 3219847))) (node (node (lf 7969714099905612644488) (lf 8855211860285916020764) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124085) (lf 105565330604086) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 1117024657037197418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 7231790286609372577804) (lf 3391797) (lf 3391797))) (node (node (lf 15100813469) (lf 119857237147676) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 1080966172667084858) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757942939812) (lf 137998776516630) (lf 129757942939812) (lf 129757942939812)) (node (lf 3228009) (lf 7969732111551181389844) (lf 3228009) (lf 3228009)))) (node (node (node (lf 80999653353768227677749252) (lf 1080976068271767563) (lf 936838889829171236) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 963886874261880904) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309074) (lf 1008889885857742872) (lf 8191291228506517274698) (lf 7822230220957885309074)) (node (lf 1499191) (lf 9150503893848021368884) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1008922871609426004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 7453223270889304653832) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 819740898920677404) (lf 12550627475) (lf 12550627475)) (node (lf 1432179870104207406) (lf 9150503894947532996662) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 53332690034767) (lf 1130496974085505032) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 7896017206044386557996) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1080966172667330618) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196226605860044872) (lf 1130496975696117792) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359091) (lf 7674755343157132083220) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 936830093736149012) (lf 155653)) (node (lf 1351717) (lf 8855247897879028072492) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 136351925076026) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712081641) (lf 1130514567882424352) (lf 16712081641) (lf 16712081641))) (node (node (lf 112711552966797) (lf 14630469643) (lf 8191210143922015158310) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 123156845821996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 1080980466318344264) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056371) (lf 1130522267685158992) (lf 2056371) (lf 2056371))) (node (node (lf 47832447000599) (lf 10201137176) (lf 8560262142076933308496) (lf 47832447000599)) (node (lf 34638307680295) (lf 8855392017465150701620) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603545) (lf 14227914836) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 7231871349203642138632) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 8855256896282189807644) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325111) (lf 954863183674900534) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195735) (lf 1130522262853320712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162439) (lf 7231844329804901122060) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 702645106632753163) (lf 855766399954960406) (lf 1597603)) (node (lf 99517413499013) (lf 7084387488397454164012) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 8855355995265201438784) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 1130511269750145062) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731785) (lf 774702703623634968) (lf 891806192090267690) (lf 2214731785)) (node (lf 3154468903) (lf 7896026217641687826484) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1080987063388209224) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 5903588682303826657288) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 117657945423896) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120623157) (lf 1008905279423381556) (lf 8120623157) (lf 8120623157)) (node (lf 66526426767385) (lf 14362132566) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326235) (lf 7969876220142187741192) (lf 3326235) (lf 3326235))) (node (node (lf 720662262378037388) (lf 7896071240443822080028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 1008906379203444790) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 936825696159399948) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375445) (lf 8560054939110678544396) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 7969714100451206758426) (lf 10000375941)) (node (lf 11879637129) (lf 864785693569187884) (lf 11879637129) (lf 11879637129)) (node (lf 12249124497688531386380) (lf 8265123235300205346880) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913489) (lf 138000118693930) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 8855247886883911794712) (lf 972881980499361854) (lf 14161207443)) (node (lf 131954281685164) (lf 9150422829054728552500) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510599237781) (lf 9150548943038434689100) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007677) (lf 5903633718300100444168) (lf 1007677) (lf 1007677))) (node (node (lf 5972893705) (lf 6715389547731715719196) (lf 5972893705) (lf 5972893705)) (node (lf 94905178124558541550665770) (lf 837769593363054646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 15033221216) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3309863) (lf 8560262102494514708488) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9150503880653881835548) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 8043645209526441345082) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638225061) (lf 1130494776001740822) (lf 15638225061) (lf 15638225061)) (node (lf 3244383) (lf 7305586274501646270484) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740205143286557491204) (lf 102259413696523) (lf 7305658340891777351716) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 9150503889449974857772) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132620) (lf 12885770304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 138001460871230) (lf 958563) (lf 958563))) (node (node (lf 99516339658901) (lf 7822284261949826400280) (lf 1044942873072304196) (lf 99516339658901)) (node (lf 3557187621) (lf 981883680853655604) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7010483398720960593928) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 1008906378532159542) (lf 4362575901) (lf 4362575901)) (node (lf 14832853197) (lf 138000521404464) (lf 14832853197) (lf 14832853197)) (node (lf 3227961) (lf 8191020978444014092300) (lf 3227961) (lf 3227961))) (node (node (lf 123705863938201) (lf 1116978477548781596) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768226848774) (lf 9150503897146556252218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65428391780391) (lf 1130500273828397082) (lf 65428391780391) (lf 65428391780391)) (node (lf 3441003) (lf 7969759133148945661972) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 6272586621870053474326) (lf 155659)) (node (lf 1315079680977813508) (lf 7084369473998944649260) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57730333745221) (lf 981890277923422272) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801067) (lf 1130531060557086752) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112161730035853) (lf 868363) (lf 7674737338654227218470) (lf 112161730035853)) (node (lf 95119232770189) (lf 11543560236) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 1008923970718318664) (lf 132506252353741) (lf 132506252353741)) (node (lf 1126035161941164210) (lf 114357061926992) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10256777044238822162438) (lf 9150503878454858579992) (lf 8560289168072744091736) (lf 10256777044238822162438)) (node (lf 65425170161687) (lf 8265105214304626065460) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426882121) (lf 9150666041026793046100) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 747672312316477448) (lf 3293455) (lf 3293455))) (node (node (lf 10478020867438799962132) (lf 837755297430192156) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738356260897) (lf 8043744286519220420662) (lf 35738356260897) (lf 35738356260897)) (node (lf 123160269373654) (lf 1130484879725854732) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293511) (lf 7969714092754625363980) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 864774695634010123) (lf 7674737329858134196246) (lf 1409359877)) (node (lf 1368103) (lf 8264979109117012951084) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8265096213702441074752) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 1130525563401519142) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 8043555118842196099096) (lf 8191327243009885143088) (lf 5436088337)) (node (lf 7449468967) (lf 819754095341912116) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 131948912361544) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 7305541231908302716936) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214797335) (lf 8855446045267516456984) (lf 2214797335) (lf 2214797335)) (node (lf 4362510361) (lf 123157382692916) (lf 4362510361) (lf 4362510361)) (node (lf 119311441764505) (lf 131955757547606) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522845) (lf 7674737322161552801800) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489035404) (lf 864776897476165660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 100062672502838) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1130491477332590612) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490133) (lf 7674728317161321299980) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 11543085067) (lf 8560226083593100328986) (lf 13221666949)) (node (lf 15637815461) (lf 918828887084433452) (lf 15637815461) (lf 15637815461)) (node (lf 130306155323595) (lf 9150566950839874437184) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488510992432) (lf 1130517867491098672) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 29139004497941) (lf 819738699897421848) (lf 7674737355146901635140) (lf 29139004497941)) (node (lf 3959873587) (lf 7822284277342989189172) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217428) (lf 119860458373196) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056429) (lf 7305586267904576503816) (lf 2056429) (lf 2056429))) (node (node (lf 119307817394327) (lf 7527046286976412385308) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911211163) (lf 7822284278442500816950) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 136354475212896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 116558702215196) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 8855301948771138011194) (lf 14295802051) (lf 14295802051)) (node (lf 15906709669) (lf 1130511268676403222) (lf 15906709669) (lf 15906709669)) (node (lf 3408225) (lf 7305604288900155785236) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 12482723851) (lf 7969786163542802956324) (lf 106507)) (node (lf 102815948431523) (lf 9150539918246993887276) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 963882476215304264) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 1130514570432561222) (lf 1007699) (lf 1007699))) (node (node (lf 117110136316053) (lf 864774698452910104) (lf 936857581526843462) (lf 117110136316053)) (node (lf 3557072917) (lf 1080962874132201524) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 8265105231896812109908) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 7674566185375712411656) (lf 3383707) (lf 3383707))) (node (node (lf 10404368996933625331722) (lf 8264952078723155656732) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 1116992771199664182) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130480481410842632) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 6051207673089068548108) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 14362927298) (lf 116560715481146) (lf 14362927298) (lf 14362927298)) (node (lf 66528037642343) (lf 1130514567479771162) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342703) (lf 7453367392674450538516) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 7674566193072293806102) (lf 548883)) (node (lf 11611185315) (lf 7896026213243641315372) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 1080969471201968192) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261412394) (lf 1130500274499485732) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385041) (lf 6641530511643681980440) (lf 8191327237512327004198) (lf 385041)) (node (lf 1062946280693907620) (lf 9150666019036560490540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16107962577) (lf 14362001480) (lf 16107962577) (lf 16107962577)) (node (lf 2023543) (lf 1130531064315183192) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 954846691000483864) (lf 12282175639) (lf 12282175639)) (node (lf 855784546461073558) (lf 9150548929844295155764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769429) (lf 8855419057754612645974) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7305766411889671651336) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 837755299443458076) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362575921) (lf 117659958689846) (lf 4362575921) (lf 4362575921)) (node (lf 53332689952801) (lf 1130493675819008012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 7674584201973245181964) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 981868287690473483) (lf 7969930271034297679894) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 9150422824656682041388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119860459299010) (lf 9150539929242110165056) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856929871) (lf 1130507971483648042) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812111379) (lf 810731500642664472) (lf 882809987951788094) (lf 1812111379)) (node (lf 62125695672337) (lf 7084387492795500675124) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623812) (lf 868424) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905708339416) (lf 630578722004631560) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5972893719) (lf 1116976278525493272) (lf 5972893719) (lf 5972893719)) (node (lf 1405158271735988248) (lf 1080962874132480052) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 136904298930389) (lf 119853881802842) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 891787500392595464) (lf 3277089) (lf 3277089))) (node (node (lf 1826977) (lf 954848888547246108) (lf 1826977) (lf 1826977)) (node (lf 13624729795) (lf 1116992771199942710) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 1130500273425743892) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424599) (lf 7674755338759085572108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 954862082686615563) (lf 7674728328156437577760) (lf 319495)) (node (lf 127555161342116) (lf 1080958476085690412) (lf 127555161342116) (lf 127555161342116)) (node (lf 130306155323589) (lf 8855446067257749012544) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 1130512370872401982) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83417800140907063963435012) (lf 8855256894083166552088) (lf 7674755369545411149892) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 864790091347263540) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 8559964864919107715080) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 8264916049926136627228) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 864791190858891318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765696388194831515674) (lf 1117024657037197414) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244337) (lf 6272559594774731063308) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516176400) (lf 117658213859356) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14295801989) (lf 1008908577555415098) (lf 14295801989) (lf 14295801989)) (node (lf 129757943185572) (lf 1130522263792844822) (lf 129757943185572) (lf 129757943185572)) (node (lf 3359079) (lf 7305631310497920057364) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155085) (lf 589835) (lf 7969885242734605287460) (lf 1155085)) (node (lf 102266125508770) (lf 117659287601196) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989323) (lf 1080976068271767624) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 138001997742150) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 918817891968155672) (lf 999907976310145094) (lf 117110136283269)) (node (lf 12148162708) (lf 8265060178308352278580) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061571222) (lf 117661971955796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 6272631650169745866760) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 98966515908636) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935570990) (lf 918834386387435574) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 8265136760400524181660) (lf 1130491476527284232) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522875) (lf 8559964867118130970636) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 810742495758942252) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 119859250413626) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361844068098150) (lf 137999044952090) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457393) (lf 7969885233938512265236) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 7453223278585886048278) (lf 1335429)) (node (lf 1417381) (lf 819749697295401004) (lf 1417381) (lf 1417381)) (node (lf 99135164195684672269221896) (lf 7896125303430559924288) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742797) (lf 137999716040740) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 8855139800492854706200) (lf 7969786166841337839658) (lf 1140957193)) (node (lf 3288719403) (lf 7084369478396991160372) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 1117012562409111624) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 138004279443560) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 8265105198911463276568) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 981883681927544884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426865689) (lf 8855446079352376918102) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 855758703373565960) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 102265050841116) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953567408) (lf 8855419040162426601526) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457250336) (lf 1130507969470382092) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440973) (lf 7674593209172499939340) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9463472261) (lf 918820090991050763) (lf 972859990266806294) (lf 9463472261)) (node (lf 12215181474) (lf 7822284272944942678060) (lf 12215181474) (lf 12215181474)) (node (lf 44535388921869) (lf 963875880487796800) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1130517867088445482) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 8043591147639215128600) (lf 891817187206545470) (lf 12013707411)) (node (lf 12953460909) (lf 8264979113515059462196) (lf 12953460909) (lf 12953460909)) (node (lf 12544308436063486509076) (lf 8855392030659290234956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007707) (lf 7305577260705321746440) (lf 1007707) (lf 1007707))) (node (node (lf 5972893717) (lf 9150666008041444212760) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 14630600794) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162407) (lf 8191291192222633558024) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 1080949679992668188) (lf 1564823) (lf 1564823)) (node (lf 15235375299) (lf 136351656640566) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 137998642298900) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 936825695689637900) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852274697) (lf 12080021515) (lf 7969930276531855818784) (lf 40133852274697)) (node (lf 1400875) (lf 8043699245025388494892) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1116998268758048832) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739632) (lf 1130522266477199422) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 99516339626131) (lf 9150422813661565763608) (lf 8560226106682844512324) (lf 99516339626131)) (node (lf 12550824099) (lf 105565196386356) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 13691043916) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 7305604282303086018568) (lf 3227907) (lf 3227907))) (node (node (lf 972865490711134356) (lf 9150359765465805717532) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094124077) (lf 918834384642572342) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 16107044970) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424565) (lf 7305577262904345001996) (lf 3424565) (lf 3424565))) (node (node (lf 12953329817) (lf 9150593952646429409308) (lf 12953329817) (lf 12953329817)) (node (lf 56630687883331) (lf 12482838586) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 1130491477735243802) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309929) (lf 7305658332095684329492) (lf 3309929) (lf 3309929)))) (node (node (node (lf 81000833945388945089052676) (lf 13690830859) (lf 8560262117887677497380) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 981901273039798344) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1130531063375659082) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 83569729404952) (lf 8560226109981379395658) (lf 7822230218758660702340)) (node (lf 3691405335) (lf 112162266251316) (lf 3691405335) (lf 3691405335)) (node (lf 1777753) (lf 1008922871877861460) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 7674584199774221926408) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 7822239228152575868956) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432179320012849198) (lf 112162400469046) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 52232909938767) (lf 1130500272620437512) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309887) (lf 7674539165976971395084) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 8043591158634331406380) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 12483084346) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361844068098120) (lf 1130500274231050272) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391859) (lf 7969903248337021779988) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 8191327227616722354196) (lf 286725)) (node (lf 29140078338083) (lf 9150395803058917769260) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852101) (lf 918839882200711232) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084363) (lf 1130517866417356832) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 94568470126724) (lf 15033171979) (lf 8560145025396877279270) (lf 94568470126724)) (node (lf 90673421238059478307602444) (lf 94565114363948) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192781) (lf 1117009263874179144) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 1130525566220091472) (lf 1859795) (lf 1859795))) (node (node (lf 10256632912558071889926) (lf 7896125281440327368728) (lf 972891876104011856) (lf 10256632912558071889926)) (node (lf 34638307680279) (lf 9150539922645040398388) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348809) (lf 1080980466318524500) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 7305658325498614562824) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 9150404801462079504412) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583414) (lf 8855392018564662329398) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101321435) (lf 1130525561388253192) (lf 15101321435) (lf 15101321435)) (node (lf 3211591) (lf 7305631306099873546252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106663500726404) (lf 774702701744422923) (lf 7305793441184017317910) (lf 106663500726404)) (node (lf 12148121765) (lf 7527109346167288709164) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 9150503900445091135552) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974509) (lf 1130512369261789222) (lf 1974509) (lf 1974509))) (node (node (lf 3288473609) (lf 7527046284777389129752) (lf 8191327239711350259754) (lf 3288473609)) (node (lf 4228243499) (lf 8043600170231632674868) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1117015860944044104) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 6124949611188743929864) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 8855419023669752184856) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362526745) (lf 1008905279691817012) (lf 4362526745) (lf 4362526745)) (node (lf 103972048137830297584074776) (lf 1117010363385987158) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3375389) (lf 8191237149027105013768) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084564) (lf 8043645193033766928412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 1130525561656688652) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391829) (lf 7969786150348663422988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 864785690750451719) (lf 7674728324857902694426) (lf 11074117765)) (node (lf 15637815463) (lf 8855301941074556616748) (lf 15637815463) (lf 15637815463)) (node (lf 12249124496039062568972) (lf 981890278728876096) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913457) (lf 1130507971886301232) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 9150395792063801491480) (lf 8560289153779092930622) (lf 12013756563)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 117661435084876) (lf 119311307415701) (lf 119311307415701)) (node (lf 958573) (lf 6272568599774962565128) (lf 958573) (lf 958573))) (node (node (lf 84122774184073) (lf 6862963500321660567580) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454554264) (lf 15033253984) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326247) (lf 972852293685411848) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732825) (lf 112160655638556) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953868503918561476612) (lf 8265006138411358617658) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906660549) (lf 1130496975025029142) (lf 15906660549) (lf 15906660549)) (node (lf 3277151) (lf 7674521155976508391444) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205143287027277830) (lf 954865381221548043) (lf 7674593222366639472676) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 112161729380396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 9150666030031676768320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 1130514570298343492) (lf 958547) (lf 958547))) (node (node (lf 117108525703317) (lf 7896071238244798824472) (lf 7969930297422576746566) (lf 117108525703317)) (node (lf 3557187605) (lf 1008905279020531764) (lf 3557187605) (lf 3557187605)) (node (lf 103367511405016791359471638) (lf 131955086458956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 7231844327605877866504) (lf 3449251) (lf 3449251))) (node (node (lf 32437539397651) (lf 810733699665920028) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094074925) (lf 100062403821622) (lf 4094074925) (lf 4094074925)) (node (lf 14832853149) (lf 138001460928574) (lf 14832853149) (lf 14832853149)) (node (lf 3277113) (lf 8559955859918876213260) (lf 3277113) (lf 3277113))) (node (node (lf 123708011454621) (lf 10469851164) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 112162668904506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 1130507970409906202) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 7305703368091958116372) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 6125039690877872898070) (lf 286731)) (node (lf 1315079681447600132) (lf 819749695013699628) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 48933166948361) (lf 1008911876090298432) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 137999447605280) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828892453707908) (lf 16643981319) (lf 8191246172719034187814) (lf 918828892453707908)) (node (lf 97318390243469) (lf 1080958476085968940) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430988) (lf 117654858416200) (lf 131956429430988) (lf 131956429430988)) (node (lf 991349) (lf 138002668830800) (lf 991349) (lf 991349))) (node (node (lf 10268893331) (lf 112160387203096) (lf 999917871914795096) (lf 10268893331)) (node (lf 100617327796375) (lf 963869283149594676) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 131955623329876) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195157) (lf 7305676339897124077576) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 7527109337371195686940) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592305) (lf 8265105215404137693238) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 8191075021639542636556) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 918817891967762443) (lf 8191246163922941165590) (lf 2483101701)) (node (lf 56628540203047) (lf 837764095536480300) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860459299010) (lf 954868680964603968) (lf 119860459299010) (lf 119860459299010)) (node (lf 1941677) (lf 1130531060959739942) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 9150359763266782461976) (lf 8560262124484747264048) (lf 5436219409)) (node (lf 7449600047) (lf 8855256909476329340980) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 835656) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 7453115184498247565320) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233367) (lf 9150593950447406153752) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120705077) (lf 1080962874132447284) (lf 8120705077) (lf 8120705077)) (node (lf 136904298930391) (lf 136353804124246) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178785) (lf 7969885227341442498568) (lf 3178785) (lf 3178785))) (node (node (lf 1319067) (lf 8855301932278463594524) (lf 1319067) (lf 1319067)) (node (lf 13624713411) (lf 1080963973644075062) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 1130493676355878932) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539285) (lf 7674737324360576057356) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 819754091852234763) (lf 6125057710773940551712) (lf 13221798021)) (node (lf 15637717129) (lf 963864884029227052) (lf 15637717129) (lf 15637717129)) (node (lf 114912724082829) (lf 119859653066816) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510795824) (lf 1130525564072607792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190542357) (lf 8264961083723387158552) (lf 7969885260326791331908) (lf 46731190542357)) (node (lf 12282405043) (lf 7896071253637961613364) (lf 12282405043) (lf 12282405043)) (node (lf 972894631594852500) (lf 1008918473562914892) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056413) (lf 7453160220494521352200) (lf 2056413) (lf 2056413))) (node (node (lf 119307280507017) (lf 7822194192156302082076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998078634) (lf 7896071254737473241142) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 50033349713947) (lf 131948912394342) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 5903624713299868942348) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293657) (lf 8043744272225569259548) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295867589) (lf 9150449853951027707962) (lf 14295867589) (lf 14295867589)) (node (lf 15637979301) (lf 1130512368188047382) (lf 15637979301) (lf 15637979301)) (node (lf 3440993) (lf 7674539170375017906196) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 105560230330375) (lf 8560081973902582349860) (lf 221195)) (node (lf 102266125508770) (lf 116559775957036) (lf 102266125508770) (lf 102266125508770)) (node (lf 6376005711) (lf 981896874993221704) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 1130517868967493702) (lf 1007667) (lf 1007667))) (node (node (lf 99516339626117) (lf 8855301930079440338968) (lf 8191327255104513048646) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 1116991671688036404) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 963886875604074580) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 7969714090555602108424) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426366930954) (lf 810733701679185948) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35738356244535) (lf 12214403126) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1130484879457419272) (lf 14832804045) (lf 14832804045)) (node (lf 3440955) (lf 7231799293808627335180) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 6715425585324827770924) (lf 2617548835) (lf 2617548835)) (node (lf 1753287) (lf 117660227125306) (lf 1753287) (lf 1753287)) (node (lf 62129454243913) (lf 1130517866014703642) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375473) (lf 7674728321559367811092) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3391869) (lf 7969714098252183502870) (lf 548899)) (node (lf 12148056227) (lf 8043600165833586163756) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874249) (lf 1116998268757803072) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288167125515646877738) (lf 1130507971080994852) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647185) (lf 7084252369413516525592) (lf 8560262118987189125158) (lf 647185)) (node (lf 1062946280693907596) (lf 131952938975276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 119853613269064) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 138003205701720) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429659287) (lf 8855392002071987912728) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974220161190) (lf 117659824472116) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287332377) (lf 9150566962934502342742) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 7674701293364533772296) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682651) (lf 837755299711893532) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362477601) (lf 8265123229802647207990) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 1130494775330652172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260747) (lf 7969732107153134878732) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 1008889885857349643) (lf 8191291199919214952470) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 102266124582956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14631395522) (lf 116561118134336) (lf 14631395522) (lf 14631395522)) (node (lf 62129856929839) (lf 1130511270018580522) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 7527082313574408159256) (lf 7674737351848366751806) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 837768491569725492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486623764) (lf 1117024657037197384) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712007896) (lf 5534689829625983565832) (lf 16712007896) (lf 16712007896))) (node (node (lf 18143619751945) (lf 10201382936) (lf 18143619751945) (lf 18143619751945)) (node (lf 1405189058732671028) (lf 1116991671688314932) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123709622493337) (lf 14630568026) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195173) (lf 7674755336560062316552) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 963856087936204828) (lf 1269911) (lf 1269911)) (node (lf 14161600707) (lf 12214681654) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 1130507970007253012) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342681) (lf 7969930265536739541004) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 963869282075574283) (lf 7674737335355692335136) (lf 581639)) (node (lf 127554490237064) (lf 1116987273641525292) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912724033677) (lf 9150593972437638709312) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 1130514569895690302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86321931657363) (lf 9150404799263056248856) (lf 8560199085085080240196) (lf 86321931657363)) (node (lf 12550856883) (lf 864790091615698996) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 123158993305676) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 675614718278418440) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394313) (lf 774704904660156444) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227823600260169882) (lf 864791191127326774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 16107044966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260721) (lf 6493920523659648335884) (lf 3260721) (lf 3260721))) (node (node (lf 10805813401) (lf 981870487519576092) (lf 10805813401) (lf 10805813401)) (node (lf 954875284410613892) (lf 102261427077178) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127558517031076) (lf 1130525562327777302) (lf 127558517031076) (lf 127558517031076)) (node (lf 3457383) (lf 7674566191972782178324) (lf 3457383) (lf 3457383)))) (node (node (node (lf 42334217674757) (lf 963882476215304203) (lf 7969930278730879074340) (lf 42334217674757)) (node (lf 12483649698) (lf 981879283881033772) (lf 12483649698) (lf 12483649698)) (node (lf 7449731147) (lf 1117004865827602504) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 1130517869235929162) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6641530511650192507012) (lf 954846689523990552) (lf 1044943972583931974) (lf 6641530511650192507012)) (node (lf 99517749035156) (lf 918833287144243252) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076770979996205891734) (lf 9150566961834990714964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 7231862342004387381256) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 6863008536317934354460) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179870104240182) (lf 918834386655871030) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 3162431) (lf 6051225687487578062860) (lf 3162431) (lf 3162431))) (node (node (lf 11476967587) (lf 7527082324569524437036) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 123157785346106) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800392) (lf 1130493677161185312) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 738672809643114518) (lf 1597573)) (node (lf 12148056197) (lf 8855256905078282829868) (lf 12148056197) (lf 12148056197)) (node (lf 99135754527527676485861384) (lf 8043699256020504772672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742765) (lf 1130496976098770982) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 9150287705672744402968) (lf 8560081977201117233194) (lf 2214731789)) (node (lf 3288719399) (lf 819754093060210740) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 14630469704) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 5460866824533992112136) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 963853890255241240) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 8855419039062914973748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 9150593984532266614870) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 7305793433487435923464) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 864776895194464284) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953567392) (lf 9150566945342316298294) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401054597152) (lf 891789700288266252) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457357) (lf 7231889365801174908940) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 963856087935844363) (lf 7231844337501482516506) (lf 10000343173)) (node (lf 11879637157) (lf 7896071249239915102252) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 8855401031261475225664) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 1130522265135022122) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 8264952076524132401176) (lf 8560226103384309628990) (lf 14161191059)) (node (lf 16174686381) (lf 837768493582991412) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 9150539935839179931724) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 7674512142180183867400) (lf 1007675) (lf 1007675))) (node (node (lf 2214797321) (lf 131951596797976) (lf 2214797321) (lf 2214797321)) (node (lf 34638710399003) (lf 136351522422836) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905638552) (lf 131956025983066) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211559) (lf 8560226073697495678984) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 1116978477548503068) (lf 1826967) (lf 1826967)) (node (lf 8338874188302428700867) (lf 864793387868880954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 1130488178931875862) (lf 7181492323) (lf 7181492323)) (node (lf 3473755) (lf 8560262104693537964044) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9739988966106397196292) (lf 864791188308672523) (lf 8191291205416773091360) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 8265060173910305767468) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 12885737536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506990543024) (lf 1130525565012131902) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 117108525670547) (lf 102264782405656) (lf 8560262135479863541828) (lf 117108525670547)) (node (lf 12550824083) (lf 918833285130944564) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907527) (lf 1080976068272013388) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 7674539163777948139528) (lf 3252619) (lf 3252619))) (node (node (lf 972861642219094152) (lf 94568469331996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124061) (lf 954863182198407222) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 16643981418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869))) (node (node (lf 15100813465) (lf 123155772080156) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 7822338323837052616762) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 1130493676758532122) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342697) (lf 7674593213570546450452) (lf 3342697) (lf 3342697)))) (node (node (node (lf 81000834017446539126980612) (lf 963886874261880843) (lf 972867686848200740) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1008900881645305900) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1008922871206674504) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 138002266177610) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 83569997840408) (lf 8191327257303536304202) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 7896161325630509187124) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348821) (lf 9150593983432754987092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7969732104954111623176) (lf 3244301) (lf 3244301))) (node (node (lf 981886983818403986) (lf 7896026204447548293148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691405495) (lf 7896161326730020814902) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756520526) (lf 1130507969201946632) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 8264952087519248678956) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 1080966172667363386) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081641) (lf 1130507970812559392) (lf 16712081641) (lf 16712081641)) (node (lf 3473779) (lf 7969930269934786052116) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 8560262109091584475156) (lf 548869)) (node (lf 29140078338053) (lf 98967589650476) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 954868679756546112) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084331) (lf 1130522264463933472) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112160656171140) (lf 835595) (lf 7305793449980110340134) (lf 112160656171140)) (node (lf 97318390292645) (lf 1080958476085936172) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 14227767368) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 1044949470611832912) (lf 1859763) (lf 1859763))) (node (node (lf 10256777027746147745798) (lf 8265060162915189489688) (lf 8560289163674697580624) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1117009263874359380) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 7453232278088559411208) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 100066027552796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1130531058946473992) (lf 15101321431) (lf 15101321431)) (node (lf 3227975) (lf 7453205258689818394636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 837753097467133963) (lf 7453367393773962166294) (lf 1089541)) (node (lf 11611185285) (lf 7822257251347178405932) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 112163071557696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130514568285077542) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 7822194189957278826520) (lf 8560262121186212380714) (lf 5435957257)) (node (lf 7449468971) (lf 8264961099116549947444) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 15033172040) (lf 14698602707) (lf 14698602707)) (node (lf 136356019486902) (lf 6272523563778688778248) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1677910037) (lf 9150566928849641881624) (lf 1677910037) (lf 1677910037)) (node (lf 8120705079) (lf 8855446060660679245876) (lf 8120705079) (lf 8120705079)) (node (lf 123709622509781) (lf 14362165334) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 8560172030501967134728) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084556) (lf 8265006121918684200988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 9150593966940080570422) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 137998105427980) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424597) (lf 8560081960708442816524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 963864884028997643) (lf 8560172040397571784730) (lf 13221601413)) (node (lf 15637733513) (lf 9150449846254446313516) (lf 15637733513) (lf 15637733513)) (node (lf 12249124497688531337228) (lf 981890278997311552) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856716849) (lf 1130512369932877872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 1044939574537420862) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 864790089333997620) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 8265123241897275113548) (lf 121510330671253) (lf 121510330671253)) (node (lf 892989) (lf 7010438362724686807048) (lf 892989) (lf 892989))) (node (node (lf 119307280507029) (lf 7084324429206577840156) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178115550791936065562) (lf 864791188845625398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 9150666047623862812768) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 8560289124092278980616) (lf 3162411) (lf 3162411))) (node (node (lf 53328528777241) (lf 8855392004271011168284) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 864793389882146874) (lf 117111747289283) (lf 117111747289283)) (node (lf 15235326117) (lf 1130500273559961622) (lf 15235326117) (lf 15235326117)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 963872580610506763) (lf 7969759141945038684196) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 954857686116761644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 131954281152576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007735) (lf 1130525565414785092) (lf 1007735) (lf 1007735))) (node (node (lf 99516071190661) (lf 8265006119719660945432) (lf 8191291226307494019142) (lf 99516071190661)) (node (lf 4094074917) (lf 98962892193844) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881991) (lf 136353133035596) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 7305631303900850290696) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 7527082315773431414812) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 100062672257078) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 138002266234954) (lf 15101305045) (lf 15101305045)) (node (lf 3309881) (lf 666609718046916620) (lf 3309881) (lf 3309881))) (node (node (lf 123708011454617) (lf 9150666010240467468316) (lf 123708011454617) (lf 123708011454617)) (node (lf 14362927298) (lf 8265096210403906191418) (lf 14362927298) (lf 14362927298)) (node (lf 108203214782563847118798918) (lf 1130511268944838682) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244399) (lf 7969786154746709934100) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 7010483406417541988374) (lf 548875)) (node (lf 11611185315) (lf 7527091331768779194412) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 105559961960512) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609034) (lf 1130494776941264932) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 139275) (lf 16643981323) (lf 8560226090190170095654) (lf 139275)) (node (lf 130304007577741) (lf 1116987273641803820) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097868) (lf 1080981565829988424) (lf 15034097868) (lf 15034097868)) (node (lf 958549) (lf 1130525566756962392) (lf 958549) (lf 958549))) (node (node (lf 100615582834835) (lf 7896161310237346398232) (lf 1044957166723465310) (lf 100615582834835)) (node (lf 105015642742935) (lf 963869283418030132) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 136353669906516) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 765686710825992200) (lf 3162391) (lf 3162391))) (node (node (lf 10478020867438799912972) (lf 7822257242551085383708) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592289) (lf 963870382661222454) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408201) (lf 6125057699778824273932) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 954846689523597323) (lf 8560181045397803286550) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 837764095804915756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13691871426) (lf 954868681233039424) (lf 13691871426) (lf 13691871426)) (node (lf 15906480301) (lf 137999850258470) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 94568200896536) (lf 7305793463174249873470) (lf 1204243)) (node (lf 1450033) (lf 9150404814656219037748) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 131948912394312) (lf 14698569875) (lf 14698569875)) (node (lf 16712122600) (lf 7674476113383164837896) (lf 16712122600) (lf 16712122600))) (node (node (lf 1677910025) (lf 123155503644696) (lf 1677910025) (lf 1677910025)) (node (lf 8120606745) (lf 1116991671688282164) (lf 8120606745) (lf 8120606745)) (node (lf 123709622509721) (lf 1008926170412744794) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211553) (lf 8191246156226359771144) (lf 3211553) (lf 3211553))) (node (node (lf 1319063) (lf 9150449837458353291292) (lf 1319063) (lf 1319063)) (node (lf 14161584323) (lf 12214648886) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 1130494775867523092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359063) (lf 7969885229540465754124) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 864790088797028363) (lf 6272640670563140157472) (lf 73735)) (node (lf 15637815433) (lf 94564845682732) (lf 15637815433) (lf 15637815433)) (node (lf 112713566560397) (lf 1008911876493148224) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312604388730732592) (lf 138000521347120) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801155093) (lf 819738701910687768) (lf 8191246189211708604484) (lf 46732801155093)) (node (lf 12550840499) (lf 8043645206227906461748) (lf 12550840499) (lf 12550840499)) (node (lf 990909030104334484) (lf 1008918473831350348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1941725) (lf 7674521149379438624776) (lf 1941725) (lf 1941725))) (node (node (lf 88520954912905) (lf 7895981168451274506268) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 8043645207327418089526) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765696389844703002698) (lf 136347495776358) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976674545680) (lf 8855401011470265925660) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 117111747289221) (lf 105565599039546) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906414757) (lf 1130514567211335702) (lf 15906414757) (lf 15906414757)) (node (lf 3490145) (lf 7969687075554907602964) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 12885426187) (lf 855774096536354852) (lf 352267)) (node (lf 11544125602) (lf 8855401020266358947884) (lf 11544125602) (lf 11544125602)) (node (lf 7449747535) (lf 112157031759944) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130525565549002822) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 9150449835259330035736) (lf 8560262136579375169606) (lf 117108525670533)) (node (lf 99517816152213) (lf 12080185396) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 8855401042256591503444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 8191075019440519381000) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 8855247889082935050268) (lf 10537361555) (lf 10537361555)) (node (lf 35738356244527) (lf 7896125297933001785398) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832803997) (lf 1130485978969063432) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 7453160222693544607756) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 6862999537914772619308) (lf 2885984291) (lf 2885984291)) (node (lf 14362927298) (lf 981886980462428218) (lf 14362927298) (lf 14362927298)) (node (lf 66527500755017) (lf 1130522264061280282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408241) (lf 8191237155624174780436) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 8560009908611962896406) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8264961094718503436332) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 12885491776) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1130514568150859812) (lf 1941613) (lf 1941613))) (node (node (lf 385035) (lf 702645109585575960) (lf 8560289140584953397286) (lf 385035)) (node (lf 1062944631225090188) (lf 136350985551916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 119853881704520) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1130531064717836382) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 9150539907251877609496) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 8265123228703135580212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 119861129461846) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 8191210127429340741640) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 8855274910680699322396) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 981884781170737206) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315920) (lf 1130496974353940492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342667) (lf 8560027917512914272268) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 10200743947) (lf 8560226081394077073430) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 864785691287486508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 1130512369530224682) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10134659219) (lf 7822230218754297856024) (lf 8191246185913173721150) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 7527109350565335220276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974708232082422267924) (lf 16107044936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056315) (lf 5682263782215928414216) (lf 2056315) (lf 2056315))) (node (node (lf 2214797333) (lf 1116976278525526040) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058732671000) (lf 12080463924) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 136903762026649) (lf 1080983764853407834) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260709) (lf 8560199052099731406856) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 1008892084880998428) (lf 1564827) (lf 1564827)) (node (lf 15235342531) (lf 9150666024534118629430) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 1130522263658627092) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359067) (lf 8191291194421656813580) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 1080962874132037643) (lf 8191246169420499304480) (lf 1122313)) (node (lf 127555161342088) (lf 11543314476) (lf 127555161342088) (lf 127555161342088)) (node (lf 130306155323533) (lf 123158187999296) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 1130517868430622782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516071190675) (lf 100065759117336) (lf 7969930296323065118788) (lf 99516071190675)) (node (lf 12282388643) (lf 8855301945472603127860) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 112157300408396) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 5903651732698609958920) (lf 3195139) (lf 3195139))) (node (node (lf 720660063086346376) (lf 774704904928591900) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575931) (lf 8855301946572114755638) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675162) (lf 16643981414) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 12953329821) (lf 9150566931048665137180) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 102261695512634) (lf 1630279) (lf 1630279)) (node (lf 129757540286628) (lf 1130531059885998102) (lf 129757540286628) (lf 129757540286628)) (node (lf 3178857) (lf 7969714097152671875092) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42334217805837) (lf 1008918473160097803) (lf 8191291207615796346916) (lf 42334217805837)) (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 13690830920) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 1130522267282505802) (lf 2056439) (lf 2056439))) (node (node (lf 7822122132367603810436) (lf 963853888912949272) (lf 7969930299621600002122) (lf 7822122132367603810436)) (node (lf 12148048020) (lf 8855355988668131672116) (lf 12148048020) (lf 12148048020)) (node (lf 9076798002144061472918) (lf 119860995244116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 7305649318299359805448) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 7084369465202851627036) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179870104240174) (lf 8855355989767643299894) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 53332690034775) (lf 1130494775062216712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 7231817308207136849932) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 7822230229749414133804) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 102261695758394) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598311496) (lf 1130494776672829472) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3506545) (lf 8560181044298291658772) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 8191102048734865047574) (lf 1335443)) (node (lf 1482917) (lf 9150404810258172526636) (lf 1482917) (lf 1482917)) (node (lf 1663051) (lf 918839883945574464) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1130500274633703462) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 85772107743256) (lf 855777395071238186) (lf 3288473613)) (node (lf 4228259887) (lf 7527091336166825705524) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 123152148201544) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 5534653800828964536328) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386017198226) (lf 8855401009271242670104) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362526773) (lf 9150566944242804670516) (lf 4362526773) (lf 4362526773)) (node (lf 53332287234073) (lf 123159664394326) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277083) (lf 7453367386077380771848) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682645) (lf 7527136358968959959068) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115624206496) (lf 119858981978166) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025212121) (lf 1130512367516958732) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490125) (lf 7674611223571009454092) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 981870486713761803) (lf 7305631313796454940698) (lf 11074084997)) (node (lf 11208532105) (lf 8043645201829859950636) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 9150548936441364922432) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143398363182) (lf 1130525563669954602) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 810731502655930392) (lf 936853183480332350) (lf 10403111059)) (node (lf 132504104607917) (lf 837768493851426868) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530389) (lf 116561923440716) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 7969660047360073564168) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233353) (lf 136349643374616) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576115739) (lf 7084387493895012302902) (lf 34638576115739) (lf 34638576115739)) (node (lf 9150593986187843240088) (lf 136354072559706) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3227943) (lf 936823496666382344) (lf 3227943) (lf 3227943))) (node (node (lf 1827007) (lf 10469572636) (lf 1827007) (lf 1827007)) (node (lf 1613893) (lf 7527136375461634375738) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1130491477466808342) (lf 1859779) (lf 1859779)) (node (lf 3490139) (lf 972854492708667404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760533807327459983364) (lf 12214255623) (lf 8560226086891635212320) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 918828889097732140) (lf 58827026571307) (lf 58827026571307)) (node (lf 8117504253868195217548) (lf 1080969471202246720) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085497268139327664) (lf 1130531062570352702) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117110136283283) (lf 864774696171208728) (lf 972885279034245188) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 954862082686779444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 1117004865827848268) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 8559982879317617229832) (lf 3285391) (lf 3285391))) (node (node (lf 972865490711134344) (lf 6715425576528734748700) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362575925) (lf 963870381587365942) (lf 4362575925) (lf 4362575925)) (node (lf 15101305051) (lf 136355548954736) (lf 15101305051) (lf 15101305051)) (node (lf 3178809) (lf 7674512144379207122956) (lf 3178809) (lf 3178809))) (node (node (lf 15101075617) (lf 1080949679992913948) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 7896125300132025040954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1130494776270176282) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 7305676346494193844244) (lf 3359083) (lf 3359083)))) (node (node (node (lf 95118293049477) (lf 14227767307) (lf 7969759143044550311974) (lf 95118293049477)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 116555078336584) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056419) (lf 972891876573773904) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 1080947480969412632) (lf 8560262138778398425162) (lf 7822230220957885309060)) (node (lf 4228309015) (lf 8265096207105371308084) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603593) (lf 123159530176596) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 738665113061720072) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 819740900933943324) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 8265096208204882935862) (lf 12953575611) (lf 12953575611)) (node (lf 1576312652513886286) (lf 1130512367248523272) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3547567) (lf 6051252709085342334988) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 810742497772208172) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 12483117114) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974505) (lf 1130511269347491872) (lf 1974505) (lf 1974505)) (node (lf 3506547) (lf 8191291198819703324692) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p33756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc36582930cfe02446fd8de31b8e393423d91e11af600ec044808502fe04ac8e480ab2362392a8e4c05123914786028802d014604a48efc05d0dcb026437286ec8123098c38c91db03de06c40db81bb037e1b2c149827901221b041d0838505f2477a048c6bf012202a405686d91c0a46e470151df854e01bc35f91df1bb636fc70480b500a211ec36c80991c061c1c8af86dd1c021c4426f810aa3bf0e5452451db836206dc0dd81bf0d8238c46f08dc51c7e37e4150806d016a014423d80a901321c1c36e87110742476c1c2471f8fd21c7a36cc2a700de1afc23a860d14ea099c3a486d90e0a02640548ddb0a9638228d8c4550bad46760d883a08e331b048ee42638d961b041318719233a46c414991dd83f209d28d8c2630d8247748ce81b11c1a1c6470d82f9061e3764028812b2362041438786d50dda090c6c4802d014601728d8c0b5036e37ca8cec2632362393c36081bb233a477615d8384a3631c6470d8e2f03da098c13b81b71be601b48ee91b1015206c470651dda34a06fc74c51b1853a014c360809923561c1c1c386dd070a1cfc17c822e8e331c64131828b1c8601bc1468e4f053606fc74c91a50376376402881b11c1a02a404c87030daa1d3c13b91b10569476e17c812b020946c60d88e0d0e32098c14691b0a35f46ac8d291aea3b30e5415a51c7901e1cea38ccda704c6475c0d88e0d013a01ac36587191c860a5c0df81bb036e3a646ec8df30306471c09491d8a38f01448d291c701320a8c11e8e2ea3b309246c447199b4e098c8eb81b11c1a027403582770d821afc14382751c36008c01981b71be6060c03c86f90daa1c640df81bb086a3a646ec8e7d016a152c0b551d78d961b0414a91d58532474e0fa827484c706c41314783901e1e0a8e8c46b00aa026438187070daa1b743d08787091215dc1ef479590221c12131c2632376390c0378e0d037e06ec0db8e991bb237cc8d2812b235202d48e8809d014602ac6d38d891d1a00ec0448437089a115473e8e690a960e9c0b584270e3e1fa43ca51d180a201bc36091c70132097412f8bfea38f02d402891c6a39f01bc14d8395239b02a40e780990dca1cb28e5c6d50dda01728e4c0b50132471e38187050e0e1b5436c86dd0e5a1c6c38881d102d615dc08351c5845e470e38991c18fd21d028dfc10500ba46f6387880f0dd946ee3608270a373113421851b78e2a07c411791b58dc61d0a3f0c8170fc146ce3a180990dc61c2a8d8c3951c9d46be0d98e98a35b07c411751ab856a254604c874f0dcb203c38146df8d7e02b415a874f0daa1c0c04c846908d6466a131c6e50d820e1436586bf0cfe06fc0dd81b7036209c474c8dd91be6390c02880b504c639f421a83ad0ba2175c12583a084c737cc70691a9234a01b436686c10d7e152c53a8a2904c625440b581a7034a1c6c38f804301121b6436f84370e0a1e542138099074e02ac73484551d1946a60bf8181030636ec6d391a7808602128d2c6bf08ee11cc8cdce7322be39f2372c6e5151319dc401c6010d5d1fce32586e78dce1fca372ca89152e1b94375c69515151b9637285ff15291b962f4919b09f61ab440386e50fe2200c3758a5715221864324848715062a2c3e98a57152216f42f383d907fa0fc45398d891cd214bc8cfc04100d12a26365867f0ba617445448a571d3617bc2f886cb233e3624124865b150d467e74d8403228239ca544c67f0d96174c2e88a5515123a6c36585ed1526196c8a082491ce6100c6c4519ba3362a5c0dd919ea34711f422e51a1843e0bc28cfd19d1d2a1a0433b830f1bb21aac74d919f09ea39cc26c8a72a33f1b2c33f83e9075609042eb519d8d0619dc18c519b8cee1ac28ccc56d0991465e29486b08dd31ba4406518d858246328cac1c70b31464e08b8318a3231a542f786ac8317059c0c5518f900a1d6640b8758a31b070c1d044e18d360f64270518b8d461ac28c4c6a10a621ac28c3c0e3230b0b3c17951838f4a205c3e55181893e14ac8bfc56f01ca132a8bec2cf01d60bca8bdc499096945e62b186d0a2ef1c9c3d3c8090f4d45d63d187b790421eda8b9c1e50b7145c6270916f8f461ebe41087ae8eb71b041a7835105b609ba34fc8090eb5138e34f85090206138a8b6c67f226d45ae2b6862b079a11728b4c80710121f328b3c68f09fe125c2595165803200841ea41f783ee07d41a9516386a645860fa826ea2bf0ecc21a515d816e03d21a9c6c106a51dd64078774a2b7053c03451598fd21c4a8abc2cf05e14556350858aa2a715a4231515182aa01a28a7c1510a89453605b80f6a29715a423344f78d822ffa278c4f70cf613c28a4c5ad0da1451e6c0854b1b09451610f85d8a2874504278442d875a10b28a0c3ab07d110b6224842ca27f12a42558689227b0bc489dc229042a009289cc62f0d0244de2b886d0a26b1aec210861b0a9e1b243db91339042204a898c1f904d91d36364874d0fea206a897c62f225b15a4368512b8d7610842a951298946129401246358c6618d404c51278c420ac432751258d7a0b2c1b683570685448e0fc823aa2431aec2bb849d0a9d447e28284812221447630f8440a237446c283850b1819446e604851d186d446688b8b5f0a3a2e3288bc5070a162d8a88acc3f18aa141460a46ad8d1a1ab2889c483090e334a888c3d90831) (ReplayFast.packedGroup 6 0x37f40dc8e5d24aa38cc13a87190046388421a829d1caa01c423991f2a4ab398c23d829b00de47ca928c2751c6549360da9251249a1a0c33b8316a4a31a0c33b8769862e13de1c3876909ed49361cd92158d8249328bdc2e301a648548bd8ddea42b1c6490a524d8ed22f228bdc2e3173208ac1cd82e31bc62e646f286c1249a2e646f286830cee0c543b44d6580a61b048d6822f23ae37825ccc2e3036e48bc6f14b358e7e08ba171c0d305c61a0c33f86770d961b0454882bb070a06ec12e831885c713dc341867f0cee1b2c1718de515220aec3b4825d06291da65da836d18c50b8e0da82e305762a42171cc630d0619dc18b84f705c60db45da42e38d0619dc18b84f71b922cd450d821b0d7e2e646b283570d0619dc35b82f11c2a2aac17582e3065a0cac1a28bb311a21da43588537104213ec5c187a322f52cd6341867706020c7c1938e21047a09141788b3481a7034c27b524f90021cfc8d6524d871a2f22924c03d00d1034e0698bb524921a0c33b923ba476492e33f86cb04ba382a924c0d3249649246f248c18cfe1b2c12ec23d24a5034e925825d1182493406948c1836e06d41808dc88e1b395423a8e6281a706d40db8dc900a209dc33b86c11c42230470a823f03e6090411e8d7d04e61abc7229245025e38cc052827b00ba366c3779243102236d438680b101a60c7c1918c60918306d40db8dc904ee1a0c360820305e206b41388dfd1c6604ac13c827d1c8a366c121924302ae36d417588c0966b1abc59a524d836e493212ed24b04ee37948dd8de123ce06ec12e8dbd0602379417c86c10362376c0df8df1037636f41c28ddf074208f41218ddd1ae2098c23d91e0a49709dc360924b24a2493c13b86c1036a09c417f8dc4a4a3492c1b59251249306d4924525184ee1b04927c2711bc1492e925924f06d62ed49288ddd04f2378c341867f0cee1b2c18a9253848a174a928c36b0d0619dc18a823d1bc60e6c1c68c62a49f492c1b68c63249e0dac1cd823d05fa377a927c6830cfe1b2c1788b370ba618041918d5ca4970dac925836d18c649360d6839ca49706d41b592498d0619dc18b8bb4a48f06d418b40d38d7e1b049218db501a605fc0be80190109490e35f86c12485491635f86c1005200ac6cd8db5248702e40cb817ca4831154044481390261b2291fcde10c1a37aa8a3d1471ae148f63418677247706ec18c523985360a7470e522f855e382a913c47708e6489a6d6cdad0246370290dd22f2436365a91bc6bf1c72457c71b52358d7e10c42268437246700a403d523190021cfa917c27f04f63842916c731245720043784e6d80da39b2914c6bf08ea11e4913ce2722be3892912c051013247b40855223816a39b2910c8210ed139c62ee85e51ce139b60db8dde97570c045d5444d8d7e457c2188d9f089a39b290fc0a9014a35ca90ec4d71a21486e13c8d929cd7389c2f28e6aa433204437d495192a20ada90bc6bf1bbe37ac2f2915f1bd144ce33a86c922661fe290ac6cb240e2a4240cc8190d91484e0228084a42347fc902426780de014c0f891cf04ce1cf44088748a3d747ac39f520f83ca0e82906c5ff0cb5482e0c1809900f64826381880f0df1481e10d8292a40b00ec04251ff8d9a1d1c0348149028a06923a3c6cd007600f40d446e388ea11e473546d58e761d0c36a86e30dda1e2c3a351fb8e0e02623a3c74700c147c640087869c7b39043558e3ca3df014c02a8e24a3af07ac13a51cf83e208c2705c1bb1c1546e635f91b8a2b704840344e0b801206c46ebc6c10d0619dc18c83a107090f961d484df07c91b762f283e081231afc23a84791c92457c723400984c6375c04881b100111b6601e915a8013475c8dd86c107420e1417c830f037e06dc00491cf1b31002636681a7054e01bc8ff827b013e47bc8f8847b00a2002404c87030e0e1b5436e874f0e220adc36c8645072a382c12391fa801301bc13d809f0011480e8af8e6e9baf02448eb91bb04c6365c0d88dd6a4031c440824dd79c62027c03582a10d820e846fc8385061e06fc0db8dc51c7e375c6f051ef9c1237c48f78183128d1b6602886bf020a042400880b509be1b646f4915f1bd547fe6c88d8d1b4a363c0548051025611ec05a91e8a3ef01740018104a3eb01e415a86fb0ea320443a851cf854e01bc36083a11bf60e1404e830f037e06dc6e38e4d1bc6375e095847b03064722048c091008a1c6413186cb0d8206fc0dd81b703620e841c282f9047e090432d91cf1b7e371c6eb839523e9473e8fb847b0742479c02891cf1bf6378c7188d7b025602d415380a323d147f68f68098a39f01448f382a123f604ac1ca91f318ce09dc32280851c8205fc8e751fb80a2376c6b980b5014a04bc8f4d1e9013147e64008710a3ef0e847268e9723de47d63228c66a3e702a41ca91aaa3e336fc6ea80a9072a11ec00451ef872a3822705cdd70256382a8f6c71123d7200438351e98e12456408247578dc61d5a3a3c00707c1002615086bf056a46ac3a7800900a2015436a8dc51b9a1d1c8af82670c1a373a8f3c06d00de37828f2c19d234d478e09388c6a3b7203c38740918d961c641498263037e06ec0db81b123b601bc15380911c2637046ee8df51c3202a423d91b1025647228d8c17f030202140218dac8123098c38c91db054e01bc0d881b70376)) (q (ReplayFast.packedGroup 6 0x19dc340806f00d601c46fc8d971c7248dc8af91b909be13e42da8e3b0b26220212fc71906e249840d681b7009e097c7198df9014604a48df80990e0e1bec4008003240146fe38c82ad1c851bee93081ad0e3237e409480a3009e472a12fd261025e1bec1b89261036e013c12f8003248a041415291fc84bf1bec1b89261009e1afc360825f02fa02bc8df46fb81361bea941c2a50536391212fd1e1036e013c12f86fb25060dc493081ad036e06d402786bf0d0619dc383870910021fa4388810501624aac94c8317173d4aae6c892431b551bee0b180d3035a028c0538e051b2246e49558e0284bf05fc0b180d3009e026c37d825f23bd1bee04d81b7009e01e437d88110e0a4a0e04c82a5054e398a8f0c71906e249840d681b9036e013c72e8e091c7e028c03782a523c202643818707101e20043968711071e4a0a8f0c1b90d7e478473c915f1cde11e474c4371a4c206e40db837105fe39728f0c4751d310dc69308da9035a06dc02786bf0d82478493c8e211bee04a491392ad255e38748dd827504ee007c011817d086a05fc713807106e2204437d80791b2a0a2470f8391053e46aa1b8c7050e5e02641b881cea55f36a4956922724c206b46fb8129036e388493c804f00de0a948ef52ad805200ac6ca92431b5d489e35f9226a3c34a8c8f052ab8c1a38320f9c1f304754aa61c882b8a5270bfc72a51e185f249840db91e105fe4a3635f928d1ca9478638c926102c6034c0db91e10c1a0bfc71951e185f24784949529f85fe398a949c23b03e6386a8f0c0710e3249840d681b71cc6383472182a523c149866d4816301a606d46e187191b8a498417c929f2526373a94fc6bf251b10d4011823aa4cf0fdc1f05261836a06e46ea9289036e37246d48dc30e32371415281ad1b7e028c027806f01321c243f4877923ef0e3c1bc4da9835a06e40db81b5009e36a48fb8dbf1b92375405182a92512498494680990e0e200439f91d78d8246b411791d71b8949860da81b723ee372415481ad1b7e028c6d486830cee08ac18e816301a6013c1cf8dc70722217494751f7835a015c8fb92610146487c6fd52619b5206b40dc81b5009e1afc360929f05524a8493081291b56382492180b91b2205f4035817f254e1d0c3e39266a54f1b048d6822f23ae37e2950c04f0dea1f1c3a1822f002200148df51f79b5206b40dc804f0d824a7c15492a72542382409486f50f8e1d0c8d6822f23ae38fa37ac04f0dea1c548fb52a7a53e0aa46d481ad009e028c04d8d9124860a246d58df9024a02c48d692a5a3860412950d29f055236a402792a10fd21c243a0822f001a0264951c47b23494a8694f82a91b5206d40db86830cee08ac18e816301a606b402792a12532218495182bd17723834318863523d747ac11a52a38d822d148dd8a2104c237e2950cda9036a06dc341867704560c7494e529f9b5206d40db86830cee08ac18e81ad0372013c35f92451bfa3974051812900ba1bcc3f49299173d4a7635f8b9ea537380c8af8e00a5331ccc389804f0d7e1b040948105021202bc2bb817d02fe074294bc09906f21c24948c7e90ef14a1e6fc82871be94a0e02786bf0d8204a408281cf015e4a1a6d4d28302c6034c0d681b7036a013c6df8dc901460aa46d4839f25020e44437928f836a06b46df81b71b920e440dc8dd525121b048d58277237637141308bce9b5306d40dc8dd5251206dc6e482a9035a36fc051816301a6013c35f86c1251a0264381880f0df24a3c6c68029252249846d480b902fa05fc03d8079086e09dc21891bb1b9e4a566e292938c1a3762948c1b5251e363401481b91baa4a240db8dc9055206b46df80a3009e4a348ef51cba3961c0a947c1b50372375494481b71b920aa40d68dbf0146013c94680990e06203c37692431b5200ac09a805ca51b01bc0358dc525170a246c652898d7e11cc23b8dcf22be3732941c1ad036e013c35f86c1060e49146fe80a30252017437686ef101e2044381870f0df64a0c04b829d0546391471991bb051209d413b8d9b003e01e4943c17f02f94a0e0db81ad1bfa04a405181b91cba013c35f92831b6a02c408384df1ca6457c72a8071250b11cc04c5283836e06b46fe80a30372397402786bf0d82490c05c8d9b02fa01ac0bf809908e611b423b92351ca94a0672283071b8d49fe27b8bc88f2b005c04c87950dad49f63608e1323a638c293dd27b1be50a1e0fa8286a4f70d04721478d8efa1e32144c6c1051209c2904d209013149e605181ad1bed49de05980b11bbe06d46e152759c620d0472242878d820a1c1395261824a4982703d22d039d374e7038dd2a4e3013c04d9270a4e7028c04d8dfb1bea484c6c8527180f2017c937d22b0df949b605a81048aa312742bb8550a4d701bc1325269835a06aa933c70b0e020264236847308ee48d4701476b902e1daa932c04f0146073c0829263a3f21cc2930c1351b7d497e0db8316a4bb1a0c33b8314a4b71f1c3805213851a484a92cc1e70b711d2e3a580170f8e1b8292bc6c9100a205c40a5255803200ec0d5817c9c0f381c6df813f1add381e098812d1ae5374e6e98e070252360a374c6e90f551ee640b87b8900f2024403524d8e1602628bdcde5036a37223d2c8170f492e6607182f281a71afc36080d305c62e648bd81b5249a39146e48051035a) (ReplayFast.packedGroup 6 0x15ec59a81c11b52393405292a1024a36e45a2834102ce38fc4c3827504e206740fa82989b530c1c3608b4500da0aa402786c10682059c71f827504e20a240f582771b4a08bc04d802900f2496c3a14b35860e0aa4080804f00ae06cc59a8dd31b5e49b259ac1b3016a01b402786bf1b52380459a8e050b46162c269810b1b5f1c4c3f48741254d2cd60d9804f014e11ac59a4da9836601b402786bf22be139c701858b0846168c70280a7166b026438388010e7e4a9a2bdcdf10366376a2bcc4f7060e4a74154857904be013c4308b3509be15ec6f48da901321c1c400873f1ac92cd643085750202097c02786bf0cee1a045c984f922be37ac2398da901324894383801110022cd26d4c6bf22be097c052809b1bc6363c144871da47e37ca2bcc36b0202097c2ba81c1253a01b405a870f02ce261c0ea81d911ae2ea42bb8579244a016c5b6470f8d822d12145c0650202097c35f86830cee1b043408ddf1bee06c40d9831d1c4238ac14586fb0a96389c8af84351c4a13e401184df04ea38741a08bec8df71afc360929d06da2fca1b8c6bf18990a2e0328df7036638ac08081b11c421a0c33b831d04be377c35f86c10d020a2c70e8341168a2f3c5f981db0a962374713810322be13e45f6428b80ca37dc0d98e2b020206c471086830cee0c7412f8ddf0d7e1b0413a8023086a389c2a582ff173d019612f86c1014604a4032828b037e0dc46ef8e6d1c561bec38782f9070a38bc15d92270d8209c470e82a7239205fc0c081831b5e469c6ca470f8df601941458371037e38ac91392231cda097c6ef81290146013c93692650e26060c3f48d950e120a2404c8e1d054e38ba37dc28b038604046eb43718602472c8f081290146013c03680b524da499438787130306203c3f486ed0e120e9c1b88da8874f013c92243718252028c37d8d93050e46fc6cb428b80ca04a4051825f009e0dc414591e1074e379472280b524da4994387817f0306203c9198d9b0dda017c909802d1c290e9e1b8828b0252028c15492a085170dc40e1810104be070403281290146013c6ef8e21016a49b41d392650e2236540bf8181100236bc3bb91a70516387415286e586820dca1b8c30106e10a2e13b804f05120a2c70f8e0f053e00b415a805d0da748ac3a943a784be377c03680650252028c02786c10306073c1b7873306821fa470e86ff04e209dc014807886df02d4036871d02d1019609480a30202097c02786c1070e0dbc17c838524520c1c6f2806d24c248cc92883a71cae1b4c0138029005a00bc6cd8e151ca2021c909844f2502395414e84690dca0192369c25f1bca02d403681290146013c35f805f0dda203c369870f002e041c1d184d3086a39541d483e71ca50e9e919825f1bca02d403681c30202070409480a3009e1afc93b805f0dda203c369870f002e041c1d184d3086a162c72a858d074d49de0138029005e366c94c8e50874f097c6f2806d0146013c02f86ed0de2203c40086d30e62005c0e883a7255e3942928c6c103d607c492852338386040412f81c10d7e49dc72b92331ca20fdc2068e531cb6139c2d1858aa4ef0ff420992ad1ca6139c72d523384be379405a806d038604040e081290146013c93b81070e1e203c37c872d255e07442c6848f086e11549198d9aa55f06040c18db51b36010c94cc455010d49de35f84d30b16168c72d84d924f2394a930c25f0d820be41c283071bca02d40e18101038204a4051804f0d7e05fc93b81d10e622004378871124c2041c269858b255a395c2d18e5b09b2103494c52ad87fa102494cce531ca249e61d583e6a4ef1b340e1825f034e1b0417c8385060e379405a8101038204a402786bf0b1a162c26981070e1e203c376926124ee396c2738e5307ee0ff47288e5708aa123a93bc58d0b2a395c206848f08aa3942930c129014648e602780648e3b1afc38e871b10022044388872f020e0744269858d0b1548a61c386c106de0be41c2837185fe38821b7c1290146097c027836f06e2377c036926d0e1e1c4c40787e90dda1c2491480992472383c922c02d00b948e6051804f00ba009c0148d952426021470f828b247148060149200a45348a4717437186e2472e09480a304be4a841558df286e347841b881290146013c936870f101e1bb48e58d99005201728f0c12901460a7495051cb809e04a4936870f101e1bb405191cb25420174155802d23c148060c18078a3c3390c1438e1aa39704a405191bf85464a826d4d27d05460264048c0911c9d0dbe1b786cd0386097c0d38371809e04a41b8926d0e1e203c37686fb8252028c02792a100ba0a7415182ab005a49f41448e4286e304a4051825f25420a741518de3051237821b7c6cd0386097c0d3817f0252028c080804f0d7e377c03680b524da1c3c3898711101e1fa440086ed0e121c740b4816b06de389c8af84312372113c7128e291c460ff4017805e86df01b434186770a9638ac0df831d1c4213dc1b784230131097e35f86830cee1b040da81b7037206b46d4926106e2097c18e92791c4238ac6fb92ad255e38748dd827504ee007c011817d086a05fc71380710df60e4494e8e1f25320a243f48d950dfe01e237dc129255a49e40e792650e6649dc3f48daf0dfe490c03c8d9484bf49840d681b9036a1c648f086fb2546097a37dc6cd0d7e))) (q (q (ReplayFast.packedGroup 6 0xe7c145842900da026438388010f0e0c2426d8df71c42389c26e8e1e8a930e4462644db89b606ec0d7839f0d7e1b040f581ed24a209d493e8df91c7213761c8854b1899136e23d804f00da026438487e90f8a1c1c400873f037606bc1cf8701045e179417c854909b61374701854b0df5152623d86c11caa394c719854b04ea008c1f784d30b01136e26e839109b61bea26ec06d08f61afc6268dd309b7152c724442980b206ec0d7839f08f6097c3608ddf1bca376c6f18de1072209d443781eb1ba50a2e02c81bb035e0cfc1cf847b04be01bc1458ddf1bca376c6f181f10722374a19fc47b0af2097c02786bf067e034c6ef842923ce378491f80990c1a457c21a8707242e37a41d183ad1002379c3c392668853097c02786c104ea0a2401181eb1b1e01ac38085e507d237a219fc47b0af201640d7804f0d8201b404c87030e0e1c2440788010fd21bb43c3873f0f8a0a2c184833f1bee380c6fc92870a9609d41d38581003e4a9c09084d305f2047a19fc47b0af2013c03680990e0e20043c3828b06121c243f487c50e06203c37686f90d820cfc214854b1c7209c4144827724023682214c57900b206bc2c0857f09a610a41f68e368853097c36686bf05120a1c0d389d9038e060c1d38d92867f11ec2bc804f00da026438388010f0e0a2c18487090fd21f1438288110f2601640dd86bf0d6e1b042a48d611c42389c2a583a908522fcc2c08d350b7a181419f833d09ba136c899454988f6013c03680990e0e200439f86c10bca122413a81eb0461122635f8e390a9634d2184c04f0d7e1b0420f843500460e8c1d682751c6a38742449236851711ec2bc804f00da026438487e90ef21c1c400873f0f0e1c0c40786f900b206bc0dd86bf0516457c2188435086e0e8c18483ad08fa46e42a4860b0c0e367c0c192348c1701b47118d95005e060c03d4607809e17948e74549809e37dc7008dff0913179493343098d7e01640dd81af08f6013c03680990e121fa43bc828b086a0e8c8af870710021e1c1848df71c0a38041fe86dc8613019402c81af0d9a16d435f81bb08f6013c03680990e121fa43bc828b086210dc8af8703101e1e8437c86c106120d041bb8bfb17ea072c2c992350bca38a2184ce571ca6164c1fe848885171afc14583090c763952184c6bf0d6e1b041a0837717e60dec5ff838b0a96152430586071c4e359c184830322650a2e35f86c1051637f2387c60d17dd15e602c81af0376019412f86bf0d82028c052809b014e376c6fe8e091c1a37ec6c88e05051246e46fc828b9c060d04306854b17dd0166032805904be013c3608dbd1b863754036857925120a2c6e2827500463764155870f0e02029404d928b1b8d1c3e2f283e91b991c068d98230851701646ec80591b860a8c0328dd52512097c6de86bf0516373c31dc54b0c1a34ea145c579009e1afc8af84351b9a0e8c1d685e51b960fdc1f0878b0f8e1d0c118406580b206f40df8dc9036636fc1c78059037a370c2bc825f1b7a01b40df8dc9055206cc6df80a30d0619dc18e804f0d7e0194118863b1b8e37642f28dcd22be373c23a80990e061c1440788110df21d241458dc506821834134463b8af2097c6de806d1b920abc1cf92151bb218ec6e945798d8207ac0f882751b8901960278059037a06fc6e4825f1b7a370c0d98dbf0146019403682a90d0619dc18e87430e761f1c407870b0e9e15e4940839f0572485431a8dd88af306f402c825f1b7a370c0df8dc905521d0c3e3873f10021ddc380828b1b8a0d041bb428b84be06f46de806d036636fc05186c104e20a2413b92011b19019603682a90d7e1b048eb87430e7e1f1c400870b0eee02641b983411b8a09d401184351b9e11d46ec4059809e1a0c33b810100ca0a2c2bc871306d60aa4183831d1aca01648d7809b0e1e06cc59a92a71b221cfc14488011bf21ddc372470f86d6040412f81c1060e0aa402786c10e1e0d046d7822f03d607b413a927d1c22365c90981d716b146be18382a9025e4a826ebc6bf08ea11e494d405980ca0a2c2bc8713060e0404341867706d60c746b2804f055e029402c8b351bae3a6259ac3071aca0dac0d9839f06e22cd45aa4dd780da0aa43608dd71c7e39b61a08b449baf1afc360827504e2008c13b8435235611d473c4059809e0aa418380a51aca01b412f80590e1e375c23d92969baf1b048d7927b04ee09c26b2c2a904be35946d7c73f10021ddc1bc471384be1c4c6f28065051604043418677063a36e46d78da89ba70aac02780a501321c0c383880f10021d3c39f82b9046218c4631471380ca36e46d4828b03621c4c12f8ddb06020162390c2751bf115e6032825f0af236e43908de50362376a6dcc1b3037e37f2390c10100ca15e46d4838705161a0c33b8721063a36be1808dae8ff7205c3fd86749b5f494405a804f0d7e36bc11787430f8e1c5408584df1ca6457c72a854b173d36be1558e628e430a2c03286c103620e1417c80590e270aac7064059809e02d43898e030a9611cc0368057254e1d0c3e3870b0dc21c54390809924da042c0b5921f00b2134c26f817f1c0249cc0f683e70746005a389c6bf0d82457c21a8e010046137c13a810b1bf21c4c15191c1235936a672e81b11c1115e614580650202097c34186770d961b041b582a9060e0c7494e84f70af2) (ReplayFast.packedGroup 6 0xbf4713425d84f6137202dc6c104ea008c02cc6bf0869002612f80090136029c02c8d8f1bda46e430540598012029c04d86bf0d8209740d881b304d2113415b805b00b2397473c8e9906821c3a02cc2b70d7e1b045f9805b0012029c13482b70136113412e81b3036206bc35f86770d020d046e48e631caa183402c84f3243a396a02cc25d0362016400480a5014e09a402d83411cc6026c2268e550c1a366c72b871924ea0adc35f85af192e123c24984550cae39442078e5e80b7016413487191c6e0fb402c80090e3209740d98e3f035e371405a82b7012a013c35f84d30b021f0c64e880100b61c4408342b78012026c0538269089a09740d981b1035e016438c86770d821a0437886e30e760d0415b8e790afe13cc73b84d717d915fe134825d0366016400480a50136029c0d886f1089a0adc6d08e751c921c6437183410d8216bc5ed848f0926115432b8e65081e39ea15bc26904ba06cc02c80090136029c37c87190dc606c43788341035e1cec34186770d82152c30682b71d1e04c446c81db0ed22f2215bc009014e06cc742809b1b4a029472686c10b5e2f5c247849308aa195c733840f1d2d09a612e81b3036206bc00480a70136016438c86bf0d8209a415b857f0dbf0d045f946339d32137c6ec457f8d0219dc1eb84f90d7e39746e48e631cae366c26f91b90dbe344215bc6810cee0f5c27c86bf1b8a38fc26f8d1684d31a0412e81b30cee06bc1eb84f903620024053809b014a016438c87210e7615fc1a082b70c66152c1348e4c856f0adc6d291b91d090ade36082b68c6718cc73c426980b21c64004809b014e09740d98721036215fc1a081af0e7602d4049825f23ce0ea42a58e990c1a09a411e8e188aff397472b8d9b0a9615fa39dc7131b1a46e46e847219c7e365c71d854b237238e212ec009014a028c02c867f0d9609746fd4269809e00b40f7874b04d11c761a086c1067d1c4e6ea854b1b9d1be674c854b0df11b6e40086da8013016446080088df31afc8cd46f18d7e394c72e915f0a963952371d2370a9638fa36fc60d1ca91b7604c8703101e1bb4030463b809e04a408346338d0215d433b83d709f21afc3608bf317da152c26f8dce8c17016438c825f06ef1c74069430b8d7e152c4ec4091875a1742032cdb91b51002602c806501220024722409180ca024402c871900ca38c412f8de306821afc360830b1c8e457c7248e4f067f18345ff430b84be016438c91e700ca38c4152804f01321c243f4877904be01946f180590e3238c41a0830b1bf61c6471882a506820e3c1bb430b87ae19dc3608681035e06cc6e384f91c9a0ade26f8bec80cb0adc12f80590e32479c35f800909b6019419f80590e32002426d82b704be1b04305830b0c66376c6fc839f0c6b0d045e7430b88ea0c2a319c25f00b21c648f3800909b6013c04c87090fd21de40d7833f06ee18cc6e283411b7918ce12f80590e32479c00484db009e026438487e90ef20cfc17f83788c17097c02c871923ce013c706927b035e06cc6ec8e99234a026438487e90ef24a7c1b9442984f20ad219fc25f00b20adc004871909b60e3419f430b8d7e375c23d8428860b0c2c1829132885311e40d98428867f1c648f386bf00cb36e46fe8de51cc638cc72e81af1b9202d431d80650d7e3954946915f05f2394c26f9224856f0e5402c800903860e7c15b833f0e32136c12f91e7009e1afc36586c10c66182c6f98e4324f613745e18bc9052a46ac36f84231d1a46e473e460b84be016438c91e7009e182a319c25f00b21c648f3804f1cc6182e8d5863318c50cfe02c8719067e398c719864504f2397c1208e14867f0ac463182b10d822f3c12f80590e32479c027927b04c218d432287031c8209044078e110dda04f492242b780b20adc00481c3073e0e5463342b78386016438c86cb067e002432d839f09b60adc12082928af31b8c73984711cf90ade09e82b686df39740de8dc8856f19040e1825f00b21c648f386cd056e182c1b781bd00e600a40d386dd04f615e46f28dc92466060c93846dd8d9a070c12f8073034e016438c8de11c66060c1c889b0856f013c016805d0de220043a982b7255209e4719436f80b21c6412f804f0c1606f436e8dc11c2a37746c991b11c220d041b746dd84820162305c2411c31181e38180988aff46e472a45798722292226ec3910682288a19fd2a30c82097c02c871923ce013c705833f09b74a0c14f8e32867f0264381880f0e9e0e5415c43098d8207ac0f8872080cb1afc23984771caa457c729405980b206ec032828b85160aac1568e20851738bc1548e6280cb15e402c81af0376019412f804f0d820a2c7178df31c1a398c74c91a500da0264381880f0dda0c24721827503ea386c09e83a68613097c6f9806d009e469404c870510221d2438d86bf068207c41328277235205a40b680130006152c73e915f086210d47398437075a482c7348da707ee46e48e88e8c851715e402c81bb00ca097c35f828b1c5639746f883091c7e0d0419f847508f210a69018e78867f0c2471f81f104be37c4036804f0d7e02643828707102220043a4878704d2183473c915f086a39bc1d183ad0bca499c733430984be37c4036804f0d7e1b0413a802303d610d473c84750e0217941f48e6e851715e402c81af0376013c35f847b067e)) (q (ReplayFast.packedGroup 6 0x13de02991aa87171a0c33b831d06e215343608e1f1ac64a045ac838b09ee44d45a2837102ce261c0418b7a84cb1a0c33b831d073e15fc36082650a9237dc6fc8e0d1b7e0c1c2f1454986e201b41c880a9242a108c94a805101321c243f487790a9218341408e1c8a9338bc72183070dc909963608c9724ea49fa0b4c06502d209942bc43898c1a3a62185c0091b02380c03686bf0d824a8c04c8c4d179e1c0c0b3880f13621cb43a3915b039d0a061838b5884cb01941cf82650a920e24185803b0af61bec03680a900a615fc23a80990e06203c3a7872d02da0e442a6828100d204840e992a90b1a17863208492850311d4029806d1d0a191c140457b82da3a622a4c0090d7e35cc8a3854884cb0e7c36681a704ca0e260b68e0884cb0e440b682651b490c0e36586c123aa09c2132c1831361097600486c11b1235e46b9860d068217820b4c065073e0c0c132825d071215fc0b48d651c550996132830a860701941cf8e1d04ca0c0a244c709013109960298065073e15fc03686c104ba12241a085790df6152c704839101522f2421180990e121fa43bc82648af305b4726448980e611f439086fa84bb1b3436586c1052a069c24483410af215ec2a58e0904ba36922bdc6bf0d822f0c514839104f636422bcc6bf0d8237ec6cc8e4d0306152c4c844898d7e38c46cb8df91c7e060c1c8854b13490e2600486bf0d8235e46bd8d73228e0d0446c430b82da38aa132c2fd0dc905b62a586fa82d3014c0368303068207c4185870510221c6c3a4826504ee4814908817f02da05a405a871286170c2c7258e051d0a02a4942430b88d2026405680ab1bf50c0e36685b50d7e38c46fc8e3f1c760e442a585931885019600486830cee1b0434080651bca37ac6b88ddf00e2014c15483771be60a1c144827104ea11d46ee8d8f04ee006c019830300fa02742bd8ddb0aea06bc8a8831d1b7a37bc279830709ae2e4a181c437087637b415e849080cb1b04032830306160e24719430b86060adc7108e55001235f403286830cee1834185831d1b92093c72f85dd17550c2e15b8e21001235f41eb86bf037a1bc41278e5f0bba34ca181c0650d0619dc360830b1c4e122418e8dcf060e0c0c1c48e3889130c2c36681af24ba380c24483411c720a246d081a70306097c4c344898d82097c5a2430b80ca1b041c486830cee0c2c18e860b07cb093c124867f0d96174a1c4c275067f008c1f4430b80ca0f5c36081af037a0cfc8ff836f003600ec13a830a86df01a408a83ec86170c2c1a086df0d82152c37c8e091b4a18340c189948617365c6fc830b1c7d0cfe00486cd228e36146b986df1af20a240d3830b1ad50c0e3608e6c84d3014c18387a080cb01b48f78579051609a472a8e21056e394c92883a90bca0c0c6e480b5067e1834719873f050e385401980170dae2044382878501320f9404e8064867f0c0c6e486830cee0c7471082b71ca617945d543039c420adc72985e50d9a1afc08081af06de37f42a58b350c1a38cc39f82890306069c4ea42698cee1a0c1818e271cfa39ac5c58e7d1cd61b3435f81af04d234d41a081671c72278414481a686070a2c33b857923de01b436686830d822f5c18e833f03661224181825b050e0a241388275034e09dc0f583890c6638946e18df70ed2383c1d480b5030600cc04e80170db601e2319c3071b9a36fc6c685e5013a1c021c4c0090c660e247128d770bb6093c71643898c660e241278e708c671afc3608b41172e059c4bf4389801235fc6b58d730bca060c4bf43038d82182c37e824f0606389470e8e2d068218341c4448980121b3435f86c11b1238bc6ec8e73049e0c1c74d85df16822e5c93d81670512069c4bf433f8d0619dc5eb831d0d820cfc3a58489049e18cc1384bd78cee1a0c0d781bd0e96093c18a839d06e2152c71582fd1b292e2e18e8bd686070c1c18183411b891bf63608bf70bc70d042f1460b801235e41a0860a8913122471f46338c66364c37e46338d7e18cc7178e251c5638b42a585db172d18ce340867709f21afc6ca8b97171639c43198e729b2b152c74c8e71175d1d2e00486bf1aee36246bf91470e951bf615d83708db71b6c37e407da41201f26b4c2fd1ad1364e2a58713060e38aa6b4c2ff1b850c0e36083071b9a376494a83028c1700243608d771ade182c6c44bf79c6e2fdc5d7433f86821b0419f8d651d31359e92787769acb152c36f44899c6e2fdc2444d11809e477a64bce491c62183472745a58b4a13d226dd28309b638c25f7cbf717dd2f5e5eb8dce97ef390c2f28e1c97df38746e28bd7860e2eba3c1c7830dd92cd671082b70d7e394c2f28d3291b30e445e146fba4ba0e6c1b8c6fb06e123061c883708f8b1afc69e47c3a4c6074a36fc6bf0d821b7a3d0d1eb01311e4e15191ac8617060c1854787809e0264381880f0dda018400287008ed338741448d948e97179469a473f9b360a24719473b813247b4083470f9cae168c72d46e38a4e0f52305c3070bc718345a145e187222f2226ec06d09b9160618392a08aff0a7c1548e1e89bb02d418392248713176c5fb43038bca2fda140c2ad01321c1c400873f0e06203c3a78d690d6e1b0415c8951071209dc13981eb03ea1c041178e190bc617841818281226511363188cb2856f098c73142699cfa1b047358bfa84bf) (q (ReplayFast.packedGroup 6 0x1b42131ce0700b9097e14f80a907220ad203ec2fd00f909763a8874882db014c183926c82d316bc24940d38f8e1dea03ec2a900a6359c372406586024a8201bc017036e005c3608169070a019435f80371a7600dc0698017037609740df836b0e26152c6d48e2b1c7e04ac1518301236e49b201bc017037e01f401b837680fb005c0b486c1070a1afc03e40378a9600da03ec2c100f905a691e801681331df43cb407d84c609943e24065857646ea00bc01702d239241cd86830cee01940da83171b9e4a4c19e8e54802f01940d6806502c61a0c33b81b5062e034c0b4839b002e37f4722807d1c421c64143407d872a058c8bd805100e2034c35f86c106020a745a78b3f084647cc13b8261237638ca00bc06502d205b403881630d0619dc0da831701a60e6c36583710846108400b8719047e136c149828104be01f46fa8df9071a0bfc13c8a0a80fb014426d81630d0619dc0da831701a60e6c03e92430131097e3608dfb1c620bfc12f409980a20bfc04c428180e206d46df8dc7052a0e4415b401780ca058c3418677036a0c5c069816907360dc4211816d00e21b0412e8d690afe005c12682e3060a0a0414591d301310a2e6fb8dab254e02c409392a481331b0405483912356026459f870704c220046d8871105150a06341867700ca06d418b81690736490c1818280860b37ec1c78b5885c706d46df8dc701524a3a00bc39f036a09743418677063a05b4038816301a615fc1b88423084a108414a82e31bf637dc6fa830706124a9c3a187c70e161b8404c809f255602c400b42e38afe06d412e807d24860b8c0548391013246ac3818277101e46ec902872d02fe0c1203ec30b060601f41c8921b235501f66cc8e131c6209f4019807c860b073c0918dad04f236c2171c25d1c3e36cc709928103da47141454295836a36fc6e38dc101520e448d5827704f246ec6e2416d80e2058c06981b5001235f46bd8d6f035a0a7c028839f243e35cc14a8391237609dc0b691aa856f1c6494a886c852b01c40da80091af6487c6b78d7300a20e4414a8d6d0162048c0dc8d8508e602643818707101e2004396871103a6041408382f90aee0dc214ac0091af235ec36592431ad60a5413d8a48851702c4091810482d301940b1816905c6090c0b48719001236046bc860d1b1100de1c48e3e802f00dc00b416980ca06b40b442898d8209d20b4c065036a09740b180d3001205a46be8e551c4237f40388249049e385472f81ed050e096c39f809d05160adc38685dd0e010a1e719860d056d05a603281b50d0619dc18e83e502d10a0633b86af050e058c06981b50d9a1a040dc806902a613cc2d983ed05020c143068e031cf60a2473b43058cee1abc7068e9b1d2a0a261c786ab22290a1e01e86cd0d7e1b0492a428197de38da12fc38f167e0984505425d80a2014c6e1416982c6034c0da80090d7e35dc6c08d731ade014c1548071060e362423a860d1af246ec143828904ee35d46b5809d006601f42108b9e80cb002436580650e3205a46f28d711bc209746f1823f07363774149838d04f2292212ec16900ca00241218d7082d3019438c80090d7e1a0c33b86cb04ba05a46be8e551c66097c7228247047e1abc1cd8e1505260bc413c82810a9606cc72e428193f629e41968a3e84bf002412f416984ba019438c86770d9605a427b8341060a091c11f86af07360a4c2a481b3050115263608e490a9a385a140c68305e20d042a482810d8238642a6c38d04f2288a2a4ce4d0503152c140430584ba019438c81b3060913de032871902d2136c12e91e700121a0c33b86cb1af238c471c8247047e1abc1cd82931c220bc41c684f7007647946d882eb15b2454471e44f78d7e365c90d809f152228fc422842323550a0635f86c117862fc41968ab884bb019438c828104ba395471982b70c1a0adc38c8e331c8a00246be86cb048e08fc32d8e5f1c2a0a4c322827915190976140839f00ca1c64360825d1c92380c71c83910c690e2e08780c684bb0194140839f04ba19fc3658247047e174a185c0a9013a366212ec719001209746bd428180ca002412f816980ca00240b4806504861c640048d890e3a35e212fc2431af905a61218d8080cb05a46ef80651bca378c341867707360c2a0b6c423118105a603281691caa097c0d980091afa388435f86830cee39742a5816d062a0e6c12686d91c2a0bc46da82eb154a2b3c18083251b92052445d425f82d238840328e45053a014c0368dfd01520adc38680990e06203c396874f04be0e5415c86410c8e395c249858d0e1e05040e9425f9bfa01b472280a91c42014c14e870d01321c0c407874f056e0e7c72a80091afa1afc72e854b02da093470a81ed072a1c0415c8631188d05b615b8e450d96196c72f86450f8905a60b481b300ca1a0c33b828102da392418a825f067905b614080650d0619dc2bc816d1c560c2e18a838d05fa2d62182c0091af2451c36f428180ca0e6a132c6311a6905a6032857f0d0619dc1cf81691c4e39247018053072202a41858e79037a0c741408dce82d301941cf86830cee1b040b48575037a0c74132827106060c146fb8dfb1b7e0c1c19ec38d16b10c1613b86830cee0c741b8854d0afe01b435b86c107160e44054921508461524304860509ee35846e18b59060a0cf45e745499c5e) (ReplayFast.packedGroup 6 0x408418090829c0f370c2cc4e058a5a35ba701c1e702b538061608dff83ce0e822aac5550df212ca6fec421224137ee2b884629bf303ac5f74df78d0e0bc26fac5670a4e2e5a6f9c4210a9d37c628a8def893212d26f6c4970a0612d26f4c7050f59379e2ab86e70c911fce3f98556902f205c30843438d7a0d6c1a14de58aae1b9c3264de38d7a0d0a6efc2490741377625383e49bb71ba425a4dd9830e06047bd4845908a20626ebcd71096537560c28f8a9ba7011c0444dd1822e127c264914109e90d0e30e8261068507f60fe81ff0d151cee05a873a9b9f0aa48fd4dcd81ce0bda276c1f504d90ede25484ed076e1a2a6e5c4a71181372621d84391eb1371e373880a8fa31f441ef41319ec204c47a44dc5809203ea6e1c6fd0ab502c605880b51e95370676a860d1d991cee028873a84bb0a6c15a825d24d536fe2eb862b0c5a02326dec4790bb60f826dcc647057136d627383ec9b6747f4084428f851e02226d8c19f0da136be1be82d5069936b62b88083035536ae5628365146936a629c86b49b4f079c2b38d809b4b079c6cb4da1931e0d8c5e04d9b892e13f425a4d9983c2365e15d83a09b2b19f41794d938ace1b426c8c5670991363e351880081ff129c21240f981fe006407c4d8d844a0bc26c4c6850ba1361e25084c89b0b0ecc1f44d838c5a1b426c0c5b31aff06fc1ce4d7d8c4a197a6bdc5570dce193a6bcc047089e35de1d683d49aeb17f435a4d738d0e175a6b8c6f90ab535be35086b09adb158425084ca9ad71e942594d698942133a6b3c22505e9359616782f49ac7089417b4d61879a133a309c61d10261b243094d33822e325e35284f897ef1a9418b4bf18582196a266c49f09992fbe10f82f697af174c33f86d0979f155c370861497571a142e985d1009a0ebc1ea4b97893e132a5c5c2cd05e92d061e685d6966b1a9408b831695731b043684a3f8abe28a635f86d093ab07941ce49a58b7e17424c8c7cb0b2d236635281170a5613ca460c177084922ee2e0802490db01b403887e509321eec422c7a70969208616083a0903f08948ab481d8ac6099240dc0ef099d1efe2e087be902f1b24409481589420e22408c6250da1203e068818c90130afc1d048018bfa1aba3ffc34724421c923fec813059248841a347f9a4ae1ab23fac2c9068d1fa6038806b0fd11f8e40387e28fd70aec1cd47e9890a110a3f2c4990aa51f7e029878b23e246d48fd800d04611cbe2b183e48aa31b7c2a84079839e1cbc03c47dd808e021a1a0c34106f51f6e2188435075a452a3c1c3e10f0601823ecc02f014a103c03047d5853e0e4492680d306e51f4e2b581aa8fa31e0c02f47cf8f9e3ba404d8f868f9f028c04e8eac8f9300ec04347c78c5e11923e2c2ff02091efe2df80248f6b0c1c08247b3894e157c2c183888f57135c08547a18ade1b423cfc3b7076a1a2a3cec30702da470c11747998e6a0f523cbc49f09911e4e33c86ae8f230b3417847818ae209923bfc029081210fc02f926f00f506860d086d08efb0c040824549860215223bdc57f0e6d195632a86d08ef3026c014805c8ee715b4368476981ee03fc05d82f08ecf0e941ef47658c4e1b423b1c04d07a91cbe90c872e8ea3006403443438ea20d0a0e8d22d03a11d0e3a185488ebb0c0427b46518ca21b423a8d22110251d2e27383e68e930eac1ea474789be042a3a1c7410afe0cca39fc3010a92470c27b402b8056098a39ac3b1075e1a2a399c05d237a13da395c55b0dfa165a38dc09f006609fc38d47298de2156a390c499078612ca01fc03f00d10c6e09484f686270c4c33e831a8e3b1aac19b471b80d647d2380c0530e011b5602a86d48e270a7c95444dd85521372133c2a304cd0026004914680c3013c030405d809e0172031c04f00c5017e027805e8c271ae430946158d721852308c6b90c21183e35c860e8a9f1aec2a7422f80a608ba0b5c06d02d50f8602a83e080f301ac03c43df80aa0f7a1f1c05507c508ce0298232846f014c11b423180a608c211ac0530469042e028810a820f0144083410980a20422213c071084d01ee035807a8e23121488e42ed8d220bb225bc68f096d12ee34784ba89731a3c25c44b58d1e12d21a1c6bd0685154e35d8552868f1af41a343458d7a0d12259c68f09651c3e40487b28ab3205c2ac470d902e1e62385c8010fb11c2640087628c0f203c30347078efe1dca382c77f0eb91c0e3bf872a8dfb1f443e746fb8fa21efa37cc7d10f551bc63e8879e8dcb1f4439446e18fea1f9236fc7f50fa91b6e3fa879c8daf1fd43c8454d90421532364c8210fbd1ade41087d28ceb1df43f546358efa1f72319c77d0f91182e3be87b48c131df43c046058f8e1f6a2f1c7c70ecd15fe3f487648af71fa4399457990221cd22aec81f0d91156e40e86c88ab32054364455790361b222aac7ff0ce915463fe86748a9b1fe433a42638146013c131454980a61e4a27bc0b5020b014408244db8d76154223ac6a1232d0d3e360834e884b1afc2ab44238d7e15621f2c6bf0ab50e2635f855486ab1b041aa43518d820d421a6c6c106990dde35f855c806f107c01b437187660f9a19ec04122a10c2e0048d88861300246c243058012360a181c0091b010b8e0048d7a856f00246bc4295801235b2145c0091af90a1e0048d86850300ec03442658c56))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc2471c32d065e238a93bc32d06462d2a93ac32f065a23c2939c32f065a23b25a7c323169d49c6634832b127d49be15d8298a4db0cac49b526b8436175a921c32715a52f3e565832715412a969218ad08cdf0c9c55246658ae22ae2331c6a109dd154e33786630cca18543de85528cdf204c5e787b70cdd499e33b86d081230eec048526592da0d8c5695263865a305a930c5130a2e329a92ec5130a2e328292dc32d18c549562f58e389947144c28b8ca2a4a317c4356524f865a30b2922c6730969490e1938aa6a47f0d9c1af89aea47b25c41b18ad8a46f1e9c17484b4a46b180410d85d8a467121c6e1522d8fc21fbc324522987060c5a913c36706be26c2911c0d1019e227a90fc5070a3a31e290ec4ab0d1545d624c87e522ea12ca90dcd3f1aae32e469683d90aee43b290cc4ab0236325a90bc67d069d485628984ba8feb0d643fa5211858e384a905c6311a0548261ec85e683eb07d42eb52058d5a1a5c58a51d98c324762901cd5b090e32ca7bdc4fd01a2072c7bd8d9aa40313fc65851ff8a2213f46464b55865a2d528fec32d187547d64b9836315b5089e1e882270bad47be346868f160947b61b3835f134d36ce0288db2979f1ae45e751eb8396370a8f3c5110a2632c28dbd1b715660d744b151e1a3c20d9c1af89a0a3c325a41b18acaa3b3121c6bd51d78a0a33b28eac1cd11250afe15f839aa3a703440e58fd6a3a302e407e51cf839631928e5c5110a2613f464851c995ae2ab41938b38a38b158c51447fd86b21af43fe51c186b20d9c1af89888fff0b243ff818c96ab0c8c5aa51bf8d322ac255fc6bd0d722afa8dbc36306ae25828d9c327156146c6288851315d946b635c8b36a357125c7095115953a0c9c57642678536099a720c6c11c81393e0538e4e9c870a7c7214db9815a36e26e7c0531b9d37462958dd09d3302a48ec4341854a0d023cec2a90f393a5e23e911483170d740c54e7d880639f273ace971d311fa630f87e88eff02843bf471381521c4a309c5610c2538862b88e749bd718647104dcb8aca372a6f0c06d00e237ac037805b1bc146a635f86c102fa008421a91a5836e005a8bdc35922f52306218842f00460ee446082728cdf19bc2a9519b82ee10943448352a2f701b403787f485070a0c8bd8625111145ee42d82830d2245ec35c86170aae01c403786e10c2a16f4443517b86ca18b4312884885070a0c42d484b8d221af41ac85568507222c8bd8617050618b4425519783ca38c2309c177207d0a0e35c869100e201bc1b2861300e201ac037874d0506191c2ab86db088545ee315887aa2b70b5418a51478602410a892c1290b01017e8de805e8f071a2418c46d58f061b52821c1ed045d368602480fc9a0b36841ab835d1341299e53386211a093de61b38369140937567bc8dd5208544762b384ca9d6b1a6c34b8d56827704ec75a511587fa3dc2226c44d1959443e48085eb11f5426684c8ac7065e237a84cc32d066222ca84bd1c30211420e0f682a9045d40fe2508424a043235c4638323127d3f1e09e80a300b93f0602380849d7f3afc0978fc69f17140c284850f19f939262f28e489f0f15b42674f7d893212ca7bdc7a50f9616726b5c805093235aa6e1cdc30b3916a62d486d080f3027403c4f79830e06047be410789be041a216c449085a35b41ea4f719ee2102420790e89ee3432c20a90d0863b1a9418e4ee98ade2e5a76ac5d11d9b1a142674eb98a8a150c2b6849f099d3ade7728eeb07e23b9a751c3f11d9d39f61fd8e7c896f1e9425b4e9b84c24492374c6e90d593a6674c90cd082e434274cc40d081e43ba74bc3f70806100486e4e9583e21c026e8c6a51ba13a3e31486d0806f00dc1814e859e6a10f475741d183a20e9a73ec3f51e4139ee342867909e9160615485809cf339e481f81851f0939e60c381811ef1358624f856d1ac139de18382a91b6539d6317808308cd39ce7398eb91d3a060c75b4e739ce63a8c0c28ed69ce7061c0c08ea08f07005400287829ce318942e84e6f892e1382736c3fd07f63d1a735c6a10d5d39a606784ba9ccf125c2594e6582663b0a731c12b1d69397e76181271d71397609e8139025e3f02085c2372386042a091cecf02463af272dce5b212e42342ed90989cb7396c87885dd21e5396e2ef85e5221d395e35186ae826b04a409a8fc49cab15943684e538c5a0894728cd7305e11e160f687850f1615e48da8605041608cc19185f69c9f1bcc3c483fd07be001c02f4065825e019236ac6d5046139361d283f307bd392e0f68e49855608c2723c0fb01ea15bc2644e45913a225419688929c870e3415c4e41810a44dc044437b855a0dea71fc0b5021519d6028924c8c7b0eec34542b383f209ba133c5e500e218340f887010462099c3a282b30cea18f271ec1d91c6138ee1968b108f7b1b843de4e398d2a1ab271bc623088138d624f8e338d4a1a2a718c56b0b6938be25383891b0a13e2714c3691c5138b63678e2b834e069402180889aef174c2e8804d1aed38a631180771c4f155c36d84469c4b1a942774e2385a6037c17a47118e521c42710c6310b7a183a70fc13d0286167270ec0470119386e29b86b09c33079c1ce4e17819a37b270ac56d04c9384e34e85bd226538461b583429c1f120c3244e0d9c1a3dc421c8f6c9c1b10ec21e90289c13) (ReplayFast.packedGroup 6 0x1214210935b932229ca530d3030d761a442b785570ab61b8437e8a6126be138c9ad842126c2357c6f58d5689c71aec40987b710321c3c2b785772242127426d8e070842058c0e192a9034a2dec07284e312194d7e35d86910aae1b842b7934d26b610849af9361a6a234ac6f58d22a6bf357c6348d2d090a46046e181cd127d4d6e673935119894d3635d88130f6e15bc2bb912109b6381c21081630386309c0d281cd01ca2432530cd5d1ab633849a884850aa7349c2bb859680eb4cf45308553079a4d7c981848d00ea0d9454a8a7b14ca121421090f7098a0ba47fc4075a6be0f341df86b90d2205fc2ab86d70db61b9c9a68a7b199634f464e935b0be2370c2239127083a01d41978262a69b1a4435c85570db60f341df934d26c24d8c9aec4210e2211042408cb6a69b0f341df856f0d824d34368935d0b8a309c6629315064e2dea9afc5070a421474481918119254d7635c86910aae1b6c21084410902498a9a6c49d26bd154e530935d26064ce42a98365152a29ec532848508422644539918114ef0cbc45749918aee26448904553a6ba1ae43488819100e154c69e92551a69154e9ae86b914ee4d849b184210aa61a442ab86db0d520b842b7934d090a370c22181c300e606ac0729365865e40829b1ccc523020cbc48653618d721a4440987b70aee136c24e913502c60c8c9548b7a94ef15bc53b84cf092a127c9af832d18814d7e3488577065a44d4613535d8ade13ec28385210992134424f80e5124549d61af8365149129de072927494c34d1c3488a9106ca206440393031ab629dc92a8d5094bf297c30d861d0c3229829adc4850902326296cc51f25b14d062429340a65f120428e859694ef148428e932f230223f253aca751a6e187453b4a758c32188453a4cdd99ba187430c8a92a6b34d6430d861d14c54d66547862319bd4d5e30e8619143943e624090f8a5e3039497846519486188c61041978c4a15bc360916b08ca19442e885d90d0a1a1c0cb9162a6ab3514541861d06ca1ae469886912606352499c8cd50aae10843708deb1a85456e1be915aa6a715bc34285c10b7e4a0c267466387960fa433152d78ba24b5c2ec4553a55236bc0b1825b0aa529fe30c861d14fd4d4624f852909914d3e94f8323065a2d42981c56f26054cf699e81b90eb706fc3ad52b5a56a2a5a99ec61326794d365dc8d5f1a560ca48c0893ca6970c8c5cf534986462ea2466c32f11994b1e16a92c6a66314dc99853478d7634ea9a2c6bb246d4d0e242807708854d062408caea3370ac432648c189063282227c56523362304315844ea67b4ce42184cdd9ab218845474a8da67a356a52fca5f19ba188c546533f86fa0e7299ec62115214cee0e38e0694bf187c3108a5e8cc7127c33153398c56199299bc69917694cd61089128a6671a5498848eb865e23aa998c0e509a14cbe283851d19194c563609314a65b0d94520532b97520c7c62b46638a52198a994cc4b0656249a993c56f15714c961b2895aa64703942a152c7a58e0d32990c35f06ca291a94fd29f18a92e765ce8c4aa63f0cc445f531d93fa0d845684197832e133a98dc26f06a54c661939118a36746cc56d531781ca3b5298ac2d51c694c4e27d93118d1a1fe2987c62715714c36208840b07fe432a985c32116f1369e29a8da6a6130c8c5b853078b8208442e953058d2a336a981c62515714c0628e8adca5ff1584250804d0092133a952c62525494bf636082d50d461a2a0fac1f504dd4bee137837f06994be63138664a5c3189497052f7857a0a6297ac4971a294abe957894106c2258a979c35f06ce0d944a352f183c206aa908cb7b2422336a0fac5c103e94bbe2dd85d0a5db032417652eb95b60cc446352378932375a3cdd2370f36110250bc323142d28561918a14a5d30c8c51052e785ca44ca972c6b90d1e34fc54b8d4b1972126430e851110894b8e06688c68b6315a42d852e1a54a10ca96fc4df1ec54ab63d392ad09750c5616a8daf06fa1a8c1598314a5bb202c36f85e68a9b0b1c34e854c917717642e983d111754b6e28e8adea5b307346e1444f8ac605dc21286850d12458c1a785d7089e06c40d352d78d0e458a96ac2030ba54b4e29886a10d654b462fe8e6a9c4b129c7124dd78d1e375a967c0cf112d491692282eca59b122c2da52cb865a282a2d8c48b0b614b262458658a58f0acc8ad52c58396071445e52c386462e22960c04501194afe0f385b2a57b19f4357519b8aca466a95dc323176918f61dc863ca57317f432c52b78646283a95ac32d14914ace2ff8658a563187430d89f4888b01dc22252af86d20d8c4f852ad89f61ad2955c2c705d94aa616a837d069d4a9e03b855b0de21112952c3bb075a4a8e2ff85d0a5430f542eb5289808a021a93bcbcf160a4a246194bcfa4ee2f3a94fc31f174d4a7615e9206a5371a5c6205299863e2de294bc37d07354a56280851719194a4e6b884baa51f12046e1528d876610ba945c56515714a2618f8b86973b0c7c5ce528781a221b2942c32f11cd4a0e06e8024a50337ac3f19254a4fb1a5c34c8b92a4db231c1948ab0a2d303641c545998b3245a43564c61a4da318255ad27d156a0d5c563481b8ada0f3c40d527f817203d293ec35f06b22ef25e5c359179526463dc899097870d645e14bcd86be0d645e6527b9c72)) (q (ReplayFast.packedGroup 6 0x12041e192d922ce249c68a811706394d6e9ac86911a72156c37d82d506a6058c69f93558fca339c2108d5c82e705cc9a9c171255144ae24c912aa647006c01183d49a5f1aec35c8d2e82e71a4499c8075268e05cc30b932324ea0cb462b851326aa305c1e18c26a65b4c141e18cac82e74ce40b983bf26a649d4196932ca6ab15649a2880518164644622532d8cc64cb4626851326894cd63348dd6a60733ac8b185d282e74ce40b99353266a17a49815335a6a24cd29a3c6b9268d4cb66538d31265a333e28b934494bb333c30d861d14b9333e667862314f94d4e03a9322a6a317fc981c2210bb105ce99c807526064c8c0b985d10bd24cd652f9275065a38dc3488559100a315c2898e3918b94cb666a83c3194d4c8e1968c34a6071ca40b9c5c10b7e05ca0fbcceb0c5617442e983c903ee05ca97ec3c90bad4b6e9908ad906c2281228ac51515d1487e28985170a3623e2533ca670c32187453451e38c424c428e5c6990d2a2e028d8c5c10422175a28ac5150a32329289accff0a3a321a5d3cba70a222daa81ac3230a262cca7c5c1af228533ae34385c1263530ae6758c2a9c37386c5768b290a222c1270dce1b23624b6a70dcae50a2e2bfa675c51d180d2cce5bf851716c52bd684c8aed12020cac60a4ae9925a240428889168b8b125c6eb44bd8b8a472c90f84bc94c317148e5916b122e3e2c67845c595d229842e24ae999d633f42858c7c94c3140428b8c8a8b8b329427f8d1c897b33c42828c84892b1a6434a8bae80eb298424a85c507960f4c03a849f0d422a340b94075892a0f34360856f0b8a20442468ae907a60f2c03a858b16562cec58792fb16662bd488084bd098a3ffc0b9801f0b824bf408f91e320692cce2b780e50a6e132c33d8e1a8b8b298424a85c515d315bc250817709c60f924c8c51d1165171603a8495079a4c0c59e83cb086626448c0856f0d821b442e2931524d9264659e848d0b162cac587913516664bec2cb87cd100e481457485f113214bee242848715b949ee3468558a26b44d428e8505162544d657690f98a0e2b826fec9f506c22b224fdc9fb06c22b3a308c5bd0c62184258dc6bb0d722c6a309c4c92646133a24ac61309292a562f885ed165d125624a8a61859e03c41794495892a29842b7935100ea2cac54a8af595ea22cc2848ae095eb147c28288b8952b2bd424a80750ade4d44360881126722cac5878a61152a12346fe84cf01de2cec59b8991090e436420780691e7537f62f4868526692cce57b8b1d16662bac21090f895eb01d42b7849526a21b04408933916562c3c54a848d0c022cec57a9107090e2642587cb210aee2c5257acaf516362c3c9a08577220d264656e8ae113222b8a24ac0750ade125424f9181099e03c459e926d262a15bc24f84cf01de4d4a578cadb06c2281a24ac56f226a039493d913501ca15bc9968075226a03940789339167a37f424a85e915e149ee344932c892b1a1424a85d502c6458a6fed27b117a143c5854af1967a2cac90288050f722cdc5908afb1bfa2c5224ad1350d0a125403a80f101ca4ce45958b3d24f62bc490285e926692bc65788b2aa4f7148428388b8a26b15bc26885430ade133c3449339157244d40f0927b03552bc640287b9166e2c8426d912b15e149ee1d0828f00364bea89ac56f2672133c3428689226a2ae40b1849509a213ec03a927b266b17541109334a69b17c45734ae9966617c4574533d95ca17c4593527b8b960bd459e85e924f54cb62a184c8a54706d40ab527ba35a1a3493d88050f724cb495192b12663188c57a532d8f721564951836115aa2b248958acea54728044fa912b13f545ae29085070a3a23da0b9c2db004a05cc98d491b9236143c2918c8a923723e4285891a85b70b6c16e8024a2ab17041004991890a264289ac0e50ade06a498d801b011134e635d86b91a7138de35d86b9188d26462108990927310d423248cd86be4cb203ac0750c27184c3adc1770eb51ca631292a289c70f341d6842e832f0c8c4664075a67a138c0cb8663152a1a449aa807512722a5c69f8d5d077e0d9435d87291c6d2a562c5856f26a20f4c1e5858b093e15bc8aa8529099603740128a8d8d820b6c2e0868a832f0f348b58197092529ce29b86b489c74cf427185530cc60f340cb46638cc6186c30e8a648cc72a443118ce08aa72a3430e86191529138e9aa86910ade01d449c83bf079a138c69d8a7b199634fc64e86630d720d942408d171c4e14140398dc3038605c40d344e38d22138c2a9913506ca2a5c52b86630a0a29ca89ac6bb079a0efc2b786c10aae1b6c71b8811266215dc24e8505226a31da2a9cd5d1966198c2828d2689c70f3434884e306ca2a4454b8a6514ae1084331848126b5138e35d83cd077e15bc36085570ab61b6c37e855309c638dc4089331a6ba0f343318cc49c6f339c54b8cb90842120471b44e389c64d322a9c3cd0ade1b046ae8ce11022198c9a08552927301d42b786c1267224e46658d3f26a2204468b8d3d090a298449485091a761ae43488a7b06ca370c0e68c4d062a0c845cf4a618ade4cc249cc6910ade298427d84c909a2127c072893926be0d945398509115d4d7e27d84c9093e12549af89230a3e324a9afc5770a1244d448649399a4e142449c4a618ade4c0c530836515222a5c54a8a6526a2) (q (ReplayFast.packedGroup 6 0x142c6204913947a27e247ec8fd1225140e81490250a32140c6484ce98fb6454a526cdf1182d243e28b8523121d228e4518a4d0a4622a2451c50b0a1e228a644d2951902142c6764c7b980e142c614491d923a145c2808c88923b33a42858c7a91fb4c8448e84ff11f94c8628c85031919244e67689130a1a3202814ccf1122e14346425025920213fc4904ec9a0523b241fe9024a63b13d40de84eea6070c8c5ad52e58d5a0cb494d52d98d2e34aa96bc69917714ade0da81a4a55b05dc1f2529f8d824a6603a92718ad61b42689d27116792d560f185b88d6319f43584ad58932125c6894aab95aa0c9c1968aaa95ab2d5456a5275865a2cea91bc6b91a1148466188327170948263189208a40730d4583831f1711372e2c18dcaa3cf0cac58251b38a721ac28d5c499093a33c28d1c56f0995466e195892c95cb2c2c2858ae4a3270cc445e5187878e133a51ec32d147940d619488c2963f4ca458f4dfd86462db26f8c32d15dd37968d98323065a2d62578d27515e134de1968b069a5f2cf4634831f177533ae6758c249a2b1a948c94b4fa53e2ca2337cb4f065a19ba5a7cb4f159d33ae94c8af8973b2e7458f4ccb8a521aca466c8cd26392496190892498ef058c0d24c4b890a370a3dec0e50a6e132a3cfc6bb0d7234da220c7bd0c1d108e210844087df1e7c1f74075884601d2548c51f190929ee20f8dea8187030c08f4a6593f6165a3f6c41f23451d6e15883611bc9198e1df8173843e175203ac07502e60c7616791a0862b12a434540758c0201d20cac2b10fe501d60ca807526720c545958afb14022c845778b070a220c7218ad18703ef1abc35a86a10a79065603a82e10eb637c499c819502ee31da0cac19506ca2a440ca8a6500ea0b8418a836514da0d9436387ed06ca29ea0caca6500ea0b8418a81952672342469d8663189632ca0cac07505c21d6c99c8df118ee0b840fb86c1199620440ca88209997058c348934700ea0b843ad933914ca186c40986c91be24adc348861b10261edc40c912b0f4e32741e192ad22ce033c68b91891251299603a82e10eb637c499c8ce12672299263bd2bd19d529969a38e570cc631dc1b28a6498ef32fc6658691093248424fdc6fd0fed1fb6210849913f6295a0fbc42324ea07da328c31f189907de3f68651268e37c418a869100ea07dc52f855910261fbc3648c77256e345452f84991a5e317418f8bae9a5f1a4440986c91bfa0b1c6974dfd90261b247098d2f97724ac45bd4ceb99d637f263bc075206a058c63b4d15999634f469a8a7b189a1214318919a98ef4d1c52f85590fde31dc64e8d3d1a6a29ec8d58c4c98ef4d1c52f855b0df615643f78d1523ce480c8958cdb14ca46ac63b41f79be205c40fb4d159a06343464385ed1a291fb6360875b102215c432880751b1e198c69781630fda313418f8b9e8fdb1a449a3855b0df61fb424c912b24211fb65c4831f1869194618a875b0ca21a442a993470ab21fbc6ad8cb31aa217b43f651ab8bda46aa328c0750d8220442b88d8f246e194418f8b18a46f4d1c6848ce1196634ec1e18511246d4ade65f8cf71a063434958c4211bd5480e613912b1899479e672912b1a79345668a8a6ca3570ac4893864b090e113268ac6b90ab21fbc6818c351a1a18c4631c2b10c951fb6548920318c6449c6ad43158d221d6c03a8d15062a4ce452e8cff1a8a2a0c5d486b906ca0b1c30086af0d42347c8d58d428d6f1adc3f64d159a2a1a443ad8075119a4ce452e8c5719aa351454186b90ab234bc3f78d4923ce0c7c81a8ba8a3cf17a48938483194d40d667582d51bfb458c98d93230ba937c6300875a9a5f18942fe92bd260507de31592d707a207da68ac07502ee34bc99c8a5d1a8a33fc68a8365150534560b186910ab61bec66a912b1a611d6e0b984238eb6108a64dc6b91ab92c9634b86e922cd113e1e19166884705dc2b2844f08452bfe35c8558924f033c6f8479b83c220820fac6250bb105ce3cd933900ea05cc57f8e1b03ea2c845008afb15de0c7624c831d124d07d63cd81f495ff280470d8af315ca2a9c5948aff162e2c941e1869908424d147be931d0f521be436d880d08821ab423e933d142f0b0432ec6250cb91e6e0b993390f35285624c842113f71444493c3c3090212cc22086db0f511e6e03a892713f6285c1b28a9706ca285428983650d8e126464d8a5715220f0c24084210f35326e1b292b6942f285c9ac8d3f19ce32e4625c51107864d1250bca1706462c6658c86230c36286a58ccb750c3a283a50bc323173e144c191934516f60f0c5b649fb80ea249c52e89fb06ca285c54049fb9a964d1c81a86910ab61be41918b7116c61c845ca4927a586343a0b9c07502e6386c99c81f523de2c64493935313f5249e8f78b1918961eec493816325522bc2625d1ef16321e9c7be93531bfa0f0c5774b1994022c6c16a855b0ab21be437d880518962c6458f4c4b940212644939345096a058c1df80c919d6458c98d85d700361b3c1a54b1995c6464458c4a01a5624cc450049278fca2bec18ec421166d07d603a8b0682e74ce40b9935300ea343c69c93590d220b54990855b0df2352c9ad82b3063a4c6c00d802307aa07d43678d3f09320d2c06484b525ca479a1a5c08903510c7669c855b0df61be416a816306964d546648c4b1936) (ReplayFast.packedGroup 6 0x47d291ed23f247936e61508db8a55b1a8497c47c781061f1a91ac56525591ef62b787bca45f18949a851e9a5e64aba113c62f044d46ce3169234968318ac5a04e778abe48ba6c3c5611b0d393e35191b29c271ae47094e4380a639da230c05123d1074605181d088bf1184367845e8fa30bf48414013853e49343ab8e42800704a472783fd22b218ec00980030fa11cee036873aa62f122c21752f98a5a1aca977c22505314b2602583d4a5670b4c17952a58c4a17fc2e9525f8a6a447292ec6bd06ba15620c5c499019a12d48bb818aa26714d495f42e590321e9c25a8dd705ca0efc9779132a43b4974640851d19f53e867d08d590c3e337a7d0c6190c36338a05fc6250bfe02fc10f8df6817f18947d080bf0106086c97b521b8c4a4b2205fcfa1017e442e2458f418c4a4aca73ace751e464df47a14d7982360fa427a41a982360c6205fcfa1017e4ee46894175a21643b42018f4082df31f490e40bf9f4215c42ff8625017e0f3498b40bf9f424efc31285ff260e02fc2e886850d0e16fc0ba86250bfe02fc2e885bf0d0e1a149838fa127724efc01280d51af205bc063810f022214ec1f58de5243502fe7d093bf0c4a17fc98383c903521a1434380bf02eb009406a81751ad7043406340bf8352171c34386851f420f241df86250bfe4ee445d80d51af202fc063810f1ad502fe33c8687017e497c6b54d7981aa1a1c34284bd022205bc0634a4d821e0c620d4cfa1277e18942ff93070792009406a857103523e849df86250bfe4c1c1e4802501aa15c452681d5034929367d093bf0c4a17fc98383c9004a03542e992f9277202fc6bc853b097a05740ad824903260f9c526921a9af33e849df86250bfe4c1c1e48025018a02fc97c93b91af24a940db8bf6a54b15c41c280170da135ae6b593c1254a2eea6bccfa1079210d20d4c4af02ea1cbc6bc81a8a77f18941e89350a77315c42ff8625058245b4368865f0ba2115422493b917cd4be697c8fa0a54b0c7c59e4fa18c4a17fc7d0856f260e4ef49d092a5004a03749b886d0a74316fc1e585d0a70b0794410534f9a5a32e427f8d0e9f434efc3129385269d293652693a1065a281c7d08b30a74331745248fa18bde3e829a7c6250bfe4e849e193bf25c2196c9388249047a00da552d34f15494f0e2ec85d30b7e0f529e0c327065a2ac29d0c6250bfe4d4402393a1277f18942ff93a4a77b18941e99350a7774a8c0d153b98362005a9dbc313047a174c9dac6870cf20c5a100c5c1042208e410053b3867a09529d8c1e50fa54ebe24c84b8a74315ac8b286250da24e8433f93a71aee4dc29d6c1b102ad49a693481a8970f04540af4b3396662e1a9d5c2c126f133f61e98cfca75306ac0d380b91b894e9e02580faa5eb4bd401253a5891e19629bfd37f18d14e8e0d881a2a743078c93881a70d7e06dc9cfc431002d41ae2e0906aa73b12a41de539b85aa345218ac6a506294e6606a838aa2a73ad48a9422984ea0a5a06dc22901b54e5e1ab89ee98f731ec2808517181148be2c180fe85c748bc17152a18d8249c2947cb310bde2bba856c3d91a592ffe35e86b917fd2fce35d86bd17e5426e1e584a3099d41ee311861d184141ae31292a0a0cf188c9474fa5837e0d3a7d0d0ad1f7a09fc13d907b09da429a7cacf9521363e9413e906a9f2b3e5413c827f1f413e567ca827b20cd38ce2538e32a54b4a942175395809a17429c9cb470652237a75fcebf0272049c7685389836e0e725f3c1a703564e2405c81b70096005c5e9c3ad00492f465e88bd30a2e2f9a5e8c51317a14e4621985bf075a175a515c36506b228aa9c7c35b06b2281a9c5cd0f2716352a950c01b00464a829c6c6250da21a0c178538b9aba32e46738a151a7d4e2601181b700b3016400b53878d120bca9bdc6850bad2cce599851d26f54e1635f9270a3df1a448f750a187b242829c1c16f034a06bc0635377a6ee2a5a9c0c4df0e754dfe601836d17754d9e9b38d6aa6fb0fd479652f58aca12bc0ba91ab885e0f9267ad1ab25ea33d272ac6bf1ca9486e2c5921aa6f72d745b1851316d54de6247865e81b744ec9ba80daa2d70eac9ba491ba2d6246a5e8c51d17a14dde6ae82611805036e06d82f2a1e343c47369106a43b1a9490e4df79bee174a9bac2d105a6009267ec3cb19f931f616b8c7ca483011c92053738b0e16d263ec2d9004914869b988f50a4231f29b9c51b0a2623e267ec0f126d52ba60e68a918902167228ac51515d22a4467e5371802e4dbe0d8936d836e06929b5ce2305ea0b440124a158c3628529b4c56f2252009406e84caa6bf386c1969360a4c34d7c89ad2612269486e90d8d4aa6cf305c61383c318694d8e0418dfaa5d7045c1894d3381c60bda689d2eb1a66344a975c8f118d20cbc56d4d33865a4baa5d3c5451a6614ea3fec6910ff92e1e5d38b86a6c330ac60a8c330a223152615cc2b0a2e144c606535f9972343c2888d4aa6bb12543564d6b98d2317460b8c35189a35ac8c85111890644429adc36d11b94d5649493538aee248a9a2c04b07aa03ec1668734a67b2d6419888d6a673047464b5331817602f434547c78ae21f1a994c565071140a62409028a643145c58352958b0e047427c51538d2a348a814c3c30a22435a69bcd371869409619689f29be32c442858aea99db142c5634a3d982e)))) (q (q (ReplayFast.packedGroup 6 0x3d4201cc03907c6191a37bcd851eb917d614f838d0bea3a74052812f0dea034c1bc45f582aa01a400e85f50eee10b22fad1f90bea182e26983e68beb38fc0848f4b025606b47a6442d853e1bda1f0c4d90266042211bce3f0f56134c7b09151003a0f9a11ac24d1e9e1f443a0915905fa06b40d783e1085a3d2a085c0a91e9a024c11a82fd002306c47ab400d80a20c1c00691fb244a48c40088236801b002c006810a885b38fc7a442a580de0a948fd43dfa08609347a740ad872a074a007c133015a003c1508f66815b17d43c4400f8c163d44099800f1d3a02941d386ed23b60422007c133085a11ac1fc80ad07be003c6d9442d82663d7c216847702123d8c38a81bf01a63d5c37bc38d06f110b627d8e4d1eb201041238f6507fe4f2c1ef8f5d074610b2305c133053a0c0484b90428beb4564084458f802208ba292c2471ea100e61d2870b08d600e41ef83e1835e3d240d992de807300e43c686f70e16149474e83e10bea3d52292c0a700c10f861f18f61067a3d641d2870b08d609247a7803907c2090c7a843e38e163a543f383e307b606bc7a481b31ec6163c3a387170d5604cc305852487c71c2c2358dbd07c53a56385846b0fce0f7c6dec4d912a306bc7a447e78f1245643a3c1b3036206bc7b18f57035a3d2405882ff0e8d1e2e0d98f628e170ff41fc83f11d3a191e7b0833d1eb117d62fa8f668c0b176c7ac83f50c0a36f20f8c06f1d2907ae32285dd001a06fc7b1847b053a014c380895103d607c413b863f84de3d4a302c6050f1517d632382a10bb611ac2fa87e70c7d17d632385db07f61c2c2fa46058c0a17d2488c28d248116962d284f88a43148479183fd21ad14861f883f71e71145628a8521243e148c28e8910916b22d49ad832f065630929adcac906622be26f1c35b0596378a559c8e106b60d84559501598ba2fec1b68bae9ddb235c9ad88f09ccb3994776812f202939960a18e64a8db07cc12c546ba4462462a34cc7d17ed519e08e86a509e55196a329467129a033c4a05467819603344fb5465914e224406888a091c30d7c1b28359144522d648588b5065a2382a31cdc91fd95186a308ff9087a3d7aa30c43f08723d72a2fc47b0c0d47ae02580fca03f0d8c8f54e09a03e3822a2ec353036e0d32a2dc1dd0b6d51660ee85b2a447488c97189729cc72e245f5836d1869397e5f68b9306da31024c5c36306ae262a72ece5d1cc6397aa2bc3fd07e23c9aa2ac40721c9514e79d840321cd5146242859ca89f0d9403b80d1031d4fee24b85010969375624c80cd0969153e6ea93fa8883108430d84410a9d507615e865aa07b18bc89b4fcb857650722fdc0290bf640f431a86f69ee301dc2234f338bd2100c7b8416582ca1e52762c5df1e6539e673c8fca9b2b1ad40a98d950d5d37066e08ec49e033c043068f0a917718ac45d42df8046008416f544d8c561742a25c2171a653b362b683cd1d9a2d02a24c6b90c361562a23c4ad28461cbaa22c087052d084e2e082131681510e1b48558a8830c043e1543f982a50f618f8b6aa87707b4119543982ee4aa2a1bc1e50b6550d612783a0a8671bb402e543188aa1f72a17c23b04a130de585832d186d50b601d8160a85727240678970a85307840b05355a6aa24baa13c4831af550962738370a84706e41c4542180860232a0fc6bd2621239e19688e6a83b086c3168298a837086c31685d2a833120c32754178ada0f34264416f82de00927d2c1b91f4948262f69208a82b1b3c0d342b5856a0e9a8b4c4a105aa05ec8b45413893e5046352811709e94f0635f93c0a7b315bc9ec403b80760222a07c0450111503602c83ad002d236624f88d8a81737d42b385272813012c26451719cce125c8b85407822e0572a02c62b0bb1500e05c80bd084950062b784cea7ff0bf41548234a7fb09dc19d826ca07b026c0304f838d1e15627bbcf77030a06047c14f779eee061c81e4fcb9f963d6a9fdcf611f9e060c7eb4fcb9fa6060c7e54ed1825604f40a08ed0a7f3007c07a53f7a66203d29fac1fd04d91b4e80083fd1fed0ad636982b4a7e719542484b5f8d321a5c5af4e63826e070c72e8e62a7e30c3c1cc425d83de09e412e53ef82561f0e3e18104a2bb00f48ae53ed85d604dc0c388928fbf00f407d47518ea2047a3c2c5dd1c961d1431a85f487c3177c3c283e0802b1f7c1f0800f002a1c029f5d3eb039a072c44c53eb91ca071c4d153e9a7d2315c47881c713614fa69f489dd038a24ba9f4c1cd0396227a237c47b08de165a906c62524194f9e1408250a7cb02dc08f4b49a7ca2d241968a9ea7cb0c9c1918ac8a7c7045c0af44b78f620efc25b52bd843e4af417853e1843e4f7e3128df6a7bb4dd401280d705e50ec6312821f260e45142e982f50762012c06b80248bcf1a2433e84f28aa315442f342e5892e0b929edc6a110054f6689484c8a7af076c9eac38107314836160920ca7a7180472b93d1a246094a916c1e10731183e916860ea79f01345e946dd809e1b729e6c4771c994f2e23883a907bd40fe2b0903ea7931e943c753c78c4e1dca388c61f0e210d16164835906894f161fb90daa7831584368501f85fe0bf480f53b981a212ea9bec6870cf20c629a8c6bd23c54be616691a0a5e7180472b52af892e376e6ed86aca47f021c14c52278c5a3b342eb51f5a44e) (ReplayFast.packedGroup 6 0x3d4405a8f5700263d8c0de81b31e9205068928f4c816b06c40dd81b7037e3d347a480b11ec618ec23984d306e23d72009c4730ded004600880131e9a003c0d780b51d39004e00880131d3a090c7aa82471eca04848cf8069003a3d9c32281cf009f0fa47ad4013827a004611b91db00223d541218e9d00260504027822b1eae3d8c91581f91e9a028c12f8f49036a3d2c0368f67046611ec8fd41f9835e0de41524011802202a405280519e9a003c74e401383760142008c013072a0e340088f4c802708dc8ed82310ea61d54915857b04563a74007823f1e9a3d3c0e9801303f23d6a009c58d001e3d3415781071eae0e641568f630b26004c2f08f5e855b06f40dc8f4901621f12009c055001e3d3423b859100263d844158039029a3d220fcc1f9067e08ea118c1f904623d3c8918f53053610a2118c2411eca08c47b34107837606dc0df8f490162041c7b1423783f21bb43a7822b1d3a003c121823f1e9a3d547a791231ea60a6c13c8e98846b0f8c7ac4231854208da115c22b1eca09141208f551e9e02941d3422b84563d5411e8f4f005a0a9a115c1f9014a0e9c0f98f4e83f307e474e822b047a09047aa8f65014a08d437687d9046248e211ac1f904563a7411e8f5505f21dd48ed829f085a3d5a115c1f91d3a0be47a7802d046a3d541228f65054e1bb48ed829f04550a9e031840f0463100c1188f5884573d5c0fc8f4f046a3d541228f651d3a00b417c91db054a3d34051838f04be3f1c7a486f3023a044c2bd857f03a61c7419b858d04550a960d781ad1e9213dc7a5423583f23a7401682f9014a0174376877523b60a7c11a8f56853f06c40dd81b71e9a0a947a44235814a0e3414f82b506e609dc13c823483f307e4028cf4900a23d9a11acf53067644c2115c6a90a863d820fcc23f17160be40078f4d04863d541ca80a91e9e362c0dd81b527e20c34188811d02263d5c7a581a3105222c4472889507de20ac474829f1eb60f741ed91f30faa08141038164828306f40df81b31e92097c7a6413f835e05047a641319ec204c409f81af1e9905a62b384ce81a704f47a681af016b04bc7a4408f9e9206bc09e8f4c80a301440d881b7037e3d347a58f63045601b409482a71d3901467ab82ad00a2003c12382431e9a3d947aa83910c8a02a417f82b9046a1d3a028cf571d3a014403680010016023c7a581ad1e9a04a402e86ed23b61f12028ce9d025e3a747ab82ad04be3d340d681b31e963d8c23d8051005a3d3c11e80b5014a3d52028c1b31ec611ec0d680b11e960ab402891df014a029c7aa8f5f048a3d9417f87c50e2a456406986f306820dec0318f530676105c0fc826d1ec20af40b4422b836e06fc7a58f6300da08ac153c47b048e090c7b28f550542191405483950cea1d5c15c422b837e3d8c23d81b71e9601b474e80a304664e041158f5a84bf097c7b342a586363d2a12fce9d04663d5c17f8f5701461bd406991f6846f191415c40b5816a01b417f846084673a7404982a7055a0a847a98f571eaa07e40d881bb036e3d347a48f4b025208f47a7802d0e660be411d422b80da1cec68884d3005e49e47ac41fb809e0aac2ee87010c0e0014a1941cf9eb20e943024109821205262f28f66821307b411981490e8100e601c8f5f00aa003c7a6812b08d602ac0f58f5105fe0e3c0a481090e2a47e406985e30e620a9419981cf05ce07ec0368489053e08da0fdc18d0e4a48843fa83748293003c7a6812b22b20426084810509be052405841eb85fe07b4154822f0e8248c48ac91fb0016041201cc2ff001e3d3409580391ea207b4154822f0f3a1d047a591590212137c0a4c1b91ec500e617f800f1e9a0e3c1b5810100723d6412182471eaa0e640f5814903f64ed450582790c7d07ae054829f05fe0e3c101812b04ee0a4412f825b0ea61d3c3aa91f90e121dd42bd84f706660dcc0e782e70ffd052610185d30c4a114c248403985fe003c7a6838f06d6040401c93b5048e0efc10185d48073003c1218399168e091c1fa8f64801f08ac7b2810b03d63d6c11f8f4f00723d7c00781491ec216bca02848e86f30bfc7a44149801e3d640f58f5b03623d5c4a882ff06f1003e08582431eaa08fc7a781eb1eb606c47ab833d233e3d840a48f4905fe1364007437989b20f8438b878d279a1e2a11bc2431ea907ae0d7878b03d63d2211ac77506f107ae0f587150bc6042c0d88f5704563d941218f5505fe0e342fa8f6102661c720f5c1b11eae06b47a580b105fe08da085c22b1eca07ac19e8f6102160ffc118d1411eb5042e1158f6503d60cf47b086ab1ea23d9c2ee810b1e9e392c3a286350bed042e0f5833d1ec208ac7b28f511ece177415582491eaa191408541eb84563d947a88f670bba0aac7ac84d70a4a3d84205823504923d54085c6ab0bf21f5c8e393ff0462042c0f58f568a4b3d9c26b8f5904563d947a885dd02aa14947a782351c96101c3a28f5f0c6a16bc2f9848f0d523ae2292c155007d135e7ac822b1eca3d442ee86410c8619147af8f5504923d3c72587450c6a0f8c0b48f6087c7102c35585f6846b1e147a7422b84563d6c0d882351ead08ae2928f67049a3d3c0d88f570fa248c43a987410afe45641278f55071a0bf41158db91ebe06bc7a485f51ec204040998313066e042426b91170b4e3d8a11ac247046a)) (q (ReplayFast.packedGroup 6 0x4e0088f51001a3a747a580051ebe003c7a6859308da000c7ad875d0e2e18cc1f68d8509a63d742a5857c801b00040028f5f00063d6c20491411eb100060028f5f000211a47ae846d1ec6000c7ad800d284a3d82006c0111ea200147af800108da3d8c0df8f57037a3d2418381b31e9a06e405880270b2a04b4005c38f0f8500060028f5f004e005401c8f4d00023a740058f5703763d2409581bf1ec6164c0db80b11e9600447a883010eba1f0c38a8395236a3d54124943b1e9d002e0028f5f004e00540008e9d001600e47a680031eb600447a88053055212242bd800d1e9206f47b18593071e074c090804f09d6004c1f3404f827e3d82006c0111ea200147af802700160aa4134400b800a3d7c01380031eb600447a8807100da025c7ae8f4b076606d40db8f491eae182c006400180723d340028f5f004e00447a8804f00da00040058f4b036a06dc7a48f570252017c3da404f800a3d7c013801500223d443c382a91eae06ec0db81311e923d2c91c86ed23b61d7201cc0051ebe009c0088f51021606bc0d88e9d1e9246bc7ab4027814e02ac0284015802a3a740018f5b000a3d7c0088f5107d20fb46c2801d07560ed42698f5d08be01a40388dc9024204547a48e431eae06dc0df8f4b06ee3d8c2a58c6c802b000c7ad801507d236141d58f5d1eb201c401786dc802b00447a882a9045a3d5c0988141053d000e0088f5100063d240dd8f57055200147af81af1e9a02ac00a8e9d07fa11ac0a486d4802b00447a88053000a3d7c0018f49035e3d34055846b036a3d2c03681bb1eae0aa48fd923123e200540a6802700d20be402087511eb2134c1f88766802b00147af80031e9206bc7a681bd1ec6164c7b085b7002a0fe426a88f9022a322a00acf61000604fc7a44003800a3d7c23580111ea2014c00a8f4d0156000c26f8f63037e06e47ab8f4b01620aa4183806d23f61184918812102523a74013c0111ea200fc8418f4e800700147af80151e9a02ac23580271eae06dc7a5800302561cea001c0111ea20a747aa80051ebe00547a6846b0156000c74e80111ea209247a783010211009e0028f5f002a3d3423580ab00063a740088f51055200342ef8f65049a00e47a74015800a3d7c23580111ea2042c0d681b303623a747a58f631eae029c26f84dc802700740344005802600547aa80051d3a00447a882491e9e1f440f68f5703763d24180822f05563d9a009c0051d3a003c7a680111ea21d048ac929100263d24095875d06023d2c0db8f57055247da009c0131eca001474e80111ea206ec7ab80271ec201842ef804f1eb600741b7402780223d440dd8f57055206d47a580051d3a00547aa82491e9e07b43a092910e7a15e40078f4d029a01a417e838f00fa006c01383731ea64ff410440618e8215fc3a280131eca001474e800f1e9a00447a88061233e048417e838f0e39018631a8013046a3d9200ac0051d3a003c7a680a900263d940088f5100c2124c2c680650242005404780a51eae0e440e987310e120bf49ff85eb066d0296090858d001e3d3405480111ea206ec0db8f4901620e54a20408f8242003c7a680a90e8215ec056406580c2124400980051d3a467c01f9404809f177c02740618c82005600880051d3a004c00a82af04a500560078f4d015200447a8829d007e04841ca82b90ea61d548fc92310af6074c00a8f630b223d840a68f490602163c0824015837e0ab47ab4013800a3a740078f4d00223d441278f55053a02a40028e9d049a3d3c0078f4d00223d4400a812b1e9206ec0da81bd00ca3d5c7a58f63246201b40098dce802b00447a880a51ec6004c030806d00163d2c0da81b71e923d5c00a8307011d029605281bd1e9102960dc8f4b037e3d5c0088f51060e05b4047d1c300223d4400283df1d3901860028e9d049a3d3c0088f5100a612249269159236a01940308f4880cb00447a881bb1eae0bf48214061800a3a741268f4f00223d440298015016206dc0f58f56802b00443be8f50800b00447a880611eae06ec0db81311e923d2c00291590eb900160028f6500c23d5c0df8f63026206dc0d88f4d0146004c7a5806d00223d4402986f3074e3d3c24480111ea20a7400a4061800a3d940088f51055201847a481b5037a06bc7a58f631e9a01b40518065014a3d5432b838f011e1cb40e9858d0925023e0088f5100a6023a052c06500c23d240d78f4d014606d47a5806d037a3d8c1c880a503a6163424980111ea20aa402986410e263d9ca2f874e814b01847a481af1e9a028c0da8f4b00da06f47b180111ea20aa4029872d011f181c009c47700263d6a032c08f00c3034c0088f51060e0aa403082a51e9a028c03240618e2a46d40088f51060e00147b28581210602947a7801584963d52002c0111ea200540518f4d035e06b40d88f491e963d5c18380d3054a1e748ac80050de60a9a00ac06100223d4405a8f5b0bbe100c00a82a91eae04c40838141a37a48e205ac0d3016904c60d881bb1e9a04a47a440b59b0a3d7403880111ea201840fd8f66812b07f413a4061812a05047b1847708e63d6c7ae83b300c2103c7ac8449091e4c5c2484061812a05047b184771eb602d437684731eba0ecc91c80610262009c0178f5906e21124371848e828300447a881bd037e06cc7a481411ead02d68ed80950022) (q (ReplayFast.packedGroup 6 0x1fd61ae835912e11fce291850b123d1f9e3ec87e38d6223b41978ad68d630cb435847d9927631941958b388faf1af460147d5a24609423e8c32d16451f160bd84af018d1ed65b18ba107b22e32390c72113351eae8ce839a8f4315dc649479da4aa1f8c03d430f861e08ea279c4a709e51e36085889b01a2230a3c5c369144d1e2653b8a068f0f287c502832111591e160db81a28a13134c48d8ca50a1224023c1c6cf16a91df6051809b1f091dde2b4848b08b9118e48d89211922147c68e445d88c63f0422e47758c3e204a3b3d4170d0a2d021c5c2d907151d6e242864e8eaf186c1564755893e025c29586050c860eac264475387d24ce232ec21b057a07d432e943105311d462c394668e9f186430d8af68e9b186459b474ba44651ac4e580cb160d1d1e010801d01f91d161f48e7a8e832b144cd80d117d51c8639089b08e7b07bc0f6907e8e7745948f54733893e3642396c72d285603340658b048e5b245c44e80d111891c968cd8b28820f041c49d472381461602390c36d130d1c7e7c187cb0d1e0f0c2408511055a16740c38e268e3b1a3c3488aca8e2f072c703454f8a9e1c56722871512e20cc44b147159c8a0cbc19589ae8e27122c32f470b8c02506a380c5830b611bfe6b786f48def09148ee82908deb2d2467546ed9a8e473c4f341cd933a07344db46e3865a314a36ecde905d91b5656b86b18662230a355ce770b0606b42da46758b3a460c9dc467189d206d407f4657954e147454e40958cfa1a0c34480948c8f0aac1f240c5818a05f2322c4870906331a321c0d901d2009231fc62118c518ee301941c8c6b0feca2b46338856511a309c62f2389184613b8ab28c1715b48c34607828a4572302c52b282517e635491528bef158440a4237833a08da2fac49f281517ce30092bc8bc745949a245558d1e15522f0c629045116de310875a8b4f0d9c407426788f2099a2cac6bf1c65164635292948a070dec281458f8c5a4a721dac3ab076a133a2bec66f1739152607a80f90096361a292c5690b711486024802501ea37141e593d8880319ec3c140b18162148420083f907e63c82058c0b10a4a10342028f2a8a4b432c2098f1c816302c486643ef8cf21a1c33f83ee89ef03ac04b44dda66a086226cc62d0f41135e316932689ab1a84665447b88f601d2244c62b079a4e8473886850b82500440d928288ff18ac544913688f718bc33244778c5628a20fdc61f03f511ce347884488db06fc4ea446b81ca0582234c53522fd11862b59172885b032463b41318d1e04c2214c56b286d109e29c83dc87ff145c39043e783c638c21f1c3690c4220621bcc3791b210f868b784e487bf1aa405f43dd8c021ad21edc21103f90f3e2b391328777077c41043a78ad24b32058c0b121c90e9631682bb240d0e468e4839116ae0cb45db4391863e0c8c632438f9bca34ba1c6cd571abe18c46ae428586d201dc3a6828486f70dec285890e86f70dec287851b18f10dee47a850111ed0de67c585b281f7012c262916501f50dbe2fe836e86eb0b241ac82ec86e705dc98d436f8c4a174a1a0c6b105e10cfe29986b4866f00ec0ab431b86fa0b5459a43118252098a186c6b923b10c1e183894706ae2512183c36106b6262215cc36906c6290215ac36906ba28ca156c68f25250aaea11817c85533c8421d8f1e854f38348134035805200cc01a8ef4854b006c00f80f68547007c01188bb264509f68268f8104fa413a14fc36d182d0a76130807a84ff142c1ec92dd232109e62b380eb09961a2425184a522760bd2134d4231bb9097e3df822500bd08de0218086811f0894047423598ae08ce1968b2a811f1b3c04782319ae60bd2117d37500b21a2a116caa5169d08ae60a8b6b063e2bb210cc513262108260a9924883fb1efc2ea41fb890a19220fcc3bb086507c6313912c83d718a410c92f6839f044c16a922882db4dd417a416b8baa1a1c17a4149879e3e1a0a1c6690cce21120a0c68d0fe504fe31782988277159c2dc4131819a2112096c021003a03d2085c10b019a033c4b7410b938e032c581410995262a042428a62802300447d38f9704f23e8a083c9e701962ce2082c1051f8a04e47674105824e04bc75e40d38aee34aa05ac67b0d120c5a058c52108123cb2056c2a303e102967688e64814317fc1d84099893e505a04bc52b172d023e1e583d3098e4daa03ec3690c464a9a03dc6190c21019631885ed0c91018633885bb079a2d047c3820325d9017e31685d680a715bc309405186b62aea027d2b702ad00e611180f305e9009e317936280273afc09981430275001e23680a10876152c0b587230e3e026437f8427000e01ea008c011213a09f4836401184fe09ec834400f836e4e8a006d1c70a91002e0db8398800b12442b48492800710d42178563084900060088f51000a3d7c0138001001a3a740078f4d00263d8c0de81bf03723d247ab8f4b01620aa4183806d0006118423f800a8007004c7b181bd1e92003474e800f1e9a000c7ad8121025a01a47b0801d0e95004e0068e9d00063d6c009812100d2005600e83e8802700147af800d1d3a003c7a6859308da009c0088f5100a6004c7a481bb036a3d5c7a582a900da12242bd838f03a5004e0028f5f08da009c0018f5b00223d4400981b71eae0aa418383ed1b0a134c7ae80711b65) (ReplayFast.packedGroup 6 0x1aa468948bf88060fec75e45918bd218942ec81750d5202fc45993c30082174c3b1873b1c3a2eac90691410b22153c9da88b703623974224454f8d5206bc08981b50a0615042a748b783ba055a459c5e924350e0e352862509162eac1c185a3192e0fa48a089a4912b22dc1988aca903719a434a8dd71a05205635e8bea9013126424b8b090ce6126424b881b13990a461c08e4a82eb18940ba82910ec717a498382cd043e45142e982f50b7e377496443838c4a2eac74c84f51ce20eac1c1472f8d4a35e222ac1cb152110060d6815a852305d41488e97065a4a3a1c1c6251ce21d8c2e942918c4a17a49d542679ce2130436841758bd2189498393bf052204642f486250d5202fc0ba8267070648340f48401043e03e4224803f1cb9112622485ef117e0cb4474444991be0cb445942918bd20a42200c5e90c4a37dc31285e90ba64ed40ba86870d0a09b435480bf04ce0e0c07c81b7018d0ec606482ac87070f346c49416852300943df83c91ce109b62f485d9079222ea133c1750d5218942f48545079a174433f93c682eb1aa431285e9174e3ab429d8eb907920f4463e9307004a043c148817502ba056c11f81ad0802031a0bac2910bd205d41248d7d1d720f441e485e90c4a4c1c012810f052205d411f831304921aa405f8ead18fa0ec48e8881504362e9c29d8e2524f212f4224872f037e0e0c136845521da43f484990ab214a099c88641758d523ae41e886251d5a17a41e48ba70a764c1c012810f02be05d46be862503624eda0bac2910d522e9c3128ead0a763ae41e883c90bd24c1c012810f02be49e405f8c7d0762474440a8e25097a11f422481b30e5e05d46498e97190e2bbc6538f7b137d05d62f4817508ab21141968e9685233ae41e883c90bd218949838025021e31f41d886a9174e3ab429d85d3241a19e49da8a4d1012090c31285e91d5a35f435484bd0a76115444a82911f2a2a2c2f78ebfa04a28da404c1b102bd0afe40481b1057d3ae63548ba70c4a3ab429d85e9280a17443438679245e1efc526810f047e057c0d883169d5b17a49d083cd128a17442e08642974f2e9c74ec52b01312e9e08b86250bd22e9c74c8e7107920f4498383e902dd3a662df8744974f1aa431285e91d320f241e88c7d260e009459a84ab174d3a6608b86a50c4a1aa42f485d10d0a1a1c2df8317174f0fa40df8ba69d2f31742f78c1688a311444084e9591d20cbc5694e8586ce03442394e27865a4c7a586c32d1619288e1968b30860f0c1c713835d06d2288a73dc1b5062539de598832f1269399624f84f89c9b06bc189413b8a6a079c09d4e4b83ae0e72722c4a10ac2390e32380b907c938fe9aa832f108938ee02381aa9c671afc250868a9c5f00dc17145a18d9e168432c4ddd81e63772713c363060d16c6a0484ca8a4b16c40d985249c4b0b049eb471786c61c5a235c1e308d5383e16a837d248e4aa2371c6e3164d383671d8c3c9c0f49d46334de98b063892142c6230509377606f8024949b0b6452646dd892e034436e84b4992332444ce8367158d373e5a3835f15390b3e16782f1043a458c8c280b901ed37264dc8369149d09e629a82788e27189c3894379893e159c1bc47338a4e1cca1bcc52706f113ce2c184f28a4b122c2924dc585764f9c9374b8b97162db25decbdb06ba26fa214c46d08510a7e6e28b471b8a0a7c5de4dc597b60db45b64c8b8d9e0a622a4d4030a912d3e5a793931829262e4c58c8b1779332e24885b48457332c1154439808e0a3a154c2a7025e0aa47428439087e3ab26dccf43025e40e2461c4cf1b72230a6dec0e50ade078c29a81ab0b7249044614db9893e150a635c50f18d536ce6d9831f0656232a6d9ca9d064a22ca665cccb168e0c8c5634d8ba33e09526b9c0f1270d35be19e82810fa535a60db81b118f238f422b94149a5f331c9674d11854a0bd2675c36706d227ca665c32d2229331e06880cd116532461af836312c9322e1ab835d133931e62488e3c88bb1174042801d086931de28d813098db1a6410c4c658c5e020c14b4c63842e0aec17b82590db20e82629d0e121aa152c8234b9d8d7232ca5c5c327182d2dae1968b368a1314ac6b644638a12118a5b1c9fb03f52d5e1e3919896ab49442f88dc711352d3e5a78901064a2daa5a7c3270662232a154c2a91d512ce630081f6961f0fdc8444abb8b7a4822559ced3027a405a009c54100252a96097812b1de12a26333866b1bb529de24b8472945308943168df6944f18ac896407983c20e82018c03100f1287e344911c93cf15846b4463f8c6218fa4e3c5831c5d26de07888c2827f020c09f49b18c3a384a4c4c12b1dc9192630c86310c91259e4ac8367140525461ad835d12b518d631a8f3d278a43a24a3c0eb1ac518d674b86351e610cde0da8336928b18ac1e6856d1da9243e1b3881a91db19e42ea48c38ade134244dc61f1c1d225614c82b2830b14bca2d4181830206140c18fd4830300040c08f88908b2c3c595482b80ee00021fac3f528a920a686e90ef07e2440a40dd3b901a21b72054c0a9072a4fba0b7c6a509ea39ec340868902dd12be2b384d0862b44a4267416f862a05ba256c6bf0d1612bc2568024854f38341538f6f087e40c240ac0bd1b41203e6d091eb0bad116622c87dc8fff1ffc1af8367133d1ffe564836312cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c1ae878a931f263c1ad894c932b4f94959811e92af255c1b4835b1329255e517835d12ad35ce0788ee899fb03c46b99401043e33f25e4c0f11ae6468a59fc97706d2282a15cc2b9134d26ae59f835d12ed239629188e4934328ec1b489a0933f267c52183691355267e1b0836312ad1bde37b8bbf06ba267a4c6c98d17920d744d5498d86c60d5c4ca46f786c60d5c4c64043808600f437b82509b5710bc7224d898d06363263fcc7f2621246628b85231231239628588e48c23184499e4005a8b60014a2c4d1182e64c42655ccab192614046434cd98d5213ec48d911d0a0532ae285851719e532a65ff9310993f2fcc9884c958d12182c6394c7fa632446a63bcddd22760bda639c2d11bba05249ba4c6fa14e1d0c84a4bfda62219a434c88d7171231dc4c34b53a6ea2d4a5f8c689094a2f56251913c9797086c15d8258978f0d7c1ac8bc6975b01d42f8404f809e15c45d649a580ea2692560c0e50ade06924d2c9a514632b041ad8a02932f265c5e58ad6932f0d5c1af8ac092b328c44cb835b12b128c61ae836914612d0e35e86b91685013e0f0804e842b08542f54bad83c202249dd4b53a7ba007c89e4ad581d637d2146c28d011125860f38e19128306ec0af421d843a37322a7c54f12820d6c4b04aa9954e144c5504a9981a24fea543c983064625ba529cad5096526a6932836706be26a2527c161016e057a0f5c07f03d528d68e091b6841f006c107923e8447088c0738d64945b12646f9499386462cc24aac99312aa0d74516499386d20d6c4c94a0994120c8c9214a0996a60cb455449ef82f64c6a3e2c2dd0f8927965868c3889e30b040f9c25903e6095a1c4c369146903fe25380ff071206d494684f093bf4e3c6d549b993720d6c1ac89ec937328241b28a9881b7036c47049318d124c72470c2f105ee03b49ba46f1837e06ec27846638cc60d841ab8a088cc72cfc1ad8a0a8c230c9c19488f08be32384308939713e104660ef81188bd70b44688454f86d20d744f743b18d722ed21c1c6b913c90b2e96589ec82e717a45f88a291e9a0e0c6c48bf10d5205cc69985f082e73d341c18a53137205cc2f58ed31e9a0e0c5f88f4b18e60e0c5f88f4d043e17a48d0854f0d0e31fc3318bfc82e70e0c7a689b914a636245ce86a917e21a342f48cab1952293c6e483b118de15742ad87070de205cc16585f186523ae2165cd89043e1a348ab8bd505963a6c1a18c0f06d638620b9cb9d043e1a3464f8485268638a420f842122ae0efc64a914502e605ac36786851c850ec67a58bf087072fc42f48a291e9a17c42f78bf10706004c5d68d33065224c21c1c5f11e9a17bc5f883830a9e34021c1c5f11e9a17bc54389df17e20e0c7a58cd906d2087c28b83c307613d2e10f8f4b04d93d365f885e927c13cce7998b729e970b4c8d04f33864e307a6bec62509160f34389914b242607d25ecc1111d311976314865c873f189436085e9058235f48a4837f073d26ee045882a937326e42f589ba97ab2f642f58bd49b13004c5b285eb16d12fc65f880131e66362454e8327241a2b1a63fcc7f0bd6320a799cbf10646004c5b2832d0bd62d1c9068b6898e3325c55e4bf18bde2cc42f785f1002617a41918bad0c4a0cb45f88b52868f0b2c1308167068d29467228d6c949731c4525861b14a131c630e862318e13cae5ce89bf2886295a3b9c62f0ee534ce10f8d328a9f153c5f78e7da34235ae1e582d11bb9234e46983232069234e556832f11a50cde2b780e503c206ac19b81a4995f3ccc73e8f1d080e3caa1bcc58706f105e60bc8d6a99474dd46ee82f2993318949d54bfd995e2e74346836900fa0ec420f84210a02328c64c87b3191d0ec68ab82f707621af435c8bfc9e9303e40004a539e9232bc30e8a529e9318643108a509e8314bc2144ceb96ee0c8c57b494999d625241b289649c4b3df458e496792ce38941b4896e9e5b19ac2594ee5865a2802551cb4d065a2a8a36ec3670db9191e2af86469dab0da41b2896097f3076c4104bd997f217bc5ec4ed38bde17ac5294eb9a21e23fa756c03b03552a161e4944c81ef4cc407b474f8e9e2cda1c1ca850705353635e86b91791335e66b8d4d0c36336274bc4ab0e5d09b6315826c9c970f34a264d899b1217ac9a6454f843e153a712c2e106ca259a6c9c5950b824bd2234c4a51165014e23480529b132cb42f78aea9b0318b49504d798576483a542c6190c422a1255ec9ff06b60da455e807512d9335e30c861f19ad325e1b2835906ce28b403a8954974f0da41564a4d8d72356a4e6caf7166e108458e49a586ca0d644b380751461238e1d5816e8027004c4718cb70bde3552471c5eb0be232b2459c221042200920bad12902e922560f38d808ec706fc2d945918c5a4bba2a7c5e90baa05ac224c5bf0b8237721c1cd4d0c3a2a1a18cc8e3112905d6321925e8027004c2f486250cb104662c285b4802705d40098625063217a49d093bd260e44a40128c7d07060464063865b036e4eda1c1c5e9091610bc32192490cb608f401b8d92863317a431285d30cfe364a08ec49f0a4e1d42009c6a9017e18942f4865d1e8205d435480bf116617a431285910442023432d82210c4a1d8c90686a90bd208f4124811d063239c439d854f116e004c22443198d0e19e43df81190631047608e838291d3) (ReplayFast.packedGroup 6 0x2e7215cc61128960a860188aaa82db121430f81fb28a2193c23782a1239900c61938030811f189c15c4031811e3794308803107fe05b435c82f508ba122c5228c35060e1a640b993110a2e2e2a245c6110142379222ec31d1bc90bd66f2825f9a6618420b6c6110062379406bc22502da039c06b825f07923d620b6c2250c5e0bd40b6868725f9089e06480e701ae3d8425d416d844a0bd40b68687044d0ffe2b684f6868f145c98842bd890e202c3738648857314bc2b4848b0e02117467441f18436056615e858f0bfe4f42018c327184e0d1c0f88a5f0d7200c434685570dc20ffc4cb4031811e00c415c861103e205644d443ff811e00c4308852f01fd056629781e30ad6038c3e981a5007606d40ac43478c22028415cc327057107c6193808f0c2200c429786b90d1a0ffc07f81f1178e155c370899c83e300c430883471a6607c21a3c3ff068e1ae434c81730d5249dc5a4822b0a2e27c21ffc347011e1844018852f0d3205cc1ff862901fe207c682898b0dee145c3568517078620143d28f7d189903fe2af858301fd18a68fa83ff8c22512c0188347011e1a640b986a9017e0ffc31486ac87ff20143d287e10ffe309c61a8c4d07fe305a4d0cc311826308c1ff8c48933b309c4cbcc4d18ce4ac462e47ff9b961ecc4cb8a7b178118a693b85098a2e08aa1a3c031011e184456a82b986462b6a018c32700621aa49b087ff147228dc308808f00620ae431489a714821ae4354868d0aba08b438380eb22fa14241a34629947213ec35c868d0a3a0c8c2ab86db158e03ac28484cd077e18a44ce42b9864e0c1c8f482b90a2645f44d04a37864e00c4308808f230230aa3ffc3270ffe00c43549361128e18423ffc0310d5208b428e822a83131aa4116851324ed00c619386b90d3205cc0188a390ffe062498889a9863a0c1a3ffc6111a6606260188a390d3205cc24486b9262100c63088031128e28dc34c81730d1a1ab46b2880480631ae434c81730d522b3c34c81730d5a203437e880b0dce20143d2870d146e09dc047861102421ffc6488189135247841e18031097526a63ff8c910312120431686110a562bf410d865d13524e44246806521ee10846244189a3da2b42018c6c709022a44223818900612bf631693c0946f1844a258a36947730647be8c1c946f1ae434c81730d521ab44028a37147649ea567d3111477186c37a4a378d3205cc35688050f4a023c3088a3714762b845678f7d156a0f0c5648359177d2b3e5e18ace95c318b472a4a3b8c22023c51b86a9147608b45a4866f142a08aa51dc62d251528de8c08bce93e3186c988408f864e023a0f8cd8903e11dde11287771ccd16162c285170a162bf22c2cae10a022b7a13fc61d140507ae31285ff03d64f0a047c6991ebe023c2c2827f13e2087c8ab861118f61ae40b9868d0d5a20146b28a4514760c1c7c1427f8b0a1a64354832304560e445048acd0c6216f413f45858c2202842c24777a7f60efc0648d7d00bd18a651b8c0b180a10842224585811e3d7c35c86990c2205cc1918acd0cba0e9c8f48a3919da4c421d3c6250bfe182c3bb843503ba16141d341f18c52358c10b82bd03e2039c91f49f184f21842047cf5f0d3218440b989f1011e446c35c868d0d5a20146b2821f22ae0c1c63f80a1148935963d282251ca6455c17882f7077e0b4c16880c901ce009425d83c91a0a512460c408f93e23d7c35c86990c2205cc075917d0072023c1838c7e8143028410f86872549088e11282231aca032406b92151ec30efc12f4d7d8d0e359a5f3c3cd13cd023e01c8c95147100e604782250072359c84d83d326e927c67af869902e61aa4346911b064608ac4b186ad100a202c3d286df1afa27c493b8f6117cd35f635c8d7c9ec31aa431285ff260e2014308868d23ea4e84a248643128a1bd27afc6111a663d7a51dca3b24221e746164f5f86461a643548acd158e142c05f839124a2202c36f8be69ebb1ba422749f193e208ac566916704360efc74d8be69eb712848d54899920a142c47948979132142c44b4c95992a0bca7acd37505e13d5e2a2931c9eab120457b40ef81de03743df40279c422f4c0134f53843618b46394f5186c60d7c4af4f4f86be0d844f64f4d80ee3d2a522c61d0c32291251cc61d0f1b186c51c410b8f1a042c48a4f4b8906111a53acdef14e9310e2438648978f18645e2c61b18452f065e38ad294772f041308a3a868f310c1a38bc49dd318c40fd4d2f96ca283431f8b68998f331c69789649dab186c5bb4b8f97222e3c31f8a129da71ae42ac8eb98c3a186c5074e9b8bfe07d24bac36306ae25d26f9c36306c2250a6e6d2c51b9935f630e9442913718c444d4c7385260a6489193e68183047c060938297cf2b345698abb15ad2eb652f84499682112476640399c46097c02f868700712a163448c7289132eb48f442dd891235f20bcc2dd02f104662af81188cbb17fc32e446b8a6a11aa45dc60b1175205e1ad8ed4830b161c0c2463b8c5218ea319c5630c6519863668be68c1716fc54243498692025214bc4a30c150a263658289052d059603681648bdf1ae440b44dd8a26137213fc5ef04fd050e33081428c1f186430740658c320192134c4a704d11536348854c95771a6c55d4a0b86ca282a6e6d1d512d537262419126931f2fbc02587688f17)) (q (ReplayFast.packedGroup 6 0x15e48ed820b006613f23bbcef91dfe1834779475d8cc61bfc01a858f03da082c3bd83388b1f3bdc77d83f11de900362c78339005200b43af8f6b1f2200347c746ff8dfe3c223abd06307fa4192380cc9d0f42329a37fcf0307e23c1237bc1bb02ad1ba6374840907fa421a374cb0f211519be7cd84091f31198e7548eaf07e23aaa323c49307da02c2226c44d196d18d67808f0684af08ec12b462985ee00f43b441339e7204cc76746278146074a049ccaf0c69017619c875f0afe471c3798fc700ba1de40498f7f1ed2451c7c045e1825e1784764461193123b22053c3390afe1bcc02e8779014e3eb41fb8faa8bc310241fb902a8b1f0ce42bf86f30a273f1c279c77909e5137619c875f23b6137427e809d03a50b8e171839a8a13012c02682f68a0309341a0815305ed13f674f8ea50eba3a8227bc33d074113ce7c483fd1f0913767618ee10eba3b5a265c487054112e601f806901e60bda225c5c90b5e168c1d0839d0496388c17886890d0e0b440db8c77207e0ef4225843088df11bc28f8505124111be496850d1a390f1e2b68bf12332132c1e380df150a44f222ecbf117de087c11584c90d9e394222cc3cd0919034e0698d4888470f0c21144359ca618b411280d71b061164991915704510b2e6ff8539068209244b042b98902338a069c0d31a790a86532864e84f30bc417980492299097e6fc8d07193611ca118c231191a320427e8ca0846308c48ff84ff1a3108c68eb8cfa845717346b582f08073394c2628038844f394c112898e80870aec6b1881f042e010c3b442238d4a14bc08b84f284271ae430c806482871efc63e8e3481ff32b46aa8a8b1b92336a050cecd079a15b4315909b1272011418a82130109023e2508f5b075a0f92032c143262100c6032803117690196018808f0c221ae40b9868d1bca0bd403280d7044e4d5c2ac80a080cb0bd401881730d1a01941138ed301431fbc402935d011e09e40188173014203fc28b8d2f168d03fe5a58a110c7e2e02050cb850a2e2da2032c031011e0d1c17a8de500ca1844111852f04f21ae434682251ca603fc8ab82f7077e0a8406488190f4e2e2415684b90a2e12645b0408f8c22028404741f1877e01f2047c6a90c22019411180bf0a5e09e40b981f1011e03fc97092770dfe19bc2ff84210a1243fa111c22b04f21ae4018861102e61a3412f927d0572089c165845d0ab24c443f78223046210d222ec611014208aa15cc22b24fa097c13c80650d7200c430881730d1a089406b8e5305ee0bc48ab83bf2646459406480e70d120a845e9864705720d1c2ad93110df224749d7843596fa142c5ae42b9810e178212fc25f045709e403286b9006218440b986a904562a8c93b86970a02117415c8435074e122a22ec2790d5249dc0188aa3092e140434b80650c2208ac35c817303c611bc22e80bf09174d5c988446f9b5a03246ed422b84f200c40b986a9154649dc37a86970a023d74115445d9e9e282c54d427980ca184413c8de4868f186476a42318a022e3a111cb4b0a022d320c4cecd1682036407487be80cb11bc01886110d52019422e8b3303121844237806501ae00c411186b902e60b2c98882310d2a2e82165c0a126ad08c631586b909ba4c441df866908e6032410f823083131844237806501ae00c4111845d0d7205cc50884f70c3a472c988406580621ae40b983470312019421a848b0c3a0b2a245d3110d2a282221ac6a90d7207c41c88a090c324cca032c6a9045a00c424481f10722373c5049255090e371c032434788de00c435c861102e61aa474e8347045a2a8c34b85072622187430c839103e20b2a1a3c3cd0ada0d1c24480e50f8e426c4f3843488df00c4354848b166611ba27bc6a9166511be237848b00621ae40b9868d09ee3ae42ad93110df219a42898b7f16e2163c259451382e600c4245846f0d7213dc75c93110d2a144c799858f8d7205cc98891cb0d2a0f0c0188b6489ef05cc018848b08de13dc35c82251ca60bdc1df80c90b1e2dfc3ab8b708b1f394c1df86b90062184428986190c3602845bb451382e64c4426e91ca89ef1ae4354822d169249dc30d84dd078608aa237c0310c2211bc111c223044e207c1504223a896088a237c48b006205cc24484f70a262d242378a090fe2201c71c451389ee2aa4289835f169513de5a8835f154d122e3088df91bc911be35481f107223ba45044347844e251c15ccf5115360d9c4bb42a192ea26aa113cdf3167d088e03a866280630c9c1508227044600c434c861102e6290c15c899f068e117461783a7063a304462f8d4d0a2e478a1a3c22300620ae44cf8a430542089c34c861102e641ec13c831d185e30446a68346844f0c9c113822300620ae44cf82a10d3218440b98a4318a20c746a6845d185e086431080a118bd11760758c94844f0c9c11180310572267c34c81731486314483d8227063a0a8215cc6111a660a82113cd4d2622147460842238c22088c06b82a084470c9c15c80310c22308411182a1128e30bc1138c3b0a5e03fc623845d0c3e197462f445d928e30bc1128e5322ae30441df898d199d089e34c81730a021ba43bb4223857200c461086990c2205cc62882a1044a251c61785130d5a20143d282270446359c6a6898d0d0e0b4493d805f0c3e317c3ee85e087ff144c2ce43078786) (q (ReplayFast.packedGroup 6 0x9b679c840f220508c665a8c75090a32920fec00503a607f431285fd19fa1abc0fb867724e107f605f800483a70784071823082d723fc479848511f104660b580f303f900be78983f11e2900160028df9097200ba043c26d1256120c483402f800a087c17882f71ad6074c043821f0f22001417b80f305e20b44651833304a20ce41e281190ace1a0c36882550ca617a404286891b2214cc27d83a30c2e455c1398df9132a12c4170844906e20e1c5f9802f05fa255c166402f805e32e21e2c21f000a0bc417b80f30d120b44651868707da0ef217ec5f90d1a0bf4356434188be2de415488d486730ccc10f81d3000a159c17886830da209543448d9107da112a199c1d3043e0bc43438333066b077c1d04333848a1752169c261025e0c0444e890b115a01dc3374261854e270c5f18a63199209840b3900a841724dc1548cde83a7001410f82f105ee35ac10f82f10d0e1a2400281d303db132436785d683a700146fc85f30a8500d675b81d30c2100be1a0802f0b1e198c0f6803504161cdc39c857f0c120cd41808ec91d9e10fc1e241d382563a8c765406385f6018c0e9402f8682178401740a7814e118a043c005044a18b417882d122ae08a417882f701e61a1c5a0808684db12042438908814f246c237405d8ada1192017c3390afe1bcc02e80a70ef200ba0e9c1d31e0a176c785406385f604f409790110bbe4032017c02f06023db2002c005043e018c41086d905ed018e031821f0bd61e4400282c1285d097e86e90d7082a3c8a07bc04b01ed053e77e907507fa41ca031c00500c6053c12481db0741018e031800527be097c17791a084bf076c118c6f70739074e2ee8ec4829f0bdc0a78820812b0bc4168942e80c717fc002405d8e860ccc2bf86f30ef23e742048f9e80871c0470440058086018c021805d070e0b8409084350462097c6ff8e1904920bc48ab82f7012a090c16981bb0192054c1278da503a600141368cb108ce0852118c043086a048402e838705c208c429d84ed043e0bc48ab82f705a205140a78c6304e60e84121800503a6356465885ed1a9d13b6021824d09e5119e68383c319bd10d62808d9485f72a94559425f991234949008d068087010c10f862681630bc412a82d10475010e02e85e9043e1e44178868304be23f402180b10be6289c52f82fa86831ba437f40b1843e0bdc12f8769003a263c02e88fd01921e442f4853d068239441f5862b091a02c46468c8119620b2e5af92ae84bf087c17b80c90f22455c2f4805d043a2d4c21a82cb12c2369427d895704fa097a21ac21f0f2208745a982f70192455c2f4805d046210d41a0827d08ce255c12f4467857613f221ac5f30a750bee1678d5d12ae2ffc5fe425f94be2ffc1668d251a0e125c12f42cda66e4c4210ac9e31a0e33745478c9b174d0276233843080bb027402e8063807e18a202ec05d0d520274281854102e60e1c1708215059a40e46dc8063043e263a031c6a90a0615047a1868d0d724374017843511f6018c47b88f511fe1a542de92550de6125c402857f0ff60bec199443587da39d210ac05d0d5202742818215043e2fbc97c8043059e1da40258e510c5650bc0b9868d26ba0bf6402880b0dce10d2129ce6714dd083640287a5100e12ec3c58818813b017404e820d05fa0bc43c882d1000a08ec129400585fa0bdc8ab8153028a04840b986a9070e0b8412182bb04e2074c25e80051c310bf609081730d520e1c1708249047e37fc25e853b212a085c289839921821b6417e918509da31ba289d09522c206ec63783012071083604e820d09e70bdc0a79434841b093404ec21f05e21e4416884dd043e0bdc07391570f2201740b986a90d1a02740f384bd041a2d4c9ae880510161b9c13e839b086b1ae415782bb14be15644aa89590c62192a13ec62b07923942106c09d043e0bc41688791072e50ba04ec05d043e0bdc07382f10d06455c3c882e10b2237fc70c8961144e06ec1a484fb086a297c0438245092249f42c68121070e04641f68431041a027431a877703da370418083330e861d7c7878f0d238e3922106c1730d722ef4988409d89e60ccc04e8301041a00b40f6820b0af21bbc289420da03a4064306901a813b1d5c016809d0ef23f1c7c0409d8dde1bcc2bc857b041a027413e44f38e1215fc39886f3013a13ca2c8c6a90b21017602e821f05e20bdc343873d0ed2012c2ea473d843e0bdc17882d105a61a1c344915700ba17cc07385d51bee2f4c367862b1c86189c0a9814f073a1d8c9c5462785e20b443c884dd84760952002c1bf0009074e81c9095060231ba04ec1d30c4e02743e78eb30c1a3a9a166c995059a09e202ec5f30bd2087c178879105ee0b1402e87690a82140c4ca803d09ba0e3481d812f1e89137635c89011276248448b89330d36125c1ec868f0b7a18c42a8405d843e1e4417882d105ee17cc02e83a1029e50ba02ec38705c2048419c87610af2087417882d105ee093c12282bb04de021402e815103ce12f439e405d870e0b8409083390afe1bcc38487310ec215e43ae858d1c3206dc0dd84dd00ba1de40168f751f1e3e4439f8f6a8ebb12f429d873d871a41f47a2873d005a082a2c8c53b12820e7227ec2f701ce035c04385908317289452d894b14b2062c452400d801a1d741d686350eee07b419c87610ebe) (ReplayFast.packedGroup 6 0x444c118400380060dda059c36906c226ba04ac1c7038a3152032ca8900c900be006831d005d00e6683834317d100be017822717de17cc01782a5000a0e1410f8769131e48bc01ac03104e64dfc1c69377213d00be0178d8d042e358c08c8039005f02cc0178035143e0bca01ac02f0166159c06f80351cfa132201ac68917a900be5f780b30ace00141c2802f0b5e479404e8811043e0b0c04a402f816614cc2b38005070a00bc018937f05162042017c0b30a4e4f9426284bf01e6037c2998567000a087c22487bf05e24dd41058e4507661244018802f006a2402105c3ed041900be0178db50b6902ce05982270166363410b8d63023200e4059c0b3059e02cc1058bef001a00141c28031044a35d410a8eed04c1085610a8bba844b00141c2803103d208940528eed0be6098628a88ad11b6235449b8e591bc50896152800504f20bbc112420b816617cc2a24035806a2d3a059cbef043e02cc08c82f08167087c05982f7098a3a6a059c31d043e0bdc17880b302331a1c3448d6b03d902ce00682f70986131417886830d1219f49fa82d11c4631dc34380f3000a00c45a081191b7e18042468543071a09a45a78385006207a401783b301660aac105834104c209b47768087217d09b617f825e84d319c4275820c84bf097c09e812b1d8d097e807812f1dc5090629e92d10a8900be1c2802f006a3bb2115c1b503760d3a112c2c3285d08561928c68841b10c41de41b98c6600920cfc39b047a0c4a0a2d20f057627540f2856b24e206dc0df81a71c5a115c2da40f784960904726839881c712146bd40b19a6a15dc691403d9a9634fc2bb8d2c801b00fc034803d05ed001600680052342087c5f7913f0cfa1a1c36c924902a6051427a82cb286a175201bc3f121c5003697c800d000a02c40f28429241e038c34182f10b0e08f48cb828f006d038e006800501622754907927104be047a058c005001a02c43418b9905e603c40718e6b05e2092c17140e38a8a09b2058c00d000a038c112862d1ca644fc17b82f111c20eac33e86d1033e02c2071c5f301c5039e2438b7681c7038c0eb800c81c70e8419c8bef001a036c2df800519fa038c2a2824b234209f433e89310596175c9c48e2c81630e740dd81bf09f10036058800c818b06bc2d2400da5f2003419a82c1018900d62f08034818b087c04a800d000a03141cb80e70a5e2e1a073c00d018a0e5c07382f705e21a1c33e800501ee289c2eb86cf09224dca073c0050a4e0f1c293856703f9031600681df0739027636686bf0d96005ca06809c801b0034058c683234100362f9800c802b254415a8998801b003400a821f04fa0fa200ac015001a468400286890cfa3d5c10e8b53043e09f200ac00d043e1122006d2f90be6483417e82af05760034062821f1b0a00148ab82f705e202c416585e91ca2297c3678269002a04540ed815f09f6039c65b844d0c961fc4403935d1971039e5f98a5f01ce4e2a00ac0150ed1031610f8005093e37e40068d8505fa0aec04582af241a12348ab82f705e202c4722867d0d0e0b2c2f48245018a4fd40f684fb09d62eb40dc8cb7089a192c3f887f7100e1bf49ae8231194a240470f8f3e83732fcc073834104160e3413082d306023c2a073c68d092a4d74402880b0dce039c4ac931081cf193c243848313ba49745f0400d867208ac17e82bb01160abc90680050bd2092c122915705ee0bc489f80c90cfa4fd47ab8a5f060a15d45ff83a3077e0034930820d046232d41508ca4801b0014178867d1eae0bdc18291570372297c16880e727ba0ccc246838705c2003408a84f4801b2ffc09080c909f6051c106800d04290836346820d26b90e8e17b913f05e219f418282d101ce4f7434383a327390c1618284f887471624218422b85fa08ac19cc21f016108ae002824b05ee0bc422e822b01e619f434384c326ea4e7421886710b123992199d14f035e13d2182c14709dd0bf65f791a105a20bbca1742cb8a1245aa147c6bf22be1b3433b86810b4646e427c81b5034d09b66b985150609097e2b586550b0e465a0fed3f30b7102ce273928d0bed001e7608f3d1d623b7c7398f370166001a0e9c54b1e6d060e82f83fd20b100b6016825f082e102c2088f20805f060c01783f7081242d20c1d0b11e220ff485740ed9cf239cc1fb8f77000203b40c18fc8829f5184a318fea81db3f441fb8fd2805b097c016840d080a3cf2016cf270826436a002c0ed005a001417b82490742078401f40ed805a001407180ed00d1047e0df8d68805b17cc0168005023e07942b589d503a61504078936c823f14ec6fc8542805b17cc002828f005a0f2406d402d843e0a3c0028bc9264609b401687910476362a016c28f000a00b42e683c911c100b6002826d0852029c14785090bd207f42468bc90b9217348b283d50f220bdc08f83ab01920bf4016890111ea0b2c47b402d860a05fc1c3814f010e3ce4819802d062236c482d42fd851e00145e4826d0f22459408f82f70852029c1828db101490a3e002826d25f200144db82fd08c212f41828781000a036c00e8023132a26dc17e8461097a07f40bf8333043e3944a17828f089a3d1486f910520763efc097877e8667001417e846103fa191a17ec005085200144db84bd060a07f43c0848c84db038ca14425f84be09b420384091e85)))) (q (q (ReplayFast.packedGroup 6 0x51402883b3017e065c03a89b916862c6417a8ab1065e0e1c0bf868d0aae156c37386fd02d90ece0a280510d522ccc3468145011e01d4006805113722d0c58c842d0ab61bf42ab86e702e60bd41d9832f070e05fc0b6cbb906ba2dec430885f02d90ece4dc8b4316322a9c55091bf043101460478145001a05cc354832906460ecc05f83f900ea0c8c194869905ea05fc34686ad100a014403a8abf140226942ac43b3801a0514047807506462804194869905ea05fc0b986a9241a0ecc70d8051957e28041c393110d5a014420888051016203438686e70dfa1fa442c816c832f195c88c832f2302065c28e88ca87f30cd48c089911179051604782f5080a1b2c0a24347868e0fe45d8444384ea4c8c8d8443f8c82111c9a088c0887710ec1ac83651456325c5178ee9144910ee59b805108223ba455e44358576382a205cb1d15ee2c0c2058b36885b0f7c04744178ade017c077922688273894581441193ea0d6c55b43b394620eca205d12b085a37ba202c1e524e219fc2eb8dd30cc1014602889fc87e70fcc501862315ed0fe630c861f16e90fd61b3836512850fce30f862113e90f1e2088948811f00c4047862d24de0e9415d80f2878b2c0c6f78b1c811f00c4906808e87672cdc5818b27155a1ae4636438987120d9c1b2894c811f0f1404783b31bfa145c96143b3878a023c0068342871327dc1b4896886874c84577421381a2084a0fdc36706ca25720f8c4952621023e018920d078a023c0f88343001a0c8c0fd4343974a14745b441fb964e147457541f1801a023c1e284fb006205ec675896714be07c43cf868d0aae0c8c36d8bb1130628745b48b9b071201dc2108405088507c63cf868d1be225bc50189cd03e21cca047c3c514be00c4006840b07e600341e284fb02e600c452f840b076e1a341e385611ada361c064808f02c60ecc19183b1176a15643f783f90c6219240fd834287671a348d68b370ab215742ab87ef0e061b841fa83b31bd6192421d818c881713ec209817b08162bec1918b7a82f7159c2508d6d1b0e16c4271808f1c8a05ec6d380f4882725246d384118a4610441b383651121104645083691125102e9a3841106462db428584830d1a0c8c2ab86db1726261c2058a2088234d1c34685570db62bbc2858483162a281c4b9840b8e660efc7b843f387e64c2428e930287e74c0457943b7929214741db895306ca25aa1dbc369076d0f1e00683c70d72003434685570dc20fcc2108deb07f30fd41918ba10a3a2d921facae70a3a2c8a1f9c3f306462e5428e8b6087e72c5c28e8ae2878f2cdc1918ba30a3a2d9a1e2ca5f001a05cc1e28967149a4b5c98843c594be00340b9935d0d1a20141e283c7070615621e3c95d06ca25ca1e2c805078a0ce6403868d06710f163468559077b0ec419191ac876f0d9c4fe43b3966e25ac4b28c4312d90e8e52f9310871311147b8842108fa2e6c09d892486db1a342ac86b919c10d8e3d2870d0d1a15643358b9d096629b44e58f4d197d0d769a48b2a8687329c2418cd486831aa49b2926c86731b0c1f18367140d0cd6572851d21f10bf63f98c8f0a1e23fa129c28f05fa399c129433398f60cb42c2431d9cbe0a7c1ec901486272f747338bde84a7094c660430589660b8a17ec6210976399c4a780d113f10bde6808cef07b2320a179cf2d0ab1094e147862304a50b8e61a8d0d14da32fc6e48c8685a716542df8d9285a32464643851b12050b3e167838913350b3e1ad835d12b90b2e65e807714d50b0e520861d18a10ad63df84ac854b307c6168c0f188a285462742a18a561332146c04505190a3e1478cbb0c4629a2147c6210c3e296213ec631038e09f2050cbe701410a2e03b8cc882d705ac531861f152509f65b1945084f314cc8c541198c420462136d1771c2d09a68568cb8801b4be40064135890e120c4e04123826a048a0b5c6230c42338a043c08702d509868d38938846339ec1a7421f837e2fda10ec68d10324c443d386951a6a24d46818dd513c107fe32487ed250107464558def114d035e3698ec0816702cc06b8a46833b51740ff812a832b36142fb83e9076e0fb206bc0b301ad02564778095135d04ae137945c82330d840ca40f1a2c2517206dc5ff2785031629b8d74807313ec3cb80a6805f06d40de903e801b087c01780f10ad64e3418e802f01b617cc011802f000a0bd41c280f10b1a4dfc1c68cfd043e34cc17b82f10d120b1433e800d070a0bd49bf893f169e398401c80c50a321504861400d843e41bc17b8d3302fe18b400682291e360674828813d03a1031617a937f070a2d3c730856b007224fc28c90c30256414406286d90b5e0eac08c412b825604f48118f1b050206d40d781a681e30c74017821d01e202fa113d0c72176100c78d42258bba176c840421d805e17cc00282f5070a4dfc1c68cfd1a66151428a90c281e335d4400867d17320bcc0788240842f2fd462b836d175100be18e802e842b34349058d08816302c46a1420da8a610547368f2e81af0d8c4ad403581ae4c3401a90db07f2434206bc82907ea435c1fd90cc806b10141f990e8805f00bc01a821d042e035c31694451b1a0b4413a420b9e3242f41fe90b882333c6c8598409217d03ce3e487d4806b00d410f85ff27bd00d600283850be6087c17882d1006900e601c8a6a81bf) (ReplayFast.packedGroup 6 0x4cb201cc68d0e9e335c1968e39100a00e462f944918450c1e34682f3100a1ab4333933485e71e9417941418c5a015402f85d326461cec0a081430f9208a2019c6a50abe00cc3388de8816b02d40088305801a23a217ec51721310a961528c5885c71a5c34a8b0d2535094e58d832d1c6d044e5118c5c816b004400691e902e6044c15980b514be094c3338695260a32b44f08d030e3e350a129ca5f0d5a0574988880506c6293205ac0b50c4a41ac06d85ff1d36010412a830f04a50ace354935e84a7003439d862501b601049d64113802200348f4805102e6044c52f80ef0d4a045c019934704a6297c34685570dce0b8c28b8ebf196632dc656863f182d094e9a386a926221a54511936682273a6c006873b016a189483580db0bfe010412a830f116d02d6008800d00a205cc354811301de02d49af80ef14be47a43468b3505aa2ffc03c93110fde1a5407fc0ff18b903be19980ef0bf2297c8f4815d8d5a2014988836d060e48da05ac1170a5e02d43a841139d36004400691e900a205cc34683bf0226297c0778117166a02d416a816d17fe13ec9888559103219a43f787a70609044e02892a502264ed20a1c1170a5e05720a0d39b0a5e091ca0340ef866617e4356880b0dce20143d291e9060a19ac129931081bb1a140779400811f03f40b0407994be027c2ac40398c32187c670401186720aec00884fb067201e435480bf0282014403a8271226a15bc047891b00722e5c1e983cb01ba31f49b481430f7e4554365925282831244230407986720aec19c82af00220144006817300f20edc15982fd04622ffc1b58345089a050465b43458a3a0d121b5c2c106710d16291892e82870f4c1e5814285fb004403c834509f601440bd82ce832729446b68d87075a36aa0bdc49f0c0a045c1f48e99079607b203cc34506720abc00884fb00a200340b9868d0ace064c1e382c102f6297c03c9347032e0bf40a08d7b090611321a2c01105a20044354926100220ce427d8051001a32ac0f38055080a4f8c39d824f0ba9023e07281e1285a023a19cc05107020e6a0efc1df27a90b3e16785070a3a324a167c3f9194d0ace52e851d1495023e2b792f08023004415d808e84b32cec1ac8c00811f1aa404780bf14be00441578051001a05cc346821d00ea277c5ff82b2843b0e044ea416383ca15ac715408f80220aec0b18a5f011e0144006817304620b3a09ad18f0765023e00680510022023c0c982af02e6058c52f8135013e2ffc12c931111b21a542ba8d43195a132c6aa4135855e297c346837d258e1a4c356880510161b9c09a836d26223caca0c8a4c826b202c3738a5f12ce252419c81350c9d064e09d82c10921023e00882bb001a05cc0478bff043a064c006808f013e004415781730d1a2ffc0b18a5f05674c442ab8695260a1b9c6a1875b1aa90a6e2fc8ca88327023c0b181930a5e17e45ff8a5f001a027c68841938022023c0c9816300a2079c5ff8a5f001a027c0b9829b049e176474986cf03f90a6e0f393e302c908760b18a5f0439064e1df800d011e027c0b98bff02c6297c0c5416385820042047c23100a1004600681730022023c2b781930c5a0a4c26b829923ba105c1df920f04a20a048c080e5245a07842fc81a506d61ab40b1834483271aa404780bf241e01d45ff8a5f001a05cc34683a103c20aca047c0510536014494b8193001a05cc0478a5f059f2ffc10e408f828a064c0088051001a05cc0be85f9241a297c1188bff011d064e9eb805080f3127c5cb85b100f105f66fa85f5093e149c03cc12d0e5e03d2008c05102fa00443168293053201e491683990502064c12892a923b901e61be844280231aa40be80bf14be004403a800d02e61a3403c8bff05670ecc402880b0dce156403a843b13490a6e316829305321f24128929723b909761be827484b32ffc2fc808f811e205c988423185aa0df46d782b3046105f6028929702fa18b4149829923ba1f24128417d82e600340288011252e05140be83a0843b1a3404783b3102e495a0f7c259278601042ec418b90364c42047c2cf011d05f65ff8a5f0d1a070c04f93110d2a4c146a18c4b1aa905b68a09410828b18942ff9378811f1bac9884011a41e014400681730022185c312862d1bfe4a5c5ff809f028a023c0b2c5f9262105165ff81730439027e0fd854e8023004402885d70b824a5c04f82750525027e0288011252e28fc6ff808b2722175c2e082730cfe003407c86d10742070c2d585ad1f2a51940a7818a80ab045c2978e988067157c4e34011a41e0044316816c8023003439d932300a205cc3548e1d028a00cc2e4929704e600446ff842c8067051493c8e1d001a1cec8b29323070e01443548a3f27221044139817d1bfe15047ca94651fb200047f18ff31fce3fec7e78033013e07bc14d805504ba0ea423881650e3510b62a09465200d104616a812a828b48340288a5f001a1cec0b98145080a2ffc04789df0439023e2af808e880b079c297811702b50fe62858d1e868b2014405876b0dae0fe41a28bed17b62fec5f2911f17e90fe65778b31162a2bec88f8b2a876738e473b42f5912e148c28789b4832f22642918c6a82db1f7414c414583be4cfa047c4910d55014604782f500a218b404782bb00f231ca005c2bb1ea607840058ac080a3023c00681730d52)) (q (ReplayFast.packedGroup 6 0x479c6194449872a0252223c00d0a5e10a4169441789fe105a222c7f515860d9c4cc435b888a28141ad8ac2888b0d941ac8a328887125c742443f967a0d7c63442b98572310a21dc49725ce29da216c4971d0a27aa20bc4970d361552209c84b17d50e4e1af839316521d6c57c44118c920ae635b8aba81bf037c6a382b919690176042805c84d309a46ab440b96522b6457c845512e10bf627d856911290b5e16b82fc880b159c0f180e51d5a11aa1fcc68320790f7e0df875287b7236429581bf03664bac11f93e284a7094c2ac421f8236087c90c43afa5ca48121b9d25b166d0bce19689ad187a2a64618411d823a0bca1b5cfa51c790cc604185711b5a069c05c93a686270344176430f86ce2602183d0b90bca4212111c2c70db907ae29382230b0607aa17ec2391a290bce9428ad083f707ec4b98369140d0196068806485d31d1c1f540338f66361401942d383ce14bc20293e3054a019c07e42a580423a5a029d18100a50a6e00d83da8533128c5ab4229934a259a029c7bd00a507ae2b085491ad905060db81a681ff27a492e8c00816b0b7c31e407f8a5e4afa02fc5171649011e28b83c3060d00e60088051001a1aa401c8047017e017c45a83050fc61a5484c80730c6203fc5aa4073966e0cb40a0405f8072011c02f80e50889017e01c8011001a05cc3548073116a0c1434a80bf21321f8c02f83f90d5a2d5440586310dbe1b9c05a814080bf00e402380110d520034039807f01ba014405f836b060a1a540b98733082e017a0a0c8eb166d017e39993150912017a08ec32d232501fe35480510072011c0398011001a02fc0b9909900fe03fe20b811d07f101fe84c83bf060a1a5435488b50d5a202c36b86df0dce03fc05a841100fe050205ac32d06621ac405a819b95762cda07fc3050d2a0f4c1e58c7d06d60474169848904a64c4203fd11124e501ce02380392302004400680731b7a0eb2039c00d0022011c01c918105c605cc1a28dbd091201d402fc42d2621011e02f8011001a0bf41ef805f008e00e40088051001a0ccc03982b280bf011c008800d02e61aa4346805f063222d41828e9b0d2a0c3c35688050f4a42641e182f309760ba459b86d50c622d5202fc0470072014407f805f0d0a1a1c2e0862d0cfe360c0f5822900fe066c9cc41eb80be19e40e740ff8072004400681730d1a0d141ef81eb091201d421693110d2a15643f780fe83d70f7c023803900a201cc006801105c605cc008800d068a062e57883a880e7015429785d709221e0a023c011001a011c17e804700720044028800d06660dcc1594047808e0efc01c8011001a05cc3548073063222d4182909903d61a54356880510161e9437384bb061e0c1c1748b3711361b52039c6a900220a6c01c8047017e0034187862d077e05cc570825303160ebc40283130e1a1e943f082af0726104c14c829314760a94039825b00f610fa1d7c6ad1c724c1469a8d51195a350c50a8d028627201440587a50dce104c325864f042a11347be864485374c8c8b28039008e18b41df801100a200340b986a90ad602fc0f18373061e110c17183d517a61ab41d788050e1a1e943dc843b045201cc570840b06260a6a21dc2e30d5a202c37386d7100a1ee43d2830f246a102c1d48447042a192c1c9843b1475111e73384bb1efa0ba45844047801a00441a283bf007201440b983df008e122403a82b3085a4c4434a8307249e2c02023c04706660bf41b9c1e306e5011e02385f1085a0d141df844703c611241b9d3230a5e045c9f1815b0082238c96440478d820b541b983330d4a1cd43cc92c9008e1f4c0f182fd85fa0c621b9c6a926460b541b98253068a112c02580470fa6078c689444b85aa1b0434687990d261ab44028af10ab10f7e1ef803888930b8c988444786320dac18344458ade18b426c8ae127224dc2209c413065a2682189c3131e962ad203fc62d00fd110e0708e3a80ff017c2e087bf00fe08a2205c9a1065a102a0a0cacd02822b1a21dcc29185a4444603431386260d641ab8ac8860b389c74a4039802200e41824417801a4264291851d11ce22f21fcc50b0a46239419688b886d71aa445a83f30c3e49ca01cc03900220144006836b07f20c3c20b442d957e0cb46a64417801a05cc0bd82e3075a0eda208c15d187a30e460d889b18110fe6008800d00a200e419c83f9147a0cb4577850b16290fe6008836b00a20034187803906720f1e1718173076f47d41d4d3110d72496c8d6436b80720044028800d02e605ec1d4836b070328d41d68bff07010dae0068011007201440bd83a9075a05cc1b5825323ea0e021d6d11b065a0cd21b5c6a900a200e40bd83a906d619e495243a98072159c31285ff17ad0e0617193110cba0d16772834486d70b541b5436da6f636421b5c4a122d238cc54682b50b7e0f4c1b1cd8713ce190c2a14345a0f61e34521417b8a5605ea19cc5671ba205f20a0cad71592444456940b5923e22a46e489048073003400880b5061e00e41718173066605020aed1fd166d05068fa931102ba48da05ac65d016900e605a801100a200340b9865d00720ce418c814105650ce60068011016a19740b980390a2e0ce405a801100a200340a0909886730034159430f8e9e0cb41878bc518bd0c3e30f8619184100e68fa80391a6e0576183815d0d2a) (q (ReplayFast.packedGroup 6 0x656356880b0dce07fa08dc013173a17e41678cb715de295c31083652621043e02992f3197101f66ae937701b6355a029c05300fa046c08e8013021e0f6c1598d43119a1a541d482330585043e08d92f3033601f402986e30c4a17fc4668013075a12e461b810f0a7643bc27983d90fa20b0a087c11b25e601f41d68013075e2014029819b0dc602fc31285ff260e233408e868d277a4e8406980250c8629741c0810f0f8a094a08dd20d00a6066c6a4405380fa147400992f300a6046c05f811309c61a541db861d06e504de31285ff260e4efc30580248237014c03e819b1c0d03fe25184e7065a09fa029d20d00a601f4009819b01fe01d412c8b3b1aaa300419786950d7a24f41ed8d0d0aa6086207fc05300fa1474009868d03362cec6aa832f1c7224f4402831b0aa603fa029c05300fa147400992f30bfe189405f85f9097248348f4811b0a763a448779311026e0f64089413782ba1874489411ba5e6014c906807d002614742fc86ad101a1bf42ff8625260e02fc9de93a1004a03dc08d813722d20e0209bc8b5090211aa08dc07d25e6014c2ff80f7017e48348f480130a3a17e435688050d1a0d1412940f781a6150c14c40d389da1704725405380fa066c703819b00fa147497980d300a635541148b3b0a3a1a346958d0d0aa612b2029c01325b2014c52682290745034e0cd807d0026147496c86ad101a1bf440287a50eb24bcc2c580d3265e046c67280f70a76165c09b83ed21d904de17b83f114a503de59d862b0ada0f340c491b1040608842768315019203dc1ba837d1801046e28e92d90d5a203437e80d3265e20143d2854302360a642cc893d065e04dc1e2411b95ee0cbc484407d80fa136206dc5bd0bdd01f69798b3d053a4bcc03e8195062e02fc9068095017e121464d8691023606e49ac88190d3e036a04ac5150a8a025206dc11b0c4a17fc98380bf094e1a940f780db056a080c16289eb0626343a0f7c1170c4a17fc00e822103de0f7c9db41b98c4a17fc98393bf03710656979819b1abe02fc9068a97097a121434881951936087c9ac855b05aa1b9467889d1187e330c0e5944e85ab10b4687421f85aa18942ff9307277e182c4f78024832b17fc31284b9260e09cc696853b097a4ddc8508d5680fb0a7435f807d062e17fc31293bd27424c1c63e8025032a087a18bc19b061b4bcc6af407d83364bcc03e84fb0a0a029c2008d2880fb4bcc14e80530d22066c6af85ff0c4a02fc9de93a1260e12140128363077e0c346899169062e15d42fb841f0fae2a5c4f5807d19cd0c5e31285ff260e4ef49d0802522d21f5c05f935908261204234430d8c4a03a62ff93aa80a712843158299079a150c8d889e700a60d8c0748316853b4bcc14e8b3c812b112c0f487150e5a03e48e980951fad0a760cd92f3053a4b6c19a830d09f6144428284ef0bfe100425e81171d320a949528e71116612a40b644018c4a17fc98393bd274200948948643021e10041c544ef9a160f6c694430d9a721a446af80bf0bfe18949838c69152e34fc4f581cb20ce339c2768d0f09320c34742420d841a43c2276c60b0c862512209cc250e2e270a19ad2f31a250a76979819b05390c3630e8d5c853b48346af4235831200e20cdc30d09da08d4595864103360cbc27a833515060d94009892f063613bc28b8bd119f2104c370829d243913be6a18bf50d2a507a19ac3db125d066e2778b0b16460cd48c8880b0dbe066a277c64109de13d653f862114f913be541836509dd13ce2fc84f3262113be00984ef09e71ae46a244ef8bf20b3c98844ed861a13669798d4a862f10ac02e42b98bda0ae2186c31709b20c32273cb6b0945136626c862109c729241968a0689b3004c28e8af102261a541d444cb9d0e379a1cac487072a35ea186c31725e64b6c186869116790c366ab85ed18d22a5c158830d1ab90c5e97984cb062e18845034317952a121c59e851d09b21a94598919109c6202c40689df0dce1bf416a837d22b6193c2ce8317055e070c9f844d98a3a1a3424392051016203440386e70dfa193c2ce82af03860e641be8bff13be2062265c641099613642a9832f09ce277c1b2831b0f11139e28e80130d22121c2718a8b126a0c6c5fd86bd059235ec6e182af03860e647088d5089c7147400984870d2a4644988880b101a1b9c37e864f0b3a0abc0e1839906fa2ffa26cc64125e6337426c43db87b605ea26cd2f319361a4454b8d5706ca17b42438641071a379a265c4870c82132c009851d0bf21ab4402880b101a1b9c37e859d0386154c00986910c9e0abc1cc837d17fe277c2ac44cba5e6355c2f68d2d05723572234c5970e561f34335870f1aae1384696429985321d9c2349416897f1a3c3488ade89730fbc93c85d0895b1a6c5268d5b0b7a10ea08dc0190042046c25583df28d1128e5228a430c42317a085d4650c42042a244c3c907a231f2242cf79264911c653580d112b511be1b3933a88d74fa42ce43b5825a0ed21abc35706b22b62233cf7906b60df44ea932512e10b664ad80cb115906a616c81a888cb037c2468ffc88c714f48c54297825a0a5a01ec58b007a123406f80a70a8644020bec00d0a4e10a40be4395872a48ca230cb1312420cac61f445f9266316c1958b2e88bb1c9462a445598c22cda226c8ad140a0cac523444b922e) (ReplayFast.packedGroup 6 0x17c65b4119861a025601980ef25e612f408c80130d2e1ab440287a50c5a086c04a849709660efc2eb810f0cfe40f408dc3b70c320dca08cd2f3015302a46ab410f8c5a086c2eb867923620e9407fce0f04e903be9798033043600440c480391a5a00cc00892f30436062401c8d5f0066086c008818900724bcc6ab92f3002200cc10d8189007202a665c8d4b0572357204accff1a06342415c8c8680a715c404182bb03c205049164011802200cc10d92f3012a00e4077856b00a602a2077c0330436025401c92f3014e02a657a807908c21f9c45a85ed0906104422a40a78c5a0aec1d287eb041e097204ac01125e600cc2b480531a2501e6182845e80a718b410d83a51b8a1c64368403d8aee1102008c0330436014c01c92f3002200f457a84610fb2117422f82b908a900f610d80390c5a0e946e2803d047250e413a4053a5e600cc00880831f96344a008c0530066086c01c801103d212349798543116a029c57a87d9247a117c06f861f0bda39fc82d8e810892509a029c0110066014c2a180a70e2a2bd414c8055023a0b8c3f192510632121c402880d0f4a1bf41ff93eb0396071c54c88b080ab03e40f4845d0e5a02547eb8dcd15b1014e351860123661acc1e6853c802300cc029805508c614fc07c8a6104360044396846480ab014c01982bb04360e947e5801127a6150c01e87dd1b0d014e029846314c200cc29f862f04360e946e2871900aa45e407c8e3f0b161d2c802405594c203e429f811a80a700cc15d821b074a0a649e9854280670154029803300f214bc0878039054a22cc254875080ab014c03c80330a5e0a9402a821880f3014c05480790066043c35485ff0c4a02fc98383a700720884085834506660f1a054c079021e02a403c810f00a600cc0778dbd0666004c171818a81df01e4019810f0026014c07f803904420844077810b8ace14d40ba91290796132207fc0790066043c009805305c6021419983af100a1e9427180ff0c420bcc59d40ffa3d20ea2054c0ff0c32139a042c535053101e6019805300f20a4416b813105a501e602980331c020a440298033021e369c03c8cab03ce4cfc04f85f91b4e004c356880514be1a342ac86bd102a1d04544407980a600cc17e80530066043c0f3933f0aa62ffc04f868d0bf2004c3fc4033821e23a402981df0522014c0548033021e021401c819f0216004c354868d0a060ecc4028bff00f1042e029810f010a02a400981eb0462027c2fc8bff0326297c98940a981521a94707809f17e6043c029817d010a00e4101801305a21a341d988050eb21e942ac828f07e6042c92240a9821e021401c819f17e6027c05480390406004c35485030bf21ab49888805051e0fcc08587590f4a4912054c053021e021401c819f013e2fcc10882212582080c009868d0b1a0be489485f914be4c4427d88a319b2065c17a8d910aba0324290828500ee173438180af016e3dcc054818e810b014c2b4847700a6087404284b1021e014c2b4862b1572027c5f9801305a212c434683b3100a1e942ac810b14e90216148810f00a604640428915065e2c0a08cc0530ad218ac55c809f17e6043c009868d023205f45338559100a0b441d9411980a615a43158ab917e6043c00986a90bf20214281809f0d1a1ab440287a50ab2042c31081d1065e27da042c62b0ad20f3414b8939234e0282022c0850032011445d410f828617fc31293070232014c979810f017e0ce490d81ff0a5e019e02a82a500cd050e02992f3021e04640f782d7026247bc6348a9725e6326c1c68d5f0b6e11f40c240678262045c297880f0286019c012816f0756175c12685d084330b5c098852f0c5606e4a0393e303c6203a0dcc62b00ce009430583c9049a175a04cc5270131046608c81b900a64bcc08780bf04320e9c59e8d2d0bfe189496d8d0f26b2326c65c8eb523de13fc172421983fe150429241198372043c9798d5f25e6355c10c92f323de31a465c85ed19360e3408c4219a5e62a5a0ffc8b5089a1c5407c872d137507be08783348373043c029856704f206e42ff8625277a0b7498384b9274205d42308af5089a117c45a83d9017e1c5404580771b3e20420dcc05304f22cf4087805304f24b6c0dc853505321014045816b0d2231a46af89eb1aae32e454b826919ce17b41588077284e0fb46ce41b980a609e40878d128263159c3aa410f80a6043c0ef82911c0a119c19c84470e5a03e40f78c9b13d600cc0dc82cb026212641458a78826305ac0ff807718ea04c448541ff915a2954098c519026107be1488339088e03e4702872d0ad218ac1c68dbb0da1043e029810f03bf0b040ef41b9811600020cfd2a906fa06d40cf410f80a6043c6d38e4f03ce4cfc1c691ef0fae357c65c8b3d1a5a355c6878c031aba09a475a85ed092e0b242de8550821f014c979810f0a82140c21480f902371cb41c69008821f014c10e92f3167a014c087808b25e6357c65c8a971a5a24fc6ab89eb19ce0f6428680cb090601dc000812d07d63ebc7d685af04123e1409e8eaa821f4bcc31583cd04620a5c8d883eb071a09cc65c8d2d1aae4ddc1ec90a280a7043c0298ca6821f014c577811b241a043c02992628237046c087801300a62e7465b8cad15de295c34a832f06ca1884481821907b6321a08dc10f00a6046a0cdc07503f5))))) (q (q (q (ReplayFast.packedGroup 6 0x44c35a833f0d5e13ec349800d034e00440ec832b156107660088b58834f0c841928963158e2b2c5668ad3092e385c08183d907c1058e0b18011156205c61928ada82c70044190832b16b1047e00688c681df15ac08f811301de1ad435792670cee168c408862b18f1047e4ea81e50ad635e40df81b7232e069c0b1924108ae45b42e8411985020462077c6af0cee00440778171070a4e1408f927082e31abc33e836a81df1abc33e80ef02e20d3a077c9d504024ab41f6801101de076477680a711be00346d940ef835e03ba0ecd2ad067e1ad427d83ed0402076410740a78416029c85a84031e29083e4ea80111c62397412f85750192397c80a8e63053e125c04e84b70125080619f856b0502080436c800d0231080635a8d6f0d5e19e40ffc03f0ba907be00888d283d700441c841df8d5e1ad433c86a11c9614f20eac9d107b226f20e8cbb9175e18c45da41cf8d5e19e438541cda11e44242f290e8839742442ef90ea838f44ec07e41c585de36820dcc5450ade230a05ec0f901ea02f426441a9a4ce1aba0cfc4350fd5065e30588b31175064e66388f51366032c56f418b8022137204ec4ff1cdd020e008838e8047008c5134027802200341c740238d0219dc33f86830436062ca0686830cee1b0421a923b0709008631685710106008481e913907f2499c33f86610436062a010c1d5010615c404e800d0326008c010801d0792009c3e385af0772391c9344193813a18b40c99149036201620c9c0830c5a37ec04e862d1caa1f6a04ec193010640f40d884930139064e2b880bf1d1e17f433f941a831f4e7c368418b8bae1b2c3454183802249da0c0c4c5274d00f624e803c82f7006c9fc412582f604920bec1e11afd05ee0bd840307f63baa0bdd055082a3b9a01bd0f5006e44220bac5470b1505be2388a04828712147bc8970801346e400440f3874a3f2c15d821b001603ca09fc011027e37f465c8601027e050c481801106422db209fc13f02db0014577415d8ad64ea20a1c13f000a2bbc3578679283604fc5398cb7190e001453984bf0d5e1a84649849700222db46568a57058e18841b28e13196504fe0068c1715de004418f8b6c82630044098832d287904c60088b4706463052093cd750c0620840aa84f0824b060c778411d8c4a0244217411b8c4a4ae208cc1ab034e02e43ef4117829e049c1534113801a344a087c011006103fe15d8f5281df06f471840a999564d3a053c41507f63c4a04acfd51dd604948094081839a071c0e28c0c80e739cc00983fd1cf1019e1da83ea80bf240c49a83d9124501561e69404802300340084053990a03b44e4403381620f643804013830241040c08dd91f990046029803300260154008805f0c5a14bc08b81e31d3202a4a0d405f8022004c702803300aa35e468940558022004c019862d00aa14bc16b806680ab015400880131c0a344a02ac0110066017c05340138066004402a8013043600e404080831f9601cc16b8094810300cc0088055043600e402f8e0700aa00cc008821b0072017c009807302f60acc0898695023501ce08e87e321320c14039851d057a464202fc21b0c5a0aec7e5808101fe371402f825105ae1efc0dc40798386365a02ac0330022086c0778055231205ec03c810f0c5a39549c5410f8436462406f848d247a3e840bd91ef022e18b464d838d18d227ac2ac8e8d20f21f2c6c18573094e043c2eb85d90b7e1d142f484fb1bce407c6a3410f8e76400c0b682eb09f6102c57640958ae20a246c140798d4a086c16b81170c5a01e42eb85d926fa091414981cf04e901e616b848907920f4459a802509560f241ef40558066004407780550c5a086c352848d25e61f6422e8af500f222d406f85ed0c3e02548f7844b0a2a15148148e8320ea3a042f18ffd05d62b64462839515d227ec1c940958fb211542de86310c1e10849e08b1e80ab00cc00880ef04364bcc08785150a8a0154152813f012a22ec12281b11c99043e5a0867f1c2903be1d280ef0c5a086c6e280ff84720e9435280fe81df0b5c18d827481534f8c127824d048e0a4c68a834925d5025619884931c41017e35281a880230044029c0331b1e02fc32e4011802200cc10d805f007206240298da506660b8c009809502ba38344f286190f3a096c63283b6812b00cc10d801100a6369402f803903120ccc1718e07043600e42b481890026369431686ad100a1e9469b81131cce0efc0ca837280bf00440298e4f00be357a03dc25b00f5017e00880531c9e34b400880531c9e02549a7801100a6025405480331b4a393c316821b0bae16ec6ae861900bd02a600880531c9e02a430c8d5c815300440298e4f0066369404a83bf1a1e326c21f85c4812b004401980531b4a393c316821b0a6a02147d0836d07a60f2c0858c7d040209ac12d80951aae2cf46ae838d0d22036a04ac357179a2b0a02fd1ef1a1e2cf475a8c9b087e10ea029d2f30066086c00880ef097a017c04a8d2919de348458880130072383471c8053100a273c3d293b9077e043a04ac0950026017c97980ef097a347c2fc8d231926349c15e86ac812b017c9798d2c80bf4bcc077853b097a00cc10d805f0072123406f809519c6342c6a38d53196a40a41ec927921c9025610d80390151017e08c809501de00cc02f83bf021e381a02fc0131a1a) (ReplayFast.packedGroup 6 0x336008822c81471a441b286210ab5026e00681ea80a7032c4ed404d894210944f392ff24fd005e3128a3f0bfe005a01fcf8d007e3e12020c77d0146026c7c6803f89be3da200ecded013239a200bc0190022007429785352216189400b86790ba6174470080310a72086c9ac800d25b633d469c83bf09f6033200bc6250082442c00e85351aee00fc0268017249638ba026c01d2216189429a8bab008200fc07385d122ca00342e9853901ee0f5405f8da102ae06d410d932304de1a2c0dd801106a20b7a020c6250cfe49c401f80e700824a8c02640419c02007433f910b0d0e14d402087990a5e0fbc2e085bf0b76043c00e80c90a6a442c297853909f600fc6ab8cf500a60b84098809308fa060c1708d39096a1ea43d186db0a9a0044028857d0dea2ecc75c842280a7007429c80fb003a00fc31285a90125013600e85352216189402093c30cfe1a1c3cc852f07de07e42e085bf0b762eac29c803f01ce0134012838b006234e46ab80ef01f64a24076805313c6275c4e181d508420f0c86440fba7ba2bb2077d43f251203b402989c3130a27441e182c7082d013631285c10b7e2eac012838b09e10106917804d0b8200fc0c5401d808203bc00e80e70b66159c01f910b01f607d4964816081f70104073803f0092058207bd3950ba5010607780e70b6615ac88585670c4a4f0c01f8a4f02c200346d0403f81de442c0738625007e17fc07b85d303ea19fc343867900821e642b385350b6503de31285ff0492196a01fc5ff007e467c0fa40efa21610c407785ff0c4a442c07381bf002e196c2d081fc81df167c8858625037e063a073c5ff03ba006206ec3851926397c05340cd9bae343a061c5bf0bad030600886f480cf26fc36e8aee80ab158c9874051843600440ac404b801a2cf201ad3e501860302017c013003200bc190892e805f00640068b2a8027004c0088019175100b600883411775004e06e800500261abc33c802d233e07fa016c01100aa037400980510d6a00640fb84d50d5e19e4016802f027e033427d8035038606bc08280fb098608dc2e88093068e0ec4316837100ce0aa403a8a9f16ee26e43489232806b1ad400c81f709aa00b4017813f073a06ec08280fb07da024a017c6af0cf219dc00c81f70d6a1894133402d8032123a009c05501ba006464c805100aa03bc06e80190022123409f851f019a03dc0168013005e3ff4073804b027a01a479c402f8272467c79c4013802206d400c854501f6130407983d31ba60d2c0da8012805b00640178035050200b404984eb0a8500d601a90d71f6a10f487b40358032150c2758093249206d40dc8013832606bc009402fa51a00d42a2802f086103de09f8019091a014407780f70502467c9248117251a00d42a18545093e279c26781170d9e024421940f78032123402880ef1796041406480f701f63b4407340f7827e006424680510022024c94682a923ca073c17d40ef80222a7c1978b7881cf416c7fe81af0db240cc0978132819b1204073405581ba014400c80110c1603bc90680550ada03e409f81df0a8a2ccc0c980cd200e124c1f48ffd07f63fca02ac01903be006406e80ef241a065c028813f0a3e182c3158011032606a44a28e4b00aa129407b80b70cf2086c1f484f90aea073c1d891950f9a201c1d98aaf19ba1a4423741cf82e6355c2f68bb6835301440c98019002203e406685451b6e1b42077c01101de15c431581a924da2aba077c0510c5615c40d48011065e2eea06ec05100220764195800d1561022e72583cd01b9014600888d680330064077889f0032022c48680510ad21abc33b82648117022c0e7811301ff004407f41cf839e022e00c88af011601460288019127d022e07784370116003403b833f01f21d2c0004103858e1b7448780998786324a028c6a90226001435480112042006604c80690032065c08192ad0402014408992491bea03bc140820b0326004410c80771f961e1a04cc05102064ab4089820101de2f2c1078a2701321cb407c8294841f00443c381930116086403b820e843300449858af8841f0de4105c72d1e91014608192ad02260804077819300220cbc1948a9d0a4601445e589ed0416022c54f807702e6080408180ef1d623ef409c85271e91082e5138173050d0146034803f0032065c028420182064ab40d3c0050225040e0d380050206080410583211679082e100810300222eea100c201065e00449364201800a069a0c9c19306420ca40068970832700444c2832f001a257a081c1a701de004419f86af000a19e407c8103032625e44bf897d12f6257c1ec80cf07da3fdc2f6898309e2467c3944193820600445c9801102062ebc00881a7000a03bc19f80f90206064c06686b504020f641f68ff70bda2ee2100c2bf01de001407c8011058213c4389828107da08045078a13142228641e183d909ee3fa2066c0cd01962a82100c2c10e26000403b8b6f16e60f647fb8fe504f63f7c1cf8270832703bc00280f9002204fc0c982bf141a0b042788713050220ac5ad410381de0cfc0d3800501f200441908103027e064c4b282c1057e13c438989f3050220ac56e41038642069c0028b15067e069c0028321160e0c840d3800502060f645984103892e040c07781a7000a1ad427d86af0d260c8427287b10f4a385c4b941a781de)) (q (ReplayFast.packedGroup 6 0x363c1eb86250bfa4c1c11d81dd03be0c7c0ce8baf07b22e4a0efc8451cb62cc20eec00d186a317425d8e5b0f5a211438292ab16b1073e31d802f0e7507061eb81c0821b077408681370c4a005c2fe800d260e07646c783d70d6a1abc33c80f70e520dbc12481dd021a14f45e9867b047618ec35486410112077c0fa815701fa4ca40e0c1cf044e066c05881c083eb06d41bb848f014e073e38081ce83bf07642fe86af0cf218ec00b800d0582363c35a872906de09240ee853d063a00bc39d8157036a485a0eec5fd0d6a003429b802d00bd070678b8403218904360ec85fd0d5e19e41b782490d6a005c29e810d038202e40ab41d98bfa005c312865f26f21abc33b867908a21ca20eac70101620f64679403f8e0200fa0e7cfa91e2e17ec86241cb8a5207da048c11d0bed000e001809106ed07160e585dd0bb6422a0cec0671539018659589ff165a18840b991ad18e200448df80612621066e1128306831b0f2c0614081851a374c2ec403f83d2324c09e80811dde41842fd803e8303066c4ef41718a3a33fa00ec01d0f2905a672e8157127d02960f480a48277124409d41638532005c2ff80d30a8504fe09f92fb1ea904ce8c4813282b314dc1ee41238a660f7208fcc9d0233046408f81231a7e18048c481591b52345c69e8d311a6a0ae469d4159a5a6345c0068b21018a363c4008cf7173e19e416392a504061b744ec879b0ca104e610d82348247003459080112695047e006802d1251046608c89290a46147c2868d3f1a62381468b411989f604641ee8d3e823313ec28b851d0a1633dc6988d17027217d4108810a819f004c08f893e813b00642e6816881332be44b88077140901361e6862b0bb2022c305804d04c101c622d9415035602e40c0405b95722b1200ec01100e2016c00e832d001a2132038c01d064e016a037c61915fd016e02d801110c20c8c00e405b80b6216a030c51d027d016e002805b003a0044191885c803b0074006885a803b018400e831f10dd01b6006802c80d700b49aa40618022218202dc00d109d012e01688c6803b012c44783dd0a7214cc002801d03ca15ac08c807100de048c15b805b06050076025888f000a026442d80cf00c20f74002852d0a7213ec035912f003a0562035c06d00d620e4412809d108d033e8d48de0803b0a0c51f801d10464a1c419401d80da01ac067886d003a20fc3d687030b4d0566036806b107620b443a809d84da169a04cc04b111e0f7429c8533000a0262030c3dd000a14cc29c8061013300b4417406187ba13ec29c852d000a026413b853300c2208c0f2856b02320274091c28324e1027603791bb056d02661b480990e4e1e9c04e80d1096a125c0168830813b231c70b8854813301b403585a725c60632025c04b110a223c00283dd09f601b404c809d024600b44178529106204f424e857709b61eec38784e1110d048e42d807100da1f943e087070f761e9c1ee84fb22ea21b449380d122f6209c411847b02b1027604c802d1065026644183dd0a6e0a0c8c4812109f601b4038806b02461f043818707013a45ec0b1817110fa45d42d380990cca20f20b8c577093a46241ee853702461eec38784fb110e1384439409d82461eec387885510a20274429416382461eec387886510ce218c04ec577013a221a091c06d00e21f94890887c809701b4035888f07ba012c002806102462cac41a91890a6e22044388cff05062ae472a8563108221dc2d39177089d048e030804b000a058c0918e551085058e1418ab92782158c42d887f07ba13ec036806b01a2169c39387a70976366c04cc099231205660ac882c8133026443a4061800a00b2025c00510d6058c03082831caa216c036806b00de45ec3b787710db61b942d388410fd21ff4310804a80c3058c442885b10fe45ec3b786db0fd21b843b6869f06b201c403784a1111621ec30c80610c29058e0b18171000a21ac1ee806d00d6363c42d884310c245ec1908771106e1b9429b85a710fd05c6036806f10d2222400288570ffa187430d88490c2621e20b1ce5502470014141404b9076184c41c402f8c4a4a7a016c02d241a058a016c02d064205c4017802d06420ca402588030d42067409f8123166d067601683210339048e59882b9162900be090802f005a0c841948601009500b609181210059048e09086010025002e8c08475022600440054095824602520dcc74d167506a67d0802119b9063e16c8a0481f303e409683e881f3063c07c419d800a2cea0cbc4530919043e1678cab021e369c48d837b09f602f609c85670d52064c08980190b9a001405e84ae832700442148030831f127c98e418b863e004a05ec0490179058646d8011023e23220acc3c30279047e191811e817b02f4268413d801a019c46341398ece00e2099c005118d04c63c9836e825f00441a040bb81760712093c01f0535045e0b982cc820b1a1c0ce40e3855e187c07140fb8c8204fa077c21b004200e2033c06700222db2033c2c7063e04fc312801705c217fc07784b101f620046ba81f70cf21a8427d85d31926080c60b879b00cd03ee1918cb881df04fc2ff83210646189400b80ef120204c464282c101a64de2077c13f0bfe0c8418f8625002e20046ba86790e5203bc12088df079a4eaa077c13f002203140938c0681cf0aec1d2821b27a5) (q (ReplayFast.packedGroup 6 0x2fc95d8009802e01440188a1708fa002419183f5171228844c3861d00c900260188b2b237e1ab440686fd231a1672003c173001a01641de8007006e00e40048023005600fc0dc81f0807f0c8c0f88619177100ae1de8031166e4cdc08b83230d5a2e0c5d18bb1101a121c31086fd07fe01e450d4023801a00e402c8173000e00dc1de8031005612540118043166d008e0038495006200ac2b683cd001a002401c862b02e6008c1918b3b032a0182011c007092a00c4015800d007201640b98037077a122a004c039000e18ac0b9800d005a15a400483cd010a125446381ef064623440ca88ce8013001c2b480310c56008c01c8059001a05cc01b83bd0082011c004803f25d2281a01fc02d0c3a00fc463852f02c9002693889d503ca39540a081bf036e047c9b785b504120022023c3bd008d01061de81930082011e59b933700870c8c50d91e31761010601f805b156100fe19189871772084c5c44039800e13ec14c80d6806f00dc01c84fb0532014a01cc031030203bc1d2825b007e00e459d8367150d00fe59b8323061d00e63ce8993175d00de315856900462ae44ef402b827203fa003c031001a1aa401c821b000e00ac360803700ea07ec00686a9006200e4003802b0d8200dc10d8a5f077a05cc02c803f03e100de2b386d10b9604ec017402b800e00e4108821b0442080c0188173001a00b43549129005600dc085809d118e058405e80c9059213ec09a82ec806f0034003817300b200dc01fc51d06b900de0188039043600ac5ff8a5f03e100ae01689b9013e0c8c19b88c6800f00e410d8a5f02e6003402c803700a6001c5ff89df26221a640234007807200c40208ddf001a00e4110821b042200c401b80750056010452f848d00b205cc097808d00a60e1c01686a9008614ec0ab84eb073a001c0db85cd01da12541c181fb262100ae8e880bb2635001e02c811109d213ac0a38093024a00fc10693cf036e001c039802a808300c400681db025d00de01c8031001a1aa406e80370d9e172c020802e81bb00c400686cd025e01060f38e19037e332a01bc0390436297c018927100b200340b9812f01ba1254082809f0082170c2e385bf09220fa492c803709f6016c0e840418abe0104248818481bb0034938812f01ba174439d803103ce00e41d0839d04921bda06ec0310072092c6ff405b83f61a641918b3b00b64d4450340d7801a016428b92c30685011e5c48b7b156228841b28046819f0f3c0de85351c05031e0c588c6818b17b402c40b180da24fa053c48300b102462068058811f102402c408187fa016203dc41500b101ae201805880cf123434880671d15016602c80fb000632da033c13f1655016602c801100ce05b40184063874a01ec6ab405980ce003457640558bfe28a201fc0d7117e00fa029c51702e101360298b2a808b07140e64043949e023a020c173021e327a019c24f073100be01680ce8007000c0df85fd002e00cc3058059005e20742c5402f805e1ad2019c04d0235000e2fe80170d6a000c017c5310395000e01786bf103a17f40ec86af0cf21ca433d86250d6a00cc017800d002e024408e80030a7a4ca40da81ad0e76055a019c5fd049204c2017c5fd0d5e19f40ec82c11b1e00bc31283850c7617f4983812a805f18946c785fd07da00bc98381d904760b04006863b002e00cc0208121018a1abc33e867901ee0dbc3948249008a055c02a8043039e19948e8826f06a9015679790b7205a415c391908c80871c0402a8e5f0086085a022c5fd0d5e19e40ec836f049219f46c783ed005e0b0400b81b500c60d3c06e8045216e029c38040639b1e06d402086250bfa076435a81470d5e19e4394836f0cfa00cc1f6802f260e08ec160863b002e244402a81a31cf209bc1aa8720808300cc3128d8f0bfa0fb4017930703b208ec35a82c10c76005c29e93bd00d201ac02a804127ca2514247404180c64d54776892f1e5e40b482b908d1c824c9c9f580410b01018e040806301610206797902d0252415a035c0170bfa1ad429e93bd00d20fb4006808100d60832040c02d027900fe7f88ebb082a3fda019c5fd0d6a1abc33c80330296054401f4055a17642dc0cd80b0808b0a7c10b820d008715dc08c403f8c4a17f4357867d0cf6005c0d68659018e04dc24740338bfa005c312853d0cb2392c247402f8c4a17f49838d8f04761ad401f802f27661762017c6250bfa1ad401f86af0cf600bc0d68002805f07641608d8f0c4a17f435a803f03621abc33c86770cf60924983823b0c761aa400b8641005e392c019853d0382054418e8179026d00ce0d08044805f17f40ec82490c4a4c1c6c7823b058218ec35480170c8202040178385063a0702017c1d90bfa18ec31286af0cf21ca41df824904061ad401f81c3260e363c11d82c1001a005c026802f03d247a4062814b036200cc021819c80670f5c27d820d03aa00cc4228809198a12cc3d287cb00aa0c7c54887b480ab268c0818b4c809b005c247403f821a07641608d8f036e0e140dd83d70c4a17f4983800d0c761aa400b864100aa4ef49d0853722524c9c81f8e4105b60094034803f018e1314261804d091e024a02ac4fb03b20b046c7810d070a06ec00685fd002e189429e86af0cf20dbc394820304920efc0ab80c9039e199402a863b03b20b0400691e9002e) (ReplayFast.packedGroup 6 0x4fc05a4023801a016a005c16902e201fc029400180160004015852b012e0a8436783d30046174c5ec87be805f412c883854b21f5008e005802b05420f2c29588b30222056c005802b054214ac24f81b32285005675e900100d63fc2000c4750016000404b8052800311d400580010b9a008a000c16b0ade1b3c2f48475001637d46b0801501be12340c6800d006600bc026804900020a847e5807902f210840a78fb300ee0502024c00b1ac211d406b4001809a17a4019802f08ea002c00686cf002a35846fa80491676000493780ee8003037c246807700020bac7c94049877e11d4005800d02d61aec6fa8d61002a037c30f804916561a441b381031af60abc645404988ea002c006816b0d7615bc6fa8d61002a037c246804900b6322c348836701c5012635d812b01260122026c4750ade027a017c56f08ea027c0058d610ade11d400686cf031a05ac00a8df50122133415084fb027a01e40bc8135005e041c026827d019500be005816b08ea37d46b0801501be12340178ff88123002c2b78d610fb9012606787108067003423a8082802b17fc00a40238542014a00ac00b1bea18946b093a4801711d4029801500460f2c06c88b3001600cc015852b1d324a92019c033031200aa019c03308ea044c23a803301d6020a019c475001601b409e852b0066076c0af403388ea01b409e80150db214ac23a804901be123401183cb0a5611d409a83e900660e84121804480671bc401940498922496201ec0b9085e0aaa015c47500a5002e015803d05e20f3400a83d3022a06bc05b81b5001603d201ec02b079a00541e983cb016e1efc33e8683035e127c0dd81b5022a06e4005c00b1c5500ae00a84750046014a00ac49f0d9e15bc26384c3002a07b406186790b82190c6ee80f8802b00ac05b84c70d9e012400a87bf0ba10056015856f035e05ac35d84c70ada159c23a85e9002a086ca1080a50256181c2ff824b01be123409281350742024c048811b007a18c403c40a585de08aa00ac21b0ade15b4a1085e9001a17fc00a402b8986131c2b6856f0d9e3a642eb85d10bd206a40599421014a003400ac24b0ada05ac23a8567091a037c2b78093002a049435d811901b600ac7dd827b215102ce2618e99098e1b3c93540a58d9e131c2618e990bae1744052824b06fe0e6a052c47509863a640d4856d024a15bca10816b0d9e131c2eb8567091a037c2e886bb016602940758093019a09342ad815f0dfa070c2cd85750bce03c2052c13d049a02920d4c4c70e51045e79a854b1e75024608b848d0126414c77580911b86033206dc13501b601e2081c1a90205069636080212531036e08c80da8213008403940c1804201d201ec6bb01be379c0f5402b81de04246f340218272207c028807900b600840d28d810055008626b8020805f108406b40219af201440108119091a037c6cc85150a8a4412015c0210d7203340f580c1084204d46f585bd0c6200bc364803d030600ac0058c40834b1b040b68d828273185c09c8051253d033e210807881933fd47f7819b1ffd022604480cf0192109c006874a8193022400680c9027f016c068809e8193033c05a408981924ec42b581e508da16d40d2808923724692044c01101924ec42b581e508da16d46bc927108ae022400d940f007606940da813f020b180426e40ff802e014a065c0cb0209033e0648123019e014a065c0cb01fd07167a381d31dbd07060de905520be01ac77541bd837a02040ca8ef0837b3b9c03d9058837308bc9fb41a99c5203b20d1c0bd0aee019202cc41b00b1068620c8058833b107402c419b87e201620cac3fb00b1064e1fb8058831f101c02c418b881e01620c2c3c100b106061ec805882f3151c219411f884a047a0bbc3e5023d05ce215811e82e3160c08f416f82ee047a0b6c565023d05ae2b0811e82d3157c08f4165894e047a0b1c6bf023d001e0738006818f00b406341618006058a0a5ce890995050e02481c6821b00449954099890e0162049c6910132368a046c08d0219018e95a8092800f001c031404d800e013204cc00701310506003818e827f001c0b4413d800e24fa09cc007035104de003816e826b001c6ab4131800e09a203ec00700f904be003835a8257001c0a14129800e1112059c0070165037e00380de824b001c0b54015800e005208ec0070fad046e00386ec820f001c0834119800e0e32084c0070211045e00392da821f001c64d410d800e4d62085c007111904160038af88207001c66940ff800e270a07dc007160903de0038a6a81df001c54940ed800e2a02074c00718d103760038d5e81af001c67340bf800e300a05ec0071a9502ee0038bba816b001c68740b1800e28ca04fc00713d502760038a708127001c502408d800e0afc7d04079800e3572039c007152d01960038d2c80c3001c160838c80b7001c59e4053800e02c2023c4a1023d010e684806f1a19010635380b4800f0044003403f93ce047a01cd03f023d005e00b83dc806f0f0c02c403189fe0162017ca1500b100ae348835f1025008e29587968033120402c40178a72180400c40099db2152c78f4007801a1aa402c8007002e002427d851d00a60a6401180cc80131aa400680070bfe00bc00480d30062008e312801701d100260038173001a1aa405f8009166e00340b980070d52)))) (q (q (ReplayFast.packedGroup 6 0x24797403b800e000412581f68073001c0068001084e0572007c3a10576001c009839d07ba00e401d8209001d00f600388ed0d5d00e600380010c024bcc01ac4dd0546049a019c39d01c21e12009c47f000d0026794854b1db500160048bf90026001c0068009084e2cac0008005160d004e0068001002600dc5834013801a2bec0068001160e004c010c3bf003b001c40186010065004e006802500160014595400b802e001a002c007000a0f7427d800d162a2cec598809900e90026006804a800b001c006802d02650006000801d001200141e68e1c800b0004004801d033e1dcc3ee4001800e0f740048537024600048cf801100261162000c011000a00b400483cd000e0f7429b801d0012048c005833d0366004c043889f0c02001c00483dd067a14dc09180010d5e07cc33e8397035a0d3c01c88dd007a059c8244013800e180c278400b800e0f7429b801d0002002493c84c502462084043889f00be3fc47d6818720a90026003860100260e8400380130d5e19ec00e83dd000a14dc091800105820024140806907da09249248149007e00b40ba848d010e00f4064905d1f6e4fb483b4009800e0b0400986af0cf60f7429b8123000200d40dd8009007e3e1c72e8175091a021c0234009800e00d4357867d1cae012433b801d07ba001429b8123025a05ec26e88b322c2385405c83530042002c0bc81bf001100d61ce8013800e0f740028537024600040d781b307da1eac1cb81ad0582124c01c8035000206cc0d68039048600b4009803d1c1101266cb81b10fd5011e04a803d00a10106020807b031e065478e404180823c9c0cd8f30805f43a40c98f3c801300bc02380090092062c029c1171db90126869854b2089002603d818f0011011e023807b031e3c92023cf3b03164362017c1c518a6023c0174041811e020486840358082012200ec007006a15bc01186af0cf6133c1ee85370412011c00281230002075c1f6839d037e00b400e803d0091014686c910703163cea023c0070ade011c09180510eca123a028c0070046048c045848c803b00d401f801d073a06dc01c404980923c9479d819b1e5d0126024808f0102433a024d0d90326439a023c007006a15bc1ee80050a6e048c000868102c6133c0ba9249008d00d6003856f07ba001429b8123000200d4368816302ea467c023c309008300b401e4035800e15bc00083dd0a6e172472b8035098a00140919279233e13c40cb804700820e6c11e800707ba001429b802d0026231c024805100d601ec7f882eb20e1014601582ff217a020485c4041a8da06c40204049800e0f7429b8013000a00b4000805f1d960bfc7894047800e0f742e48537233e173c12a4041835601c421c403da6a624ba019c679289900ae8178081206d009e1ee8006804b000c00340238c02001a010c00700061232003c007004d00760c881b30071001e0038023058200740a24007800e0084011c053004a023400e80230232001c09a80c100f21ae40288067002203cc095804901b9009600e80230232001c00080c1079a062431580a12362086c11083ed01b2009402e8173034605d409890f28047014401180070ada046400083cd01a6062431591b1049a086c110831506160394321801100820172011c007003a0464028808d00ce0044079812f00f9007600380ff0776007409d40218002058200ec007010a03fa005c16b008e008a003c027000e001402d4007804e00f4031800b01620154170802102521a4400e8079023a155c3708006801700cc1b3802b001500ce013800b021e1a4402a801d00dd002e087803d0066008434882e1003a04ac076800b1ae2018201ec10f0042027c01e805501461be405a803301a2366c05e403d84ee00f40058064807b018c05f4033804e00cc03982e100c602d405f800b021e00f2039c021013d018e348801d06b2015419d864100e6018a037c5570dc201ba030c02105c203dc09b8d9b013900860308021017e0184039c01d10961b84013805500df001c03c406180ee009c03980ff1bfe05f41f38079055e018423e869100aa0074326806f0fdd01de170812f06ca0422039c69101820b8409780550c820074031c11900f90156013920d01b901460028026807b0074032805b0152110a00ec0790c3a007401e805500a2018a02ac05500e500f603c861d003a0afc039401d80f2187401e80ef00ee1b14363801c80ef00f404d40759cce4f24026403d8c3201e2011c03d004501360c080c50341012606f80c51bcd00ce6d280fe8057008404f4023885e05da00ec2bf01ba01e430c80db04b60e92005c00b003a01d47a08052803b002c03a81a50d9e01e4312862b0212008c015868f006600740d3805a80670d84074402b8046000400680fa8047000417081830016069408483650d2201d4367802300f21ae431581390ab601b437d813d0a5e078c2d98575145a035a011c16502e205bc08f401d8d72000429781e301ba02d406b85b30eea15d40b887b71459002e005920d004d002e06e801100460b840418001004601cc005869105c204ac05a80bb09320b1c09a89b100f1002e08780230d220b8409580730c42206434f802b0002002c05a809f021602ec05e82c705da081c1028135018a498404c8dc3055a11cc6f381c9030a126c31c8637003900ae011800105c2) (ReplayFast.packedGroup 5 0xe0c15640038006001c00283dd09f64ee43d486d701a2080c0108d9717f2002c00081010056008c35786790036015c0a9805907ae174c01e83a1032e0a8c13782431faa01148018fe11fba072423c80ac80370044004815700361372015c00704060044004802a8007001c10180110012000c017802b8056055c00d8104805f001c00280d104062fe40058009001a000401186af0cf2174c01e862b032e1cec7e24003800e001406882030c02001c1ee8147029a4624008800109ba000c1f682a3008100860039189002200040058009000a0f7427d801f19fe277430088030d260084015802f09761e8c3d7803902ae040401d890f040600d201dc0070022002c00283dd09f619cc1638b8d0f6a139201cc00707ba13ec00f8001001633fc8c48601004200ac01784bb0f461ebc00888030d2600241c389dd02420014006874700360fac26e81bd0406050c055890f015e19cc1638b8d0f6a1f0c272402f8012003400083bf031e023c02082e91d81008600386010016000467f801f17f246240088009001a0084001874700360fac26e8203005a0efc01b801d091a333466880c5005d00b60038009001627740008cff003e2fe48c48011000a0f7427d84bb121e1ea416386d7171a2e840268ba48007001c8c48003002a400475e927903163fb2010c00717f246241ee8153000e1804003805700160f7427d80390f52008436b8d1b1a8200b40c083bf00b100e6003800b000233fc00f83dd09f612ec1df802c8043001c005801f07ba13ec3d486d71a860314800819d00421232015c007001650d435786790056026405380391bbe174a01cc62b19a900ae003918907ba054c0a6943517f2002c6a48007005a0efc35786790022002400283dd09f6000400c802b1722273c6778cc100670b1c31592d5121d00b66ef803c8057001c00c802b0d5e1a4c33c801100020f7427d83bf24f200b417b8cbb170a3f0c31583010ba608fc7ed402d805a06046aa402da2e2164c7e9402b8742007c04c82c10053002400280011a1a03444f4401f81120024002800119fe03444ee4017800e0004002869107ba13ec6e18cfe8007001c0018007002e124a00dc00d0002006c00f80fc80271a7431885bd03021542004c0070012079400081e11671003e16482c71689002601283a10026003c1468039091a001c1d0800f0492004c1468039007600cc006802d073a0f7415d824b02fa013c35780d5028e19e400481b71c5500260bf86cf02da06642e88001070e4c8c9e7874903820024023803f00f600ac7d88029062100fe01f8fac808f02040358fb9007f00a41314009838a00240ca80528013)) (q (ReplayFast.packedGroup 4 0x299c91b80168013001c5fc8011001200141ee84fb0c02200c33c800f077e005400c89e9177200cc6724019800e46240079279077e18041ee800302a2002c00c801f1a86347c06281811fed006600380030386462400283dd09f6026433a801a802b001c8c4800f24f20efc30083dd000605440aa8bf90022002c0028001086e123499184dd04060064053802d002a034400d4019800e2fe40058437091a0f74001815102aa352401480190029003e00388030cfa039c30083dd000605545fc91890022002c004800509f6049c01e801d040600dc1378257072e0d34007890f00462772001c0070006008401b83bf231200760038011001200141ee84fb0c02007401e89c5198a2dec10182228043001c00183bf0042365c5fc8001001600240068389005e02645338d03018a180400e848d042a052a017c0010069000e0178001000600d65fc8d0c805f001c0008003231233cc00380210132000c0008d97001a00241c48bf9000a1a441ee84fb1a060134021878e8057000400489ca8007001c0108bf923120024001802393d2006e004809913a6001c00483dd09f601d44f04003800e000c6cb8bf90022001434883dd09f64ee448787a70cda0b1c5dc83e31441000e0038601000e000c1018009000a0f7427d86af0cf20b9c17585d30c2e) (q (ReplayFast.packedGroup 3 0x3e003800d004a003c009831f1676002459880c52312180458a8031030201d487483bf006e0fbca268afa8027001c30080150062134c0098011175e060403a80c521d20efc01b83ef289a2dea00ac01117264f6c0034013802200945dc400f800e00940008601001d00060008c66801f001c0008009004e14c46208537186a125c006871d09f6004462e8b5915b6060403a80c5058e43a41df803707de51346708e89002500260038001001a01b430080c711e100160068001021a2caa001c001001a00449014001800e00040058b39000200245fc8d0d000e039c002800b0002002467f802b06ce000c0e18bf90132) (ReplayFast.packedGroup 1 0x11004a002c0008493000500060058025001a001404c8b3b17720c7c0004003800e003c00481590005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33756 : (runProg 6 (evenMask 217) (s33756,get4 s33756 0) p33756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h63 h64 h79 h84 h94 h100 h114 h115 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u119 := (R (R (R (R (R Z2877 u87 87) u103 103) u115 115) u117 117) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s33756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7165,(R u1 Z4 1)⟩,⟨Z859,(R Z5204 u117 117),Z859,Z859⟩,⟨Z1827,(R (R Z5585 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6324,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z292,Z4595,Z7598,Z292⟩,⟨Z1089,Z5296,Z1089,Z1089⟩,⟨Z2041,(R (R Z5668 u100 100) u117 117),Z2041,Z2041⟩,⟨(R u121 Z2959 121),Z6675,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,(R Z4847 u100 100),Z7843,Z493⟩,⟨(R u28 Z1349 28),(R Z5377 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2245,(R Z5780 u115 115),Z2245,Z2245⟩,⟨Z3378,Z6806,Z3378,Z3378⟩⟩,⟨⟨Z653,(R Z4962 u117 117),Z653,Z653⟩,⟨(R u79 Z1585 79),(R Z5468 u115 115),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6008,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3641,Z6933,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7262,(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5221 u63 63) u127 127),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1879,(R Z5604 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2787 62),Z6416,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4768,Z7669,(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5317,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R (R Z5689 u100 100) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z6715,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,Z4874,Z546,Z546⟩,⟨(R u28 Z1397 28),(R (R Z5396 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2261,(R Z5808 u115 115),Z2261,Z2261⟩,⟨Z3447,Z6858,Z3447,Z3447⟩⟩,⟨⟨Z693,Z4981,Z693,Z693⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5489 u115 115),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2482,Z6080,Z2482,Z2482⟩,⟨Z3689,Z6978,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,Z7302,(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),Z5240,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1945 u46 46),(R (R Z5624 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2878,Z6488,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4795 u117 117),Z7792,(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z5337,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2173,Z5722,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6746,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z565 28),Z4921,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1461,(R Z5426 u115 115),Z1461,Z1461⟩,⟨(R Z2292 u100 100),(R Z5844 u115 115),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z754 79),Z5005,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1714,Z5511,Z1714,Z1714⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6180,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3741,Z7038,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4367 u63 63) u127 127),Z7486,(R Z164 u20 20)⟩,⟨Z1032,Z5265,Z1032,Z1032⟩,⟨Z1973,(R Z5648 u117 117),Z1973,Z1973⟩,⟨(R u57 Z2933 57),(R Z6597 u119 119),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z477,Z4827,Z7815,Z477⟩,⟨Z1288,(R Z5354 u100 100),Z1288,Z1288⟩,⟨Z2210,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2210,Z2210⟩,⟨Z3325,Z6780,Z3325,Z3325⟩⟩,⟨⟨(R Z598 u92 92),Z4938,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1515 62),(R Z5446 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),Z5902,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3582,Z6897,Z3582,Z3582⟩⟩,⟨⟨Z796,(R (R (R Z5050 u63 63) u115 115) u127 127),Z796,Z796⟩,⟨Z1788,Z5535,Z1788,Z1788⟩,⟨Z2626,Z6248,Z2626,Z2626⟩,⟨Z3803,Z7113,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R Z7169 u119 119),(R u1 Z10 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5208,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1831,(R Z5589 u100 100),Z1831,Z1831⟩,⟨Z2731,Z6340,Z2731,Z2731⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4711 u117 117),Z7607,(R (R Z296 u69 69) u72 72)⟩,⟨Z1105,(R Z5305 u115 115),Z1105,Z1105⟩,⟨Z2052,(R Z5672 u100 100),Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z6683,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4856,(R Z7848 u119 119),(R Z518 u15 15)⟩,⟨Z1359,Z5382,Z1359,Z1359⟩,⟨Z2249,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2249,Z2249⟩,⟨Z3386,Z6813,Z3386,Z3386⟩⟩,⟨⟨Z664,Z4966,Z664,Z664⟩,⟨Z1608,(R (R Z5472 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u79 Z2440 79),(R Z6028 u119 119),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3647,Z6941,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3997,Z7267,(R u1 Z36 1)⟩,⟨(R u114 Z910 114),Z5227,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1897,Z5608,Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6432,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4775,(R Z7726 u119 119),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5322 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R (R Z5698 u100 100) u115 115) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨Z551,(R (R Z4882 u63 63) u127 127),Z551,Z551⟩,⟨(R u28 Z1404 28),Z5401,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2271,Z5814,Z2271,Z2271⟩,⟨Z3456,Z6863,Z3456,Z3456⟩⟩,⟨⟨(R Z703 u94 94),(R Z4986 u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,Z6104,Z2491,Z2491⟩,⟨Z3712,Z7006,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4243,Z7389,(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,Z5629,Z1951,Z1951⟩,⟨(R Z2899 u64 64),Z6512,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z440,Z4799,Z7797,Z440⟩,⟨(R u57 Z1242 57),Z5341,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u122 122),Z5730,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6756,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z577,(R Z4925 u100 100),Z577,Z577⟩,⟨Z1484,Z5432,Z1484,Z1484⟩,⟨Z2308,(R (R Z5851 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3519,Z6884,Z3519,Z3519⟩⟩,⟨⟨Z773,Z5019,Z773,Z773⟩,⟨(R u114 Z1744 114),(R Z5517 u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2598 114),Z6200,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3757,Z7060,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4411,Z7510,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1049,Z5274,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6628 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,(R Z4833 u115 115),Z7825,Z481⟩,⟨(R u28 Z1300 28),(R (R Z5359 u100 100) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2222,Z5753,Z2222,Z2222⟩,⟨Z3337,Z6787,Z3337,Z3337⟩⟩,⟨⟨(R Z620 u15 15),Z4942,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u62 Z1520 62),(R Z5451 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2388 126),Z5942,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,Z6902,Z3589,Z3589⟩⟩,⟨⟨(R Z810 u72 72),(R (R Z5055 u63 63) u127 127),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),Z5549,(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115)⟩,⟨Z2666,Z6268,Z2666,Z2666⟩,⟨Z3823,Z7145,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,Z7195,(R u1 Z15 1)⟩,⟨(R u114 (R u84 Z894 84) 114),Z5212,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1835,(R (R Z5594 u100 100) u117 117),Z1835,Z1835⟩,⟨Z2741,Z6356,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z303 7),Z4734,(R Z7626 u119 119),(R u7 Z303 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5678 u100 100),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6695,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z523,Z4861,Z523,Z523⟩,⟨Z1387,Z5387,Z1387,Z1387⟩,⟨Z2253,(R Z5792 u117 117),Z2253,Z2253⟩,⟨Z3425,Z6848,Z3425,Z3425⟩⟩,⟨⟨Z679,Z4971,Z679,Z679⟩,⟨Z1614,Z5478,Z1614,Z1614⟩,⟨Z2461,Z6044,Z2461,Z2461⟩,⟨Z3656,Z6947,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4015,Z7278,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5232,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5614,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2826,Z6452,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),Z4786,Z7771,(R u1 Z389 1)⟩,⟨Z1197,(R (R Z5326 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2136,(R (R Z5703 u100 100) u117 117),Z2136,Z2136⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6729,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z555,(R Z4895 u115 115),Z555,Z555⟩,⟨(R u28 Z1413 28),(R (R (R Z5411 u63 63) u115 115) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2278,(R (R Z5822 u63 63) u127 127),Z2278,Z2278⟩,⟨Z3471,Z6867,Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4990 u63 63) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5503 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u128 128),Z6124,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3718,Z7020,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4267 u100 100),(R Z7460 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5254 u100 100) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1961,(R Z5634 u117 117),Z1961,Z1961⟩,⟨Z2916,Z6572,Z2916,Z2916⟩⟩,⟨⟨Z459,(R Z4809 u117 117),Z7801,Z459⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u122 122),Z5735,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6760,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z585,Z4929,Z585,Z585⟩,⟨(R Z1497 u94 94),Z5436,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2318 u46 46),(R (R (R (R Z5865 u63 63) u115 115) u117 117) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3546,Z6888,Z3546,Z3546⟩⟩,⟨⟨(R Z780 u15 15),Z5027,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u114 Z1757 114),(R Z5522 u100 100),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6216,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3763,Z7074,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4487 u100 100),Z7547,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5283,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6648,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R (R Z4837 u63 63) u127 127),Z7830,Z485⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5364,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2237,Z5759,Z2237,Z2237⟩,⟨Z3353,Z6791,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z628 79),Z4950,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1558,Z5457,Z1558,Z1558⟩,⟨(R u126 Z2394 126),Z5968,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3595,Z6912,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),Z5195,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5564,Z1819,Z1819⟩,⟨Z2683,Z6284,Z2683,Z2683⟩,⟨Z3828,Z7153,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7203,(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z5217 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1839,Z5598,Z1839,Z1839⟩,⟨(R u62 Z2774 62),Z6392,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4742,(R Z7631 u119 119),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1128 u94 94),Z5313,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5684 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z6708 u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4867 u63 63) u127 127),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1391 u92 92),(R Z5392 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2257,(R Z5798 u117 117),Z2257,Z2257⟩,⟨Z3441,Z6854,Z3441,Z3441⟩⟩,⟨⟨Z685,Z4977,Z685,Z685⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5484 u117 117),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6060,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3672,Z6963,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,Z7288,(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z5236,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R Z5620 u115 115),Z1925,Z1925⟩,⟨Z2832,Z6472,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z418 65),Z4790,Z7780,(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),Z5332,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2161 u46 46),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6733,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5415,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2287,(R Z5833 u117 117),Z2287,Z2287⟩,⟨Z3496,Z6874,Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z4997 u100 100) u115 115),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1703 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u128 128),Z6160,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3735,Z7029,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4309 u63 63) u127 127),Z7472,Z152⟩,⟨(R (R u84 Z1022 84) u92 92),Z5258,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1968,(R (R Z5643 u115 115) u117 117),Z1968,Z1968⟩,⟨(R (R Z2925 u119 119) u128 128),Z6585,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨Z470,(R Z4822 u117 117),Z7809,Z470⟩,⟨(R u121 Z1277 121),Z5350,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5744 u115 115),Z2198,Z2198⟩,⟨Z3320,Z6771,Z3320,Z3320⟩⟩,⟨⟨Z594,Z4934,Z594,Z594⟩,⟨(R u62 Z1507 62),(R (R Z5442 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2345,(R Z5869 u117 117),Z2345,Z2345⟩,⟨Z3564,Z6893,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5035 u63 63) u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1773,(R Z5529 u100 100),Z1773,Z1773⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6232 u119 119),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3795,Z7091,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z268,Z4543,(R Z7560 u119 119),Z268⟩,⟨Z1077,Z5290,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5663 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z489,(R Z4842 u100 100),Z7834,Z489⟩,⟨Z1341,Z5371,Z1341,Z1341⟩,⟨Z2241,(R Z5769 u115 115),Z2241,Z2241⟩,⟨Z3372,Z6800,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z637 79),(R Z4954 u100 100),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1578 u15 15) u63 63),Z5462,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2403,Z5984,Z2403,Z2403⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),Z5199,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z5578 u115 115),Z1823,Z1823⟩,⟨(R Z2691 u20 20),Z6304,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3833,Z7158,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7166 u119 119),(R u1 Z5 1)⟩,⟨Z864,Z5205,Z864,Z864⟩,⟨Z1828,(R (R Z5586 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u84 Z2710 84),Z6328,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z293,(R (R Z4647 u63 63) u127 127),Z7602,Z293⟩,⟨Z1100,(R (R Z5297 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2042,(R Z5669 u100 100),Z2042,Z2042⟩,⟨(R u121 Z2960 121),Z6676,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z503,(R (R (R Z4848 u63 63) u100 100) u127 127),Z7844,Z503⟩,⟨Z1352,Z5379,Z1352,Z1352⟩,⟨Z2246,(R (R (R Z5782 u63 63) u115 115) u127 127),Z2246,Z2246⟩,⟨Z3382,Z6810,Z3382,Z3382⟩⟩,⟨⟨Z654,Z4963,Z654,Z654⟩,⟨(R u79 Z1591 79),(R Z5469 u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2428,Z6016,Z2428,Z2428⟩,⟨Z3642,Z6938,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3975,(R Z7264 u119 119),(R u65 Z33 65)⟩,⟨Z907,Z5222,Z907,Z907⟩,⟨Z1885,Z5605,Z1885,Z1885⟩,⟨(R u62 Z2792 62),Z6420,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4772 u100 100),(R Z7672 u119 119),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5318,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5690 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6716,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,(R (R Z4875 u63 63) u127 127),Z547,Z547⟩,⟨(R u28 Z1398 28),(R Z5398 u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2262,(R (R (R Z5810 u63 63) u115 115) u127 127),Z2262,Z2262⟩,⟨Z3449,Z6859,Z3449,Z3449⟩⟩,⟨⟨(R Z699 u94 94),Z4982,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,(R Z5490 u117 117),Z1659,Z1659⟩,⟨Z2485,Z6081,Z2485,Z2485⟩,⟨Z3707,Z6980,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4119 u63 63) u127 127),Z7303,(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z5243 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1948 u46 46),Z5625,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2884,(R Z6492 u119 119),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z428 65),Z4796,(R Z7793 u119 119),(R u65 Z428 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5338,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2175,Z5723,Z2175,Z2175⟩,⟨(R u62 Z3183 62),Z6749,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4922,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1469,(R Z5427 u117 117),Z1469,Z1469⟩,⟨(R Z2293 u100 100),(R (R (R Z5846 u63 63) u115 115) u127 127),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3505,Z6879,Z3505,Z3505⟩⟩,⟨⟨Z758,Z5010,Z758,Z758⟩,⟨Z1723,Z5513,Z1723,Z1723⟩,⟨(R u114 Z2590 114),Z6184,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3753,Z7046,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4375 u100 100),Z7494,(R Z165 u20 20)⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨Z1974,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1974,Z1974⟩,⟨(R u57 Z2935 57),(R Z6600 u119 119),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z478,Z4828,(R Z7817 u119 119),Z478⟩,⟨(R u28 Z1290 28),(R Z5355 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨Z3326,Z6784,Z3326,Z3326⟩⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨(R u62 Z1516 62),(R Z5447 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2382 126),Z5910,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3583,Z6898,Z3583,Z3583⟩⟩,⟨⟨Z797,(R Z5052 u117 117),Z797,Z797⟩,⟨Z1790,Z5540,Z1790,Z1790⟩,⟨Z2631,Z6252,Z2631,Z2631⟩,⟨Z3805,Z7114,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,Z7176,(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z5209,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1832,(R Z5590 u100 100),Z1832,Z1832⟩,⟨Z2732,Z6344,Z2732,Z2732⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7613,(R (R Z297 u69 69) u72 72)⟩,⟨Z1108,(R (R (R Z5306 u63 63) u115 115) u127 127),Z1108,Z1108⟩,⟨Z2070,(R Z5673 u100 100),Z2070,Z2070⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6685 u119 119),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z519 u15 15),Z4857,Z7849,(R Z519 u15 15)⟩,⟨Z1360,Z5383,Z1360,Z1360⟩,⟨Z2250,Z5786,Z2250,Z2250⟩,⟨Z3388,(R Z6817 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R Z675 u46 46),(R Z4967 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1609,Z5473,Z1609,Z1609⟩,⟨(R (R Z2448 u103 103) u127 127),Z6032,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3649,Z6942,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3999,Z7273,(R u1 Z37 1)⟩,⟨Z917,Z5228,Z917,Z917⟩,⟨Z1902,Z5610,Z1902,Z1902⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6440,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4776,Z7727,(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5323 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R (R Z5699 u100 100) u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3091 28),Z6724,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z552 28),Z4886,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1406 28),(R (R Z5402 u63 63) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2272,(R (R Z5815 u63 63) u127 127),Z2272,Z2272⟩,⟨Z3458,Z6864,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u94 94),(R Z4987 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5499 u115 115) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6112,Z2493,Z2493⟩,⟨Z3713,Z7011,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4251 u63 63) u127 127),Z7390,(R u65 Z70 65)⟩,⟨(R u84 Z1009 84),(R Z5247 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1953,Z5630,Z1953,Z1953⟩,⟨(R Z2900 u64 64),Z6516,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z452,(R Z4801 u100 100),Z7798,Z452⟩,⟨(R u57 Z1248 57),Z5342,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u122 122),(R (R Z5731 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3197 126),Z6757,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z579,Z4926,Z579,Z579⟩,⟨Z1487,Z5433,Z1487,Z1487⟩,⟨Z2310,(R (R Z5852 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩,⟨⟨Z774,(R (R Z5020 u63 63) u127 127),Z774,Z774⟩,⟨(R u114 Z1746 114),Z5518,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2599 114),Z6204,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3759,Z7061,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4419 u63 63) u127 127),Z7518,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z5275,Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z5654 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z6632,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z482,(R Z4834 u117 117),(R Z7826 u119 119),Z482⟩,⟨(R u28 Z1302 28),(R Z5360 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z5754,Z2224,Z2224⟩,⟨Z3341,Z6788,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u15 15),Z4945,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1553,(R Z5452 u100 100),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z5956,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3591,Z6903,Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R Z5056 u63 63) u127 127),Z811,Z811⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R Z5550 u63 63) u127 127),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2671,Z6272,Z2671,Z2671⟩,⟨Z3825,Z7146,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,Z7197,(R u1 Z16 1)⟩,⟨(R u114 Z897 114),Z5213,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1836,(R Z5595 u100 100),Z1836,Z1836⟩,⟨Z2743,Z6360,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z305 7),Z4735,Z7627,(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),Z5310,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z5679 u63 63) u100 100) u127 127),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z525 79),(R Z4864 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1388 u92 92),Z5388,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2254,Z5793,Z2254,Z2254⟩,⟨Z3427,Z6849,Z3427,Z3427⟩⟩,⟨⟨Z680,(R Z4974 u115 115),Z680,Z680⟩,⟨(R u28 Z1617 28),(R (R Z5480 u63 63) u127 127),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2463,Z6048,Z2463,Z2463⟩,⟨Z3663,Z6954,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4019,Z7283,(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z5233,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5615,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2828,Z6460,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z392 1),(R Z4787 u100 100),(R Z7775 u119 119),(R u1 Z392 1)⟩,⟨Z1198,Z5327,Z1198,Z1198⟩,⟨(R Z2157 u46 46),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6730 u119 119),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4896 u115 115),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5412 u117 117),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2280,(R (R Z5828 u115 115) u117 117),Z2280,Z2280⟩,⟨Z3472,(R Z6868 u119 119),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4992 u100 100),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1698 65),(R Z5504 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z6128,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3719,Z7022,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4275,Z7463,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5255 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1962,Z5635,Z1962,Z1962⟩,⟨Z2917,Z6576,Z2917,Z2917⟩⟩,⟨⟨Z461,Z4810,Z7803,Z461⟩,⟨(R u121 Z1271 121),(R Z5347 u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨Z3317,Z6762,Z3317,Z3317⟩⟩,⟨⟨Z587,Z4930,Z587,Z587⟩,⟨(R Z1498 u94 94),(R Z5438 u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2320 u46 46),(R Z5866 u115 115),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3547,Z6889,Z3547,Z3547⟩⟩,⟨⟨(R Z783 u15 15),(R (R Z5028 u63 63) u127 127),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u114 Z1758 114),(R Z5525 u100 100),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6220,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3784,Z7075,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4511 u63 63) u100 100) u127 127),Z7548,Z247⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5284 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5660 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6652 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,(R Z4838 u100 100),(R Z7831 u119 119),Z486⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5366,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2238,(R (R Z5760 u63 63) u127 127),Z2238,Z2238⟩,⟨Z3355,Z6794,Z3355,Z3355⟩⟩,⟨⟨Z631,(R (R Z4951 u63 63) u127 127),Z631,Z631⟩,⟨(R Z1574 u15 15),(R Z5459 u115 115),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2396,Z5972,Z2396,Z2396⟩,⟨Z3596,Z6915,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z5196 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5565 u63 63) u127 127),Z1820,Z1820⟩,⟨(R (R Z2688 u20 20) u50 50),(R Z6292 u119 119),(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩,⟨Z3829,Z7154,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7209,(R u65 Z22 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z5218 u117 117),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1840,Z5599,Z1840,Z1840⟩,⟨(R u62 Z2780 62),(R Z6400 u119 119),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4748,Z7639,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5314,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R Z5685 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3032 57),(R Z6712 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,Z4869,Z535,Z535⟩,⟨(R Z1392 u92 92),(R Z5393 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2258,Z5799,Z2258,Z2258⟩,⟨Z3443,(R Z6855 u119 119),Z3443,Z3443⟩⟩,⟨⟨Z687,(R (R Z4978 u63 63) u127 127),Z687,Z687⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5485,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6068,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3674,Z6966,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4079,(R Z7289 u119 119),(R u65 Z62 65)⟩,⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z5237,(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨Z1928,(R Z5621 u117 117),Z1928,Z1928⟩,⟨Z2837,Z6476,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),Z4791,(R Z7781 u119 119),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z5333,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2162 u46 46),Z5714,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6741,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u28 Z562 28),Z4901,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1447,(R (R Z5416 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2289 u100 100),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3498,Z6875,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4999 u100 100),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1704 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z6168 u119 119),Z2507,Z2507⟩,⟨Z3737,(R Z7030 u119 119),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4311 u63 63) u127 127),Z7479,Z159⟩,⟨Z1023,Z5260,Z1023,Z1023⟩,⟨Z1969,(R Z5645 u115 115),Z1969,Z1969⟩,⟨(R (R Z2926 u119 119) u128 128),Z6588,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨Z472,Z4824,Z7810,Z472⟩,⟨(R u121 Z1279 121),(R (R Z5351 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R (R (R Z5746 u63 63) u115 115) u127 127),Z2200,Z2200⟩,⟨Z3321,Z6772,Z3321,Z3321⟩⟩,⟨⟨(R Z595 u92 92),Z4935,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1509 62),(R Z5443 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2346,Z2346⟩,⟨Z3566,Z6894,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z790 79),Z5040,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1779,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1779,Z1779⟩,⟨Z2619,Z6236,Z2619,Z2619⟩,⟨Z3799,Z7100,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4551 u63 63) u127 127),Z7562,Z269⟩,⟨Z1079,(R (R Z5291 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5664 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6668,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z490,(R (R Z4844 u100 100) u115 115),Z7835,Z490⟩,⟨(R u28 Z1344 28),(R (R Z5372 u63 63) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2242,(R Z5770 u117 117),Z2242,Z2242⟩,⟨Z3373,Z6801,Z3373,Z3373⟩⟩,⟨⟨Z644,Z4956,Z644,Z644⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R Z5463 u63 63) u127 127),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2412,Z5988,Z2412,Z2412⟩,⟨Z3611,Z6927,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),Z5200,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R (R (R Z5580 u63 63) u115 115) u127 127),Z1824,Z1824⟩,⟨(R (R Z2692 u20 20) u50 50),Z6308,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩,⟨Z3835,Z7159,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,Z7167,(R u1 Z6 1)⟩,⟨Z869,Z5206,Z869,Z869⟩,⟨Z1829,(R Z5587 u100 100),Z1829,Z1829⟩,⟨Z2722,Z6332,Z2722,Z2722⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4671 u63 63) u127 127),Z7603,(R (R Z294 u69 69) u72 72)⟩,⟨Z1102,(R (R Z5303 u115 115) u117 117),Z1102,Z1102⟩,⟨Z2044,(R Z5670 u100 100),Z2044,Z2044⟩,⟨(R u121 Z2961 121),Z6680,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4850,(R Z7845 u119 119),(R Z514 u15 15)⟩,⟨Z1353,Z5380,Z1353,Z1353⟩,⟨Z2247,(R Z5783 u117 117),Z2247,Z2247⟩,⟨Z3384,Z6811,Z3384,Z3384⟩⟩,⟨⟨Z657,Z4964,Z657,Z657⟩,⟨(R (R Z1601 u87 87) u127 127),Z5470,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u79 Z2431 79),Z6020,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3644,Z6939,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3983,Z7265,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u114 Z908 114),Z5224,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1888,Z5606,Z1888,Z1888⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6424,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4773,Z7682,(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5319,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z5691 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z6718,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,Z4880,Z548,Z548⟩,⟨(R u28 Z1400 28),(R Z5399 u117 117),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2267,(R Z5812 u117 117),Z2267,Z2267⟩,⟨Z3451,Z6860,Z3451,Z3451⟩⟩,⟨⟨(R Z701 u94 94),Z4983,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z5491,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6092,Z2487,Z2487⟩,⟨Z3708,Z6988,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4201,Z7372,(R u65 Z67 65)⟩,⟨(R u84 Z1003 84),Z5244,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1949 u46 46),(R Z5627 u115 115),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2885,Z6500,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z430 65),Z4797,Z7794,(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5339 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2177,(R (R Z5724 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u62 Z3188 62),Z6752,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z574,Z4923,Z574,Z574⟩,⟨Z1470,(R (R Z5430 u63 63) u127 127),Z1470,Z1470⟩,⟨(R Z2294 u100 100),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3506,(R Z6880 u119 119),Z3506,Z3506⟩⟩,⟨⟨Z770,(R (R Z5011 u63 63) u127 127),Z770,Z770⟩,⟨(R Z1737 u50 50),Z5514,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u114 Z2592 114),Z6188,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3754,Z7048,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4383,Z7496,(R Z166 u20 20)⟩,⟨Z1044,(R (R Z5267 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1975,Z5650,Z1975,Z1975⟩,⟨(R u57 Z2936 57),Z6608,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z479,Z4829,Z7823,Z479⟩,⟨(R u28 Z1291 28),(R Z5356 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2213,(R (R Z5751 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3333,Z6785,Z3333,Z3333⟩⟩,⟨⟨Z605,(R Z4940 u100 100),Z605,Z605⟩,⟨(R u62 Z1518 62),(R (R Z5449 u100 100) u115 115),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2384 126),Z5918,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3585,Z6899,Z3585,Z3585⟩⟩,⟨⟨Z800,(R (R (R Z5053 u63 63) u117 117) u127 127),Z800,Z800⟩,⟨Z1791,(R (R Z5541 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2632,Z6260,Z2632,Z2632⟩,⟨Z3806,Z7121,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,Z7189,(R u1 Z13 1)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z5210 u100 100),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1833,(R Z5591 u100 100),Z1833,Z1833⟩,⟨Z2735,(R Z6348 u119 119),Z2735,Z2735⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4729 u63 63) u127 127),Z7615,(R Z298 u69 69)⟩,⟨Z1114,(R Z5307 u117 117),Z1114,Z1114⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5676 u100 100) u117 117),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6688 u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4858 u63 63) u127 127),(R Z7850 u119 119),(R u79 Z520 79)⟩,⟨Z1381,(R Z5385 u115 115),Z1381,Z1381⟩,⟨Z2251,(R (R Z5787 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3413,Z6822,Z3413,Z3413⟩⟩,⟨⟨(R Z677 u46 46),Z4968,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1611 28),Z5474,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2454,Z6036,Z2454,Z2454⟩,⟨Z3651,Z6943,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,Z7275,(R u1 Z38 1)⟩,⟨Z935,(R Z5230 u115 115),Z935,Z935⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5612 u115 115),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6444,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4782,Z7728,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5324,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R (R (R Z5701 u63 63) u100 100) u115 115) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),Z6725,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z553,Z4887,Z553,Z553⟩,⟨(R u28 Z1407 28),(R Z5409 u115 115),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2274,(R (R Z5816 u63 63) u127 127),Z2274,Z2274⟩,⟨Z3469,Z6865,Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4988,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1692 65),(R Z5500 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6116,Z2495,Z2495⟩,⟨Z3715,Z7017,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4255,Z7398,(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R Z5249 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1954,(R (R Z5631 u63 63) u127 127),Z1954,Z1954⟩,⟨(R Z2902 u64 64),Z6524,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z453,Z4806,Z7799,Z453⟩,⟨(R u121 Z1265 121),Z5343,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u122 122),(R Z5733 u115 115),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3198 126),Z6758,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z581,Z4927,Z581,Z581⟩,⟨(R Z1495 u94 94),Z5434,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2313,(R (R Z5863 u115 115) u117 117),Z2313,Z2313⟩,⟨Z3531,Z6886,Z3531,Z3531⟩⟩,⟨⟨Z777,Z5021,Z777,Z777⟩,⟨(R u114 Z1755 114),Z5519,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2602 114),Z6208,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3760,Z7063,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4453 u117 117),Z7520,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5276 u63 63) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),(R Z5655 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),Z6636,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z483,Z4835,Z7827,Z483⟩,⟨Z1313,(R Z5361 u100 100),Z1313,Z1313⟩,⟨Z2232,(R Z5757 u117 117),Z2232,Z2232⟩,⟨Z3351,Z6789,Z3351,Z3351⟩⟩,⟨⟨(R Z623 u15 15),(R Z4947 u115 115),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1554,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z5960,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3593,Z6909,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),Z5193,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),(R (R Z5558 u63 63) u127 127),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115)⟩,⟨Z2672,Z6276,Z2672,Z2672⟩,⟨Z3826,Z7147,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,Z7198,(R u1 Z17 1)⟩,⟨(R u114 Z899 114),Z5214,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1837,(R Z5596 u100 100),Z1837,Z1837⟩,⟨Z2744,Z6368,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z306 7),Z4738,Z7628,(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R (R Z5311 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R (R Z5682 u100 100) u115 115),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6700 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4865,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1389 u92 92),(R (R Z5389 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2255,Z5794,Z2255,Z2255⟩,⟨Z3428,Z6851,Z3428,Z3428⟩⟩,⟨⟨Z682,(R Z4975 u117 117),Z682,Z682⟩,⟨(R u28 Z1623 28),Z5481,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2472,Z6052,Z2472,Z2472⟩,⟨Z3666,Z6955,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4023,Z7284,(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R Z5234 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5616 u63 63) u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2829,Z6464,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),Z4788,Z7777,(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z5328 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2159 u46 46),(R Z5705 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6731,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z557,(R (R (R Z4897 u63 63) u115 115) u127 127),Z557,Z557⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5413 u117 117),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2281,(R (R (R Z5831 u63 63) u115 115) u127 127),Z2281,Z2281⟩,⟨Z3489,Z6869,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4993 u100 100),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u128 128),Z6136,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3732,Z7027,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4279,Z7469,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5256 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1963,Z5636,Z1963,Z1963⟩,⟨Z2920,Z6580,Z2920,Z2920⟩⟩,⟨⟨Z467,Z4811,Z7806,Z467⟩,⟨(R u121 Z1274 121),(R Z5348 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R (R Z5737 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3318,(R Z6763 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z590,(R Z4932 u115 115),Z590,Z590⟩,⟨Z1499,(R Z5439 u117 117),Z1499,Z1499⟩,⟨Z2342,(R (R (R Z5867 u63 63) u115 115) u127 127),Z2342,Z2342⟩,⟨Z3548,Z6890,Z3548,Z3548⟩⟩,⟨⟨(R u79 Z785 79),(R Z5031 u115 115),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1760 u100 100),(R (R Z5527 u100 100) u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6224,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3789,Z7077,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z266,Z4519,Z7557,Z266⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5288 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5661 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),Z6656,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z487,(R Z4839 u100 100),(R Z7832 u119 119),Z487⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5369 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2239,Z5766,Z2239,Z2239⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩,⟨⟨Z632,Z4952,Z632,Z632⟩,⟨(R (R Z1576 u15 15) u63 63),(R Z5460 u117 117),(R (R Z1576 u15 15) u63 63),(R (R Z1576 u15 15) u63 63)⟩,⟨Z2401,Z5976,Z2401,Z2401⟩,⟨Z3606,Z6918,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z843 65),Z5197,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5571 u63 63) u127 127),Z1821,Z1821⟩,⟨(R (R Z2689 u20 20) u50 50),Z6296,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,⟨Z3830,Z7155,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7214 u119 119),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z5219,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1844,Z5600,Z1844,Z1844⟩,⟨(R u62 Z2781 62),Z6404,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4749,Z7641,(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5315 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4872 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1393,Z5394,Z1393,Z1393⟩,⟨Z2259,Z5800,Z2259,Z2259⟩,⟨Z3445,Z6856,Z3445,Z3445⟩⟩,⟨⟨Z689,(R Z4979 u100 100),Z689,Z689⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5486,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6075,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3675,Z6974,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4087,Z7299,(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z5238,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z5622,Z1931,Z1931⟩,⟨Z2848,Z6480,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),Z4792,Z7789,(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),(R Z5335 u115 115),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2164,Z5715,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6743,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4902 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1450,(R (R Z5417 u63 63) u127 127),Z1450,Z1450⟩,⟨(R Z2290 u100 100),(R (R Z5836 u63 63) u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3500,Z6876,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5000 u100 100),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1706,(R Z5509 u100 100),Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6172,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3738,Z7032,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4319,Z7480,(R Z162 u20 20)⟩,⟨Z1025,Z5261,Z1025,Z1025⟩,⟨Z1971,(R (R (R Z5646 u63 63) u115 115) u127 127),Z1971,Z1971⟩,⟨(R (R Z2928 u119 119) u128 128),Z6592,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4825 u63 63) u127 127),Z7813,Z473⟩,⟨(R u121 Z1280 121),(R Z5352 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2206,(R Z5747 u117 117),Z2206,Z2206⟩,⟨Z3322,Z6774,Z3322,Z3322⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4936 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1510 62),(R Z5444 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2347,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2347,Z2347⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5041 u63 63) u127 127),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1782,Z5532,Z1782,Z1782⟩,⟨Z2620,Z6240,Z2620,Z2620⟩,⟨Z3800,Z7102,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z270,Z4555,(R Z7563 u119 119),Z270⟩,⟨Z1082,(R Z5294 u117 117),Z1082,Z1082⟩,⟨Z2030,(R Z5665 u100 100),Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z6672 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R (R Z4845 u100 100) u117 117),Z7837,Z491⟩,⟨(R u28 Z1346 28),Z5373,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨Z3375,Z6802,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u69 69),Z4957,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1580,Z5464,Z1580,Z1580⟩,⟨(R Z2423 u15 15),Z5996,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3613,Z6928,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),Z5201,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z5581 u117 117),Z1825,Z1825⟩,⟨(R u114 Z2703 114),Z6316,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3839,Z7163,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,Z7168,(R u1 Z7 1)⟩,⟨Z881,(R (R Z5207 u63 63) u127 127),Z881,Z881⟩,⟨Z1830,(R Z5588 u100 100),Z1830,Z1830⟩,⟨Z2723,Z6336,Z2723,Z2723⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4707 u63 63) u115 115) u127 127),Z7605,(R (R Z295 u69 69) u72 72)⟩,⟨Z1103,(R Z5304 u115 115),Z1103,Z1103⟩,⟨Z2047,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2047,Z2047⟩,⟨(R u121 Z2962 121),Z6681,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4852,Z7846,(R Z515 u15 15)⟩,⟨Z1358,(R (R Z5381 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2248,(R Z5784 u117 117),Z2248,Z2248⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩,⟨⟨Z663,(R (R Z4965 u63 63) u127 127),Z663,Z663⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u79 Z2434 79),Z6024,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3645,Z6940,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3995,Z7266,Z35⟩,⟨(R u114 Z909 114),Z5225,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1893,(R (R Z5607 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6428,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4774,Z7683,(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5320,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3069 u115 115) u127 127),Z6719,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u28 Z549 28),Z4881,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1401 28),Z5400,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2269,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2269,Z2269⟩,⟨Z3454,Z6861,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u94 94),Z4984,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z6100 u119 119),Z2489,Z2489⟩,⟨Z3710,Z6990,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4219,Z7375,(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),Z5245,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1950 u46 46),(R Z5628 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2888,Z6508,Z2888,Z2888⟩⟩,⟨⟨Z436,(R (R Z4798 u63 63) u127 127),(R Z7796 u119 119),Z436⟩,⟨(R u57 Z1239 57),(R Z5340 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z5725,Z2180,Z2180⟩,⟨(R u62 Z3192 62),Z6755,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z576,Z4924,Z576,Z576⟩,⟨Z1472,(R Z5431 u100 100),Z1472,Z1472⟩,⟨Z2295,Z5850,Z2295,Z2295⟩,⟨Z3517,Z6881,Z3517,Z3517⟩⟩,⟨⟨Z771,Z5018,Z771,Z771⟩,⟨Z1743,(R Z5516 u115 115),Z1743,Z1743⟩,⟨(R u114 Z2596 114),Z6192,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3756,Z7049,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4387,Z7508,(R u84 Z181 84)⟩,⟨Z1046,(R Z5273 u117 117),Z1046,Z1046⟩,⟨Z1976,(R (R Z5651 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2938 57),Z6620,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z480,Z4831,Z7824,Z480⟩,⟨(R u28 Z1299 28),(R (R Z5358 u100 100) u115 115),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2220,(R (R Z5752 u63 63) u127 127),Z2220,Z2220⟩,⟨Z3335,Z6786,Z3335,Z3335⟩⟩,⟨⟨Z609,Z4941,Z609,Z609⟩,⟨(R u62 Z1519 62),(R (R Z5450 u100 100) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2386 126),Z5930,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3586,(R Z6900 u119 119),Z3586,Z3586⟩⟩,⟨⟨Z803,Z5054,Z803,Z803⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5544,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2634,Z6264,Z2634,Z2634⟩,⟨Z3821,Z7124,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,Z7193,(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z5211,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R (R Z5593 u100 100) u115 115),Z1834,Z1834⟩,⟨Z2740,Z6352,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4731 u63 63) u127 127),Z7625,(R u7 Z302 7)⟩,⟨Z1118,(R Z5308 u117 117),Z1118,Z1118⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5677 u100 100),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6692,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z522,Z4859,(R Z7852 u119 119),Z522⟩,⟨Z1384,(R Z5386 u117 117),Z1384,Z1384⟩,⟨Z2252,(R (R Z5788 u63 63) u127 127),Z2252,Z2252⟩,⟨Z3422,(R Z6828 u119 119),Z3422,Z3422⟩⟩,⟨⟨(R Z678 u46 46),Z4969,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1612 28),(R Z5476 u115 115),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3653,Z6946,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4011,Z7276,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z5231 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5613 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2818 126),(R Z6448 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,(R (R Z4783 u63 63) u127 127),Z7769,Z387⟩,⟨Z1182,Z5325,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5702 u100 100) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6726,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4888 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1410 28),(R Z5410 u115 115),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2275,(R Z5819 u117 117),Z2275,Z2275⟩,⟨Z3470,Z6866,Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4989,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1694 65),(R (R (R Z5502 u63 63) u115 115) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6120,Z2498,Z2498⟩,⟨Z3716,Z7018,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4263,Z7411,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5253 u100 100) u115 115),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1957,(R Z5633 u115 115),Z1957,Z1957⟩,⟨(R Z2904 u64 64),(R Z6532 u119 119),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z456,(R Z4808 u115 115),Z7800,Z456⟩,⟨(R u121 Z1268 121),Z5344,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2187 u122 122),(R Z5734 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3207 126),Z6759,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z583,Z4928,Z583,Z583⟩,⟨(R Z1496 u94 94),Z5435,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2316 u46 46),(R (R Z5864 u115 115) u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3545,Z6887,Z3545,Z3545⟩⟩,⟨⟨(R Z779 u15 15),Z5026,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1756,(R (R Z5520 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u114 Z2605 114),Z6212,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3762,Z7064,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4467 u63 63) u127 127),(R Z7538 u119 119),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5282,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5658 u100 100) u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6644,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,Z4836,Z7828,Z484⟩,⟨Z1322,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1322,Z1322⟩,⟨Z2236,Z5758,Z2236,Z2236⟩,⟨Z3352,Z6790,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z626 79),Z4949,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1555,Z5455,Z1555,Z1555⟩,⟨(R u126 Z2393 126),Z5964,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3594,Z6911,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),Z5194,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R Z5562 u117 117),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨Z2674,Z6280,Z2674,Z2674⟩,⟨Z3827,Z7149,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,Z7200,(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z5215,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1838,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1838,Z1838⟩,⟨Z2772,Z6380,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z309 7),(R Z4739 u100 100),Z7630,(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),(R (R Z5312 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6704,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,Z4866,Z529,Z529⟩,⟨(R Z1390 u92 92),Z5390,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2256,(R (R Z5795 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3430,Z6853,Z3430,Z3430⟩⟩,⟨⟨Z683,Z4976,Z683,Z683⟩,⟨Z1640,(R Z5483 u115 115),Z1640,Z1640⟩,⟨(R (R Z2475 u46 46) u64 64),Z6056,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3670,Z6957,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4047 u63 63) u127 127),Z7285,(R u1 Z43 1)⟩,⟨Z943,(R Z5235 u100 100),Z943,Z943⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨Z2831,Z6468,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z415 65),Z4789,Z7779,(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5329,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2160,(R (R (R Z5706 u63 63) u100 100) u127 127),Z2160,Z2160⟩,⟨Z3124,Z6732,Z3124,Z3124⟩⟩,⟨⟨(R u28 Z558 28),(R Z4899 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2284,(R Z5832 u117 117),Z2284,Z2284⟩,⟨Z3493,Z6872,Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4995 u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1701 65),Z5506,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z6156,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3733,Z7028,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4303,Z7471,Z141⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1966,(R (R Z5637 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2923,Z6584,Z2923,Z2923⟩⟩,⟨⟨Z469,(R (R Z4812 u63 63) u127 127),Z7808,Z469⟩,⟨(R u121 Z1276 121),Z5349,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z5743 u115 115) u117 117),Z2196,Z2196⟩,⟨Z3319,Z6764,Z3319,Z3319⟩⟩,⟨⟨(R Z593 u92 92),(R Z4933 u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1504 62),Z5440,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2344,(R (R (R Z5868 u63 63) u115 115) u127 127),Z2344,Z2344⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z787 79),Z5034,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R (R Z5528 u100 100) u117 117),Z1765,Z1765⟩,⟨(R (R u114 Z2611 114) u122 122),Z6228,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3793,Z7078,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z267,Z4527,Z7558,Z267⟩,⟨Z1076,Z5289,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z6660,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z488,(R Z4840 u100 100),Z7833,Z488⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5370,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2240,(R (R Z5767 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3359,Z6799,Z3359,Z3359⟩⟩,⟨⟨Z635,Z4953,Z635,Z635⟩,⟨(R (R Z1577 u15 15) u63 63),Z5461,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2402,Z5980,Z2402,Z2402⟩,⟨Z3609,Z6924,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),Z5198,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5577 u115 115) u117 117),Z1822,Z1822⟩,⟨(R (R Z2690 u20 20) u50 50),Z6300,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,⟨Z3831,Z7156,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,Z7224,(R u65 Z31 65)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5220,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1871,(R Z5603 u115 115),Z1871,Z1871⟩,⟨(R u62 Z2786 62),Z6408,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4750 u63 63) u127 127),(R Z7659 u119 119),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5316,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R (R Z5688 u100 100) u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z6714,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z543 u67 67),Z4873,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1395 28),Z5395,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2260,(R (R Z5801 u63 63) u127 127),Z2260,Z2260⟩,⟨Z3446,Z6857,Z3446,Z3446⟩⟩,⟨⟨Z691,Z4980,Z691,Z691⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5487 u63 63) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2481,Z6076,Z2481,Z2481⟩,⟨Z3677,Z6977,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4091,Z7300,(R u65 Z64 65)⟩,⟨(R u84 Z999 84),Z5239,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,Z5623,Z1937,Z1937⟩,⟨(R Z2850 u63 63),Z6484,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4794 u115 115),(R Z7790 u119 119),(R u65 Z424 65)⟩,⟨Z1223,(R Z5336 u117 117),Z1223,Z1223⟩,⟨Z2166,(R (R Z5716 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6744,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z564,(R (R Z4903 u63 63) u127 127),Z564,Z564⟩,⟨Z1459,Z5418,Z1459,Z1459⟩,⟨Z2291,(R (R Z5837 u63 63) u127 127),Z2291,Z2291⟩,⟨Z3501,(R Z6877 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6176,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3739,(R Z7033 u119 119),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4365 u63 63) u127 127),Z7481,Z163⟩,⟨Z1027,(R Z5264 u117 117),Z1027,Z1027⟩,⟨Z1972,(R Z5647 u117 117),Z1972,Z1972⟩,⟨(R Z2930 u128 128),Z6596,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z476,(R Z4826 u100 100),(R Z7814 u119 119),Z476⟩,⟨Z1282,(R Z5353 u100 100),Z1282,Z1282⟩,⟨Z2207,(R Z5748 u117 117),Z2207,Z2207⟩,⟨Z3324,Z6777,Z3324,Z3324⟩⟩,⟨⟨(R Z597 u92 92),Z4937,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1513 62),(R Z5445 u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2377 126),(R (R Z5872 u63 63) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3581,Z6896,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z794 79),(R Z5048 u115 115),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1787,Z5533,Z1787,Z1787⟩,⟨Z2623,Z6244,Z2623,Z2623⟩,⟨Z3801,Z7111,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4587 u63 63) u127 127),Z7574,Z290⟩,⟨Z1088,Z5295,Z1088,Z1088⟩,⟨Z2035,(R (R Z5667 u100 100) u115 115),Z2035,Z2035⟩,⟨(R u121 Z2958 121),Z6673,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z492,(R Z4846 u100 100),Z7838,Z492⟩,⟨(R u28 Z1347 28),Z5375,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2244,(R (R Z5773 u63 63) u127 127),Z2244,Z2244⟩,⟨Z3376,(R Z6805 u119 119),Z3376,Z3376⟩⟩,⟨⟨Z652,(R Z4961 u115 115),Z652,Z652⟩,⟨(R u79 Z1582 79),Z5466,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6004,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3620,Z6932,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R Z5203 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1826,Z1826⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6320,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,⟨Z3840,Z7164,Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33756 ok33756)
