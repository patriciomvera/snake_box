import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s9450 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 7986798647) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 15369412777) (lf 1490998) (lf 15369412777) (lf 15369412777)) (node (lf 4228341815) (lf 126458199326806) (lf 4228341815) (lf 4228341815)) (node (lf 14564360344) (lf 1071953475720003632) (lf 14564360344) (lf 14564360344))) (node (node (lf 117110136316053) (lf 3440925) (lf 117110136316053) (lf 117110136316053)) (node (lf 1044931881915957384) (lf 117657945423896) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1867973) (lf 8560036922513145774088) (lf 1867973) (lf 1867973)) (lf 7181492323)) (node (node (lf 88520954929301) (lf 3490139) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 4966400012) (lf 1728595) (lf 1728595)) (lf 9076843046387410583718)) (node (node (lf 1310877) (lf 3375485) (lf 1310877) (lf 1310877)) (node (lf 434217) (lf 125356540198966) (lf 434217) (lf 434217)) (node (lf 122610110881991) (lf 792721498568917018) (lf 122610110881991) (lf 122610110881991)) (lf 1957999))) (node (node (node (lf 1376393) (lf 16577781943) (lf 1376393) (lf 1376393)) (node (lf 15302295724) (lf 1753174) (lf 15302295724) (lf 15302295724)) (node (lf 516129) (lf 128658162139236) (lf 516129) (lf 516129)) (node (lf 12765696388194831515674) (lf 118760409858116) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 47832447000599) (lf 3506491) (lf 47832447000599) (lf 47832447000599)) (node (lf 58826892337187) (lf 128653061865496) (lf 58826892337187) (lf 58826892337187)) (node (lf 7047012421) (lf 108860778528776) (lf 7047012421) (lf 7047012421)) (lf 15772475619)) (node (node (lf 720660063086346376) (lf 3457381) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550840499) (lf 125355600674856) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 720657306387431444) (lf 14430150867) (lf 14430150867)) (lf 860263)) (node (node (lf 2214830105) (lf 3539325) (lf 2214830105) (lf 2214830105)) (node (lf 94905178124558541550665754) (lf 117660227125306) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 855780690384781338) (lf 1777753) (lf 1777753)) (lf 24696913968))) (node (node (node (lf 1140957193) (lf 1007675) (lf 1140957193) (lf 1140957193)) (node (lf 2751782921) (lf 1917034) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 972865488294707232) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 127556637229126) (lf 6376054863) (lf 6376054863))) (node (node (lf 117659959230615) (lf 3547567) (lf 117659959230615) (lf 117659959230615)) (node (lf 1450033) (lf 102265050841116) (lf 1450033) (lf 1450033)) (node (lf 7047012361) (lf 855765297221763084) (lf 7047012361) (lf 7047012361)) (lf 1603345245998456900)) (node (node (lf 1286173) (lf 3457387) (lf 1286173) (lf 1286173)) (node (lf 12148162708) (lf 102266124582956) (lf 12148162708) (lf 12148162708)) (node (lf 12544308436063486623812) (lf 720657309206052884) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 128108608659625)) (node (node (lf 270361) (lf 102264782405656) (lf 270361) (lf 270361)) (node (lf 12752216242) (lf 126456320278586) (lf 12752216242) (lf 12752216242)) (node (lf 729173) (lf 8560262115688654241824) (lf 729173) (lf 729173)) (lf 2023603))) (node (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 7046832169) (lf 94568200896536) (lf 7046832169) (lf 7046832169)) (node (lf 6778691653) (lf 7969669054559328321544) (lf 6778691653) (lf 6778691653)) (lf 23623041056)) (node (node (lf 5972893719) (lf 3490133) (lf 5972893719) (lf 5972893719)) (node (lf 401449) (lf 126454307012636) (lf 401449) (lf 401449)) (node (lf 7047159817) (lf 87963749056524) (lf 7047159817) (lf 7047159817)) (lf 108203214782563847118798918)) (node (node (lf 18143888187405) (lf 3359091) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220062870) (lf 102266795671606) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 118761551708308) (lf 7010555464011580047382) (lf 118761551708308) (lf 118761551708308)) (lf 61030076604459)) (node (node (lf 1319064) (lf 1277980) (lf 1319064) (lf 1319064)) (node (lf 499765) (lf 126458065109076) (lf 499765) (lf 499765)) (node (lf 14564376788) (lf 1071953475719790634) (lf 14564376788) (lf 14564376788)) (lf 958565)))) (node (node (node (node (lf 872488965) (lf 7986667575) (lf 872488965) (lf 872488965)) (node (lf 15369412781) (lf 128655343566906) (lf 15369412781) (lf 15369412781)) (node (lf 12819325111) (lf 125358956118106) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 127555160834096) (lf 1794139) (lf 1794139))) (node (node (lf 117110136348821) (lf 3490077) (lf 117110136348821) (lf 117110136348821)) (node (lf 32438747504683) (lf 119856968712216) (lf 32438747504683) (lf 32438747504683)) (node (lf 6912925767) (lf 792708304429465608) (lf 6912925767) (lf 6912925767)) (lf 6913024035)) (node (node (lf 84122774184073) (lf 3490145) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 116559507521576) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 855780690384781324) (lf 5839167571) (lf 5839167571)) (lf 9076870068535266164902)) (node (node (lf 1286292) (lf 3441021) (lf 1286292) (lf 1286292)) (node (lf 434201) (lf 126456051843126) (lf 434201) (lf 434201)) (node (lf 119311441649815) (lf 855771894291628058) (lf 119311441649815) (lf 119311441649815)) (lf 7449960551))) (node (node (node (lf 11275534473) (lf 16577650871) (lf 11275534473) (lf 11275534473)) (node (lf 127005875314855) (lf 1785946) (lf 127005875314855) (lf 127005875314855)) (node (lf 401441) (lf 720658411603361814) (lf 401441) (lf 401441)) (node (lf 1794258) (lf 127556503011396) (lf 1794258) (lf 1794258))) (node (node (lf 118209782161559) (lf 3522875) (lf 118209782161559) (lf 118209782161559)) (node (lf 58827831877675) (lf 92369446043676) (lf 58827831877675) (lf 58827831877675)) (node (lf 4765294601) (lf 9127411720) (lf 4765294601) (lf 4765294601)) (lf 13134604255219359170628)) (node (node (lf 972865490711134344) (lf 3506533) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12550856883) (lf 126455112319016) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 855765297221812244) (lf 14698586323) (lf 14698586323)) (lf 860261)) (node (node (lf 2214830105) (lf 3383707) (lf 2214830105) (lf 2214830105)) (node (lf 94905178115550791936065562) (lf 8634058113476532584506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401685) (lf 1071953475719790618) (lf 5973401685) (lf 5973401685)) (lf 811091))) (node (node (node (lf 1812127763) (lf 208915397509180) (lf 1812127763) (lf 1812127763)) (node (lf 7046766631) (lf 8412417942723020161048) (lf 7046766631) (lf 7046766631)) (node (lf 5704818755) (lf 11812118576) (lf 5704818755) (lf 5704818755)) (node (lf 14967062742) (lf 14496235594) (lf 14967062742) (lf 14967062742))) (node (node (lf 14362787991) (lf 3457357) (lf 14362787991) (lf 14362787991)) (node (lf 3288719401) (lf 116558702215196) (lf 3288719401) (lf 3288719401)) (node (lf 7047159877) (lf 81368826675212) (lf 7047159877) (lf 7047159877)) (lf 15638241507)) (node (node (lf 18143888236565) (lf 3375473) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 116559775957036) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486623764) (lf 7969714097152671875092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 15638249700)) (node (node (lf 10805805208) (lf 119856968712216) (lf 10805805208) (lf 10805805208)) (node (lf 499771) (lf 117661971955796) (lf 499771) (lf 499771)) (node (lf 5973385241) (lf 8560081975002093977638) (lf 5973385241) (lf 5973385241)) (lf 1859763))) (node (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 7046766601) (lf 100065759117336) (lf 7046766601) (lf 7046766601)) (node (lf 6778691653) (lf 720650709317664776) (lf 6778691653) (lf 6778691653)) (lf 1859683)) (node (node (lf 2214797321) (lf 3359067) (lf 2214797321) (lf 2214797321)) (node (lf 1450156) (lf 94569274638376) (lf 1450156) (lf 1450156)) (node (lf 7181393995) (lf 792721498568917004) (lf 7181393995) (lf 7181393995)) (lf 131407143297191)) (node (node (lf 10478020867438799962132) (lf 3424627) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 450613) (lf 116560447045686) (lf 450613) (lf 450613)) (node (lf 117112082825364) (lf 8781442895090918227990) (lf 117112082825364) (lf 117112082825364)) (lf 13355992209000575549482)) (node (node (lf 10805805208) (lf 1376296) (lf 10805805208) (lf 10805805208)) (node (lf 499757) (lf 128657088397396) (lf 499757) (lf 499757)) (node (lf 119311374647448) (lf 7305766433879904206896) (lf 119311374647448) (lf 119311374647448)) (lf 958549)))) (node (node (node (node (lf 1122313) (lf 2023607) (lf 1122313) (lf 1122313)) (node (lf 12081004712) (lf 1523770) (lf 12081004712) (lf 12081004712)) (node (lf 12819316918) (lf 126458467762266) (lf 12819316918) (lf 12819316918)) (node (lf 52232909840411) (lf 8560262124484747264048) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 98966516727957) (lf 3375405) (lf 98966516727957) (lf 98966516727957)) (node (lf 58827026571307) (lf 125354526933016) (lf 58827026571307) (lf 58827026571307)) (node (lf 1753287) (lf 8560081958509419560968) (lf 1753287) (lf 1753287)) (lf 15504023779)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959873587) (lf 117659019165736) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1071953475719790604) (lf 6107603027) (lf 6107603027)) (lf 1908841)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (node (lf 335897) (lf 128655075131446) (lf 335897) (lf 335897)) (node (lf 135804250415255) (lf 87965896540186) (lf 135804250415255) (lf 135804250415255)) (lf 16040935654))) (node (node (node (lf 3020136461) (lf 1007723) (lf 3020136461) (lf 3020136461)) (node (lf 15436415143) (lf 1867876) (lf 15436415143) (lf 15436415143)) (node (lf 1441185969645944864) (lf 104461456883738) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 14899962066) (lf 8560262135479863541828) (lf 14899962066) (lf 14899962066))) (node (node (lf 12215058583) (lf 3375425) (lf 12215058583) (lf 12215058583)) (node (lf 1351112876781576234) (lf 6862963500321660567580) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 7047159879) (lf 118756383326216) (lf 7047159879) (lf 7047159879)) (lf 1603345245998456930)) (node (node (lf 972865490711117960) (lf 3359079) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557187605) (lf 128654135607336) (lf 3557187605) (lf 3557187605)) (node (lf 14698602707) (lf 6493974571253223391252) (lf 14698602707) (lf 14698602707)) (lf 7047258153)) (node (node (lf 2214830097) (lf 85772107743256) (lf 2214830097) (lf 2214830097)) (node (lf 12752216242) (lf 119859250413626) (lf 12752216242) (lf 12752216242)) (node (lf 729175) (lf 606234) (lf 729175) (lf 729175)) (lf 111830139851395718072385586))) (node (node (node (lf 1220629) (lf 1958079) (lf 1220629) (lf 1220629)) (node (lf 57727112241161) (lf 85772107743256) (lf 57727112241161) (lf 57727112241161)) (node (lf 696389) (lf 972874284387729456) (lf 696389) (lf 696389)) (node (lf 23623090264) (lf 127557845188696) (lf 23623090264) (lf 23623090264))) (node (node (lf 2214797335) (lf 3424597) (lf 2214797335) (lf 2214797335)) (node (lf 3288703017) (lf 117658213859356) (lf 3288703017) (lf 3288703017)) (node (lf 5973254153) (lf 2818785292) (lf 5973254153) (lf 5973254153)) (lf 15369789637)) (node (node (lf 18143888236557) (lf 3457393) (lf 18143888236557) (lf 18143888236557)) (node (lf 855784546461073558) (lf 125355869110316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311307415701) (lf 8191075026037589147668) (lf 119311307415701) (lf 119311307415701)) (lf 128108541542568)) (node (node (lf 10805805208) (lf 128653061865496) (lf 10805805208) (lf 10805805208)) (node (lf 4094124077) (lf 119860995244116) (lf 4094124077) (lf 4094124077)) (node (lf 729113) (lf 8781442903887011250214) (lf 729113) (lf 729113)) (lf 1728691))) (node (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 11342766217) (lf 102264782405656) (lf 11342766217) (lf 11342766217)) (node (lf 5704818693) (lf 7969714090555602108424) (lf 5704818693) (lf 5704818693)) (lf 6913040483)) (node (node (lf 5972959257) (lf 3440987) (lf 5972959257) (lf 5972959257)) (node (lf 1450152) (lf 100066832859176) (lf 1450152) (lf 1450152)) (node (lf 22280749124) (lf 855771894291628044) (lf 22280749124) (lf 22280749124)) (lf 9076870068535266394278)) (node (node (lf 10478020867438799962124) (lf 3449251) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 450601) (lf 117659958689846) (lf 450601) (lf 450601)) (node (lf 119311441748167) (lf 747685501624123418) (lf 119311441748167) (lf 119311441748167)) (lf 13355992207350703931434)) (node (node (lf 12148121769) (lf 1409068) (lf 12148121769) (lf 12148121769)) (node (lf 499741) (lf 119861129461846) (lf 499741) (lf 499741)) (node (lf 119311374647448) (lf 855780691190202416) (lf 119311374647448) (lf 119311374647448)) (lf 958517)))) (node (node (node (node (lf 11275534473) (lf 16577781975) (lf 11275534473) (lf 11275534473)) (node (lf 15302230184) (lf 1736788) (lf 15302230184) (lf 15302230184)) (node (lf 516145) (lf 126459138850916) (lf 516145) (lf 516145)) (node (lf 12765696389844703002650) (lf 108864805060676) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 116558702772373) (lf 3359035) (lf 116558702772373) (lf 116558702772373)) (node (lf 32438613270563) (lf 126454038577176) (lf 32438613270563) (lf 32438613270563)) (node (lf 1884359) (lf 107761266884616) (lf 1884359) (lf 1884359)) (lf 15772459235)) (node (node (lf 88520954912905) (lf 3424613) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405043) (lf 119858042454056) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 606220) (lf 6107619411) (lf 6107619411)) (lf 7047274597)) (node (node (lf 2214846493) (lf 3506557) (lf 2214846493) (lf 2214846493)) (node (lf 94905178124558541550665770) (lf 116560715481146) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 1071944679626637338) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 24696963176))) (node (node (node (lf 1216014783430770704) (lf 1007707) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3288670247) (lf 1884262) (lf 3288670247) (lf 3288670247)) (node (lf 5033746499) (lf 792721503199559712) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 118760544075846) (lf 6376087639) (lf 6376087639))) (node (node (lf 14362542231) (lf 3522881) (lf 14362542231) (lf 14362542231)) (node (lf 1441965) (lf 100066027552796) (lf 1441965) (lf 1441965)) (node (lf 5973270537) (lf 127552476479496) (lf 5973270537) (lf 5973270537)) (lf 1603345245797105732)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170901) (lf 100067101294636) (lf 12148170901) (lf 12148170901)) (node (lf 119861130461395) (lf 7010483405318030360596) (lf 119861130461395) (lf 119861130461395)) (lf 860201)) (node (node (lf 270365) (lf 94568200896536) (lf 270365) (lf 270365)) (node (lf 1532082) (lf 125356808634426) (lf 1532082) (lf 1532082)) (node (lf 5973401625) (lf 10738024480) (lf 5973401625) (lf 5973401625)) (lf 2023651))) (node (node (node (lf 46731190509587) (lf 3195139) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288670217) (lf 92369177608216) (lf 3288670217) (lf 3288670217)) (node (lf 827461) (lf 5903633718300100444168) (lf 827461) (lf 827461)) (lf 193520355442720)) (node (node (lf 1677910025) (lf 3473749) (lf 1677910025) (lf 1677910025)) (node (lf 401453) (lf 125354795368476) (lf 401453) (lf 401453)) (node (lf 7046995977) (lf 104457765601292) (lf 7046995977) (lf 7046995977)) (lf 57731273252903)) (node (node (lf 15944730714125) (lf 3482023) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986125593821334) (lf 116560312827956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 118761551708356) (lf 7969714098252183502870) (lf 118761551708356) (lf 118761551708356)) (lf 15638249640)) (node (node (lf 1319068) (lf 1245208) (lf 1319068) (lf 1319068)) (node (lf 4094124061) (lf 125358553464916) (lf 4094124061) (lf 4094124061)) (node (lf 119311441764505) (lf 855780690384781354) (lf 119311441764505) (lf 119311441764505)) (lf 135255098540210))) (node (node (node (lf 117108525703317) (lf 3375389) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879653513) (lf 116558433779736) (lf 11879653513) (lf 11879653513)) (node (lf 15302557893) (lf 6494001586253917896712) (lf 15302557893) (lf 15302557893)) (lf 7181475939)) (node (node (lf 5972893705) (lf 3473755) (lf 5972893705) (lf 5972893705)) (node (lf 11879678120) (lf 8633913988392851816488) (lf 11879678120) (lf 11879678120)) (node (lf 5302214727) (lf 87965896540172) (lf 5302214727) (lf 5302214727)) (lf 8781695141208057757862)) (node (node (lf 10738704532) (lf 3219847) (lf 10738704532) (lf 10738704532)) (node (lf 450585) (lf 119858981978166) (lf 450585) (lf 450585)) (node (lf 119311441748119) (lf 87963749056538) (lf 119311441748119) (lf 119311441748119)) (lf 1925346)) (node (node (lf 15369347241) (lf 1474612) (lf 15369347241) (lf 15369347241)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 14564376728) (lf 8781541988576371720240) (lf 14564376728) (lf 14564376728)) (lf 7986798679)))))
set_option maxRecDepth 524288 in
private def p9450 : Prog := (q (ReplayFast.packedGroup 6 0x1460bb8246808f050c08d8150807f078c0d08088805b08340164039804e08b201bc039063a00dc1ab4039807e00e2016c20f04220baa012c149040d0076011806280370074031401981e603140808058802708441068282802302ac0068341066a04ec0278282800b03cc0ca400380060044002828b002609dc019828702e601e4038801900c2009a00cc05f06a6006c13c4013806605ec0ae816103190016002827900c2004403c4005802600141484013802209dc035805100ea004c001802d06be07641b3801901920a14055827d015e027c03e831b04f6054c04a835c8033014413b827f004a00641a4402d84ee01ac02880750026060c0c2804f050a032413f802500320d540c98161048e03d41a9401380a20d94027821d050a03240124011802200cc1458003024a05240bb801f048e055c13c8121034e0a4409d836d07260d1c09c80550656011c1b7401180060a1c0028291027a0a2c10b8124800b069c14681c703e20a3a001c07f0132020409781c5010a001404c807f0142032403e802d05020a1413e8105020202ec05b836906ee0dec1a1837d06b2029c051813f021e0044001801281430324142808b00fa06fc0e080a104fa07840cd81a901620a44044c0ad01560594112407f84c2021404c81c500fe09f405d80b701120a3c0e3828d034e0a440f281e307020dfc1bc836b068a059c09f810f0156029405480110006004c142835b01a603c2044c20901160944044407f813201fc09140db84aa0e5a05ec1c5026209a204dc0bd015d015e19d805706c10266042809b04f5021604281c9051d021606d8123038a06940e0808b017a06dc04580af034e0214064829104f60a1413e80ab01320c8a070c0e104f506de045800881b7048c14080db01ba09ea06dc2810102036a0b3c375036e0dfa091c1cb051903d60b9828681c3038413f40ad81ea02b201ec1c9024500ee0a4820b0056059a01ac035007600f418c40e9818a03a2025c02b009505d6063817480bb031407b805d0202087c12a80e8830f013c0c3412b82560e2a0a9c1bb0119051603481450036054c110805a81c709dc071827e838308240e040ad815602b20fec0dd059d07de01780d683b707f416b4175811a09320b2c24f03b5057e0b2815f03ed03960ba824a81ab00ac06a40938126037406f829681270a6c07282bc811f023c04d809901260c7a091c1e30245003e101800e847f08fc1cc424d84160e8211bc20d073a09920e1c1f9038508ce1268252827b051409d8171022a054409e8233046d098e0d28262849705c414f416d82e205b20b7c171053e05bc179416d82da0bca0dec07900c1040e104808b034a07440de40ed824a0702065c0cb020603b2103c20703ed03c606580f0847305140a182fc819b03340f640e783f6039a114c16b05fd070e106819f035b0e740d640eb845203aa0dcc239049504b609681c2832b06540864123824606e216bc1fb05ad09ae1a68107069d025e0bb809680b703dc02d4129826204a2121c1c704b901960e58064825f072c0e48306825b04bc09641c3865e04be09781c280cb073c164401380260194000419984860662134c387026e0e420adc14902b507be0558396825f04bc0988394812f082c04b41c3871e04e41c8412982520c9a0dfc1c303de06fa01cc039062d09460d281c0847f094411f425b841e0314027825a84cf052410581f684cb067c0d541dd833a07e40f641978486065a077c21101dd062e0cf80ab02760772019c14b031500b6132802d050a00cc082828104f203dc0628267045603a402782170515099e07b82170516013c186821104250996142810105010246055835e80b30844048405380b2014c1a780570679016602c836284c30a0406dc0db04fd00b6030802d00c50916122822681cf03bc0a840598696016419b405380a601541984097805605240938166812302ac12f825501cd023e047832501220dca047c099011e025c19041af833e06ba121c24304c1098e10481f684bb06740d64219828605ac0a941e984b208640f440ef84720982064c0c901dd095e0a5815a848f05240ac422384460982122c23502a508be12a821e80bb01bc02e41f18352077a0cac22f0425036613082430329035606a81f101b104b60e2812c83bb08340ee41db841a076a0d7c1f9035d054e0fd815281cf08440734189841e0622075c21101d503a610880e882a307ec0a841b183f206c20d5c1f9035506b60fc81ac84630974123422f846208ba115c2310455090e12282428473091411c4223848a088a128c25704a108ce12b82328493095c124424f84d6093a126c26b0499084e134821284c3099c109425f84c2084a12cc2650425089e1318212830f083c0c3402d808200b20d3c1a703bd087610e805500a60cca10ec33f00ae0d4210bc14d0315003e0a181ec80030004007821d042d061e0a3818f030d086e10d822684ab09ac11341ed83da084c1cd8258843b097c10e4219843209521d0c02b01ad016e027805a84830074116c0c701a1086e10d822c803f05240bb801f02b10886110823584ba08d2114c241048a08a211dc26b0475096e0c3823d83da08f412e825a813f027c003412d865a0cbc0968328873f07e40d8839d8426091c12e8262873709ac1304399841e04ec0c443978422031408080f301cd) (q (ReplayFast.packedGroup 6 0x7a200fc00d00b1005e0f8800180d601a400680830142019402380010052084402a801701ee007a02ac21105f20204159402984520bda000c047042201cc0358069001a020c032800105c20b8c04082ae80030034062821100ca028402e80890002005c07b82b500fe0ae200bc259044e092411a8029033a0152000c211056e0c1c17f80f70286039c0cc80d9015207b40f48113023a019c0368191002e068c05980008113084417c82b305ee02060ce80f70245011e03580690106011a03ec14703b901a60198069018201ac041800d021201cc02f809903f201f416e82df05c60abc0a38187033a08f203ec0dd00e60af416381f905960b14155819d01a501d6006809880e701cc16e81ff05c501ce1008203060101c6006808680d701ac006803f009d01ae03581f303bd01ae03480d1001a0054030809f00d6037416d82d903f603bc10c406b80b60b041618211015101a6068802100310166030805880bf0b0406e82d880bb0b0c16582c900fe0b1201fc0b901ba0b3c17182d9007e0b9202cc0590575016e162816b058500c607580310575016616382cd05560b1415e80b10581014e06e82e480630b3416182bd058202ac0fd8030809f0b3416582bb0582025401f40238172073c1c1401f82d60ad200ec00d03ad0066049800d8192006410b800d003a00640458037037a0074006808b003200dc03e827904fa0a1413b828b03e201cc034804f01220a4200ec019042e007400c81090046007c03e8081017601d2011c0ed021201f404080230176016406d81cb01c9008e00e80510031007600c821700fa06f40298023037a007403e80538102042407d805c803b020403e80190176007407d80590396037c044811102b5008e00a802300b5006600c80530066003403e80fb045a00540f88013019d0066095807d00be02ec00980ed0102028400c80db02da072c078405f8066014a02cc2b705aa028c17782e100de02dc02c405380e20424029807d048203ec040809d014203cc113825f002a08d411d80af00be05b403540f3845a014a04ec071015a014e084800d00a601f40f8808100eb03ec050822704260064118822b0272046404e4053803a01c4010807d020a09e403b805280e3003403a81bd00e101d6063808b00e901c603880bb83e20032029c0bb00a5037e09882a880d7043c03540db8142004c17382db01fe00c2067c289050e05b405440af8566086415a406b85e6061c17a405f85ce0864174405d80ba0604035405d854a03cc09b400d819e0074064807d0102003402e8051015d017602e8081001a085c116801500bd017602e80cf810202be08f812f03a604541c5405d801a014410b80810279011e17882e905de01fc17340298602011c17c400d80520034010808100b9006618482ef05c2006416a40a382660c22006c22d0102003402ec11f02da05e4096400d81020484084807d01020184097811705de0adc170830305aa003402e407180fa01ec09d8081015e046c038800d0672037c17280ab05b100a60928033005100c607680db04bd00a601480cf027d00a6084813f018e00c403e80610102028c0b48029026a096407e8249020e043209fc13f024b02040e98124827f00cc09f41218242095a09fc0d1002a020402fc27904ee0a14146828b00d2017a09ec10900c204bc09a8117822e0e7a083c071020e0a9a092c17d025e047c0b78124827704ec16740fd826a071c17180df054d03ce0b982f681db03f407982b0805301ec0fc82ff01da0a9401482e080b709e413b82850502016c145413b81be0a6209cc2fb05a60b9c0f782da826f0a9417b830305de051415b412d822a0e2207dc0fb025904d617080df0549027604e81b082670bbc05582d481cb05c4078406b839601ec07280f100d504c606f82e4825b03cc16840ff85f603fc173412b803606f2094c37102160e12092c11507190176027805c822b045c08a82f6813b06bc04e412383f206b208dc0df055d02be154829505420a8c14e82a5015e0a62087c23900f1043608481f9032e0964124825d0602063c1824109841e0844176410784860a9202fc1f900bd0296052812d02aa009a05ec107017a04e40998326820f02f41c58135065d02f61c4832d026e0e52052c0bd014901ae159829f05ce01ac07b8311033103fe05582d281eb009c06840f183f609641248119035607ac0734085809e0212012c1a5004903b603780ec80bf084402f405981e6016201ec1ff007903b6038829281d7084410682be817b02f409483288163031405840e9834a03b2031c02f00c5018607e8060816302ac05840d3831e051c12d40af809e051c05740b18276051c02780eb031102be11f818a815b0084116403d834200f2054c14300f1028e05180d0810b03cc04240a783c6079a052c32f02560e42051c1f502b102760e5830880af0274004405380ae014a050c1f903f60bda04fc2dd01ba0b1204cc2e101ba0b2204ac0b70575015e08480ff020e015c135408983f208da042c10101d100ee0bb803a800b084400240518042014203fc19d008e071c0dc805480f307ec1224075840a07da031c08d01ad016e02780f700d2040402d822f01d100a6014830a808f05ac023406181f603cc156405f81ee088c02d405982020e5c10d810c80ab046c0d54037818e093201ac035006d) (ReplayFast.packedGroup 5 0x20984000800f000a001c14680e10006022c081821501a9000e003828d034e032c009809703b6000c004828702e2002a002c0e1000e0014104808b001a0a32002c011034e0a3c148800505110046003828c801f0004071400d83a203a2002c1c90009002e00581e8800f0004070800d000e038a005c10b0331001e003800d001303e413f400780120a3c006827f01960a1410880070006049c01d80e5050d001e14481ff033a07e410880c300160a2c019828702da001a005c1ff00f9002600181f103860a42002c005014d001e0a180cd01510016119803c80030004002824103790016064800d013600340438001018e00140038009006e07c4030802b015a098c0a0814d00ae00b403b804b009205a400a8079050d0026006809b000e0014005803300c200340f88179002601dc004804d002a033a005c00b000a001c000800f0042053c063826300e100160008007001a05d4002800d01190016003800d001e00140ea80650136000410280c701ae010402180450042003405f808f00b604a2002c001040a031c00380d7001e010c0068083003a069c002400b801a026a003c00d01360004003801100720004063802500e1001e006808d001a026c0088001018e003400580f504ce01c40d981b5000e02f2005c00f0022000410280c7001a035c0b1815f00e206cc00580a480230004065800f004e003404d8071000201ec0bf8205018e005c131814b034e07dc02b802f006a09bc13a826d04e60044138401780020814063800d00c5003e116800181920002002c0bf011e013a000c00100360062000c005001a000400781f1002603b402f80170142014c109822b003e037417081cd0385007e10b8058800b00140d380830172003405f801301da00a2002c00d01060012007c00f001a007c04180b901da019406e82d905c208440fc81e8803f003c000800d057a020c15582c1042203b416481f904be095410b801e801f0034007803f0009005e00680510125003e0068005017e069c0ea8022800b02fc15e82c105560254080806f000a01dc187400181da00c4000800d002e07c40078013001a014c06e804705c1005e0418016806300cc07680170106003402a803100ea07e408482130456073402cc2bd003e0aaa02ac001002e07c40418075001a070c029c053059900c616081cd05dd007e04282c6801f028400982cd057a0b0416282c30592067c062800e802f007c00b800d0062073c006803103fa02d400980bf00c205b40bc831503d1011e0cf81cd0245007e0198017001a007c05f801300c202e4014c313039e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9450 : (runProg 5 (evenMask 217) (s9450,get4 s9450 0) p9450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h69 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R u69 (R Z3966 u60 60) 69) u124 124)
  have u36 := (R (R (R u69 (R Z4508 u60 60) 69) u100 100) u124 124)
  have u127 := (R (R u69 (R (R Z4732 u60 60) u63 63) 69) u124 124)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u48 := (R (R (R u69 (R Z4668 u60 60) 69) u112 112) u124 124)
  have u56 := (R (R (R u69 (R Z4724 u60 60) 69) u120 120) u124 124)
  have u40 := (R u56 (R u48 (R u36 Z2047 36) 48) 56)
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u102 := (R (R (R (R (R Z1974 u70 70) u101 101) u104 104) u110 110) u118 118)
  have u38 := (R (R (R u69 (R Z4548 u60 60) 69) u102 102) u124 124)
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u54 := (R u62 (R u56 (R u38 Z2786 38) 56) 62)
  have good : Claims4 f s9450 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u57 Z3033 57),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u82 Z905 82),(R (R u69 (R Z4364 u60 60) 69) u124 124),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u32 Z1554 32),(R (R Z5809 u60 60) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7722 u101 101),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩⟩,⟨⟨Z482,Z3454,Z482,Z482⟩,⟨(R Z1021 u92 92),(R (R Z4874 u60 60) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),Z6816,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102)⟩,(R u57 Z2518 57)⟩,⟨⟨Z573,Z3739,Z573,Z573⟩,⟨Z1235,(R (R Z5113 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2083,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2083,Z2083⟩,Z2663⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z3873,(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5497 u60 60) u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2220,(R Z7296 u77 77),Z2220,Z2220⟩,Z2825⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u121 Z3059 121),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R (R u69 (R Z4616 u60 60) 69) u124 124),(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5858 u60 60) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2320 u46 46),(R (R Z7808 u40 40) u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z503,Z3595,Z503,Z503⟩,⟨Z1030,(R (R Z4899 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u36 Z1821 36),(R (R Z6864 u40 40) u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u121 Z2544 121)⟩,⟨⟨(R Z593 u92 92),Z3780,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 Z1268 121),(R (R Z5181 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),(R Z7053 u77 77),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u56 (R u36 Z2672 36) 56)⟩,⟨⟨(R u32 Z770 32),Z3879,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1470,(R (R Z5557 u60 60) u124 124),Z1470,Z1470⟩,⟨Z2242,(R Z7344 u77 77),Z2242,Z2242⟩,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u62 (R u57 Z3131 57) 62),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z978 28),(R (R u69 (R Z4716 u60 60) 69) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1712,Z6333,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R (R Z7825 u40 40) u104 104),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z3620,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1182,(R (R Z4977 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u36 Z1828 36),(R Z6892 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2586 u18 18) u54 54)⟩,⟨⟨Z652,Z3806,Z652,Z652⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5233 u60 60) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2157 u46 46),(R Z7076 u101 101),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z2696⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R u69 Z3996 69),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R Z5579 u60 60) u124 124),(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨(R u48 (R u36 Z2253 36) 48),Z7484,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨Z452,Z3335,Z452,Z452⟩,⟨(R u28 Z988 28),(R (R Z4782 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1726 36),Z6760,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64)⟩,⟨⟨(R u28 Z556 28),Z3713,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z5049 u60 60) u124 124),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u36 Z1838 36),(R (R Z6934 u70 70) u85 85),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2634⟩,⟨⟨Z663,Z3833,Z663,Z663⟩,⟨(R Z1392 u92 92),(R (R Z5429 u60 60) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7239,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z2735⟩,⟨⟨(R (R (R (R Z809 u72 72) u79 79) u96 96) u112 112),(R (R u69 (R Z4116 u60 60) 69) u124 124),(R (R (R (R Z809 u72 72) u79 79) u96 96) u112 112),(R (R (R (R Z809 u72 72) u79 79) u96 96) u112 112)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5781 u60 60) u124 124),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7642 u85 85),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u57 Z3034 57),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z908 82),(R u69 Z4408 69),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u127 Z1592 127),(R (R Z5826 u60 60) u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2295,(R (R Z7725 u40 40) u104 104),Z2295,Z2295⟩⟩,⟨⟨Z485,Z3456,Z485,Z485⟩,⟨Z1025,(R (R Z4881 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u36 Z1773 36),(R Z6818 u85 85),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2522 57)⟩,⟨⟨Z574,Z3762,Z574,Z574⟩,⟨(R u57 Z1242 57),(R (R Z5155 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z6983 u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2664⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z3876,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5501 u60 60) u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2224,(R Z7298 u77 77),Z2224,Z2224⟩,(R u56 Z2826 56)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u121 Z3060 121),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z952,(R (R u69 (R Z4644 u60 60) 69) u124 124),Z952,Z952⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6173,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R Z7810 u40 40) u104 104),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨Z529,Z3596,Z529,Z529⟩,⟨Z1032,(R (R Z4919 u60 60) u124 124),Z1032,Z1032⟩,⟨(R u36 Z1822 36),(R (R (R Z6869 u40 40) u101 101) u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2581 u54 54)⟩,⟨⟨(R Z597 u92 92),Z3782,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u121 Z1274 121),(R (R Z5185 u60 60) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R Z7059 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u56 (R u36 Z2678 36) 56)⟩,⟨⟨(R u48 Z771 48),Z3881,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1472,Z5562,Z1472,Z1472⟩,⟨(R u48 Z2243 48),(R Z7352 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z979 28),Z4745,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u38 Z1717 38),(R (R Z6513 u40 40) u104 104),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z7833 u40 40) u101 101) u104 104),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z3675,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u56 Z1189 56),(R (R Z5019 u60 60) u124 124),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u36 Z1832 36),(R (R Z6895 u70 70) u101 101),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u82 Z2590 82)⟩,⟨⟨Z653,Z3826,Z653,Z653⟩,⟨Z1384,(R (R Z5275 u60 60) u124 124),Z1384,Z1384⟩,⟨(R Z2159 u46 46),Z7078,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R u69 Z4020 69),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5759 u60 60) u124 124),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u48 Z2255 48),Z7586,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨Z453,Z3341,Z453,Z453⟩,⟨(R u28 Z990 28),(R (R Z4811 u60 60) u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u38 Z1729 38),(R Z6764 u77 77),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2507⟩,⟨⟨(R u28 Z563 28),Z3733,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R Z5071 u60 60) u124 124),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120)⟩,⟨(R u38 Z1879 38),(R Z6935 u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2658⟩,⟨⟨(R Z675 u46 46),Z3837,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5471 u60 60) u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7247,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R Z2741 u54 54)⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R u69 (R Z4184 u60 60) 69) u124 124),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5784 u60 60) u124 124),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7698,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u127 (R u121 Z3057 121) 127),Z141,Z141⟩,⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R (R u69 (R Z4416 u60 60) 69) u124 124),(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5830 u60 60) u124 124),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2310,Z7728,Z2310,Z2310⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3527,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1027,(R (R Z4892 u60 60) u124 124),Z1027,Z1027⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z6837,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,(R u121 Z2535 121)⟩,⟨⟨Z576,Z3763,Z576,Z576⟩,⟨(R u57 Z1248 57),(R (R Z5163 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z6991 u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2666⟩,⟨⟨(R u7 Z716 7),Z3877,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5504 u60 60) u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2225,(R (R Z7301 u77 77) u101 101),Z2225,Z2225⟩,(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R u62 (R u57 Z3129 57) 62),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R u69 (R Z4688 u60 60) 69) u124 124),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6257 u77 77),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),Z7813,(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z3614,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R (R Z1098 u18 18) u54 54),Z4923,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R u36 Z1826 36),(R (R Z6874 u40 40) u104 104),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R (R Z2582 u18 18) u54 54)⟩,⟨⟨(R Z598 u92 92),Z3784,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1291 28),(R (R Z5188 u60 60) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2121 121),Z7071,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u56 Z2679 56)⟩,⟨⟨(R u48 Z773 48),(R u69 Z3976 69),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z5564 u60 60) u124 124),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u48 (R u36 Z2247 36) 48),(R (R (R (R Z7383 u40 40) u77 77) u101 101) u104 104),(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨Z440,(R u128 (R u127 Z3246 127) 128),Z440,Z440⟩,⟨Z980,(R (R Z4749 u60 60) u124 124),Z980,Z980⟩,⟨(R u38 (R u36 Z1723 36) 38),Z6517,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R Z7844 u40 40) u104 104),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩⟩,⟨⟨(R u28 Z552 28),Z3710,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u56 Z1195 56),(R (R Z5027 u60 60) u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u36 Z1833 36),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u82 Z2596 82)⟩,⟨⟨Z654,Z3829,Z654,Z654⟩,⟨(R Z1388 u92 92),(R (R Z5301 u60 60) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2177,Z7079,Z2177,Z2177⟩,(R (R Z2714 u120 120) u124 124)⟩,⟨⟨(R (R (R Z806 u72 72) u79 79) u112 112),(R u69 Z4036 69),(R (R (R Z806 u72 72) u79 79) u112 112),(R (R (R Z806 u72 72) u79 79) u112 112)⟩,⟨(R u62 Z1509 62),(R (R Z5766 u60 60) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u48 (R u36 Z2260 36) 48),Z7587,(R u48 (R u36 Z2260 36) 48),(R u48 (R u36 Z2260 36) 48)⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨Z478,Z3384,Z478,Z478⟩,⟨(R u82 Z999 82),(R (R Z4824 u60 60) u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z1730 38),Z6789,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u28 Z565 28),Z3737,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120),(R (R Z5100 u60 60) u124 124),(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120)⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R Z6937 u70 70),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,Z2661⟩,⟨⟨(R Z676 u46 46),Z3861,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5479 u60 60) u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2217,(R Z7294 u77 77),Z2217,Z2217⟩,(R Z2744 u54 54)⟩,⟨⟨(R u82 Z901 82),(R (R u69 (R Z4248 u60 60) 69) u124 124),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5794 u60 60) u124 124),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7699 u101 101),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z3058 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R u69 (R Z4584 u60 60) 69) u124 124),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5855 u60 60) u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2318 u46 46),(R (R Z7798 u40 40) u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3589,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1028,(R (R Z4896 u60 60) u124 124),Z1028,Z1028⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R Z6858 u40 40) u104 104),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,(R u121 Z2538 121)⟩,⟨⟨Z583,Z3778,Z583,Z583⟩,⟨(R u121 Z1265 121),(R (R Z5170 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R (R (R (R Z7022 u40 40) u70 70) u101 101) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u56 Z2667 56)⟩,⟨⟨(R u48 Z762 48),Z3878,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1469,(R (R Z5549 u60 60) u124 124),Z1469,Z1469⟩,⟨Z2239,(R Z7306 u77 77),Z2239,Z2239⟩,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u62 (R u57 Z3130 57) 62),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u28 Z975 28),(R (R u69 (R Z4704 u60 60) 69) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u1 Z1672 1),Z6305,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2402 48),(R (R Z7823 u40 40) u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z3619,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R Z4964 u60 60) u124 124),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R u36 Z1827 36),(R (R Z6876 u40 40) u104 104),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R Z2585 u18 18) u54 54)⟩,⟨⟨Z609,Z3801,Z609,Z609⟩,⟨(R u82 Z1322 82),(R (R Z5220 u60 60) u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7073,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u56 (R u36 Z2685 36) 56)⟩,⟨⟨(R u48 (R u32 Z774 32) 48),(R u69 Z3984 69),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R Z5575 u60 60) u124 124),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R u48 Z2249 48),(R (R (R Z7474 u40 40) u101 101) u104 104),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨Z447,Z3319,Z447,Z447⟩,⟨(R u28 Z987 28),(R (R Z4766 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u38 (R u36 Z1724 36) 38),Z6749,(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨⟨(R u28 Z554 28),Z3712,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z5045 u60 60) u124 124),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u36 Z1834 36),(R (R Z6923 u70 70) u77 77),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2623⟩,⟨⟨Z657,Z3830,Z657,Z657⟩,⟨(R Z1391 u92 92),(R (R Z5380 u60 60) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7198,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨⟨(R (R (R (R Z808 u72 72) u79 79) u96 96) u112 112),(R (R u69 (R Z4044 u60 60) 69) u124 124),(R (R (R (R Z808 u72 72) u79 79) u96 96) u112 112),(R (R (R (R Z808 u72 72) u79 79) u96 96) u112 112)⟩,⟨(R u62 Z1510 62),(R (R Z5777 u60 60) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2272,(R Z7634 u85 85),Z2272,Z2272⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z479,Z3451,Z479,Z479⟩,⟨(R u82 Z1008 82),(R (R Z4866 u60 60) u124 124),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6807,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u28 Z566 28),Z3738,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),Z5111,(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,⟨(R u7 Z1990 7),(R (R Z6940 u70 70) u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2662⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z3868,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5486 u60 60) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2219,(R (R Z7295 u77 77) u85 85),Z2219,Z2219⟩,(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125)⟩,⟨⟨(R u82 Z903 82),(R (R u69 (R Z4308 u60 60) 69) u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1553,(R (R Z5805 u60 60) u124 124),Z1553,Z1553⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z7717,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,(R u57 Z3032 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9450 ok9450)
